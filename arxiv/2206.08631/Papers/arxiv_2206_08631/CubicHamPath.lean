module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.CubicHamPath.Forward
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# NP-Completeness of Hamiltonian Path on 3-Regular Graphs

This module proves backward soundness of `toCubicGraph : CNF ℕ → Graph` and establishes the
unconditional `NP`-completeness of `CubicHamPath` (Hamiltonian path on 3-regular simple graphs
with unspecified endpoints, cited in `arXiv:2206.08631`, Section 3) via polynomial-time reduction
from `Cslib.Complexity.PositiveOneInExactThreeSAT`.

## Main results

- `oneSatisfiable_of_validCubicGraph_mem_CubicHamPath`: every Hamiltonian path in
  `validCubicGraph φ` yields an exact-one satisfying assignment of `φ`.
- `toCubicGraph_mem_CubicHamPath_iff`:
  `toCubicGraph φ ∈ CubicHamPath ↔ φ ∈ PositiveOneInExactThreeSAT`.
- `polyTimeReducible_PositiveOneInExactThreeSAT_CubicHamPath`, `CubicHamPath_npHard`,
  `CubicHamPath_npComplete`.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Complexity Cslib.Logic.PL

/-! ### Path-adjacency and interior-component helpers -/

/-- Two vertices are adjacent along a list path `p`. -/
private def PathAdj (p : List ℕ) (u v : ℕ) : Prop :=
  ∃ i, ∃ _ : i + 1 < p.length,
    (p[i] = u ∧ p[i + 1] = v) ∨ (p[i] = v ∧ p[i + 1] = u)

private theorem PathAdj.symm {p : List ℕ} {u v : ℕ} (h : PathAdj p u v) : PathAdj p v u := by
  obtain ⟨i, hi, h1 | h2⟩ := h
  · exact ⟨i, hi, Or.inr h1⟩
  · exact ⟨i, hi, Or.inl h2⟩

private theorem PathAdj.to_adj {p : List ℕ} {R : ℕ → ℕ → Prop} (hch : p.IsChain R)
    (hsym : ∀ a b, R a b → R b a) {u v : ℕ} (h : PathAdj p u v) : R u v := by
  obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact List.isChain_iff_getElem.1 hch i hi
  · exact hsym _ _ (List.isChain_iff_getElem.1 hch i hi)

private theorem exists_pathAdj_exit {p : List ℕ} {C : ℕ → Prop}
    (hnoend : ∀ u, C u → p.head? ≠ some u ∧ p.getLast? ≠ some u)
    (hCin : ∃ x ∈ p, C x) (hCout : ∃ z ∈ p, ¬C z) :
    ∃ u v, C u ∧ ¬C v ∧ PathAdj p u v := by
  classical
  obtain ⟨x, hx, hCx⟩ := hCin
  have hpne : p ≠ [] := by rintro rfl; simp at hx
  let Sidx : Finset (Fin p.length) := Finset.univ.filter fun k ↦ C p[k.val]
  obtain ⟨ix, hix, hxeq⟩ := List.getElem_of_mem hx
  have hS_ne : Sidx.Nonempty := ⟨⟨ix, hix⟩, by simp [Sidx, hxeq, hCx]⟩
  let imin := Sidx.min' hS_ne
  have himin_C : C p[imin.val] := (Finset.mem_filter.1 (Finset.min'_mem Sidx hS_ne)).2
  have himin_pos : 0 < imin.val := by
    by_contra h0
    have heq0 : imin.val = 0 := by omega
    have hhead : p.head? = some p[imin.val] := by
      rw [List.head?_eq_some_head hpne, List.head_eq_getElem]; simp [heq0]
    exact (hnoend _ himin_C).1 hhead
  have hprev_out : ¬C (p[imin.val - 1]'(by omega)) := by
    intro hCprev
    have hmem : (⟨imin.val - 1, by omega⟩ : Fin p.length) ∈ Sidx := by simp [Sidx, hCprev]
    have hle := Fin.le_def.1 (Finset.min'_le Sidx ⟨imin.val - 1, by omega⟩ hmem)
    dsimp at hle; omega
  have hidx : imin.val - 1 + 1 = imin.val := by omega
  exact ⟨p[imin.val], p[imin.val - 1]'(by omega), himin_C, hprev_out, imin.val - 1, by omega,
    Or.inr ⟨rfl, by simp [hidx]⟩⟩

private theorem interior_pathAdj_two {p : List ℕ} (hnd : p.Nodup) {u : ℕ}
    (hu : u ∈ p) (hnoend : p.head? ≠ some u ∧ p.getLast? ≠ some u) :
    ∃ a b : ℕ, a ≠ b ∧ ∀ w, PathAdj p u w ↔ w = a ∨ w = b := by
  have hpne : p ≠ [] := by rintro rfl; simp at hu
  obtain ⟨i, hi, hu_eq⟩ := List.getElem_of_mem hu
  have hi_pos : 0 < i := by
    by_contra h0; have hi0 : i = 0 := by omega
    apply hnoend.1
    rw [List.head?_eq_some_head hpne, List.head_eq_getElem, ← hu_eq]; simp [hi0]
  have hi_lt : i + 1 < p.length := by
    by_contra hge; have hil : i = p.length - 1 := by omega
    apply hnoend.2
    rw [List.getLast?_eq_some_getLast hpne, List.getLast_eq_getElem, ← hu_eq]; simp [hil]
  refine ⟨p[i - 1]'(by omega), p[i + 1]'hi_lt, fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hnd).1 h; omega, fun w ↦ ?_⟩
  constructor
  · rintro ⟨j, hj, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
    · have hji : j = i := (List.Nodup.getElem_inj_iff hnd).1 (h1.trans hu_eq.symm)
      subst hji; exact Or.inr rfl
    · have hji : j + 1 = i := (List.Nodup.getElem_inj_iff hnd).1 (h2.trans hu_eq.symm)
      have hj_eq : j = i - 1 := by omega
      subst hj_eq; exact Or.inl rfl
  · rintro (rfl | rfl)
    · have hidx : i - 1 + 1 = i := by omega
      exact ⟨i - 1, by omega, Or.inr ⟨rfl, by simpa [hidx] using hu_eq⟩⟩
    · exact ⟨i, hi_lt, Or.inl ⟨hu_eq, rfl⟩⟩

private theorem interior_deg3_two_of_three {p : List ℕ} {R : ℕ → ℕ → Prop}
    (hnd : p.Nodup) (hch : p.IsChain R) (hsym : ∀ a b, R a b → R b a)
    {u x y z : ℕ} (hu : u ∈ p) (hnoend : p.head? ≠ some u ∧ p.getLast? ≠ some u)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : ∀ w, R u w → w = x ∨ w = y ∨ w = z) :
    (PathAdj p u x ∧ PathAdj p u y ∧ ¬PathAdj p u z) ∨
    (PathAdj p u x ∧ ¬PathAdj p u y ∧ PathAdj p u z) ∨
    (¬PathAdj p u x ∧ PathAdj p u y ∧ PathAdj p u z) := by
  obtain ⟨a, b, hab, hpa⟩ := interior_pathAdj_two hnd hu hnoend
  have ha : a = x ∨ a = y ∨ a = z :=
    hN a ((hpa a).2 (Or.inl rfl) |>.to_adj hch hsym)
  have hb : b = x ∨ b = y ∨ b = z :=
    hN b ((hpa b).2 (Or.inr rfl) |>.to_adj hch hsym)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | exact Or.inl ⟨(hpa _).2 (Or.inl rfl), (hpa _).2 (Or.inr rfl),
        fun h ↦ by rcases (hpa _).1 h with h1 | h1; exact hxz h1.symm; exact hyz h1.symm⟩
    | exact Or.inl ⟨(hpa _).2 (Or.inr rfl), (hpa _).2 (Or.inl rfl),
        fun h ↦ by rcases (hpa _).1 h with h1 | h1; exact hyz h1.symm; exact hxz h1.symm⟩
    | exact Or.inr (Or.inl ⟨(hpa _).2 (Or.inl rfl),
        fun h ↦ by rcases (hpa _).1 h with h1 | h1; exact hxy h1.symm; exact hyz h1,
        (hpa _).2 (Or.inr rfl)⟩)
    | exact Or.inr (Or.inl ⟨(hpa _).2 (Or.inr rfl),
        fun h ↦ by rcases (hpa _).1 h with h1 | h1; exact hyz h1; exact hxy h1.symm,
        (hpa _).2 (Or.inl rfl)⟩)
    | exact Or.inr (Or.inr ⟨
        fun h ↦ by rcases (hpa _).1 h with h1 | h1; exact hxy h1; exact hxz h1,
        (hpa _).2 (Or.inl rfl), (hpa _).2 (Or.inr rfl)⟩)
    | exact Or.inr (Or.inr ⟨
        fun h ↦ by rcases (hpa _).1 h with h1 | h1; exact hxz h1; exact hxy h1,
        (hpa _).2 (Or.inr rfl), (hpa _).2 (Or.inl rfl)⟩)

private theorem k4e_forced_ends {p : List ℕ} {R : ℕ → ℕ → Prop}
    (hnd : p.Nodup) (hch : p.IsChain R) (hsym : ∀ x y, R x y → R y x)
    {u a b c d v : ℕ}
    (ha : a ∈ p) (hb : b ∈ p) (hab : a ≠ b)
    (hnoend : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → p.head? ≠ some x ∧ p.getLast? ≠ some x)
    (hN_a : ∀ w, R a w → w = u ∨ w = c ∨ w = d)
    (hN_b : ∀ w, R b w → w = v ∨ w = c ∨ w = d)
    (hN_c : ∀ w, R c w → w = a ∨ w = b ∨ w = d)
    (hN_d : ∀ w, R d w → w = a ∨ w = b ∨ w = c) :
    PathAdj p u a ∧ PathAdj p b v := by
  classical
  let K : ℕ → Prop := fun x ↦ x = a ∨ x = b ∨ x = c ∨ x = d
  have hpne : p ≠ [] := by rintro rfl; simp at ha
  let Sidx : Finset (Fin p.length) := Finset.univ.filter fun k ↦ K p[k.val]
  obtain ⟨ia, hia, haeq⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, hbeq⟩ := List.getElem_of_mem hb
  have hS_ne : Sidx.Nonempty := ⟨⟨ia, hia⟩, by simp [Sidx, K, haeq]⟩
  let imin := Sidx.min' hS_ne
  let imax := Sidx.max' hS_ne
  have himin_K : K p[imin.val] := (Finset.mem_filter.1 (Finset.min'_mem Sidx hS_ne)).2
  have himax_K : K p[imax.val] := (Finset.mem_filter.1 (Finset.max'_mem Sidx hS_ne)).2
  have hne_idx : imin.val ≠ imax.val := by
    intro heq
    have h1 := Fin.le_def.1 (Finset.min'_le Sidx ⟨ia, hia⟩ (by simp [Sidx, K, haeq]))
    have h2 := Fin.le_def.1 (Finset.le_max' Sidx ⟨ia, hia⟩ (by simp [Sidx, K, haeq]))
    have h3 := Fin.le_def.1 (Finset.min'_le Sidx ⟨ib, hib⟩ (by simp [Sidx, K, hbeq]))
    have h4 := Fin.le_def.1 (Finset.le_max' Sidx ⟨ib, hib⟩ (by simp [Sidx, K, hbeq]))
    dsimp at h1 h2 h3 h4
    have hia_ib : ia = ib := by omega
    subst hia_ib; exact hab (haeq.symm.trans hbeq)
  have hne_vert : p[imin.val] ≠ p[imax.val] := fun h ↦
    hne_idx ((List.Nodup.getElem_inj_iff hnd).1 h)
  have himin_pos : 0 < imin.val := by
    by_contra h0; have heq0 : imin.val = 0 := by omega
    exact (hnoend _ himin_K).1
      (by rw [List.head?_eq_some_head hpne, List.head_eq_getElem]; simp [heq0])
  have himax_lt : imax.val + 1 < p.length := by
    by_contra hge; have heql : imax.val = p.length - 1 := by omega
    exact (hnoend _ himax_K).2
      (by rw [List.getLast?_eq_some_getLast hpne, List.getLast_eq_getElem]; simp [heql])
  have hprev_out : ¬K (p[imin.val - 1]'(by omega)) := by
    intro hK
    have hle := Fin.le_def.1 (Finset.min'_le Sidx ⟨imin.val - 1, by omega⟩ (by simp [Sidx, hK]))
    dsimp at hle; omega
  have hnext_out : ¬K (p[imax.val + 1]'himax_lt) := by
    intro hK
    have hle := Fin.le_def.1 (Finset.le_max' Sidx ⟨imax.val + 1, himax_lt⟩ (by simp [Sidx, hK]))
    dsimp at hle; omega
  have hPA_min : PathAdj p p[imin.val] (p[imin.val - 1]'(by omega)) := by
    have hidx : imin.val - 1 + 1 = imin.val := by omega
    exact ⟨imin.val - 1, by omega, Or.inr ⟨rfl, by simp [hidx]⟩⟩
  have hPA_max : PathAdj p p[imax.val] (p[imax.val + 1]'himax_lt) :=
    ⟨imax.val, himax_lt, Or.inl ⟨rfl, rfl⟩⟩
  have hexit : ∀ x y, K x → ¬K y → R x y → (x = a ∧ y = u) ∨ (x = b ∧ y = v) := by
    intro x y hKx hKy hR
    rcases hKx with rfl | rfl | rfl | rfl
    · rcases hN_a y hR with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hKy
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hKy
    · rcases hN_b y hR with rfl | rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hKy
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hKy
    · rcases hN_c y hR with rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hKy
      · exact absurd (Or.inr (Or.inl rfl)) hKy
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hKy
    · rcases hN_d y hR with rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hKy
      · exact absurd (Or.inr (Or.inl rfl)) hKy
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hKy
  have h1 := hexit _ _ himin_K hprev_out (hPA_min.to_adj hch hsym)
  have h2 := hexit _ _ himax_K hnext_out (hPA_max.to_adj hch hsym)
  rcases h1 with ⟨ha1, hu1⟩ | ⟨hb1, hv1⟩ <;> rcases h2 with ⟨ha2, hu2⟩ | ⟨hb2, hv2⟩
  · exact absurd (ha1.trans ha2.symm) hne_vert
  · rw [ha1, hu1] at hPA_min; rw [hb2, hv2] at hPA_max
    exact ⟨hPA_min.symm, hPA_max⟩
  · rw [hb1, hv1] at hPA_min; rw [ha2, hu2] at hPA_max
    exact ⟨hPA_max.symm, hPA_min⟩
  · exact absurd (hb1.trans hb2.symm) hne_vert

/-- Core 18-vertex 3-regular XOR gadget dichotomy: either Side 1 (`e0--0` and `5--e5`) is used and
Side 2 (`e4--4` and `1--e1`) is unused, or vice versa. -/
private theorem xor_gadget_dichotomy {p : List ℕ} {R : ℕ → ℕ → Prop}
    (hnd : p.Nodup) (hch : p.IsChain R) (hsym : ∀ x y, R x y → R y x)
    {xid e0 e1 e4 e5 : ℕ}
    (hmem : ∀ l < 18, vXOR xid l ∈ p)
    (hnoend : ∀ l < 18, p.head? ≠ some (vXOR xid l) ∧ p.getLast? ≠ some (vXOR xid l))
    (houts : ∃ z ∈ p, ∀ l < 18, z ≠ vXOR xid l)
    (he0 : ∀ l < 18, e0 ≠ vXOR xid l) (he1 : ∀ l < 18, e1 ≠ vXOR xid l)
    (he4 : ∀ l < 18, e4 ≠ vXOR xid l) (he5 : ∀ l < 18, e5 ≠ vXOR xid l)
    (hN : ∀ l < 18, ∀ w, R (vXOR xid l) w →
      (∃ l2 ∈ xorIntNeighbors l, w = vXOR xid l2) ∨
      (l = 0 ∧ w = e0) ∨ (l = 1 ∧ w = e1) ∨ (l = 4 ∧ w = e4) ∨ (l = 5 ∧ w = e5)) :
    (PathAdj p e0 (vXOR xid 0) ↔ PathAdj p (vXOR xid 5) e5) ∧
    (PathAdj p e4 (vXOR xid 4) ↔ PathAdj p (vXOR xid 1) e1) ∧
    (PathAdj p e0 (vXOR xid 0) ↔ ¬PathAdj p e4 (vXOR xid 4)) := by
  have hneq : ∀ a b, a < 18 → b < 18 → a ≠ b → vXOR xid a ≠ vXOR xid b :=
    fun a b ha hb hne h ↦ hne (vXOR_inj ha hb h).2
  have hN_int : ∀ l < 18, ∀ w, R (vXOR xid l) w →
      (l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 4 ∧ l ≠ 5) → ∃ l2 ∈ xorIntNeighbors l, w = vXOR xid l2 := by
    intro l hl w hw hnp
    rcases hN l hl w hw with h | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h
    all_goals omega
  -- Step 1: Apply `k4e_forced_ends` to the 3 `K₄ - e` chains
  have hk0 : PathAdj p (vXOR xid 0) (vXOR xid 6) ∧ PathAdj p (vXOR xid 7) (vXOR xid 1) := by
    refine k4e_forced_ends (c := vXOR xid 8) (d := vXOR xid 9) hnd hch hsym
      (hmem 6 (by omega)) (hmem 7 (by omega))
      (hneq 6 7 (by omega) (by omega) (by omega))
      (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> exact hnoend _ (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_6] using hN_int 6 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_7] using hN_int 7 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_8] using hN_int 8 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_9] using hN_int 9 (by omega) w hw (by omega))
  have hk1 : PathAdj p (vXOR xid 2) (vXOR xid 10) ∧ PathAdj p (vXOR xid 11) (vXOR xid 3) := by
    refine k4e_forced_ends (c := vXOR xid 12) (d := vXOR xid 13) hnd hch hsym
      (hmem 10 (by omega)) (hmem 11 (by omega))
      (hneq 10 11 (by omega) (by omega) (by omega))
      (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> exact hnoend _ (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_10] using hN_int 10 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_11] using hN_int 11 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_12] using hN_int 12 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_13] using hN_int 13 (by omega) w hw (by omega))
  have hk2 : PathAdj p (vXOR xid 4) (vXOR xid 14) ∧ PathAdj p (vXOR xid 15) (vXOR xid 5) := by
    refine k4e_forced_ends (c := vXOR xid 16) (d := vXOR xid 17) hnd hch hsym
      (hmem 14 (by omega)) (hmem 15 (by omega))
      (hneq 14 15 (by omega) (by omega) (by omega))
      (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> exact hnoend _ (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_14] using hN_int 14 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_15] using hN_int 15 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_16] using hN_int 16 (by omega) w hw (by omega))
      (fun w hw ↦ by simpa [xorIntNeighbors_17] using hN_int 17 (by omega) w hw (by omega))
  -- Step 2: Each of `0..5` already uses its chain edge, so uses exactly 1 of its other 2 edges
  have hdeg0 : PathAdj p (vXOR xid 0) e0 ↔ ¬PathAdj p (vXOR xid 0) (vXOR xid 3) := by
    have hd := interior_deg3_two_of_three hnd hch hsym (hmem 0 (by omega)) (hnoend 0 (by omega))
      (hneq 6 3 (by omega) (by omega) (by omega)) (fun h ↦ he0 6 (by omega) h.symm)
      (fun h ↦ he0 3 (by omega) h.symm) fun w hw ↦ by
        rcases hN 0 (by omega) w hw with ⟨l2, hl2, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp only [xorIntNeighbors_0, List.mem_cons, List.not_mem_nil, or_false] at hl2
          rcases hl2 with rfl | rfl <;> simp
        · exact Or.inr (Or.inr rfl)
        all_goals omega
    rcases hd with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h0, _, _⟩
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h1 h⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    · exact absurd hk0.1 h0
  have hdeg3 : PathAdj p (vXOR xid 3) (vXOR xid 0) ↔ ¬PathAdj p (vXOR xid 3) (vXOR xid 4) := by
    have hd := interior_deg3_two_of_three hnd hch hsym (hmem 3 (by omega)) (hnoend 3 (by omega))
      (hneq 11 4 (by omega) (by omega) (by omega)) (hneq 11 0 (by omega) (by omega) (by omega))
      (hneq 4 0 (by omega) (by omega) (by omega)) fun w hw ↦ by
        simpa [xorIntNeighbors_3] using hN_int 3 (by omega) w hw (by omega)
    rcases hd with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h0, _, _⟩
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h1 h⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    · exact absurd hk1.2.symm h0
  have hdeg4 : PathAdj p (vXOR xid 4) e4 ↔ ¬PathAdj p (vXOR xid 4) (vXOR xid 3) := by
    have hd := interior_deg3_two_of_three hnd hch hsym (hmem 4 (by omega)) (hnoend 4 (by omega))
      (hneq 14 3 (by omega) (by omega) (by omega)) (fun h ↦ he4 14 (by omega) h.symm)
      (fun h ↦ he4 3 (by omega) h.symm) fun w hw ↦ by
        rcases hN 4 (by omega) w hw with ⟨l2, hl2, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · simp only [xorIntNeighbors_4, List.mem_cons, List.not_mem_nil, or_false] at hl2
          rcases hl2 with rfl | rfl <;> simp
        · omega
        · omega
        · exact Or.inr (Or.inr rfl)
        · omega
    rcases hd with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h0, _, _⟩
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h1 h⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    · exact absurd hk2.1 h0
  have hdeg1 : PathAdj p (vXOR xid 1) e1 ↔ ¬PathAdj p (vXOR xid 1) (vXOR xid 2) := by
    have hd := interior_deg3_two_of_three hnd hch hsym (hmem 1 (by omega)) (hnoend 1 (by omega))
      (hneq 7 2 (by omega) (by omega) (by omega)) (fun h ↦ he1 7 (by omega) h.symm)
      (fun h ↦ he1 2 (by omega) h.symm) fun w hw ↦ by
        rcases hN 1 (by omega) w hw with ⟨l2, hl2, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp only [xorIntNeighbors_1, List.mem_cons, List.not_mem_nil, or_false] at hl2
          rcases hl2 with rfl | rfl <;> simp
        · omega
        · exact Or.inr (Or.inr rfl)
        all_goals omega
    rcases hd with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h0, _, _⟩
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h1 h⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    · exact absurd hk0.2.symm h0
  have hdeg2 : PathAdj p (vXOR xid 2) (vXOR xid 1) ↔ ¬PathAdj p (vXOR xid 2) (vXOR xid 5) := by
    have hd := interior_deg3_two_of_three hnd hch hsym (hmem 2 (by omega)) (hnoend 2 (by omega))
      (hneq 10 1 (by omega) (by omega) (by omega)) (hneq 10 5 (by omega) (by omega) (by omega))
      (hneq 1 5 (by omega) (by omega) (by omega)) fun w hw ↦ by
        simpa [xorIntNeighbors_2] using hN_int 2 (by omega) w hw (by omega)
    rcases hd with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h0, _, _⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h2 h⟩
    · exact absurd hk1.1 h0
  have hdeg5 : PathAdj p (vXOR xid 5) e5 ↔ ¬PathAdj p (vXOR xid 5) (vXOR xid 2) := by
    have hd := interior_deg3_two_of_three hnd hch hsym (hmem 5 (by omega)) (hnoend 5 (by omega))
      (hneq 15 2 (by omega) (by omega) (by omega)) (fun h ↦ he5 15 (by omega) h.symm)
      (fun h ↦ he5 2 (by omega) h.symm) fun w hw ↦ by
        rcases hN 5 (by omega) w hw with ⟨l2, hl2, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · simp only [xorIntNeighbors_5, List.mem_cons, List.not_mem_nil, or_false] at hl2
          rcases hl2 with rfl | rfl <;> simp
        · omega
        · omega
        · omega
        · exact Or.inr (Or.inr rfl)
    rcases hd with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h0, _, _⟩
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h1 h⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    · exact absurd hk2.2.symm h0
  have h04 : PathAdj p e0 (vXOR xid 0) ↔ ¬PathAdj p e4 (vXOR xid 4) := by
    constructor
    · intro h0 h4
      have h03 : ¬PathAdj p (vXOR xid 0) (vXOR xid 3) := hdeg0.1 h0.symm
      have h43 : ¬PathAdj p (vXOR xid 4) (vXOR xid 3) := hdeg4.1 h4.symm
      exact h03 (hdeg3.2 fun h ↦ h43 h.symm).symm
    · intro hn4
      have h43 : PathAdj p (vXOR xid 4) (vXOR xid 3) := by
        by_contra h; exact hn4 (hdeg4.2 h).symm
      have h30 : ¬PathAdj p (vXOR xid 3) (vXOR xid 0) := fun h ↦ hdeg3.1 h h43.symm
      exact (hdeg0.2 fun h ↦ h30 h.symm).symm
  have h51 : PathAdj p (vXOR xid 5) e5 ↔ ¬PathAdj p (vXOR xid 1) e1 := by
    constructor
    · intro h5 h1
      have h52 : ¬PathAdj p (vXOR xid 5) (vXOR xid 2) := hdeg5.1 h5
      have h12 : ¬PathAdj p (vXOR xid 1) (vXOR xid 2) := hdeg1.1 h1
      exact h12 (hdeg2.2 fun h ↦ h52 h.symm).symm
    · intro hn1
      have h12 : PathAdj p (vXOR xid 1) (vXOR xid 2) := by
        by_contra h; exact hn1 (hdeg1.2 h)
      have h25 : ¬PathAdj p (vXOR xid 2) (vXOR xid 5) := hdeg2.1 h12.symm
      exact hdeg5.2 fun h ↦ h25 h.symm
  -- Step 3: Exclude the two closed-12-cycle swapping configurations
  have h05 : PathAdj p e0 (vXOR xid 0) ↔ PathAdj p (vXOR xid 5) e5 := by
    constructor
    · intro h0_use
      by_contra h5_no
      have h4_no : ¬PathAdj p (vXOR xid 4) e4 := fun h ↦ (h04.1 h0_use) h.symm
      have h03_no : ¬PathAdj p (vXOR xid 0) (vXOR xid 3) := hdeg0.1 h0_use.symm
      have h25_yes : PathAdj p (vXOR xid 5) (vXOR xid 2) := by
        by_contra h; exact h5_no (hdeg5.2 h)
      have h21_no : ¬PathAdj p (vXOR xid 2) (vXOR xid 1) := fun h ↦ (hdeg2.1 h) h25_yes.symm
      let C : ℕ → Prop := fun x ↦ ∃ l ∈ ([2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ),
        x = vXOR xid l
      have hC_lt : ∀ l ∈ ([2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ), l < 18 := by
        decide
      obtain ⟨z, hz, hz_out⟩ := houts
      obtain ⟨u, v, ⟨l, hl, rfl⟩, hv_out, hPA⟩ := exists_pathAdj_exit (C := C)
        (fun _ ⟨l, hl, hx⟩ ↦ by subst hx; exact hnoend l (hC_lt l hl))
        ⟨vXOR xid 2, hmem 2 (by omega), 2, by decide, rfl⟩
        ⟨z, hz, fun ⟨l, hl, h⟩ ↦ hz_out l (hC_lt l hl) h⟩
      have hR := hPA.to_adj hch hsym
      rcases hN l (hC_lt l hl) v hR with ⟨l2, hl2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hfin : ∀ a ∈ ([2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ),
            ∀ b ∈ xorIntNeighbors a,
              b ∈ ([2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ) ∨
              (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide
        rcases hfin l hl l2 hl2 with hin | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv_out ⟨l2, hin, rfl⟩
        · exact h03_no hPA.symm
        · exact h21_no hPA
      · simp at hl
      · simp at hl
      · exact h4_no hPA
      · exact h5_no hPA
    · intro h5_use
      by_contra h0_no
      have h1_no : ¬PathAdj p (vXOR xid 1) e1 := h51.1 h5_use
      have h03_yes : PathAdj p (vXOR xid 0) (vXOR xid 3) := by
        by_contra h; exact h0_no (hdeg0.2 h).symm
      have h34_no : ¬PathAdj p (vXOR xid 3) (vXOR xid 4) := hdeg3.1 h03_yes.symm
      have h25_no : ¬PathAdj p (vXOR xid 5) (vXOR xid 2) := hdeg5.1 h5_use
      let C' : ℕ → Prop := fun x ↦ ∃ l ∈ ([0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ),
        x = vXOR xid l
      have hC_lt : ∀ l ∈ ([0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ), l < 18 := by decide
      obtain ⟨z, hz, hz_out⟩ := houts
      obtain ⟨u, v, ⟨l, hl, rfl⟩, hv_out, hPA⟩ := exists_pathAdj_exit (C := C')
        (fun _ ⟨l, hl, hx⟩ ↦ by subst hx; exact hnoend l (hC_lt l hl))
        ⟨vXOR xid 0, hmem 0 (by omega), 0, by decide, rfl⟩
        ⟨z, hz, fun ⟨l, hl, h⟩ ↦ hz_out l (hC_lt l hl) h⟩
      have hR := hPA.to_adj hch hsym
      rcases hN l (hC_lt l hl) v hR with ⟨l2, hl2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hfin : ∀ a ∈ ([0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ),
            ∀ b ∈ xorIntNeighbors a,
              b ∈ ([0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ) ∨
              (a = 3 ∧ b = 4) ∨ (a = 2 ∧ b = 5) := by decide
        rcases hfin l hl l2 hl2 with hin | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv_out ⟨l2, hin, rfl⟩
        · exact h34_no hPA
        · exact h25_no hPA.symm
      · exact h0_no hPA.symm
      · exact h1_no hPA
      · simp at hl
      · simp at hl
  have h41 : PathAdj p e4 (vXOR xid 4) ↔ PathAdj p (vXOR xid 1) e1 := by
    constructor
    · intro h4
      by_contra hn1
      exact h04.1 (h05.2 (h51.2 hn1)) h4
    · intro h1
      by_contra hn4
      exact h51.1 (h05.1 (h04.2 hn4)) h1
  exact ⟨h05, h41, h04⟩

/-- Backward soundness: every Hamiltonian path in `validCubicGraph φ` (for a nonempty well-formed
positive exact-3-CNF formula `φ`) induces an exact-one satisfying assignment of `φ`. -/
theorem oneSatisfiable_of_validCubicGraph_mem_CubicHamPath {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    (hmem : validCubicGraph φ ∈ CubicHamPath) : φ.OneSatisfiable := by
  classical
  rw [mem_CubicHamPath_iff] at hmem
  obtain ⟨_, p, hnd, hcov, _, hch⟩ := hmem
  have hP := pearlList_length_pos hWF
  have hsym : ∀ a b, (validCubicGraph φ).toSimpleGraph.Adj a b →
      (validCubicGraph φ).toSimpleGraph.Adj b a := fun _ _ h ↦ h.symm
  have hp_mem : ∀ u, u ∈ validCubicVertices φ → u ∈ p := fun u hu ↦ (hcov u).2 hu
  have hS_in : vS ∈ p := hp_mem vS (mem_validCubicVertices_iff.2 (Or.inl vS_lt_ten))
  -- Step 1: Endpoints lie in `< 5` and `[5, 10)`, so every vertex `≥ 10` is interior in `p`
  have hendS : (∃ a, p.head? = some a ∧ a < 5) ∨ (∃ b, p.getLast? = some b ∧ b < 5) := by
    refine endpoint_in_of_single_exit hnd hch hsym (S := fun u ↦ u < 5) (anchor := vS) ?_ ?_ ?_
    · intro u v hadj hu hv
      rcases (lt_five_iff_capS u).1 hu with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rcases (by simpa using (validCubicGraph_adj_vCapS (φ := φ) (r := 0) (by omega) v).1 hadj)
          with rfl | rfl | rfl
        · exact absurd vS_lt_five hv
        · exact absurd (vCapS_lt_five (by omega)) hv
        · exact absurd (vCapS_lt_five (by omega)) hv
      · rcases (by simpa using (validCubicGraph_adj_vCapS (φ := φ) (r := 1) (by omega) v).1 hadj)
          with rfl | rfl | rfl
        · exact absurd vS_lt_five hv
        · exact absurd (vCapS_lt_five (by omega)) hv
        · exact absurd (vCapS_lt_five (by omega)) hv
      · rcases (by simpa using (validCubicGraph_adj_vCapS (φ := φ) (r := 2) (by omega) v).1 hadj)
          with rfl | rfl | rfl
        · exact absurd (vCapS_lt_five (by omega)) hv
        · exact absurd (vCapS_lt_five (by omega)) hv
        · exact absurd (vCapS_lt_five (by omega)) hv
      · rcases (by simpa using (validCubicGraph_adj_vCapS (φ := φ) (r := 3) (by omega) v).1 hadj)
          with rfl | rfl | rfl
        · exact absurd (vCapS_lt_five (by omega)) hv
        · exact absurd (vCapS_lt_five (by omega)) hv
        · exact absurd (vCapS_lt_five (by omega)) hv
    · exact ⟨0, 1, hp_mem 0 (mem_validCubicVertices_iff.2 (Or.inl (by omega))),
        hp_mem 1 (mem_validCubicVertices_iff.2 (Or.inl (by omega))), by omega, by omega, by omega⟩
    · exact ⟨5, hp_mem 5 (mem_validCubicVertices_iff.2 (Or.inl (by omega))), by omega⟩
  have hendT : (∃ a, p.head? = some a ∧ 5 ≤ a ∧ a < 10) ∨
      (∃ b, p.getLast? = some b ∧ 5 ≤ b ∧ b < 10) := by
    refine endpoint_in_of_single_exit hnd hch hsym (S := fun u ↦ 5 ≤ u ∧ u < 10) (anchor := vT)
      ?_ ?_ ?_
    · intro u v hadj hu hv
      rcases (mem_five_ten_iff_capT u).1 hu with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rcases (by simpa using (validCubicGraph_adj_vCapT (φ := φ) (r := 0) (by omega) v).1 hadj)
          with rfl | rfl | rfl
        · exact absurd ⟨vT_ge_five, vT_lt_ten⟩ hv
        · exact absurd ⟨by have := vCapT_ge_six 2; omega, vCapT_lt_ten (by omega)⟩ hv
        · exact absurd ⟨by have := vCapT_ge_six 3; omega, vCapT_lt_ten (by omega)⟩ hv
      · rcases (by simpa using (validCubicGraph_adj_vCapT (φ := φ) (r := 1) (by omega) v).1 hadj)
          with rfl | rfl | rfl
        · exact absurd ⟨vT_ge_five, vT_lt_ten⟩ hv
        · exact absurd ⟨by have := vCapT_ge_six 2; omega, vCapT_lt_ten (by omega)⟩ hv
        · exact absurd ⟨by have := vCapT_ge_six 3; omega, vCapT_lt_ten (by omega)⟩ hv
      · rcases (by simpa using (validCubicGraph_adj_vCapT (φ := φ) (r := 2) (by omega) v).1 hadj)
          with rfl | rfl | rfl
        · exact absurd ⟨by have := vCapT_ge_six 0; omega, vCapT_lt_ten (by omega)⟩ hv
        · exact absurd ⟨by have := vCapT_ge_six 1; omega, vCapT_lt_ten (by omega)⟩ hv
        · exact absurd ⟨by have := vCapT_ge_six 3; omega, vCapT_lt_ten (by omega)⟩ hv
      · rcases (by simpa using (validCubicGraph_adj_vCapT (φ := φ) (r := 3) (by omega) v).1 hadj)
          with rfl | rfl | rfl
        · exact absurd ⟨by have := vCapT_ge_six 0; omega, vCapT_lt_ten (by omega)⟩ hv
        · exact absurd ⟨by have := vCapT_ge_six 1; omega, vCapT_lt_ten (by omega)⟩ hv
        · exact absurd ⟨by have := vCapT_ge_six 2; omega, vCapT_lt_ten (by omega)⟩ hv
    · exact ⟨5, 6, hp_mem 5 (mem_validCubicVertices_iff.2 (Or.inl (by omega))),
        hp_mem 6 (mem_validCubicVertices_iff.2 (Or.inl (by omega))), by omega, by omega, by omega⟩
    · exact ⟨0, hp_mem 0 (mem_validCubicVertices_iff.2 (Or.inl (by omega))), by omega⟩
  have hge10_noend : ∀ u, 10 ≤ u → p.head? ≠ some u ∧ p.getLast? ≠ some u := by
    intro u hu
    rcases hendS with ⟨a, ha, ha5⟩ | ⟨b, hb, hb5⟩ <;>
    rcases hendT with ⟨c, hc, hc5, hc10⟩ | ⟨d, hd, hd5, hd10⟩
    · rw [ha] at hc; obtain rfl := Option.some.inj hc; omega
    · constructor
      · intro h; rw [ha] at h; obtain rfl := Option.some.inj h; omega
      · intro h; rw [hd] at h; obtain rfl := Option.some.inj h; omega
    · constructor
      · intro h; rw [hc] at h; obtain rfl := Option.some.inj h; omega
      · intro h; rw [hb] at h; obtain rfl := Option.some.inj h; omega
    · rw [hb] at hd; obtain rfl := Option.some.inj hd; omega
  -- Step 2: Instantiate `xor_gadget_dichotomy` for every clause-XOR and consistency-XOR
  have hCX_dich : ∀ (ci si : ℕ) (hci : ci < φ.length) (hsi : si < 3)
      (pi : ℕ) (hpi : pi < (pearlList φ).length) (hpeq : ((pearlList φ)[pi]'hpi).1 = (ci, si)),
      let e0 := if ((pearlList φ)[pi]'hpi).2.1 then vXOR (consXorId (pi - 1)) 5 else vJO pi
      (PathAdj p e0 (vXOR (clauseXorId ci si) 0) ↔
        PathAdj p (vXOR (clauseXorId ci si) 5) (vJI pi)) ∧
      (PathAdj p (clausePortVert ci si) (vXOR (clauseXorId ci si) 4) ↔
        PathAdj p (vXOR (clauseXorId ci si) 1) (vCL ci 4)) ∧
      (PathAdj p e0 (vXOR (clauseXorId ci si) 0) ↔
        ¬PathAdj p (clausePortVert ci si) (vXOR (clauseXorId ci si) 4)) := by
    intro ci si hci hsi pi hpi hpeq
    refine xor_gadget_dichotomy hnd hch hsym
      (fun l hl ↦ hp_mem _ (mem_validCubicVertices_iff.2
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨ci, hci, si, hsi, l, hl, rfl⟩))))))
      (fun l _ ↦ hge10_noend _ (vXOR_ge_ten _ _))
      ⟨vS, hS_in, fun l _ ↦ vS_ne_vXOR _ _⟩
      (fun l hl h ↦ by
        split_ifs at h
        · exact clauseXorId_ne_consXorId ci si (pi - 1) (vXOR_inj (by omega) hl h).1.symm
        · exact absurd h (vJO_ne_vXOR _ _ _))
      (fun l _ h ↦ absurd h (vCL_ne_vXOR _ _ _ _))
      (fun l _ h ↦ absurd h (clausePortVert_ne_vXOR _ _ _ _))
      (fun l _ h ↦ absurd h (vJI_ne_vXOR _ _ _))
      fun l hl w hw ↦ ?_
    rcases (validCubicGraph_adj_vXOR_clause hci hsi hpi hpeq hl w).1 hw with h1 | h2
    · exact Or.inl h1
    · rcases (clauseXorPortExt_eq_some_iff hpi).1 h2 with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hVX_dich : ∀ (pi : ℕ) (hpi : pi < (pearlList φ).length)
      (hnext : ((pearlList φ)[pi]'hpi).2.2 = true) (hpi1 : pi + 1 < (pearlList φ).length),
      let q1 := (pearlList φ)[pi + 1]'hpi1
      (PathAdj p (vJO (pi + 1)) (vXOR (consXorId pi) 0) ↔
        PathAdj p (vXOR (consXorId pi) 5) (vXOR (clauseXorId q1.1.1 q1.1.2) 0)) ∧
      (PathAdj p (vJO pi) (vXOR (consXorId pi) 4) ↔
        PathAdj p (vXOR (consXorId pi) 1) (vJI pi)) ∧
      (PathAdj p (vJO (pi + 1)) (vXOR (consXorId pi) 0) ↔
        ¬PathAdj p (vJO pi) (vXOR (consXorId pi) 4)) := by
    intro pi hpi hnext hpi1
    refine xor_gadget_dichotomy hnd hch hsym
      (fun l hl ↦ hp_mem _ (mem_validCubicVertices_iff.2
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨pi, hpi, hnext, l, hl, rfl⟩))))))
      (fun l _ ↦ hge10_noend _ (vXOR_ge_ten _ _))
      ⟨vS, hS_in, fun l _ ↦ vS_ne_vXOR _ _⟩
      (fun l _ h ↦ absurd h (vJO_ne_vXOR _ _ _))
      (fun l _ h ↦ absurd h (vJI_ne_vXOR _ _ _))
      (fun l _ h ↦ absurd h (vJO_ne_vXOR _ _ _))
      (fun l hl h ↦ clauseXorId_ne_consXorId _ _ pi (vXOR_inj (by omega) hl h).1)
      fun l hl w hw ↦ ?_
    rcases (validCubicGraph_adj_vXOR_cons hpi hnext hl w).1 hw with h1 | h2
    · exact Or.inl h1
    · rcases (consXorPortExt_eq_some_iff hpi1).1 h2 with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  -- Step 3: Pearl rail predicates and local cycle-exclusion `usedTrue pi ↔ ¬usedFalse pi`
  let usedTrue : ∀ pi (hpi : pi < (pearlList φ).length), Prop := fun pi hpi ↦
    let q := (pearlList φ)[pi]'hpi
    PathAdj p (vJO pi) (if q.2.1 then vXOR (consXorId (pi - 1)) 0
      else vXOR (clauseXorId q.1.1 q.1.2) 0)
  let usedFalse : ∀ pi (hpi : pi < (pearlList φ).length), Prop := fun pi hpi ↦
    let q := (pearlList φ)[pi]'hpi
    PathAdj p (vJO pi) (if q.2.2 then vXOR (consXorId pi) 4 else vJI pi)
  have htrue_to_CX : ∀ pi (hpi : pi < (pearlList φ).length),
      let q := (pearlList φ)[pi]'hpi
      usedTrue pi hpi ↔ PathAdj p (vXOR (clauseXorId q.1.1 q.1.2) 5) (vJI pi) := by
    intro pi hpi
    have hqb := pearlList_slot_lt hpi
    have hdCX := hCX_dich _ _ hqb.1 hqb.2 pi hpi rfl
    cases hpr : ((pearlList φ)[pi]'hpi).2.1
    · simpa [usedTrue, hpr] using hdCX.1
    · have hp_pos : 0 < pi := by
        by_contra h0; have hp0 : pi = 0 := by omega
        have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, hpr] at this
      have hidx : pi - 1 + 1 = pi := by omega
      have hstep := (pearlList_step_properties (φ := φ) (p := pi - 1) (by omega)).1
      have hn_prev : ((pearlList φ)[pi - 1]'(by omega)).2.2 = true := by
        simpa [hidx, hpr] using hstep.symm
      have hdVX := hVX_dich (pi - 1) (by omega) hn_prev (by omega)
      have h1 : PathAdj p (vJO pi) (vXOR (consXorId (pi - 1)) 0) ↔
          PathAdj p (vXOR (consXorId (pi - 1)) 5)
            (vXOR (clauseXorId ((pearlList φ)[pi]'hpi).1.1 ((pearlList φ)[pi]'hpi).1.2) 0) := by
        simpa [hidx] using hdVX.1
      have h2 : PathAdj p (vXOR (consXorId (pi - 1)) 5)
            (vXOR (clauseXorId ((pearlList φ)[pi]'hpi).1.1 ((pearlList φ)[pi]'hpi).1.2) 0) ↔
          PathAdj p (vXOR (clauseXorId ((pearlList φ)[pi]'hpi).1.1
            ((pearlList φ)[pi]'hpi).1.2) 5) (vJI pi) := by
        simpa [hpr] using hdCX.1
      simpa [usedTrue, hpr] using h1.trans h2
  have hpearl_xor : ∀ pi (hpi : pi < (pearlList φ).length),
      usedTrue pi hpi ↔ ¬usedFalse pi hpi := by
    intro pi hpi
    let q := (pearlList φ)[pi]'hpi
    have hqb := pearlList_slot_lt hpi
    have hJO_deg := interior_deg3_two_of_three hnd hch hsym
      (hp_mem _ (mem_validCubicVertices_iff.2 (Or.inr (Or.inl ⟨pi, hpi, Or.inl rfl⟩))))
      (hge10_noend _ (vJO_ge_ten _))
      (by split_ifs <;> first | exact vS_ne_vXOR _ _ | exact vJI_ne_vXOR _ _ _)
      (by split_ifs <;> first | exact vS_ne_vXOR _ _ | exact vS_ne_vJI _ |
        exact vJI_ne_vXOR _ _ _ | (intro h; have := vJI_inj h; omega))
      (by split_ifs <;> first | exact (vJI_ne_vXOR _ _ _).symm |
        exact fun h ↦ clauseXorId_ne_consXorId _ _ _ (vXOR_inj (by omega) (by omega) h).1 |
        exact fun h ↦ by have := (vXOR_inj (by omega) (by omega) h).2; omega)
      fun w hw ↦ (validCubicGraph_adj_vJO hpi w).1 hw
    have hJI_deg := interior_deg3_two_of_three hnd hch hsym
      (hp_mem _ (mem_validCubicVertices_iff.2 (Or.inr (Or.inl ⟨pi, hpi, Or.inr rfl⟩))))
      (hge10_noend _ (vJI_ge_ten _))
      (by split_ifs <;> first | exact vJO_ne_vXOR _ _ _ | exact vCL_ne_vXOR _ _ _ _)
      (by split_ifs <;> first | exact vJO_ne_vXOR _ _ _ | exact vCL_ne_vXOR _ _ _ _ |
        exact (vJO_ne_vCL _ _ _).symm | (intro h; have := vJO_inj h; omega))
      (by split_ifs <;> first | exact (vJO_ne_vXOR _ _ _).symm |
        exact fun h ↦ clauseXorId_ne_consXorId _ _ _ (vXOR_inj (by omega) (by omega) h).1)
      fun w hw ↦ (validCubicGraph_adj_vJI hpi w).1 hw
    have hnot_both : ¬(usedTrue pi hpi ∧ usedFalse pi hpi) := by
      rintro ⟨hT, hF⟩
      have hJO_no_prev : ¬PathAdj p (vJO pi) (if pi = 0 then vS else vJI (pi - 1)) := by
        rcases hJO_deg with ⟨_, _, hn⟩ | ⟨_, hn, _⟩ | ⟨hn, _, _⟩
        · exact absurd hF hn
        · exact absurd hT hn
        · exact hn
      have hCX5 : PathAdj p (vJI pi) (vXOR (clauseXorId q.1.1 q.1.2) 5) :=
        ((htrue_to_CX pi hpi).1 hT).symm
      have hF_JI : PathAdj p (vJI pi) (if q.2.2 then vXOR (consXorId pi) 1 else vJO pi) := by
        cases hnx : q.2.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (by simpa [usedFalse, q, hnx] using hF : PathAdj p (vJO pi) (vJI pi)).symm
        · simp only [↓reduceIte]
          have hpi1 : pi + 1 < (pearlList φ).length := by
            by_contra hge; have hlast : pi = (pearlList φ).length - 1 := by omega
            have hf := pearlList_hasNext_last (φ := φ) hP; simp [← hlast, q, hnx] at hf
          have hdVX := hVX_dich pi hpi hnx hpi1
          exact (hdVX.2.1.1 (by simpa [usedFalse, q, hnx] using hF)).symm
      have hJI_no_next : ¬PathAdj p (vJI pi)
          (if pi + 1 < (pearlList φ).length then vJO (pi + 1) else vCL 0 0) := by
        rcases hJI_deg with ⟨_, _, hn⟩ | ⟨_, hn, _⟩ | ⟨hn, _, _⟩
        · exact absurd hF_JI hn
        · exact absurd hCX5 hn
        · exact hn
      let C : ℕ → Prop := fun x ↦
        x = vJO pi ∨ x = vJI pi ∨
        (∃ l < 18, x = vXOR (clauseXorId q.1.1 q.1.2) l) ∨
        (q.2.1 = true ∧ ∃ l < 18, x = vXOR (consXorId (pi - 1)) l) ∨
        (q.2.2 = true ∧ ∃ l < 18, x = vXOR (consXorId pi) l)
      have hC_ge10 : ∀ x, C x → 10 ≤ x := by
        rintro x (rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩)
        · exact vJO_ge_ten _
        · exact vJI_ge_ten _
        · exact vXOR_ge_ten _ _
        · exact vXOR_ge_ten _ _
        · exact vXOR_ge_ten _ _
      obtain ⟨u, v, hCu, hv_out, hPA⟩ := exists_pathAdj_exit (C := C)
        (fun x hx ↦ hge10_noend x (hC_ge10 x hx))
        ⟨vJO pi, hp_mem _ (mem_validCubicVertices_iff.2 (Or.inr (Or.inl ⟨pi, hpi, Or.inl rfl⟩))),
          Or.inl rfl⟩
        ⟨vS, hS_in, fun hCS ↦ by have := hC_ge10 vS hCS; have := vS_lt_ten; omega⟩
      have hR := hPA.to_adj hch hsym
      rcases hCu with rfl | rfl | ⟨l, hl, rfl⟩ | ⟨hpr, l, hl, rfl⟩ | ⟨hnx, l, hl, rfl⟩
      · rcases (validCubicGraph_adj_vJO hpi v).1 hR with rfl | rfl | rfl
        · exact hJO_no_prev hPA
        · by_cases hpr : ((pearlList φ)[pi]'hpi).2.1 = true
          · simp only [hpr, ↓reduceIte] at hv_out
            exact hv_out (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpr, 0, by omega, rfl⟩))))
          · simp only [hpr] at hv_out
            exact hv_out (Or.inr (Or.inr (Or.inl ⟨0, by omega, rfl⟩)))
        · by_cases hnx : ((pearlList φ)[pi]'hpi).2.2 = true
          · simp only [hnx, ↓reduceIte] at hv_out
            exact hv_out (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnx, 4, by omega, rfl⟩))))
          · simp only [hnx] at hv_out
            exact hv_out (Or.inr (Or.inl rfl))
      · rcases (validCubicGraph_adj_vJI hpi v).1 hR with rfl | rfl | rfl
        · exact hJI_no_next hPA
        · exact hv_out (Or.inr (Or.inr (Or.inl ⟨5, by omega, rfl⟩)))
        · by_cases hnx : ((pearlList φ)[pi]'hpi).2.2 = true
          · simp only [hnx, ↓reduceIte] at hv_out
            exact hv_out (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnx, 1, by omega, rfl⟩))))
          · simp only [hnx] at hv_out
            exact hv_out (Or.inl rfl)
      · rcases (validCubicGraph_adj_vXOR_clause hqb.1 hqb.2 hpi rfl hl v).1 hR with
          ⟨l2, hl2, rfl⟩ | hext
        · exact hv_out (Or.inr (Or.inr (Or.inl ⟨l2, (by
            have hfin : ∀ a ∈ List.range 18, ∀ b ∈ xorIntNeighbors a, b < 18 := by decide
            exact hfin l (List.mem_range.2 hl) l2 hl2), rfl⟩)))
        · have hdCX := hCX_dich _ _ hqb.1 hqb.2 pi hpi rfl
          have hCX0 : PathAdj p (if q.2.1 then vXOR (consXorId (pi - 1)) 5 else vJO pi)
              (vXOR (clauseXorId q.1.1 q.1.2) 0) := hdCX.1.2 hCX5.symm
          rcases (clauseXorPortExt_eq_some_iff hpi).1 hext with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hpr : ((pearlList φ)[pi]'hpi).2.1 = true
            · simp only [hpr, ↓reduceIte] at hv_out
              exact hv_out (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpr, 5, by omega, rfl⟩))))
            · simp only [hpr] at hv_out
              exact hv_out (Or.inl rfl)
          · exact (hdCX.2.2.1 hCX0) (hdCX.2.1.2 hPA)
          · exact (hdCX.2.2.1 hCX0) hPA.symm
          · exact hv_out (Or.inr (Or.inl rfl))
      · have hp_pos : 0 < pi := by
          by_contra h0; have hp0 : pi = 0 := by omega
          have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, q, hpr] at this
        have hidx : pi - 1 + 1 = pi := by omega
        have hstep := (pearlList_step_properties (φ := φ) (p := pi - 1) (by omega)).1
        have hn_prev : ((pearlList φ)[pi - 1]'(by omega)).2.2 = true := by
          simpa [hidx, q, hpr] using hstep.symm
        rcases (validCubicGraph_adj_vXOR_cons (p := pi - 1) (by omega) hn_prev hl v).1 hR with
          ⟨l2, hl2, rfl⟩ | hext
        · exact hv_out (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpr, l2, (by
            have hfin : ∀ a ∈ List.range 18, ∀ b ∈ xorIntNeighbors a, b < 18 := by decide
            exact hfin l (List.mem_range.2 hl) l2 hl2), rfl⟩))))
        · have hdVX := hVX_dich (pi - 1) (by omega) hn_prev (by omega)
          have hVX0 : PathAdj p (vJO (pi - 1 + 1)) (vXOR (consXorId (pi - 1)) 0) := by
            simpa [usedTrue, q, hpr, hidx] using hT
          rcases (consXorPortExt_eq_some_iff (by omega)).1 hext with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv_out (Or.inl (by simp [hidx]))
          · exact (hdVX.2.2.1 hVX0) (hdVX.2.1.2 hPA)
          · exact (hdVX.2.2.1 hVX0) hPA.symm
          · exact hv_out (Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp [q, hidx]⟩)))
      · have hpi1 : pi + 1 < (pearlList φ).length := by
          by_contra hge; have hlast : pi = (pearlList φ).length - 1 := by omega
          have hf := pearlList_hasNext_last (φ := φ) hP; simp [← hlast, q, hnx] at hf
        rcases (validCubicGraph_adj_vXOR_cons hpi hnx hl v).1 hR with ⟨l2, hl2, rfl⟩ | hext
        · exact hv_out (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnx, l2, (by
            have hfin : ∀ a ∈ List.range 18, ∀ b ∈ xorIntNeighbors a, b < 18 := by decide
            exact hfin l (List.mem_range.2 hl) l2 hl2), rfl⟩))))
        · have hdVX := hVX_dich pi hpi hnx hpi1
          have hVX4 : PathAdj p (vJO pi) (vXOR (consXorId pi) 4) := by
            simpa [usedFalse, q, hnx] using hF
          rcases (consXorPortExt_eq_some_iff hpi1).1 hext with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hdVX.2.2.1 hPA.symm) hVX4
          · exact hv_out (Or.inr (Or.inl rfl))
          · exact hv_out (Or.inl rfl)
          · exact (hdVX.2.2.1 (hdVX.1.2 hPA)) hVX4
    constructor
    · intro hT hF; exact hnot_both ⟨hT, hF⟩
    · intro hnotF
      rcases hJO_deg with ⟨_, hT, _⟩ | ⟨_, _, hF⟩ | ⟨_, hT, _⟩
      · exact hT
      · exact absurd hF hnotF
      · exact hT
  -- Step 4: Variable consistency across consecutive pearls with `hasNext = true`
  have hstep_cons : ∀ pi (hpi : pi + 1 < (pearlList φ).length),
      ((pearlList φ)[pi]'(by omega)).2.2 = true →
      (usedTrue pi (by omega) ↔ usedTrue (pi + 1) hpi) := by
    intro pi hpi hnx
    have hprev1 : ((pearlList φ)[pi + 1]'hpi).2.1 = true := by
      rw [(pearlList_step_properties (φ := φ) hpi).1, hnx]
    have hdVX := hVX_dich pi (by omega) hnx hpi
    have h1 : usedTrue pi (by omega) ↔ ¬usedFalse pi (by omega) := hpearl_xor pi (by omega)
    have h2 : usedFalse pi (by omega) ↔ PathAdj p (vJO pi) (vXOR (consXorId pi) 4) := by
      simp [usedFalse, hnx]
    have h3 : usedTrue (pi + 1) hpi ↔ PathAdj p (vJO (pi + 1)) (vXOR (consXorId pi) 0) := by
      simp [usedTrue, hprev1]
    exact h1.trans ((not_congr h2).trans (hdVX.2.2.symm.trans h3.symm))
  have hsame_var : ∀ p1 p2 (hp1 : p1 < (pearlList φ).length) (hp2 : p2 < (pearlList φ).length),
      occVar φ ((pearlList φ)[p1]'hp1).1.1 ((pearlList φ)[p1]'hp1).1.2 =
      occVar φ ((pearlList φ)[p2]'hp2).1.1 ((pearlList φ)[p2]'hp2).1.2 →
      (usedTrue p1 hp1 ↔ usedTrue p2 hp2) := by
    have hchain : ∀ p1 d (hp2 : p1 + d < (pearlList φ).length),
        (∀ j, p1 ≤ j → ∀ (hj : j < p1 + d), ((pearlList φ)[j]'(by omega)).2.2 = true) →
        (usedTrue p1 (by omega) ↔ usedTrue (p1 + d) hp2) := by
      intro p1 d
      induction d with
      | zero => intro _ _; rfl
      | succ d ih =>
        intro hp2 hnx
        have h1 := ih (by omega) fun j hj1 hj2 ↦ hnx j hj1 (by omega)
        have h2 := hstep_cons (p1 + d) hp2 (hnx (p1 + d) (by omega) (by omega))
        exact h1.trans h2
    intro p1 p2 hp1 hp2 hsame
    rcases lt_trichotomy p1 p2 with hlt | rfl | hgt
    · have hEq : p1 + (p2 - p1) = p2 := by omega
      have hc := hchain p1 (p2 - p1) (by omega) fun j hj1 hj2 ↦
        pearlList_sameVar_chain hp1 hp2 hsame j hj1 (by omega)
      simpa [hEq] using hc
    · rfl
    · have hEq : p2 + (p1 - p2) = p1 := by omega
      have hc := hchain p2 (p1 - p2) (by omega) fun j hj1 hj2 ↦
        pearlList_sameVar_chain hp2 hp1 hsame.symm j hj1 (by omega)
      have hc' : usedTrue p2 hp2 ↔ usedTrue p1 hp1 := by simpa [hEq] using hc
      exact hc'.symm
  -- Step 5: Define truth assignment `τ` and verify `φ.evalOne τ = true` via `vCL ci 4`
  let τ : ℕ → Bool := fun v ↦
    decide (∃ pi, ∃ hpi : pi < (pearlList φ).length,
      occVar φ ((pearlList φ)[pi]'hpi).1.1 ((pearlList φ)[pi]'hpi).1.2 = v ∧ usedTrue pi hpi)
  refine ⟨τ, (CNF.evalOne_eq_true_iff τ φ).2 fun c hc ↦ ?_⟩
  obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
  have hslot_iff : ∀ si (hsi : si < 3),
      τ (occVar φ ci si) = true ↔ ¬PathAdj p (vCL ci 4) (vXOR (clauseXorId ci si) 1) := by
    intro si hsi
    obtain ⟨pi, ⟨hpi, hpeq⟩, _⟩ := pearlList_occ_bijection hWF hci hsi
    have hτ_eq : τ (occVar φ ci si) = true ↔ usedTrue pi hpi := by
      simp only [τ, decide_eq_true_eq]
      constructor
      · rintro ⟨p2, hp2, hv, hT2⟩
        exact (hsame_var pi p2 hpi hp2 (by rw [hpeq]; exact hv.symm)).2 hT2
      · intro hT
        exact ⟨pi, hpi, by rw [hpeq], hT⟩
    have hdCX := hCX_dich ci si hci hsi pi hpi hpeq
    have h1 : usedTrue pi hpi ↔ PathAdj p (vXOR (clauseXorId ci si) 5) (vJI pi) := by
      simpa [hpeq] using htrue_to_CX pi hpi
    have h2 : PathAdj p (vCL ci 4) (vXOR (clauseXorId ci si) 1) ↔
        PathAdj p (vXOR (clauseXorId ci si) 1) (vCL ci 4) := ⟨PathAdj.symm, PathAdj.symm⟩
    exact hτ_eq.trans (h1.trans (hdCX.1.symm.trans (hdCX.2.2.trans
      (not_congr (hdCX.2.1.trans h2.symm)))))
  have hCL4_deg := interior_deg3_two_of_three
    (x := vXOR (clauseXorId ci 0) 1) (y := vXOR (clauseXorId ci 1) 1)
    (z := vXOR (clauseXorId ci 2) 1) hnd hch hsym
    (hp_mem _ (mem_validCubicVertices_iff.2 (Or.inr (Or.inr (Or.inl ⟨ci, hci, 4, by omega, rfl⟩)))))
    (hge10_noend _ (vCL_ge_ten _ _))
    (fun h ↦ by have := (clauseXorId_inj (by omega) (by omega)
      (vXOR_inj (by omega) (by omega) h).1).2; omega)
    (fun h ↦ by have := (clauseXorId_inj (by omega) (by omega)
      (vXOR_inj (by omega) (by omega) h).1).2; omega)
    (fun h ↦ by have := (clauseXorId_inj (by omega) (by omega)
      (vXOR_inj (by omega) (by omega) h).1).2; omega)
    fun w hw ↦ by simpa using (validCubicGraph_adj_vCL hWF hci (r := 4) (by omega) w).1 hw
  rw [Clause.evalOne_eq_true_iff]
  have hlen : φ[ci].length = 3 := hWF.clause_length hci
  rcases hlist : φ[ci] with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · have hp0 : l0.2 = true := by simpa [hlist] using hWF.lit_pos hci (si := 0) (by omega)
    have hp1 : l1.2 = true := by simpa [hlist] using hWF.lit_pos hci (si := 1) (by omega)
    have hp2 : l2.2 = true := by simpa [hlist] using hWF.lit_pos hci (si := 2) (by omega)
    have hv0 : occVar φ ci 0 = l0.1 := by
      simpa [hlist] using occVar_eq_getElem hWF hci (si := 0) (by omega)
    have hv1 : occVar φ ci 1 = l1.1 := by
      simpa [hlist] using occVar_eq_getElem hWF hci (si := 1) (by omega)
    have hv2 : occVar φ ci 2 = l2.1 := by
      simpa [hlist] using occVar_eq_getElem hWF hci (si := 2) (by omega)
    have hs0 := hslot_iff 0 (by omega); rw [hv0] at hs0
    have hs1 := hslot_iff 1 (by omega); rw [hv1] at hs1
    have hs2 := hslot_iff 2 (by omega); rw [hv2] at hs2
    simp only [List.countP_cons, List.countP_nil, Literal.eval, hp0, hp1, hp2, beq_true]
    rcases hCL4_deg with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have hb0 : τ l0.1 = false := Bool.eq_false_iff.2 fun h ↦ hs0.1 h h0
      have hb1 : τ l1.1 = false := Bool.eq_false_iff.2 fun h ↦ hs1.1 h h1
      have hb2 : τ l2.1 = true := hs2.2 h2
      simp [hb0, hb1, hb2]
    · have hb0 : τ l0.1 = false := Bool.eq_false_iff.2 fun h ↦ hs0.1 h h0
      have hb1 : τ l1.1 = true := hs1.2 h1
      have hb2 : τ l2.1 = false := Bool.eq_false_iff.2 fun h ↦ hs2.1 h h2
      simp [hb0, hb1, hb2]
    · have hb0 : τ l0.1 = true := hs0.2 h0
      have hb1 : τ l1.1 = false := Bool.eq_false_iff.2 fun h ↦ hs1.1 h h1
      have hb2 : τ l2.1 = false := Bool.eq_false_iff.2 fun h ↦ hs2.1 h h2
      simp [hb0, hb1, hb2]
  · simp [hlist] at hlen

/-! ### Full reduction equivalence and `NP`-completeness of `CubicHamPath` -/

/-- Exact reduction correctness:
`toCubicGraph φ ∈ CubicHamPath ↔ φ ∈ PositiveOneInExactThreeSAT`. -/
theorem toCubicGraph_mem_CubicHamPath_iff (φ : CNF ℕ) :
    toCubicGraph φ ∈ CubicHamPath ↔ φ ∈ PositiveOneInExactThreeSAT := by
  by_cases hchk : posExactThreeCheck φ = true
  · have hsyn : (∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) ∧
        OneSAT.positiveCheck φ = true := (posExactThreeCheck_eq_true_iff φ).1 hchk
    by_cases hemp : φ.isEmpty = true
    · have hnil : φ = [] := List.isEmpty_iff.1 hemp
      subst hnil
      rw [toCubicGraph_nil]
      constructor
      · intro _
        exact ⟨hsyn.1, hsyn.2, ⟨fun _ ↦ false, rfl⟩⟩
      · intro _; exact k4Graph_mem_CubicHamPath
    · have hne : φ ≠ [] := fun h ↦ hemp (by simp [h])
      have hWF : WellFormedPos3 φ := ⟨hchk, hne⟩
      rw [toCubicGraph_of_wellFormed hchk hne]
      change validCubicGraph φ ∈ CubicHamPath ↔ _
      constructor
      · intro hG
        exact ⟨hsyn.1, hsyn.2, oneSatisfiable_of_validCubicGraph_mem_CubicHamPath hWF hG⟩
      · rintro ⟨_, _, hsat⟩
        exact validCubicGraph_mem_CubicHamPath_of_oneSatisfiable hWF hsat
  · rw [toCubicGraph_of_invalid (Bool.eq_false_iff.2 hchk)]
    constructor
    · intro h; exact absurd h cubicNoGraph_notMem_CubicHamPath
    · rintro ⟨h1, h2, _⟩
      exact absurd ((posExactThreeCheck_eq_true_iff φ).2 ⟨h1, h2⟩) hchk

/-- `PositiveOneInExactThreeSAT` polynomial-time reduces to `CubicHamPath`. -/
theorem polyTimeReducible_PositiveOneInExactThreeSAT_CubicHamPath :
    PolyTimeReducible encCNF encGraph PositiveOneInExactThreeSAT CubicHamPath :=
  ⟨toCubicGraph, computableInPolyTime_toCubicGraph,
    fun φ ↦ (toCubicGraph_mem_CubicHamPath_iff φ).symm⟩

/-- `CubicHamPath` is `NP`-hard. -/
theorem CubicHamPath_npHard : NPHard encGraph CubicHamPath :=
  PositiveOneInExactThreeSAT_npHard.trans polyTimeReducible_PositiveOneInExactThreeSAT_CubicHamPath

/-- Hamiltonian path on 3-regular simple graphs (`CubicHamPath`) is `NP`-complete. -/
theorem CubicHamPath_npComplete : NPComplete encGraph CubicHamPath :=
  ⟨CubicHamPath.mem_NP, CubicHamPath_npHard⟩

end Papers.arxiv_2206_08631
