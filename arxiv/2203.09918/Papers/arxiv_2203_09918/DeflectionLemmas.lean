module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.IntersectionPoly

import Mathlib.Data.Fintype.BigOperators

/-!
# Deflection Candidate Out-Neighbors (`Γ_{i,j}^+` and `Γ_{i,j}^⋆`)

This module formalizes the technical neighbor-selection lemmas needed for deflection routing in
Section 4.1 (`Lemma tech-3` and `Lemma tech-3-bis`), identifying the out-neighbors `w ∈ S_1(v)` for
which `S_i(v) ∩ S_j(w) ≠ ∅` or `S_i^⋆(v) ∩ S_j^⋆(w) ≠ ∅`.

## Main declarations

- `interWalkNeighbors`, `interWalkNeighborsFinset`, `interDistNeighbors`,
  `interDistNeighborsFinset`: neighbor sets `Γ_{i,j}^+(v)` and `Γ_{i,j}^⋆(v)`.
- `deflectionCandidate`, `deflectionCandidate_mem_of_nonempty`,
  `deflectionCandidate_seq_of_nonempty`, `deflectionCandidate_mapEquiv`: canonical selection of the
  unique out-neighbor `w_v = v_2 ⋯ v_D v_{i+(D-j)}` when `Γ_{i,j}^+(v) ≠ ∅`.
- `interWalkNeighbors_nonempty_iff`, `interWalkNeighbors_eq_singleton_of_nonempty`,
  `interWalkNeighbors_eq_singleton_self`, `interDistNeighbors_iff`: `Lemma tech-3` (all three
  statements).
- `interWalkNeighbors_dim_eq_walkLayer`, `interWalkNeighbors_dim_kautz_ne`: `Lemma tech-3-bis`
  (characterization and exact cardinality `d` or `d - 1` of `Γ_{i,D}^+(v)`).
- `card_distLayerFinset_mapEquiv`, `card_distLayerFinset_inter_mapEquiv`: `Lemma tech-11`
  (alphabet-permutation invariance of distance-layer and intersection cardinalities).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Section 4.1:
- `Lemma tech-3` (lines 1208–1236): `interWalkNeighbors_nonempty_iff`,
  `interWalkNeighbors_eq_singleton_of_nonempty`, `interWalkNeighbors_eq_singleton_self`,
  `interDistNeighbors_iff`, `interDistNeighbors_nonempty_iff_eq_singleton`,
  `interDistNeighbors_nonempty_iff_eq_interWalkNeighbors` (bundled in
  `interDistNeighbors_nonempty_iff`), note: standard index precondition `1 ≤ i` is made explicit
  on `S_{i-1}(w) ⊆ S_i(v)`.
- `Lemma tech-3-bis` (lines 1238–1255): `interWalkNeighbors_dim_eq_walkLayer`,
  `interWalkNeighbors_dim_kautz_ne`.
- `Lemma tech-11` (lines 1270–1277): `card_distLayerFinset_mapEquiv`,
  `card_distLayerFinset_inter_mapEquiv`, `interWalkNeighbors_mapEquiv`,
  `interDistNeighbors_mapEquiv`, `deflectionCandidate_mapEquiv`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section InterNeighborsDefs

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- The set `Γ_{i,j}^+(v)` of out-neighbors `w ∈ S_1(v)` satisfying `S_i(v) ∩ S_j(w) ≠ ∅`. -/
def interWalkNeighbors (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (i j : ℕ) : Set (NetworkVertex kind α D) :=
  { w | w ∈ walkLayer kind D v 1 ∧ (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty }

lemma mem_interWalkNeighbors {v w : NetworkVertex kind α D} {i j : ℕ} :
    w ∈ interWalkNeighbors kind D v i j ↔
      w ∈ walkLayer kind D v 1 ∧ (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty :=
  Iff.rfl

/-- Finite set version of `interWalkNeighbors`. -/
noncomputable def interWalkNeighborsFinset [Fintype α] (kind : NetworkKind) (D : ℕ)
    (v : NetworkVertex kind α D) (i j : ℕ) : Finset (NetworkVertex kind α D) := by
  classical
  exact Finset.univ.filter (· ∈ interWalkNeighbors kind D v i j)

@[simp, grind =]
lemma mem_interWalkNeighborsFinset [Fintype α] {v w : NetworkVertex kind α D} {i j : ℕ} :
    w ∈ interWalkNeighborsFinset kind D v i j ↔ w ∈ interWalkNeighbors kind D v i j := by
  classical
  simp [interWalkNeighborsFinset]

/-- The set `Γ_{i,j}^⋆(v)` of out-neighbors `w ∈ S_1(v)` satisfying
`S_i^⋆(v) ∩ S_j^⋆(w) ≠ ∅`. -/
def interDistNeighbors (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (i j : ℕ) : Set (NetworkVertex kind α D) :=
  { w | w ∈ walkLayer kind D v 1 ∧
    ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty }

lemma mem_interDistNeighbors {v w : NetworkVertex kind α D} {i j : ℕ} :
    w ∈ interDistNeighbors kind D v i j ↔
      w ∈ walkLayer kind D v 1 ∧
        ((networkDigraph kind α D).distLayer v i ∩
          (networkDigraph kind α D).distLayer w j).Nonempty :=
  Iff.rfl

/-- Finite set version of `interDistNeighbors`. -/
noncomputable def interDistNeighborsFinset [Fintype α] (kind : NetworkKind) (D : ℕ)
    (v : NetworkVertex kind α D) (i j : ℕ) : Finset (NetworkVertex kind α D) := by
  classical
  exact Finset.univ.filter (· ∈ interDistNeighbors kind D v i j)

@[simp, grind =]
lemma mem_interDistNeighborsFinset [Fintype α] {v w : NetworkVertex kind α D} {i j : ℕ} :
    w ∈ interDistNeighborsFinset kind D v i j ↔ w ∈ interDistNeighbors kind D v i j := by
  classical
  simp [interDistNeighborsFinset]

lemma interDistNeighbors_subset_interWalkNeighbors {v : NetworkVertex kind α D} {i j : ℕ} :
    interDistNeighbors kind D v i j ⊆ interWalkNeighbors kind D v i j := by
  rintro w ⟨hw, z, hzv, hzw⟩
  rw [distLayer_eq_walkLayer_sdiff] at hzv hzw
  exact ⟨hw, z, hzv.1, hzw.1⟩

/-- Canonical out-neighbor `w_v` selected from `Γ_{i,j}^+(v)` when nonempty (defaulting to `v`
when empty). -/
noncomputable def deflectionCandidate (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (i j : ℕ) : NetworkVertex kind α D := by
  classical
  exact if h : (interWalkNeighbors kind D v i j).Nonempty then h.some else v

end InterNeighborsDefs

section LemmaTech3

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma walkLayer_one_seq_of_mem_eq_drop_snoc (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) :
    w.seq = v.seq.drop 1 ++ [w.seq[D - 1]'(by rw [w.length_seq]; omega)] := by
  apply List.ext_getElem
  · simp [v.length_seq, w.length_seq]; omega
  · intro r hr1 _
    rw [w.length_seq] at hr1
    by_cases hrD : r + 1 < D
    · have hget := getElem_of_mem_walkLayer_one hD hw (j := r) hrD
      rw [hget, List.getElem_append_left (by simp [v.length_seq]; omega), List.getElem_drop]
      congr 1; omega
    · have hr_eq : r = D - 1 := by omega
      subst hr_eq
      rw [List.getElem_append_right (by simp [v.length_seq])]
      have hidx : D - 1 - (v.seq.drop 1).length = 0 := by simp [v.length_seq]
      simp only [hidx, List.getElem_singleton]

private lemma mem_walkLayer_one_of_drop_snoc (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) (c : α)
    (hc : kind = .kautz →
      v.seq[D - 1]'(by rw [v.length_seq]; omega) ≠ c) :
    let w_seq := v.seq.drop 1 ++ [c]
    have hw_len : w_seq.length = D := by simp [w_seq, v.length_seq]; omega
    have hw_chain : kind = .kautz → w_seq.IsChain (· ≠ ·) := by
      intro hkind
      subst hkind
      apply List.isChain_append.mpr
      refine ⟨v.isChain_seq_of_kautz.drop 1, .singleton c, fun x hx y hy ↦ ?_⟩
      rw [List.head?_singleton, Option.mem_some_iff] at hy
      subst hy
      rcases eq_or_lt_of_le hD with hD1 | hD2
      · have h0 : v.seq.drop 1 = [] := List.length_eq_zero_iff.mp (by simp [v.length_seq, ← hD1])
        rw [h0, List.getLast?_nil] at hx
        cases hx
      · have hdrop_ne : v.seq.drop 1 ≠ [] := by
          intro h0
          have hl := congrArg List.length h0
          simp only [List.length_drop, v.length_seq, List.length_nil] at hl
          omega
        have hlast : (v.seq.drop 1).getLast? =
            some (v.seq[D - 1]'(by rw [v.length_seq]; omega)) := by
          rw [List.getLast?_eq_some_getLast hdrop_ne, List.getLast_eq_getElem, Option.some.injEq,
            List.getElem_drop]
          congr 1; simp [v.length_seq]; omega
        rw [hlast, Option.mem_some_iff] at hx
        rw [← hx]
        exact hc rfl
    NetworkVertex.mk kind w_seq hw_len hw_chain ∈ walkLayer kind D v 1 := by
  intro w_seq hw_len hw_chain
  rw [mem_walkLayer_iff_of_le hD hD]
  refine ⟨?_, ?_⟩
  · rw [NetworkVertex.seq_mk]
    dsimp only [w_seq]
    have hl : (v.seq.drop 1).length = D - 1 := by simp [v.length_seq]
    rw [← hl, List.take_left]
  · intro hkind h1D
    have hD1 : D = 1 := h1D.symm
    have hdrop0 : v.seq.drop 1 = [] := List.length_eq_zero_iff.mp (by simp [v.length_seq, hD1])
    rw [NetworkVertex.seq_mk]
    dsimp only [w_seq]
    rw [hdrop0, List.nil_append, List.head?_singleton, getLast?_eq_some_getElem v hD,
      ne_eq, Option.some.injEq]
    have hc' := hc hkind
    convert hc' using 2

private lemma interWalk_mem_iff_seq [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hij : i ≤ j) (hj : j < D) :
    (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty ↔
      (j < D - 1 → v.subseq (i + 1) (D + i - j - 1) = v.subseq (j + 2) D) ∧
        w.seq[D - 1]'(by rw [w.length_seq]; omega) =
          v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega) := by
  rw [walkLayer_inter_nonempty_iff_subset_of_lt hd hcard hD v w hij hj,
    walkLayer_subset_iff_seq_of_lt hd hcard hD v w hij hj]
  have hlen1 : (v.subseq (i + 1) (D - (j - i))).length = D - j := by
    rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
  have hlen2 : (w.subseq (j + 1) D).length = D - j := by
    rw [w.length_subseq (by omega) (by omega) (le_refl D)]; omega
  constructor
  · intro heq
    have hlast : w.seq[D - 1]'(by rw [w.length_seq]; omega) =
        v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega) := by
      have ha := v.getElem_subseq (a := i + 1) (b := D - (j - i)) (k := D - j - 1)
        (by omega) (by omega)
      have hb := w.getElem_subseq (a := j + 1) (b := D) (k := D - j - 1)
        (by omega) (by omega)
      have hget : (v.subseq (i + 1) (D - (j - i)))[D - j - 1]'(by omega) =
          (w.subseq (j + 1) D)[D - j - 1]'(by omega) := by simp only [heq]
      rw [ha, hb] at hget
      convert hget.symm using 2 <;> omega
    refine ⟨fun hj1 ↦ ?_, hlast⟩
    apply List.ext_getElem
    · rw [v.length_subseq (by omega) (by omega) (by omega),
        v.length_subseq (by omega) (by omega) (by omega)]
      omega
    · intro r hr1 _
      rw [v.length_subseq (by omega) (by omega) (by omega)] at hr1
      rw [v.getElem_subseq (a := i + 1) (b := D + i - j - 1) (k := r) (by omega) (by omega),
        v.getElem_subseq (a := j + 2) (b := D) (k := r) (by omega) (by omega)]
      have ha := v.getElem_subseq (a := i + 1) (b := D - (j - i)) (k := r) (by omega) (by omega)
      have hb := w.getElem_subseq (a := j + 1) (b := D) (k := r) (by omega) (by omega)
      have hget : (v.subseq (i + 1) (D - (j - i)))[r]'(by omega) =
          (w.subseq (j + 1) D)[r]'(by omega) := by simp only [heq]
      rw [ha, hb] at hget
      have hstep := getElem_of_mem_walkLayer_one hD hw (j := j + r) (by omega)
      calc v.seq[i + 1 - 1 + r]'(by rw [v.length_seq]; omega)
          = w.seq[j + 1 - 1 + r]'(by rw [w.length_seq]; omega) := by convert hget using 2
        _ = v.seq[j + 2 - 1 + r]'(by rw [v.length_seq]; omega) := by
            convert hstep using 2 <;> omega
  · rintro ⟨hpref, hlast⟩
    apply List.ext_getElem (hlen1.trans hlen2.symm)
    intro r hr1 _
    rw [hlen1] at hr1
    rw [v.getElem_subseq (a := i + 1) (b := D - (j - i)) (k := r) (by omega) (by omega),
      w.getElem_subseq (a := j + 1) (b := D) (k := r) (by omega) (by omega)]
    by_cases hr_last : r < D - j - 1
    · have hj1 : j < D - 1 := by omega
      have hp := hpref hj1
      have hlen1' : r < (v.subseq (i + 1) (D + i - j - 1)).length := by
        rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
      have ha := v.getElem_subseq (a := i + 1) (b := D + i - j - 1) (k := r) (by omega) (by omega)
      have hb := v.getElem_subseq (a := j + 2) (b := D) (k := r) (by omega) (by omega)
      have hget : (v.subseq (i + 1) (D + i - j - 1))[r]'hlen1' =
          (v.subseq (j + 2) D)[r]'(by
            rw [v.length_subseq (by omega) (by omega) (by omega)]; omega) := by
        simp only [hp]
      rw [ha, hb] at hget
      have hstep := getElem_of_mem_walkLayer_one hD hw (j := j + r) (by omega)
      calc v.seq[i + 1 - 1 + r]'(by rw [v.length_seq]; omega)
          = v.seq[j + 2 - 1 + r]'(by rw [v.length_seq]; omega) := by convert hget using 2
        _ = w.seq[j + 1 - 1 + r]'(by rw [w.length_seq]; omega) := by
            convert hstep.symm using 2 <;> omega
    · have hr_eq : r = D - j - 1 := by omega
      subst hr_eq
      convert hlast.symm using 2 <;> omega

private lemma subseq_diag_iff_const (v : NetworkVertex kind α D) {i : ℕ} (hi : i < D - 1) :
    v.subseq (i + 1) (D - 1) = v.subseq (i + 2) D ↔
      ∀ m, i ≤ m → ∀ (hm : m < D),
        v.seq[m]'(by rw [v.length_seq]; exact hm) =
          v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
  constructor
  · intro heq
    have hstep : ∀ m, i ≤ m → ∀ (hm1 : m + 1 < D),
        v.seq[m]'(by rw [v.length_seq]; omega) =
          v.seq[m + 1]'(by rw [v.length_seq]; exact hm1) := by
      intro m hm hm1
      let r := m - i
      have hlen1 : r < (v.subseq (i + 1) (D - 1)).length := by
        rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
      have ha := v.getElem_subseq (a := i + 1) (b := D - 1) (k := r) (by omega) (by omega)
      have hb := v.getElem_subseq (a := i + 2) (b := D) (k := r) (by omega) (by omega)
      have hget : (v.subseq (i + 1) (D - 1))[r]'hlen1 =
          (v.subseq (i + 2) D)[r]'(by
            rw [v.length_subseq (by omega) (by omega) (le_refl D)]; omega) := by
        simp only [heq]
      rw [ha, hb] at hget
      convert hget using 2 <;> omega
    have hup : ∀ t m, i ≤ m → ∀ (hmt : m + t < D),
        v.seq[m]'(by rw [v.length_seq]; omega) =
          v.seq[m + t]'(by rw [v.length_seq]; exact hmt) := by
      intro t
      induction t with
      | zero => intro m _ _; simp
      | succ t ih =>
        intro m hm hmt
        have h1 := hstep m hm (by omega)
        have h2 := ih (m + 1) (by omega) (by omega)
        calc v.seq[m]'(by rw [v.length_seq]; omega)
            = v.seq[m + 1]'(by rw [v.length_seq]; omega) := h1
          _ = v.seq[m + (t + 1)]'(by rw [v.length_seq]; exact hmt) := by
              convert h2 using 2; omega
    intro m hm hmD
    have he := hup (D - 1 - m) m hm (by omega)
    convert he using 2; omega
  · intro hconst
    apply List.ext_getElem
    · rw [v.length_subseq (by omega) (by omega) (by omega),
        v.length_subseq (by omega) (by omega) (le_refl D)]
      omega
    · intro r hr1 _
      rw [v.length_subseq (by omega) (by omega) (by omega)] at hr1
      rw [v.getElem_subseq (a := i + 1) (b := D - 1) (k := r) (by omega) (by omega),
        v.getElem_subseq (a := i + 2) (b := D) (k := r) (by omega) (by omega)]
      rw [hconst (i + 1 - 1 + r) (by omega) (by omega),
        hconst (i + 2 - 1 + r) (by omega) (by omega)]

/-- **Lemma `tech-3` (part 1)**: For `0 ≤ i ≤ j < D` (`1 ≤ D`, `2 ≤ d`), `Γ_{i,j}^+(v) ≠ ∅`
if and only if one of conditions (a), (b), or (c) holds. -/
theorem interWalkNeighbors_nonempty_iff [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i j : ℕ} (hij : i ≤ j) (hj : j < D) :
    (interWalkNeighbors kind D v i j).Nonempty ↔
      (i < j ∧ j < D - 1 ∧ v.subseq (i + 1) (D + i - j - 1) = v.subseq (j + 2) D) ∨
        (i < j ∧ j = D - 1 ∧
          (kind = .deBruijn ∨
            v.seq[i]'(by rw [v.length_seq]; omega) ≠
              v.seq[D - 1]'(by rw [v.length_seq]; omega))) ∨
        (i = j ∧ kind = .deBruijn ∧
          ∀ m, i ≤ m → ∀ (hm : m < D),
            v.seq[m]'(by rw [v.length_seq]; exact hm) =
              v.seq[D - 1]'(by rw [v.length_seq]; omega)) := by
  constructor
  · rintro ⟨w, hw, hne⟩
    obtain ⟨hpref, hlast⟩ := (interWalk_mem_iff_seq hd hcard hD hw hij hj).mp hne
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · right; right
      have hconst : ∀ m, i ≤ m → ∀ (hm : m < D),
          v.seq[m]'(by rw [v.length_seq]; exact hm) =
            v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
        by_cases hi1 : i < D - 1
        · have heq := hpref hi1
          have hidx : D + i - i - 1 = D - 1 := by omega
          rw [hidx] at heq
          exact (subseq_diag_iff_const v hi1).mp heq
        · intro m hm hmD
          congr 1; omega
      have hdb : kind = .deBruijn := by
        cases kind with
        | deBruijn => rfl
        | kautz =>
          exfalso
          rcases eq_or_lt_of_le hD with hD1 | hD2
          · rw [mem_walkLayer_iff_of_le hD hD] at hw
            apply hw.2 rfl hD1
            rw [getLast?_eq_some_getElem v hD, head?_eq_some_getElem w hD, Option.some.injEq]
            have hi0 : i = D - 1 := by omega
            have hw0 : w.seq[0]'(by rw [w.length_seq]; omega) =
                w.seq[D - 1]'(by rw [w.length_seq]; omega) := by congr 1; omega
            rw [hw0, hlast]
            congr 1; omega
          · by_cases hi1 : i < D - 1
            · have hchain := List.isChain_iff_getElem.mp v.isChain_seq_of_kautz i
                (by rw [v.length_seq]; omega)
              exact hchain ((hconst i (le_refl i) (by omega)).trans
                (hconst (i + 1) (by omega) (by omega)).symm)
            · have hi_eq : i = D - 1 := by omega
              have hadj := getElem_of_mem_walkLayer_one hD hw (j := D - 2) (by omega)
              have hchain := List.isChain_iff_getElem.mp w.isChain_seq_of_kautz (D - 2)
                (by rw [w.length_seq]; omega)
              apply hchain
              rw [hadj]
              convert hlast.symm using 2 <;> omega
      exact ⟨rfl, hdb, hconst⟩
    · by_cases hj1 : j < D - 1
      · left
        exact ⟨hij_lt, hj1, hpref hj1⟩
      · right; left
        have hj_eq : j = D - 1 := by omega
        refine ⟨hij_lt, hj_eq, ?_⟩
        cases kind with
        | deBruijn => left; rfl
        | kautz =>
          right
          have hD2 : 2 ≤ D := by omega
          have hadj := getElem_of_mem_walkLayer_one hD hw (j := D - 2) (by omega)
          have hchain := List.isChain_iff_getElem.mp w.isChain_seq_of_kautz (D - 2)
            (by rw [w.length_seq]; omega)
          intro heq
          apply hchain
          rw [hadj]
          have hlast' : w.seq[D - 1]'(by rw [w.length_seq]; omega) =
              v.seq[i]'(by rw [v.length_seq]; omega) := by
            convert hlast using 2; omega
          have hfin := hlast'.trans heq
          have hidx : D - 2 + 1 = D - 1 := by omega
          simp only [hidx]
          exact hfin.symm
  · rintro (⟨hij_lt, hj1, hsub⟩ | ⟨hij_lt, hj_eq, hcond⟩ | ⟨rfl, rfl, hconst⟩)
    · have hne_kautz : kind = .kautz →
          v.seq[D - 1]'(by rw [v.length_seq]; omega) ≠
            v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega) := by
        intro hkind
        subst hkind
        have hlen1 : D - j - 2 < (v.subseq (i + 1) (D + i - j - 1)).length := by
          rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
        have ha := v.getElem_subseq (a := i + 1) (b := D + i - j - 1) (k := D - j - 2)
          (by omega) (by omega)
        have hb := v.getElem_subseq (a := j + 2) (b := D) (k := D - j - 2) (by omega) (by omega)
        have hget : (v.subseq (i + 1) (D + i - j - 1))[D - j - 2]'hlen1 =
            (v.subseq (j + 2) D)[D - j - 2]'(by
              rw [v.length_subseq (by omega) (by omega) (by omega)]; omega) := by
          simp only [hsub]
        rw [ha, hb] at hget
        have hchain := List.isChain_iff_getElem.mp v.isChain_seq_of_kautz
          (i + (D - j) - 2) (by rw [v.length_seq]; omega)
        intro heq
        apply hchain
        have h1 : v.seq[i + (D - j) - 2]'(by rw [v.length_seq]; omega) =
            v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
          convert hget using 2 <;> omega
        have h2 : v.seq[i + (D - j) - 2 + 1]'(by rw [v.length_seq]; omega) =
            v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega) := by
          congr 1; omega
        rw [h1, h2, heq]
      let c := v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega)
      have hw := mem_walkLayer_one_of_drop_snoc hD v c hne_kautz
      refine ⟨_, hw, (interWalk_mem_iff_seq hd hcard hD hw hij hj).mpr ⟨fun _ ↦ hsub, ?_⟩⟩
      simp [c, v.length_seq]
    · have hne_kautz : kind = .kautz →
          v.seq[D - 1]'(by rw [v.length_seq]; omega) ≠
            v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega) := by
        intro hkind
        rcases hcond with h | h
        · rw [hkind] at h; cases h
        · intro heq; apply h
          convert heq.symm using 2; omega
      let c := v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega)
      have hw := mem_walkLayer_one_of_drop_snoc hD v c hne_kautz
      refine ⟨_, hw, (interWalk_mem_iff_seq hd hcard hD hw hij hj).mpr ⟨fun hj1 ↦ by omega, ?_⟩⟩
      simp [c, v.length_seq]
    · let c := v.seq[i + (D - i) - 1]'(by rw [v.length_seq]; omega)
      have hw := mem_walkLayer_one_of_drop_snoc hD v c (fun h ↦ by cases h)
      refine ⟨_, hw, (interWalk_mem_iff_seq hd hcard hD hw hij hj).mpr ⟨fun hi1 ↦ ?_, ?_⟩⟩
      · have hidx : D + i - i - 1 = D - 1 := by omega
        rw [hidx]
        exact (subseq_diag_iff_const v hi1).mpr hconst
      · simp [c, v.length_seq]

/-- **Lemma `tech-3` (part 2a)**: Whenever `Γ_{i,j}^+(v) ≠ ∅` (`0 ≤ i ≤ j < D`), it is the
singleton `{w}` with `w = v_2 ⋯ v_D v_{i+(D-j)}`. -/
theorem interWalkNeighbors_eq_singleton_of_nonempty [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v : NetworkVertex kind α D} {i j : ℕ} (hij : i ≤ j) (hj : j < D)
    (hne : (interWalkNeighbors kind D v i j).Nonempty) :
    ∃ w : NetworkVertex kind α D,
      interWalkNeighbors kind D v i j = {w} ∧
        w.seq = v.seq.drop 1 ++ [v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega)] := by
  obtain ⟨w, hw_mem⟩ := hne
  refine ⟨w, Set.ext fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ hw_mem⟩, ?_⟩
  · have h1 := (interWalk_mem_iff_seq hd hcard hD hw_mem.1 hij hj).mp hw_mem.2
    have h2 := (interWalk_mem_iff_seq hd hcard hD hu.1 hij hj).mp hu.2
    apply NetworkVertex.ext
    rw [walkLayer_one_seq_of_mem_eq_drop_snoc hD hu.1,
      walkLayer_one_seq_of_mem_eq_drop_snoc hD hw_mem.1, h2.2, h1.2]
  · rw [walkLayer_one_seq_of_mem_eq_drop_snoc hD hw_mem.1,
      ((interWalk_mem_iff_seq hd hcard hD hw_mem.1 hij hj).mp hw_mem.2).2]

lemma deflectionCandidate_mem_of_nonempty {v : NetworkVertex kind α D} {i j : ℕ}
    (hne : (interWalkNeighbors kind D v i j).Nonempty) :
    deflectionCandidate kind D v i j ∈ interWalkNeighbors kind D v i j := by
  classical
  simp only [deflectionCandidate]
  split_ifs
  exact hne.some_mem

lemma deflectionCandidate_seq_of_nonempty [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v : NetworkVertex kind α D} {i j : ℕ} (hij : i ≤ j) (hj : j < D)
    (hne : (interWalkNeighbors kind D v i j).Nonempty) :
    (deflectionCandidate kind D v i j).seq =
      v.seq.drop 1 ++ [v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega)] := by
  obtain ⟨w, hsing, hseq⟩ := interWalkNeighbors_eq_singleton_of_nonempty hd hcard hD hij hj hne
  have hmem := deflectionCandidate_mem_of_nonempty hne
  rw [hsing, Set.mem_singleton_iff] at hmem
  rwa [hmem]

lemma interWalkNeighbors_eq_singleton_deflectionCandidate [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v : NetworkVertex kind α D} {i j : ℕ} (hij : i ≤ j) (hj : j < D)
    (hne : (interWalkNeighbors kind D v i j).Nonempty) :
    interWalkNeighbors kind D v i j = {deflectionCandidate kind D v i j} := by
  obtain ⟨w, hsing, _⟩ := interWalkNeighbors_eq_singleton_of_nonempty hd hcard hD hij hj hne
  have hmem := deflectionCandidate_mem_of_nonempty hne
  rw [hsing, Set.mem_singleton_iff] at hmem
  rwa [← hmem] at hsing

/-- **Lemma `tech-3` (part 2b)**: When `i = j < D` and `w ∈ Γ_{i,i}^+(v)`, we have
`kind = .deBruijn`, `S_{i-1}(w) ⊆ S_i(v)` (for `1 ≤ i`), and `S_k(v) = S_k(w)` with
`S_k(v) ⊆ S_{k+1}(v)` for all `k ≥ i`. -/
theorem interWalkNeighbors_eq_singleton_self [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} {i : ℕ} (hi : i < D)
    (hw : w ∈ interWalkNeighbors kind D v i i) :
    kind = .deBruijn ∧
      (1 ≤ i → walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i) ∧
      ∀ k, i ≤ k →
        walkLayer kind D v k = walkLayer kind D w k ∧
          walkLayer kind D v k ⊆ walkLayer kind D v (k + 1) := by
  rcases (interWalkNeighbors_nonempty_iff hd hcard hD v (le_refl i) hi).mp ⟨w, hw⟩ with
    hcond1 | hcond2 | ⟨_, hdb, hconst⟩
  · exact absurd hcond1.1 (lt_irrefl i)
  · exact absurd hcond2.1 (lt_irrefl i)
  · subst hdb
    have hlast := ((interWalk_mem_iff_seq hd hcard hD hw.1 (le_refl i) hi).mp hw.2).2
    have hdrop_i : v.seq.drop i = w.seq.drop i := by
      apply List.ext_getElem
      · simp [v.length_seq, w.length_seq]
      · intro r hr1 _
        simp only [List.length_drop, v.length_seq] at hr1
        rw [List.getElem_drop, List.getElem_drop]
        by_cases hrl : i + r + 1 < D
        · rw [getElem_of_mem_walkLayer_one hD hw.1 (j := i + r) hrl,
            hconst (i + r) (Nat.le_add_right i r) (by omega),
            hconst (i + r + 1) (by omega) hrl]
        · have hr_eq : i + r = D - 1 := by omega
          rw [hconst (i + r) (Nat.le_add_right i r) (by omega)]
          convert hlast.symm using 2
          omega
    refine ⟨rfl, fun hi1 ↦ ?_, fun k hk ↦ ⟨?_, ?_⟩⟩
    · simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw.1
    · rcases le_or_gt D k with hkD | hkD
      · rw [walkLayer_deBruijn_eq_univ_of_le hD v hkD,
          walkLayer_deBruijn_eq_univ_of_le hD w hkD]
      · have hdrop_k : v.seq.drop k = w.seq.drop k := by
          have h := congrArg (List.drop (k - i)) hdrop_i
          simp only [List.drop_drop] at h
          have hk_eq : k - i + i = k := by omega
          have hk_eq' : i + (k - i) = k := by omega
          simpa [hk_eq, hk_eq'] using h
        ext z
        simp only [mem_walkLayer_iff_of_le hD hkD.le, hdrop_k, reduceCtorEq, false_implies,
          and_true]
    · rcases le_or_gt D (k + 1) with hkD | hkD
      · rw [walkLayer_deBruijn_eq_univ_of_le hD v hkD]
        exact Set.subset_univ _
      · rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v v (Nat.le_succ k) hkD]
        apply List.ext_getElem
        · rw [v.length_subseq (by omega) (by omega) (by omega),
            v.length_subseq (by omega) (by omega) (le_refl D)]
          omega
        · intro r hr1 _
          rw [v.length_subseq (by omega) (by omega) (by omega)] at hr1
          rw [v.getElem_subseq (a := k + 1) (b := D - (k + 1 - k)) (by omega) (by omega),
            v.getElem_subseq (a := k + 1 + 1) (b := D) (by omega) (by omega)]
          rw [hconst (k + 1 - 1 + r) (by omega) (by omega),
            hconst (k + 1 + 1 - 1 + r) (by omega) (by omega)]

/-- **Lemma `tech-3` (part 3a)**: For `0 ≤ i ≤ j < D` (`1 ≤ D`, `2 ≤ d`),
`w ∈ Γ_{i,j}^⋆(v)` if and only if `w ∈ Γ_{i,j}^+(v)` and `S_i(v) ⊈ S_{t,j}(w)` for all
`i ≤ t < j`. -/
theorem interDistNeighbors_iff [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} {i j : ℕ} (hij : i ≤ j) (hj : j < D) :
    w ∈ interDistNeighbors kind D v i j ↔
      w ∈ interWalkNeighbors kind D v i j ∧
        ∀ t, i ≤ t → t < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w t j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · constructor
    · rintro ⟨hw, z, hzv, hzw⟩
      rw [Digraph.distLayer_zero, Set.mem_singleton_iff] at hzv
      subst hzv
      rw [distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD w hj.le] at hzw
      refine ⟨⟨hw, z, by simp, hzw.1⟩, fun t _ htj hsub ↦ ?_⟩
      exact hzw.2 (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr htj, hsub (by simp)⟩)
    · rintro ⟨⟨hw, z, hzv, hzw⟩, hnsub⟩
      rw [walkLayer_zero, Set.mem_singleton_iff] at hzv
      subst hzv
      refine ⟨hw, z, by simp [Digraph.distLayer_zero], ?_⟩
      rw [distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD w hj.le]
      refine ⟨hzw, fun hmem ↦ ?_⟩
      obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp hmem
      rw [Finset.mem_range] at ht
      have hsub : walkLayer kind D z 0 ⊆ minimalWalkLayer kind D w t j := by
        rw [walkLayer_zero, Set.singleton_subset_iff]; exact hzt
      exact hnsub t (Nat.zero_le t) ht hsub
  · have hi_lt : i < D := lt_of_le_of_lt hij hj
    constructor
    · rintro ⟨hw, hne⟩
      rcases lt_or_eq_of_le hd with hd3 | rfl
      · obtain ⟨hne_w, hnsub⟩ :=
          (distLayer_inter_nonempty_iff_of_three_le hd3 hcard hD hw hij hi_lt hj.le).mp hne
        exact ⟨⟨hw, hne_w⟩, hnsub⟩
      · obtain ⟨hne_w, hnsub, _⟩ :=
          (distLayer_inter_nonempty_iff_of_two hcard hD hw hi1 hij hi_lt hj.le).mp hne
        exact ⟨⟨hw, hne_w⟩, hnsub⟩
    · rintro ⟨⟨hw, hne_w⟩, hnsub⟩
      refine ⟨hw, ?_⟩
      rcases lt_or_eq_of_le hd with hd3 | rfl
      · exact (distLayer_inter_nonempty_iff_of_three_le hd3 hcard hD hw hij hi_lt hj.le).mpr
          ⟨hne_w, hnsub⟩
      · exact (distLayer_inter_nonempty_iff_of_two hcard hD hw hi1 hij hi_lt hj.le).mpr
          ⟨hne_w, hnsub, Or.inl hj⟩

/-- **Lemma `tech-3` (part 3b)**: For `0 ≤ i ≤ j < D` (`1 ≤ D`, `2 ≤ d`),
`Γ_{i,j}^⋆(v) ≠ ∅` iff there exists `w` with `Γ_{i,j}^⋆(v) = {w}` iff there exists `w` with
`Γ_{i,j}^⋆(v) = Γ_{i,j}^+(v) = {w}`. -/
theorem interDistNeighbors_nonempty_iff [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i j : ℕ} (hij : i ≤ j) (hj : j < D) :
    ((interDistNeighbors kind D v i j).Nonempty ↔
        ∃ w, interDistNeighbors kind D v i j = {w}) ∧
      ((interDistNeighbors kind D v i j).Nonempty ↔
        ∃ w, interDistNeighbors kind D v i j = interWalkNeighbors kind D v i j ∧
          interWalkNeighbors kind D v i j = {w}) := by
  have hsub := fun ⦃u⦄ (hu : u ∈ interDistNeighbors kind D v i j) ↦
    interDistNeighbors_subset_interWalkNeighbors hu
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w₀, hsing, _⟩ :=
      interWalkNeighbors_eq_singleton_of_nonempty hd hcard hD hij hj ⟨w, hsub hw⟩
    refine ⟨w₀, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun u hu ↦ ?_⟩⟩
    · have hmem : w ∈ ({w₀} : Set (NetworkVertex kind α D)) := by rw [← hsing]; exact hsub hw
      rwa [Set.mem_singleton_iff.mp hmem] at hw
    · have hmem : u ∈ ({w₀} : Set (NetworkVertex kind α D)) := by rw [← hsing]; exact hsub hu
      exact Set.mem_singleton_iff.mp hmem
  · rintro ⟨w, h⟩; rw [h]; exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w₀, hsing, _⟩ :=
      interWalkNeighbors_eq_singleton_of_nonempty hd hcard hD hij hj ⟨w, hsub hw⟩
    refine ⟨w₀, Set.Subset.antisymm hsub fun u hu ↦ ?_, hsing⟩
    have hu_eq : u = w₀ := Set.mem_singleton_iff.mp (hsing ▸ hu)
    have hw_eq : w = w₀ := Set.mem_singleton_iff.mp (hsing ▸ hsub hw)
    rwa [hu_eq, ← hw_eq]
  · rintro ⟨w, h1, h2⟩; rw [h1, h2]; exact ⟨w, rfl⟩

end LemmaTech3

section LemmaTech3Bis

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- **Lemma `tech-3-bis` (part 1)**: For `0 ≤ i < D` (`1 ≤ D`, `2 ≤ d`), if `G = B(d, D)` or
`G = K(d, D)` with `v_{i+1} = v_D`, then `Γ_{i,D}^+(v) = S_1(v)` and `|Γ_{i,D}^+(v)| = d`. -/
theorem interWalkNeighbors_dim_eq_walkLayer [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi : i < D)
    (hcond : kind = .deBruijn ∨
      v.seq[i]'(by rw [v.length_seq]; exact hi) =
        v.seq[D - 1]'(by rw [v.length_seq]; omega)) :
    interWalkNeighbors kind D v i D = walkLayer kind D v 1 ∧
      (interWalkNeighborsFinset kind D v i D).card = d := by
  have hset : interWalkNeighbors kind D v i D = walkLayer kind D v 1 := by
    refine Set.Subset.antisymm (fun _ hw ↦ hw.1) fun w hw ↦ ⟨hw, ?_⟩
    cases kind with
    | deBruijn =>
      rw [walkLayer_deBruijn_eq_univ_of_le hD w (le_refl D), Set.inter_univ]
      exact walkLayer_nonempty_of_deBruijn hD v i
    | kautz =>
      have heq_coord : v.seq[i]'(by rw [v.length_seq]; exact hi) =
          v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
        rcases hcond with h | h
        · cases h
        · exact h
      have hvw_ne : v.seq[D - 1]'(by rw [v.length_seq]; omega) ≠
          w.seq[D - 1]'(by rw [w.length_seq]; omega) := by
        rcases eq_or_lt_of_le hD with hD1 | hD2
        · rw [mem_walkLayer_iff_of_le hD hD] at hw
          have hlast := hw.2 rfl hD1
          rw [getLast?_eq_some_getElem v hD, head?_eq_some_getElem w hD, ne_eq,
            Option.some.injEq] at hlast
          convert hlast using 2; omega
        · have hadj := getElem_of_mem_walkLayer_one hD hw (j := D - 2) (by omega)
          have hchain := List.isChain_iff_getElem.mp w.isChain_seq_of_kautz (D - 2)
            (by rw [w.length_seq]; omega)
          intro heq
          apply hchain
          rw [hadj]
          convert heq using 2 <;> omega
      rw [walkLayer_inter_nonempty_iff_subset_of_lt_dim hd hcard hD v w hi,
        walkLayer_subset_iff_seq_of_lt_dim hd hcard hD v w hi]
      rwa [heq_coord]
  refine ⟨hset, ?_⟩
  have hfin : interWalkNeighborsFinset kind D v i D = walkLayerFinset kind D v 1 := by
    ext u
    simp [hset]
  rw [hfin, card_walkLayerFinset hcard v hD, pow_one]

/-- **Lemma `tech-3-bis` (part 2)**: In `K(d, D)` (`1 ≤ D`, `2 ≤ d`), if `0 ≤ i < D` and
`v_{i+1} ≠ v_D`, then `w ∈ Γ_{i,D}^+(v)` iff `w ∈ S_1(v)` and `v_{i+1} ≠ w_D`, and
`|Γ_{i,D}^+(v)| = d - 1` (in particular, `Γ_{i,D}^+(v) ≠ ∅`). -/
theorem interWalkNeighbors_dim_kautz_ne [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) (hD : 1 ≤ D)
    (v : NetworkVertex .kautz α D) {i : ℕ} (hi : i < D)
    (hne : v.seq[i]'(by rw [v.length_seq]; exact hi) ≠
      v.seq[D - 1]'(by rw [v.length_seq]; omega)) :
    (∀ w, w ∈ interWalkNeighbors .kautz D v i D ↔
        w ∈ walkLayer .kautz D v 1 ∧
          v.seq[i]'(by rw [v.length_seq]; exact hi) ≠
            w.seq[D - 1]'(by rw [w.length_seq]; omega)) ∧
      (interWalkNeighborsFinset .kautz D v i D).card = d - 1 ∧
      (interWalkNeighbors .kautz D v i D).Nonempty := by
  classical
  have hchar : ∀ w, w ∈ interWalkNeighbors .kautz D v i D ↔
      w ∈ walkLayer .kautz D v 1 ∧
        v.seq[i]'(by rw [v.length_seq]; exact hi) ≠
          w.seq[D - 1]'(by rw [w.length_seq]; omega) := by
    intro w
    simp only [mem_interWalkNeighbors]
    refine and_congr_right fun _ ↦ ?_
    rw [walkLayer_inter_nonempty_iff_subset_of_lt_dim hd hcard hD v w hi,
      walkLayer_subset_iff_seq_of_lt_dim hd hcard hD v w hi]
  let c := v.seq[i]'(by rw [v.length_seq]; exact hi)
  let w₀_seq := v.seq.drop 1 ++ [c]
  have hw₀_len : w₀_seq.length = D := by simp [w₀_seq, v.length_seq]; omega
  have hw₀_chain : NetworkKind.kautz = .kautz → w₀_seq.IsChain (· ≠ ·) := by
    intro _
    apply List.isChain_append.mpr
    refine ⟨v.isChain_seq_of_kautz.drop 1, .singleton c, fun x hx y hy ↦ ?_⟩
    rw [List.head?_singleton, Option.mem_some_iff] at hy
    subst hy
    rcases eq_or_lt_of_le hD with hD1 | hD2
    · have h0 : v.seq.drop 1 = [] := List.length_eq_zero_iff.mp (by simp [v.length_seq, ← hD1])
      rw [h0, List.getLast?_nil] at hx
      cases hx
    · have hdrop_ne : v.seq.drop 1 ≠ [] := by
        intro h0
        have hl := congrArg List.length h0
        simp only [List.length_drop, v.length_seq, List.length_nil] at hl
        omega
      have hlast : (v.seq.drop 1).getLast? =
          some (v.seq[D - 1]'(by rw [v.length_seq]; omega)) := by
        rw [List.getLast?_eq_some_getLast hdrop_ne, List.getLast_eq_getElem, Option.some.injEq,
          List.getElem_drop]
        congr 1; simp [v.length_seq]; omega
      rw [hlast, Option.mem_some_iff] at hx
      rw [← hx]
      exact hne.symm
  let w₀ := NetworkVertex.mk .kautz w₀_seq hw₀_len hw₀_chain
  have hw₀_mem : w₀ ∈ walkLayerFinset .kautz D v 1 := by
    rw [mem_walkLayerFinset]
    exact mem_walkLayer_one_of_drop_snoc hD v c (fun _ ↦ hne.symm)
  have hw₀_last : w₀.seq[D - 1]'(by rw [w₀.length_seq]; omega) = c := by
    change (v.seq.drop 1 ++ [c])[D - 1]'(by simp [v.length_seq]) = c
    rw [List.getElem_append_right (by simp [v.length_seq])]
    have hidx : D - 1 - (v.seq.drop 1).length = 0 := by simp [v.length_seq]
    simp only [hidx, List.getElem_singleton]
  have hfin : interWalkNeighborsFinset .kautz D v i D =
      (walkLayerFinset .kautz D v 1).erase w₀ := by
    ext u
    simp only [mem_interWalkNeighborsFinset, Finset.mem_erase, mem_walkLayerFinset, hchar u]
    constructor
    · rintro ⟨hu, hne_u⟩
      refine ⟨fun heq ↦ hne_u ?_, hu⟩
      rw [heq, hw₀_last]
    · rintro ⟨hne_u, hu⟩
      refine ⟨hu, fun heq ↦ hne_u ?_⟩
      apply NetworkVertex.ext
      rw [walkLayer_one_seq_of_mem_eq_drop_snoc hD hu, ← heq]
      rfl
  have hcard_eq : (interWalkNeighborsFinset .kautz D v i D).card = d - 1 := by
    rw [hfin, Finset.card_erase_of_mem hw₀_mem, card_walkLayerFinset hcard v hD, pow_one]
  refine ⟨hchar, hcard_eq, ?_⟩
  have hpos : 0 < (interWalkNeighborsFinset .kautz D v i D).card := by rw [hcard_eq]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, mem_interWalkNeighborsFinset.mp hu⟩

end LemmaTech3Bis

section LemmaTech11

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma mapEquiv_symm_mapEquiv (σ : Equiv.Perm α) (u : NetworkVertex kind α D) :
    NetworkVertex.mapEquiv σ.symm kind D (NetworkVertex.mapEquiv σ kind D u) = u := by
  apply NetworkVertex.ext
  simp

private lemma mapEquiv_mapEquiv_symm (σ : Equiv.Perm α) (u : NetworkVertex kind α D) :
    NetworkVertex.mapEquiv σ kind D (NetworkVertex.mapEquiv σ.symm kind D u) = u := by
  apply NetworkVertex.ext
  simp

private lemma exists_arrowWalk_mapEquiv (σ : Equiv.Perm α) {x y : NetworkVertex kind α D}
    (p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom x y) :
    ∃ q : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom
        (NetworkVertex.mapEquiv σ kind D x) (NetworkVertex.mapEquiv σ kind D y),
      q.length = p.length := by
  rw [← networkDigraphMapPermIso_apply, ← networkDigraphMapPermIso_apply]
  let φ := networkDigraphMapPermIso kind σ D
  change ∃ q : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom (φ x) (φ y),
    q.length = p.length
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil _, rfl⟩
  | cons _ e ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q.cons ⟨φ.map_rel_iff.mpr e.down⟩, by simp [hq]⟩

lemma mem_walkLayer_mapEquiv (σ : Equiv.Perm α) (v u : NetworkVertex kind α D) (i : ℕ) :
    NetworkVertex.mapEquiv σ kind D u ∈
        walkLayer kind D (NetworkVertex.mapEquiv σ kind D v) i ↔
      u ∈ walkLayer kind D v i := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨p, hp⟩ := exists_arrowWalk_mapEquiv σ.symm q
    change ∃ r : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v u, r.length = i
    rw [← mapEquiv_symm_mapEquiv σ v, ← mapEquiv_symm_mapEquiv σ u]
    exact ⟨p, hp.trans hq⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq⟩ := exists_arrowWalk_mapEquiv σ p
    exact ⟨q, hq.trans hp⟩

lemma mem_distLayer_mapEquiv (σ : Equiv.Perm α) (v u : NetworkVertex kind α D) (i : ℕ) :
    NetworkVertex.mapEquiv σ kind D u ∈
        (networkDigraph kind α D).distLayer (NetworkVertex.mapEquiv σ kind D v) i ↔
      u ∈ (networkDigraph kind α D).distLayer v i := by
  simp only [Digraph.mem_distLayer_iff, ← networkDigraphMapPermIso_apply,
    (networkDigraphMapPermIso kind σ D).edist_eq]

lemma mem_interWalkNeighbors_mapEquiv (σ : Equiv.Perm α) (v w : NetworkVertex kind α D)
    (i j : ℕ) :
    NetworkVertex.mapEquiv σ kind D w ∈
        interWalkNeighbors kind D (NetworkVertex.mapEquiv σ kind D v) i j ↔
      w ∈ interWalkNeighbors kind D v i j := by
  simp only [mem_interWalkNeighbors, mem_walkLayer_mapEquiv]
  constructor
  · rintro ⟨hw, z, hzv, hzw⟩
    refine ⟨hw, NetworkVertex.mapEquiv σ.symm kind D z, ?_, ?_⟩
    · rw [← mem_walkLayer_mapEquiv σ, mapEquiv_mapEquiv_symm]; exact hzv
    · rw [← mem_walkLayer_mapEquiv σ, mapEquiv_mapEquiv_symm]; exact hzw
  · rintro ⟨hw, z, hzv, hzw⟩
    refine ⟨hw, NetworkVertex.mapEquiv σ kind D z, ?_, ?_⟩
    · exact (mem_walkLayer_mapEquiv σ v z i).mpr hzv
    · exact (mem_walkLayer_mapEquiv σ w z j).mpr hzw

lemma interWalkNeighbors_nonempty_mapEquiv (σ : Equiv.Perm α) (v : NetworkVertex kind α D)
    (i j : ℕ) :
    (interWalkNeighbors kind D (NetworkVertex.mapEquiv σ kind D v) i j).Nonempty ↔
      (interWalkNeighbors kind D v i j).Nonempty := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨NetworkVertex.mapEquiv σ.symm kind D w, ?_⟩
    rw [← mem_interWalkNeighbors_mapEquiv σ, mapEquiv_mapEquiv_symm]
    exact hw
  · rintro ⟨w, hw⟩
    exact ⟨NetworkVertex.mapEquiv σ kind D w, (mem_interWalkNeighbors_mapEquiv σ v w i j).mpr hw⟩

lemma deflectionCandidate_mapEquiv [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (σ : Equiv.Perm α) (v : NetworkVertex kind α D) {i j : ℕ} (hij : i ≤ j) (hj : j < D)
    (hne : (interWalkNeighbors kind D v i j).Nonempty) :
    deflectionCandidate kind D (NetworkVertex.mapEquiv σ kind D v) i j =
      NetworkVertex.mapEquiv σ kind D (deflectionCandidate kind D v i j) := by
  have hne' : (interWalkNeighbors kind D (NetworkVertex.mapEquiv σ kind D v) i j).Nonempty :=
    (interWalkNeighbors_nonempty_mapEquiv σ v i j).mpr hne
  have hsing := interWalkNeighbors_eq_singleton_deflectionCandidate hd hcard hD hij hj hne'
  have hmem : NetworkVertex.mapEquiv σ kind D (deflectionCandidate kind D v i j) ∈
      interWalkNeighbors kind D (NetworkVertex.mapEquiv σ kind D v) i j :=
    (mem_interWalkNeighbors_mapEquiv σ v _ i j).mpr (deflectionCandidate_mem_of_nonempty hne)
  rw [hsing, Set.mem_singleton_iff] at hmem
  exact hmem.symm

lemma mem_interDistNeighbors_mapEquiv (σ : Equiv.Perm α) (v w : NetworkVertex kind α D)
    (i j : ℕ) :
    NetworkVertex.mapEquiv σ kind D w ∈
        interDistNeighbors kind D (NetworkVertex.mapEquiv σ kind D v) i j ↔
      w ∈ interDistNeighbors kind D v i j := by
  simp only [mem_interDistNeighbors, mem_walkLayer_mapEquiv]
  constructor
  · rintro ⟨hw, z, hzv, hzw⟩
    refine ⟨hw, NetworkVertex.mapEquiv σ.symm kind D z, ?_, ?_⟩
    · rw [← mem_distLayer_mapEquiv σ, mapEquiv_mapEquiv_symm]; exact hzv
    · rw [← mem_distLayer_mapEquiv σ, mapEquiv_mapEquiv_symm]; exact hzw
  · rintro ⟨hw, z, hzv, hzw⟩
    refine ⟨hw, NetworkVertex.mapEquiv σ kind D z, ?_, ?_⟩
    · exact (mem_distLayer_mapEquiv σ v z i).mpr hzv
    · exact (mem_distLayer_mapEquiv σ w z j).mpr hzw

/-- **Lemma `tech-11` (part 1)**: Alphabet permutations preserve distance-layer cardinalities
`|S_i^⋆(v)| = |S_i^⋆(σ(v))|`. -/
theorem card_distLayerFinset_mapEquiv [Fintype α] (σ : Equiv.Perm α)
    (v : NetworkVertex kind α D) (i : ℕ) :
    (distLayerFinset kind D (NetworkVertex.mapEquiv σ kind D v) i).card =
      (distLayerFinset kind D v i).card := by
  classical
  refine Finset.card_bij (fun z _ ↦ NetworkVertex.mapEquiv σ.symm kind D z) ?_ ?_ ?_
  · intro z hz
    rw [mem_distLayerFinset] at hz ⊢
    rw [← mem_distLayer_mapEquiv σ, mapEquiv_mapEquiv_symm]
    exact hz
  · intro z₁ _ z₂ _ h
    exact (NetworkVertex.mapEquiv σ.symm kind D).injective h
  · intro z hz
    refine ⟨NetworkVertex.mapEquiv σ kind D z, ?_, mapEquiv_symm_mapEquiv σ z⟩
    rw [mem_distLayerFinset] at hz ⊢
    exact (mem_distLayer_mapEquiv σ v z i).mpr hz

/-- **Lemma `tech-11` (part 2)**: Alphabet permutations preserve intersection layer cardinalities
`|S_i^⋆(v) ∩ S_j^⋆(w)| = |S_i^⋆(σ(v)) ∩ S_j^⋆(σ(w))|`. -/
theorem card_distLayerFinset_inter_mapEquiv [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (v w : NetworkVertex kind α D) (i j : ℕ) :
    (distLayerFinset kind D (NetworkVertex.mapEquiv σ kind D v) i ∩
        distLayerFinset kind D (NetworkVertex.mapEquiv σ kind D w) j).card =
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card := by
  classical
  refine Finset.card_bij (fun z _ ↦ NetworkVertex.mapEquiv σ.symm kind D z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_inter, mem_distLayerFinset] at hz ⊢
    refine ⟨?_, ?_⟩
    · rw [← mem_distLayer_mapEquiv σ, mapEquiv_mapEquiv_symm]; exact hz.1
    · rw [← mem_distLayer_mapEquiv σ, mapEquiv_mapEquiv_symm]; exact hz.2
  · intro z₁ _ z₂ _ h
    exact (NetworkVertex.mapEquiv σ.symm kind D).injective h
  · intro z hz
    simp only [Finset.mem_inter, mem_distLayerFinset] at hz ⊢
    exact ⟨NetworkVertex.mapEquiv σ kind D z,
      ⟨(mem_distLayer_mapEquiv σ v z i).mpr hz.1, (mem_distLayer_mapEquiv σ w z j).mpr hz.2⟩,
      mapEquiv_symm_mapEquiv σ z⟩

end LemmaTech11

end Papers.arxiv_2203_09918
