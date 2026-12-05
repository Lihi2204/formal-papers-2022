module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12375.PivotOperations

/-!
# Pivot Invariance of Planar Grid Path Matrices

This module proves pivot invariance (`gridPathMatrix_pivotArray`) for
`pivotArray` and verifies the worked `6 × 6` pivot examples (`\label{good-network-1-ex}`--
`\label{good-network-3-ex}`) and pivot sharpness (`exists_pivotArray_gridPathMatrix_ne_of_ne`),
following Section 2.1 of Galvin and Zhang (`main.tex`).

## Main declarations

- `Papers.arxiv_2208_12375.gridPathMatrix_pivotArray`,
  `Papers.arxiv_2208_12375.gridPathMatrix_pivotArray_of_entry_eq_zero`:
  $M(A^{\mathrm{p}}(m, k)) = M(A)$ when the triangle headed at $(m, k)$ is an instance of
  $A(\mathbf{f}, \mathbf{g})$ with $f_0 = g_0$ (equivalently $A_{m, k} = 0$).
- `Papers.arxiv_2208_12375.origArray_example_finSix`,
  `Papers.arxiv_2208_12375.pivotArray_example_finSix_step1`,
  `Papers.arxiv_2208_12375.pivotArray_example_finSix_step2`,
  `Papers.arxiv_2208_12375.gridPathMatrix_example_finSix`,
  `Papers.arxiv_2208_12375.exists_pivotArray_gridPathMatrix_ne_of_ne`.

## Source correspondence

- `main.tex`, Section 2.1:
  - `\label{lemma-pivot}` (`main.tex:474-480`): `gridPathMatrix_pivotArray`,
    `gridPathMatrix_pivotArray_of_entry_eq_zero`.
  - Figs. `\label{good-network-1-ex}`--`\label{good-network-3-ex}` (`main.tex:360-385,
    419-472`): `origArray_example_finSix`, `pivotArray_example_finSix_step1`,
    `pivotArray_example_finSix_step2`, `gridPathMatrix_example_finSix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset Digraph TauCeti Relation Polynomial

section PivotInvariance

private lemma basisChangeMatrix_succ_of_head_eq {R : Type*} [CommRing R] {n : ℕ}
    (f g : Fin (n + 1) → R) (h0 : f 0 = g 0) (a' : Fin (n + 1)) :
    basisChangeMatrix R f g a'.succ 0 = 0 ∧ ∀ b' : Fin (n + 1),
      basisChangeMatrix R f g a'.succ b'.succ =
        basisChangeMatrix R (f ∘ Fin.succ) (g ∘ Fin.succ) a' b' := by
  let f' := f ∘ Fin.succ; let g' := g ∘ Fin.succ
  let c : Fin (n + 2) → R := Fin.cons 0 fun b' : Fin (n + 1) ↦ basisChangeMatrix R f' g' a' b'
  have hc : basisChangeMatrix R f g a'.succ = c := by
    refine (basisChangeMatrix_eq_iff f g a'.succ c).mpr ?_
    rw [Fin.sum_univ_succ]; simp only [c, Fin.cons_zero, Fin.cons_succ, C_0, zero_mul, zero_add]
    rw [fallingBasisPoly_succ_head g a', ← h0,
      fallingBasisPoly_eq_sum_basisChangeMatrix f' g' a', Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_; rw [fallingBasisPoly_succ_head f b']; ring
  exact ⟨congrFun hc 0, fun b' ↦ congrFun hc b'.succ⟩

private lemma mem_vertices_cons_left {n : ℕ} {u x y : Fin (n + 1) × Fin (n + 2)}
    (q : TauCeti.ArrowWalk (planarGrid n).AdjHom u x) (e : (planarGrid n).AdjHom x y) :
    x ∈ (q.cons e).vertices := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
  exact Or.inl (_root_.Quiver.Path.end_mem_vertices q)

private lemma target_mem_vertices_of_mem_arrows {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (p : TauCeti.ArrowWalk (planarGrid n).AdjHom u v) {a : Σ x y, (planarGrid n).AdjHom x y}
    (ha : a ∈ p.arrows) : a.2.1 ∈ p.vertices :=
  List.mem_of_mem_tail (p.map_target_arrows ▸ List.mem_map_of_mem (f := fun z ↦ z.2.1) ha)

private def diagScore {n : ℕ} (w : Fin (n + 1) × Fin (n + 2)) : ℤ := (w.1.1 : ℤ) - (w.2.1 : ℤ)

private lemma diagScore_succ_of_adj {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (h : (planarGrid n).Adj u v) : diagScore v = diagScore u - 1 := by
  rw [planarGrid_adj] at h; rcases h with ⟨hrow, _⟩ | ⟨_, hcol, _, _⟩
  · have := congrArg Fin.val hrow; simp only [diagScore]; omega
  · have := congrArg Fin.val hcol; simp only [diagScore]; omega

private lemma diagScore_add_length {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (p : TauCeti.ArrowWalk (planarGrid n).AdjHom u v) :
    diagScore v + (TauCeti.ArrowWalk.length p : ℤ) = diagScore u := by
  induction p with
  | nil => simp
  | @cons _ _ q e ih =>
    have := diagScore_succ_of_adj e.down
    change diagScore _ + ((TauCeti.ArrowWalk.length q + 1 : ℕ) : ℤ) = _; omega

private lemma eq_of_mem_vertices_diagScore_eq {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (p : TauCeti.ArrowWalk (planarGrid n).AdjHom u v) {w₁ w₂ : Fin (n + 1) × Fin (n + 2)}
    (hw₁ : w₁ ∈ p.vertices) (hw₂ : w₂ ∈ p.vertices) (hs : diagScore w₁ = diagScore w₂) :
    w₁ = w₂ := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  have hlt : ∀ {x y : Fin (n + 1) × Fin (n + 2)} (q : TauCeti.ArrowWalk (planarGrid n).AdjHom x y)
      {w}, w ∈ q.vertices → diagScore y ≤ diagScore w := fun q _ hw ↦ by
    obtain ⟨_, q₂, -⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices q hw
    have := diagScore_add_length q₂; omega
  induction p with
  | nil => simp_all
  | @cons x y q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hw₁ hw₂
    have := diagScore_succ_of_adj e.down
    rcases hw₁ with hw₁ | rfl <;> rcases hw₂ with hw₂ | rfl
    all_goals first | exact ih ‹_› ‹_› | (have := hlt q ‹_›; omega) | rfl

private lemma exists_mem_vertices_diagScore {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (p : TauCeti.ArrowWalk (planarGrid n).AdjHom u v) (d : ℤ)
    (hu : d ≤ diagScore u) (hv : diagScore v ≤ d) : ∃ w ∈ p.vertices, diagScore w = d := by
  induction p with
  | nil => exact ⟨u, by simp, by omega⟩
  | @cons x y q e ih =>
    have := diagScore_succ_of_adj e.down; by_cases hdy : diagScore y = d
    · exact ⟨y, by simp, hdy⟩
    · obtain ⟨w, hw, hwd⟩ := ih (by omega)
      exact ⟨w, by simp [hw], hwd⟩

private lemma gridAcyc (n : ℕ) :
    @TauCeti.Quiver.IsAcyclic (Fin (n + 1) × Fin (n + 2)) ⟨(planarGrid n).AdjHom⟩ :=
  isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n)

private lemma totalPathWeight_pivotArray_congr {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) {u v : Fin (n + 1) × Fin (n + 2)}
    (hnot : ∀ (p : TauCeti.ArrowWalk (planarGrid n).AdjHom u v)
      (a : Σ x y, (planarGrid n).AdjHom x y), a ∈ p.arrows → a.1.1 ≠ a.2.1.1 →
        a.1.1.1 = a.2.1.1.1 + 1 → 1 ≤ a.1.2.1 →
        ¬ (k ≤ m ∧ m.1 ≤ a.2.1.1 ∧ k.1 ≤ a.1.2.1 - 1 ∧ (a.1.2.1 - 1) - k.1 ≤ a.2.1.1 - m.1)) :
    TauCeti.totalPathWeight (gridAcyc n) (gridWeights (pivotArray A m k)) u v =
      TauCeti.totalPathWeight (gridAcyc n) (gridWeights A) u v := by
  simp only [TauCeti.totalPathWeight_def, TauCeti.pathWeight_def]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg List.prod (List.map_congr_left fun a ha ↦ ?_)
  by_cases hrow : a.1.1 = a.2.1.1
  · rw [gridWeights_horiz _ hrow a.2.2, gridWeights_horiz _ hrow a.2.2]
  · obtain ⟨_, _, h1, _, h3, _, hwt1⟩ := gridWeights_of_fst_ne (pivotArray A m k) hrow a.2.2
    obtain ⟨_, _, _, _, _, _, hwt2⟩ := gridWeights_of_fst_ne A hrow a.2.2
    rw [hwt1, hwt2]; exact pivotArray_apply_of_not_mem A fun h ↦
      hnot p a ha hrow h1 h3 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private lemma totalPathWeight_split_mid {V : Type*} {Q : V → V → Type*} [Finite V]
    [∀ x y, Finite (Q x y)] (hacyc : @TauCeti.Quiver.IsAcyclic V ⟨Q⟩) {R : Type*} [CommRing R]
    (w : ∀ x y, Q x y → R) {I : Type*} [Fintype I] (midL midR : I → V)
    (conn : ∀ i, TauCeti.ArrowWalk Q (midL i) (midR i))
    (hconn : ∀ i, TauCeti.pathWeight w (conn i) = 1) (s t : V) (idx : TauCeti.ArrowWalk Q s t → I)
    (hsplit : ∀ p : TauCeti.ArrowWalk Q s t,
      ∃ (p₁ : TauCeti.ArrowWalk Q s (midL (idx p))) (p₂ : TauCeti.ArrowWalk Q (midR (idx p)) t),
        p = p₁.comp ((conn (idx p)).comp p₂))
    (hidx : ∀ i (p₁ : TauCeti.ArrowWalk Q s (midL i)) (p₂ : TauCeti.ArrowWalk Q (midR i) t),
      idx (p₁.comp ((conn i).comp p₂)) = i) :
    TauCeti.totalPathWeight hacyc w s t = ∑ i : I,
      TauCeti.totalPathWeight hacyc w s (midL i) * TauCeti.totalPathWeight hacyc w (midR i) t := by
  classical
  rw [TauCeti.totalPathWeight_def, ← Finset.sum_fiberwise_of_maps_to
    (s := TauCeti.arrowWalkFinset hacyc s t) (t := Finset.univ) (g := idx) (fun _ _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.totalPathWeight_def, TauCeti.totalPathWeight_def, Finset.sum_mul_sum,
    ← Finset.sum_product']; symm
  refine Finset.sum_bij (fun q _ ↦ q.1.comp ((conn i).comp q.2))
    (fun q _ ↦ Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _, hidx i q.1 q.2⟩)
    (fun _ _ _ _ h ↦ let ⟨h1, h2⟩ := TauCeti.arrowWalk_comp_inj_of_isAcyclic hacyc h
      Prod.ext h1 (TauCeti.arrowWalk_comp_inj_of_isAcyclic hacyc h2).2)
    (fun p hp ↦ by
      obtain ⟨q₁, q₂, hq⟩ := hsplit p; obtain rfl : idx p = i := (Finset.mem_filter.mp hp).2
      exact ⟨(q₁, q₂), Finset.mem_product.mpr ⟨by simp, by simp⟩, hq.symm⟩)
    (fun q _ ↦ by rw [TauCeti.pathWeight_comp, TauCeti.pathWeight_comp, hconn i, one_mul])

private lemma exists_enterCol_split {n : ℕ} (k : Fin n) {r c : Fin (n + 1)}
    (p : TauCeti.ArrowWalk (planarGrid n).AdjHom (gridSource n r) (gridSink n c)) :
    ∃ r_in : Fin (n + 1),
      ∃ (p₁ : TauCeti.ArrowWalk (planarGrid n).AdjHom (gridSource n r) (r_in, ⟨k.1, by omega⟩))
        (p₂ : TauCeti.ArrowWalk (planarGrid n).AdjHom (r_in, ⟨k.1 + 1, by omega⟩) (gridSink n c)),
        p = p₁.comp (((TauCeti.ArrowWalk.nil (r_in, ⟨k.1, by omega⟩)).cons
          ⟨planarGrid_adj_horiz r_in ⟨k.1, Nat.lt_succ_of_lt k.2⟩⟩).comp p₂) := by
  obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, e, he_arr, hxC, hyC⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := {w | w.2.1 ≤ k.1}) p
      (by simp) (by simp)
  change x₂.1 ≤ k.1 at hxC; change ¬ y₂.1 ≤ k.1 at hyC
  have hhoriz : x₁ = y₁ ∧ x₂.1 + 1 = y₂.1 :=
    ((planarGrid_adj n (x₁, x₂) (y₁, y₂)).mp e.down).resolve_right fun h ↦ by
      have : x₂.1 = y₂.1 := congrArg Fin.val h.2.1; omega
  obtain ⟨p₁, p₂, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_arr
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  have hpx : (x₁, x₂) = (x₁, ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt k.2)⟩) :=
    Prod.ext rfl (Fin.ext (by dsimp only; omega))
  have hpy : (y₁, y₂) = (x₁, ⟨k.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩) :=
    Prod.ext hhoriz.1.symm (Fin.ext (by dsimp only; omega))
  refine ⟨x₁, _root_.Quiver.Path.cast rfl hpx p₁, _root_.Quiver.Path.cast hpy rfl p₂, ?_⟩
  cases hpx; cases hpy; rw [hp_eq]; congr 2

private noncomputable def enterRow {n : ℕ} (k : Fin n) {r c : Fin (n + 1)}
    (p : TauCeti.ArrowWalk (planarGrid n).AdjHom (gridSource n r) (gridSink n c)) : Fin (n + 1) :=
  (exists_enterCol_split k p).choose

private lemma enterRow_eq_of_comp {n : ℕ} (k : Fin n) {r c r_in : Fin (n + 1)}
    {p : TauCeti.ArrowWalk (planarGrid n).AdjHom (gridSource n r) (gridSink n c)}
    (p₁ : TauCeti.ArrowWalk (planarGrid n).AdjHom (gridSource n r) (r_in, ⟨k.1, by omega⟩))
    (p₂ : TauCeti.ArrowWalk (planarGrid n).AdjHom (r_in, ⟨k.1 + 1, by omega⟩) (gridSink n c))
    (hp : p = p₁.comp (((TauCeti.ArrowWalk.nil (r_in, ⟨k.1, by omega⟩)).cons
      ⟨planarGrid_adj_horiz r_in ⟨k.1, Nat.lt_succ_of_lt k.2⟩⟩).comp p₂)) :
    enterRow k p = r_in := by
  obtain ⟨q₁, q₂, hq⟩ := (exists_enterCol_split k p).choose_spec
  have hmem : (⟨(r_in, ⟨k.1, by omega⟩), (r_in, ⟨k.1 + 1, by omega⟩),
      ⟨planarGrid_adj_horiz r_in ⟨k.1, Nat.lt_succ_of_lt k.2⟩⟩⟩) ∈ p.arrows := by
    rw [hp]; simp [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons]
  rw [hq, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp,
    TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append] at hmem
  rcases List.mem_append.mp hmem with h1 | hmid
  · have hb := Fin.le_def.mp (mem_vertices_arrowWalk_planarGrid_bounds
      (target_mem_vertices_of_mem_arrows q₁ h1)).2.2.2; dsimp only at hb; omega
  · rcases List.mem_append.mp hmid with hmid | h2
    · exact (congrArg (fun a : Σ x y, (planarGrid n).AdjHom x y ↦ a.1.1)
        (List.mem_singleton.mp hmid)).symm
    · have hb := Fin.le_def.mp (mem_vertices_arrowWalk_planarGrid_bounds
        (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows q₂ h2)).2.2.1; dsimp only at hb; omega

private lemma totalPathWeight_split_col {n : ℕ} {R : Type*} [CommRing R]
    (W : Matrix (Fin n) (Fin n) R) (k : Fin n) (r c : Fin (n + 1)) :
    gridPathMatrix W r c = ∑ r_in : Fin (n + 1),
      TauCeti.totalPathWeight (gridAcyc n) (gridWeights W)
        (gridSource n r) (r_in, ⟨k.1, by omega⟩) *
      TauCeti.totalPathWeight (gridAcyc n) (gridWeights W)
        (r_in, ⟨k.1 + 1, by omega⟩) (gridSink n c) :=
  (gridPathMatrix_apply W r c).trans <| totalPathWeight_split_mid _ (gridWeights W)
    (fun r_in ↦ (r_in, ⟨k.1, by omega⟩)) (fun r_in ↦ (r_in, ⟨k.1 + 1, by omega⟩))
    (fun r_in ↦ (TauCeti.ArrowWalk.nil _).cons ⟨planarGrid_adj_horiz r_in ⟨k.1, by omega⟩⟩)
    (fun _ ↦ by simp [gridWeights_horiz]) (gridSource n r) (gridSink n c) (enterRow k)
    (fun p ↦ (exists_enterCol_split k p).choose_spec)
    (fun _ q₁ q₂ ↦ enterRow_eq_of_comp k q₁ q₂ rfl)

private def exitV {n : ℕ} {m k : Fin n} (hkm : k ≤ m) (b : Fin (n - m.1 + 1)) :
    Fin (n + 1) × Fin (n + 2) :=
  (⟨m.1 + b.1, by omega⟩, ⟨k.1 + (b.1 + 1), by have : k.1 ≤ m.1 := hkm; omega⟩)

private lemma diagScore_exitV {n : ℕ} {m k : Fin n} (hkm : k ≤ m) (b : Fin (n - m.1 + 1)) :
    diagScore (exitV hkm b) = (m.1 : ℤ) - (k.1 + 1 : ℤ) := by simp only [diagScore, exitV]; omega

private lemma path_cast_comp_cast {V : Type*} {Q : V → V → Type*} {a b b' c : V}
    (hb : b = b') (p : TauCeti.ArrowWalk Q a b) (q : TauCeti.ArrowWalk Q b c) :
    TauCeti.ArrowWalk.comp (@_root_.Quiver.Path.cast V ⟨Q⟩ a b a b' rfl hb p)
      (@_root_.Quiver.Path.cast V ⟨Q⟩ b c b' c hb rfl q) =
      TauCeti.ArrowWalk.comp p q := by cases hb; rfl

private lemma exists_exitV_split {n : ℕ} {m k : Fin n} (hkm : k ≤ m)
    (a : Fin (n - m.1 + 1)) {c : Fin (n + 1)}
    (q : TauCeti.ArrowWalk (planarGrid n).AdjHom
      (⟨m.1 + a.1, by omega⟩, ⟨k.1 + 1, by omega⟩) (gridSink n c)) :
    ∃ b : Fin (n - m.1 + 1),
      ∃ (q₁ : TauCeti.ArrowWalk (planarGrid n).AdjHom
          (⟨m.1 + a.1, by omega⟩, ⟨k.1 + 1, by omega⟩) (exitV hkm b))
        (q₂ : TauCeti.ArrowWalk (planarGrid n).AdjHom (exitV hkm b) (gridSink n c)),
        q = q₁.comp q₂ := by
  let d : ℤ := (m.1 : ℤ) - (k.1 + 1 : ℤ)
  obtain ⟨w, hw, hwd⟩ := exists_mem_vertices_diagScore q d (by simp only [diagScore, d]; omega)
    (by have : k.1 ≤ m.1 := hkm
        simp only [diagScore, gridSink_fst, gridSink_snd, Fin.val_last, d]; omega)
  have hb := mem_vertices_arrowWalk_planarGrid_bounds hw; dsimp only at hb
  have hcol : k.1 + 1 ≤ w.2.1 := hb.2.2.1; have hrow : w.1.1 ≤ m.1 + a.1 := hb.2.1
  let b : Fin (n - m.1 + 1) := ⟨w.2.1 - (k.1 + 1), by
    have := a.2; simp only [diagScore, d] at hwd; omega⟩
  have hw_eq : w = exitV hkm b := Prod.ext
    (Fin.ext (by simp only [exitV, b, diagScore, d] at hwd ⊢; omega))
    (Fin.ext (by simp only [exitV, b]; omega))
  obtain ⟨q₁, q₂, hq⟩ := @_root_.Quiver.Path.exists_eq_comp_of_mem_vertices _
    ⟨(planarGrid n).AdjHom⟩ _ _ q _ hw
  refine ⟨b, @_root_.Quiver.Path.cast _ ⟨(planarGrid n).AdjHom⟩ _ _ _ _ rfl hw_eq q₁,
    @_root_.Quiver.Path.cast _ ⟨(planarGrid n).AdjHom⟩ _ _ _ _ hw_eq rfl q₂,
    hq.trans (path_cast_comp_cast hw_eq q₁ q₂).symm⟩

private noncomputable def exitIdx {n : ℕ} {m k : Fin n} (hkm : k ≤ m)
    (a : Fin (n - m.1 + 1)) {c : Fin (n + 1)}
    (q : TauCeti.ArrowWalk (planarGrid n).AdjHom
      (⟨m.1 + a.1, by omega⟩, ⟨k.1 + 1, by omega⟩) (gridSink n c)) : Fin (n - m.1 + 1) :=
  (exists_exitV_split hkm a q).choose

private lemma exitIdx_eq_of_comp {n : ℕ} {m k : Fin n} (hkm : k ≤ m)
    (a b : Fin (n - m.1 + 1)) {c : Fin (n + 1)}
    {q : TauCeti.ArrowWalk (planarGrid n).AdjHom
      (⟨m.1 + a.1, by omega⟩, ⟨k.1 + 1, by omega⟩) (gridSink n c)}
    (q₁ : TauCeti.ArrowWalk (planarGrid n).AdjHom
      (⟨m.1 + a.1, by omega⟩, ⟨k.1 + 1, by omega⟩) (exitV hkm b))
    (q₂ : TauCeti.ArrowWalk (planarGrid n).AdjHom (exitV hkm b) (gridSink n c))
    (hq : q = q₁.comp q₂) : exitIdx hkm a q = b := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  let b' := exitIdx hkm a q; obtain ⟨p₁, p₂, hp⟩ := (exists_exitV_split hkm a q).choose_spec
  have hmem1 : exitV hkm b ∈ q.vertices := hq ▸ TauCeti.ArrowWalk.vertices_comp q₁ q₂ ▸
    List.mem_append.mpr (Or.inr (_root_.Quiver.Path.start_mem_vertices q₂))
  have hmem2 : exitV hkm b' ∈ q.vertices := hp ▸ TauCeti.ArrowWalk.vertices_comp p₁ p₂ ▸
    List.mem_append.mpr (Or.inr (_root_.Quiver.Path.start_mem_vertices p₂))
  have hfst := congrArg (fun w : Fin (n + 1) × Fin (n + 2) ↦ w.1.1)
    (eq_of_mem_vertices_diagScore_eq q hmem2 hmem1
      ((diagScore_exitV hkm b').trans (diagScore_exitV hkm b).symm))
  simp only [exitV] at hfst; exact Fin.ext (by omega)

private lemma totalPathWeight_split_diag {n : ℕ} {R : Type*} [CommRing R]
    (W : Matrix (Fin n) (Fin n) R) {m k : Fin n} (hkm : k ≤ m)
    (a : Fin (n - m.1 + 1)) (c : Fin (n + 1)) :
    TauCeti.totalPathWeight (gridAcyc n) (gridWeights W)
        (⟨m.1 + a.1, by omega⟩, ⟨k.1 + 1, by omega⟩) (gridSink n c) =
      ∑ b : Fin (n - m.1 + 1),
        TauCeti.totalPathWeight (gridAcyc n) (gridWeights W)
          (⟨m.1 + a.1, by omega⟩, ⟨k.1 + 1, by omega⟩) (exitV hkm b) *
        TauCeti.totalPathWeight (gridAcyc n) (gridWeights W) (exitV hkm b) (gridSink n c) :=
  totalPathWeight_split_mid _ (gridWeights W) (exitV hkm) (exitV hkm)
    (fun b ↦ TauCeti.ArrowWalk.nil (exitV hkm b)) (fun _ ↦ TauCeti.pathWeight_nil _ _)
    _ (gridSink n c) (exitIdx hkm a)
    (fun q ↦ let ⟨q₁, q₂, hq⟩ := (exists_exitV_split hkm a q).choose_spec
      ⟨q₁, q₂, hq.trans (congrArg q₁.comp
        (@_root_.Quiver.Path.nil_comp _ ⟨(planarGrid n).AdjHom⟩ _ _ q₂).symm)⟩)
    (fun b q₁ q₂ ↦ exitIdx_eq_of_comp hkm a b q₁ q₂
      (congrArg q₁.comp (@_root_.Quiver.Path.nil_comp _ ⟨(planarGrid n).AdjHom⟩ _ _ q₂)))

private def shiftHom {n : ℕ} {m k : Fin n} (hkm : k ≤ m) :
    (planarGrid (n - m.1)).Hom (planarGrid n) where
  toFun u := (⟨m.1 + u.1.1, by omega⟩, ⟨k.1 + u.2.1, by have : k.1 ≤ m.1 := hkm; omega⟩)
  map_rel' {u v} h := by
    rw [planarGrid_adj] at h ⊢; rcases h with ⟨hrow, hcol⟩ | ⟨hrow, hcol, _, _⟩
    · exact Or.inl ⟨Fin.ext (by simp [congrArg Fin.val hrow]), by dsimp only; omega⟩
    · have : k.1 ≤ m.1 := hkm
      exact Or.inr ⟨by dsimp only; omega, Fin.ext (by simp [congrArg Fin.val hcol]),
        by simp; omega, by simp; omega⟩

private lemma shiftHom_apply {n : ℕ} {m k : Fin n} (hkm : k ≤ m)
    (u : Fin (n - m.1 + 1) × Fin (n - m.1 + 2)) :
    shiftHom hkm u = (⟨m.1 + u.1.1, by omega⟩, ⟨k.1 + u.2.1, by have := hkm; omega⟩) := rfl

private lemma shiftHom_inj {n : ℕ} {m k : Fin n} (hkm : k ≤ m) :
    Function.Injective (shiftHom hkm) := fun u v huv ↦ by
  simp only [shiftHom_apply, Prod.mk.injEq, Fin.ext_iff] at huv
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def subMatrix {n : ℕ} {R : Type*} (W : Matrix (Fin n) (Fin n) R)
    {m k : Fin n} (hkm : k ≤ m) : Matrix (Fin (n - m.1)) (Fin (n - m.1)) R :=
  Matrix.of fun i j ↦ W ⟨m.1 + i.1, by omega⟩ ⟨k.1 + j.1, by have : k.1 ≤ m.1 := hkm; omega⟩

private lemma pathWeight_mapArrowWalk_shiftHom {n : ℕ} {R : Type*} [CommRing R]
    (W : Matrix (Fin n) (Fin n) R) {m k : Fin n} (hkm : k ≤ m)
    {u v : Fin (n - m.1 + 1) × Fin (n - m.1 + 2)}
    (p : TauCeti.ArrowWalk (planarGrid (n - m.1)).AdjHom u v) :
    TauCeti.pathWeight (gridWeights W) ((shiftHom hkm).mapArrowWalk p) =
      TauCeti.pathWeight (gridWeights (subMatrix W hkm)) p := by
  induction p with
  | nil => simp [Digraph.Hom.mapArrowWalk_def]
  | @cons x y q e ih =>
    change TauCeti.pathWeight (gridWeights W)
        (((shiftHom hkm).mapArrowWalk q).cons ⟨(shiftHom hkm).map_rel e.down⟩) = _
    rw [TauCeti.pathWeight_cons, TauCeti.pathWeight_cons, ih]; congr 1
    by_cases hrow : x.1 = y.1
    · rw [gridWeights_horiz _ (Fin.ext (by simp [shiftHom_apply, congrArg Fin.val hrow])) _,
        gridWeights_horiz _ hrow e]
    · obtain ⟨_, _, _, _, _, _, hwt1⟩ := gridWeights_of_fst_ne (subMatrix W hkm) hrow e
      have hrow' : (shiftHom hkm x).1 ≠ (shiftHom hkm y).1 := fun h ↦ hrow (Fin.ext (by
        have := congrArg Fin.val h; simp only [shiftHom_apply] at this; omega))
      obtain ⟨_, _, _, _, _, _, hwt2⟩ :=
        gridWeights_of_fst_ne W hrow' ⟨(shiftHom hkm).map_rel e.down⟩
      rw [hwt1, hwt2]; simp only [subMatrix, Matrix.of_apply, shiftHom_apply]
      exact congrArg₂ (W · ·) (Fin.ext (by simp)) (Fin.ext (by dsimp only; omega))

private lemma exists_unshift_vertices_eq {n : ℕ} {m k : Fin n} (hkm : k ≤ m)
    (b : Fin (n - m.1 + 1)) :
    ∀ {x y : Fin (n + 1) × Fin (n + 2)} (q : TauCeti.ArrowWalk (planarGrid n).AdjHom x y)
      (u v : Fin (n - m.1 + 1) × Fin (n - m.1 + 2)),
      shiftHom hkm u = x → shiftHom hkm v = y → 1 ≤ u.2.1 → b.1 ≤ v.1.1 → v.2.1 ≤ b.1 + 1 →
      ∃ p : TauCeti.ArrowWalk (planarGrid (n - m.1)).AdjHom u v,
        ((shiftHom hkm).mapArrowWalk p).vertices = q.vertices := by
  intro x y q; induction q with
  | nil => intro u v hu hv _ _ _; obtain rfl := shiftHom_inj hkm (hu.trans hv.symm)
           exact ⟨.nil u, by simp [hu]⟩
  | @cons w y q e ih =>
    intro u v hu hv hu2 hv1 hv2; subst hu hv
    obtain ⟨hwy, hwu, huw, hwy2⟩ := mem_vertices_arrowWalk_planarGrid_bounds
      (mem_vertices_cons_left q e)
    simp only [shiftHom_apply, Fin.le_def] at hwy hwu huw hwy2
    have := u.1.2; have := b.2; have : k.1 ≤ m.1 := hkm
    let w' : Fin (n - m.1 + 1) × Fin (n - m.1 + 2) :=
      (⟨w.1.1 - m.1, by omega⟩, ⟨w.2.1 - k.1, by omega⟩)
    have hw' : shiftHom hkm w' = w := Prod.ext (Fin.ext (by simp [shiftHom_apply, w']; omega))
      (Fin.ext (by simp [shiftHom_apply, w']; omega))
    obtain ⟨p', hp'⟩ := ih u w' rfl hw' hu2 (by dsimp only [w']; omega) (by dsimp only [w']; omega)
    have hadj : (planarGrid (n - m.1)).Adj w' v := by
      rw [planarGrid_adj]
      rcases (planarGrid_adj n w (shiftHom hkm v)).mp e.down with ⟨hrow, hcol⟩ | ⟨hrow, hcol, _, _⟩
      · have hr := congrArg Fin.val hrow; simp only [shiftHom_apply] at hr hcol
        exact Or.inl ⟨Fin.ext (by dsimp only [w']; omega), by dsimp only [w']; omega⟩
      · have hc := congrArg Fin.val hcol; simp only [shiftHom_apply] at hrow hc
        exact Or.inr ⟨by dsimp only [w']; omega, Fin.ext (by dsimp only [w']; omega),
          by dsimp only [w']; omega, by dsimp only [w']; omega⟩
    refine ⟨p'.cons ⟨hadj⟩, ?_⟩
    change (((shiftHom hkm).mapArrowWalk p').cons ⟨(shiftHom hkm).map_rel hadj⟩).vertices = _
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, hp']

private lemma totalPathWeight_shiftHom_eq {n : ℕ} {R : Type*} [CommRing R]
    (W : Matrix (Fin n) (Fin n) R) {m k : Fin n} (hkm : k ≤ m) (a b : Fin (n - m.1 + 1)) :
    TauCeti.totalPathWeight (gridAcyc n) (gridWeights W)
        (⟨m.1 + a.1, by omega⟩, ⟨k.1 + 1, by omega⟩) (exitV hkm b) =
      TauCeti.totalPathWeight (gridAcyc (n - m.1)) (gridWeights (subMatrix W hkm))
        (a, ⟨1, by omega⟩) (b, ⟨b.1 + 1, by omega⟩) := by
  rw [TauCeti.totalPathWeight_def, TauCeti.totalPathWeight_def]; symm
  refine Finset.sum_bij (fun p _ ↦ (shiftHom hkm).mapArrowWalk p)
    (fun _ _ ↦ TauCeti.mem_arrowWalkFinset _ _) (fun _ _ _ _ h ↦
      TauCeti.ArrowWalk.vertices_injective (List.map_injective_iff.mpr (shiftHom_inj hkm) (by
        have hv1 := congrArg TauCeti.ArrowWalk.vertices h
        simp only [Digraph.Hom.vertices_mapArrowWalk] at hv1; exact hv1)))
    (fun q _ ↦ by
      obtain ⟨p, hp⟩ := exists_unshift_vertices_eq hkm b q (a, ⟨1, by omega⟩)
        (b, ⟨b.1 + 1, by omega⟩) rfl rfl (by simp) (by simp) (by simp)
      exact ⟨p, TauCeti.mem_arrowWalkFinset _ _, TauCeti.ArrowWalk.vertices_injective hp⟩)
    (fun p _ ↦ (pathWeight_mapArrowWalk_shiftHom W hkm p).symm)

private lemma gridPartialPathWeight_eq_gridPathMatrix {N : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin N) (Fin N) R) (a b : Fin (N + 1)) :
    ∀ d : ℕ, ∀ c : Fin (N + 2), N + 1 - c.1 = d → b.1 < c.1 →
      gridPartialPathWeight B a b c = gridPathMatrix B a b
  | 0, c, _, _ => (Fin.ext (by simp only [Fin.val_last]; omega) : c = Fin.last (N + 1)) ▸
      gridPartialPathWeight_last B a b
  | d + 1, c, _, _ =>
    let c' : Fin (N + 1) := ⟨c.1, by omega⟩
    (gridPartialPathWeight_succ_of_not B a (k := b) (c := c') (by simp [c']; omega)).symm.trans
      (gridPartialPathWeight_eq_gridPathMatrix B a b d c'.succ (by simp [c']; omega)
        (by simp [c']; omega))

private def gridSourceStep {N : ℕ} (a : Fin (N + 1)) :
    (planarGrid N).AdjHom (gridSource N a) (a, ⟨1, by omega⟩) :=
  ⟨by rw [gridSource_def]; exact planarGrid_adj_horiz a 0⟩

private lemma exists_gridSourceStep_comp {N : ℕ} (a : Fin (N + 1)) {v : Fin (N + 1) × Fin (N + 2)}
    (hv : 1 ≤ v.2.1) (w : TauCeti.ArrowWalk (planarGrid N).AdjHom (gridSource N a) v) :
    ∃ p : TauCeti.ArrowWalk (planarGrid N).AdjHom (a, ⟨1, by omega⟩) v,
      w = ((TauCeti.ArrowWalk.nil (gridSource N a)).cons (gridSourceStep a)).comp p := by
  let _ : _root_.Quiver (Fin (N + 1) × Fin (N + 2)) := ⟨(planarGrid N).AdjHom⟩
  obtain ⟨x, y, e₀, he₀, hx0, _⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := {u | u.2.1 = 0}) w
      (by simp) (by simp only [Set.mem_ofPred_eq]; omega)
  change x.2.1 = 0 at hx0
  have hhoriz0 : x.1 = y.1 ∧ x.2.1 + 1 = y.2.1 :=
    ((planarGrid_adj N x y).mp e₀.down).resolve_right fun h ↦ by
      have : x.2.1 = y.2.1 := congrArg Fin.val h.2.1; omega
  obtain ⟨w₀, w₁, hw⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he₀
  cases w₀ with
  | nil =>
    have hy_eq : y = (a, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ N)⟩) :=
      Prod.ext (hhoriz0.1.symm.trans (gridSource_fst N a)) (Fin.ext (by dsimp only; omega))
    refine ⟨@_root_.Quiver.Path.cast _ ⟨(planarGrid N).AdjHom⟩ _ _ _ _ hy_eq rfl w₁, ?_⟩
    have hw' := hw.trans (@_root_.Quiver.Path.nil_comp _ ⟨(planarGrid N).AdjHom⟩ _ _ _)
    cases hy_eq; exact hw'.trans (congrArg
      (fun e ↦ ((TauCeti.ArrowWalk.nil (gridSource N a)).cons e).comp w₁)
      (Subsingleton.elim (α := (planarGrid N).AdjHom _ _) _ _))
  | @cons u _ _ e' =>
    exfalso; rcases (planarGrid_adj N u x).mp e'.down with ⟨_, hcol⟩ | ⟨_, hcol, _, _⟩
    · omega
    · have : u.2.1 = x.2.1 := congrArg Fin.val hcol; omega

private lemma totalPathWeight_subgrid_eq_gridPathMatrix {N : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin N) (Fin N) R) (a b : Fin (N + 1)) :
    TauCeti.totalPathWeight (gridAcyc N) (gridWeights B)
        (a, ⟨1, by omega⟩) (b, ⟨b.1 + 1, by omega⟩) = gridPathMatrix B a b := by
  rw [← gridPartialPathWeight_eq_gridPathMatrix B a b (N - b.1) ⟨b.1 + 1, by omega⟩
      (by simp) (by simp), gridPartialPathWeight_def,
    TauCeti.totalPathWeight_def, TauCeti.totalPathWeight_def]
  refine Finset.sum_bij (fun p _ ↦ ((TauCeti.ArrowWalk.nil _).cons (gridSourceStep a)).comp p)
    (fun _ _ ↦ TauCeti.mem_arrowWalkFinset _ _)
    (fun _ _ _ _ h ↦ (TauCeti.arrowWalk_comp_inj_of_isAcyclic (gridAcyc N) h).2)
    (fun w _ ↦ let ⟨p, hp⟩ := exists_gridSourceStep_comp a (by simp) w
      ⟨p, TauCeti.mem_arrowWalkFinset _ _, hp.symm⟩)
    (fun p _ ↦ by rw [TauCeti.pathWeight_comp, TauCeti.pathWeight_cons, TauCeti.pathWeight_nil,
      one_mul, gridWeights_horiz B (gridSource_fst N a), one_mul])

private lemma gridPathMatrix_subMatrix_orig {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {m k : Fin n} {f g : Fin (n - m.1) → R}
    (hT : IsTriangleInstance A m k f g) (a b : Fin (n - m.1 + 1)) :
    gridPathMatrix (subMatrix A hT.le) a b = basisChangeMatrix R f g a b := by
  rw [← gridPathMatrix_origArray f g]; rcases lt_or_ge a b with hab | hba
  · rw [gridPathMatrix_eq_zero_of_lt _ hab, gridPathMatrix_eq_zero_of_lt _ hab]
  · rw [gridPathMatrix_eq_sum_antitone _ hba, gridPathMatrix_eq_sum_antitone _ hba]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : (p.1 i).1 ≤ b.1 + i.1 := (p.2.2 i).trans (Nat.le_add_right _ _)
    simp only [subMatrix, Matrix.of_apply]
    rw [origArray_apply_of_le f g (Fin.le_def.mpr hle)]
    convert hT.entry_eq (l₁ := ⟨b.1 + i.1, by omega⟩) (l₂ := p.1 i) hle using 2

private lemma gridPathMatrix_eq_basisChangeMatrix_of_zeroCol {N' : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (N' + 1)) (Fin (N' + 1)) R) (f₀ g₀ : Fin (N' + 1) → R)
    (h0 : f₀ 0 = g₀ 0) (hcol0 : ∀ i, B i 0 = 0)
    (hinner : ∀ i j : Fin (N' + 1), (hj : 0 < j.1) → (hji : j ≤ i) →
      B i j = origArray (f₀ ∘ Fin.succ) (g₀ ∘ Fin.succ)
        ⟨i.1 - 1, by have := i.2; have := hj; have : j.1 ≤ i.1 := hji; omega⟩
        ⟨j.1 - 1, by have := j.2; have := hj; omega⟩)
    (a b : Fin (N' + 2)) : gridPathMatrix B a b = basisChangeMatrix R f₀ g₀ a b := by
  let f' := f₀ ∘ Fin.succ; let g' := g₀ ∘ Fin.succ
  cases a using Fin.cases with
  | zero => cases b using Fin.cases with
    | zero => rw [gridPathMatrix_diag, basisChangeMatrix_zero_zero]
    | succ b₀ => rw [gridPathMatrix_eq_zero_of_lt B (Fin.succ_pos b₀),
        basisChangeMatrix_eq_zero_of_lt f₀ g₀ (Fin.succ_pos b₀)]
  | succ a₀ => cases b using Fin.cases with
    | zero =>
      rw [(basisChangeMatrix_succ_of_head_eq f₀ g₀ h0 a₀).1,
        gridPathMatrix_eq_sum_antitone B (Fin.zero_le a₀.succ)]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.prod_eq_zero
        (Finset.mem_univ (⟨0, by simp⟩ : Fin (a₀.succ.1 - (0 : Fin (N' + 2)).1))) ?_
      rw [show p.1 ⟨0, by simp⟩ = 0 from Fin.ext (Nat.eq_zero_of_le_zero (p.2.2 _))]; exact hcol0 _
    | succ b₀ =>
      rcases lt_or_ge a₀ b₀ with hab | hba
      · rw [gridPathMatrix_eq_zero_of_lt B (Fin.succ_lt_succ_iff.mpr hab),
          basisChangeMatrix_eq_zero_of_lt f₀ g₀ (Fin.succ_lt_succ_iff.mpr hab)]
      · have hba' : b₀.succ ≤ a₀.succ := Fin.succ_le_succ_iff.mpr hba
        let P := {g : Fin (a₀.succ.1 - b₀.succ.1) → Fin (N' + 1) //
          Antitone g ∧ ∀ i, (g i).1 ≤ b₀.succ.1}
        rw [(basisChangeMatrix_succ_of_head_eq f₀ g₀ h0 a₀).2 b₀, ← gridPathMatrix_origArray f' g',
          gridPathMatrix_eq_sum_antitone B hba',
          gridPathMatrix_eq_sum_antitone (origArray f' g') hba,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : P ↦ ∀ i, 0 < (p.1 i).1)]
        have hzero : ∑ p ∈ Finset.univ.filter (fun p : P ↦ ¬ ∀ i, 0 < (p.1 i).1),
            ∏ i : Fin (a₀.succ.1 - b₀.succ.1), B ⟨b₀.succ.1 + i.1, by omega⟩ (p.1 i) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            have hnot := (Finset.mem_filter.mp hp).2; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            rw [show p.1 i₀ = 0 from Fin.ext (Nat.eq_zero_of_le_zero hi₀)]; exact hcol0 _
        rw [hzero, add_zero]
        have hsub_eq : a₀.succ.1 - b₀.succ.1 = a₀.1 - b₀.1 := by simp
        refine Finset.sum_bij'
          (fun p hp ↦ ⟨fun i ↦ ⟨(p.1 ⟨i.1, by omega⟩).1 - 1, by
              have := (p.1 ⟨i.1, by omega⟩).2; have := i.2; have := b₀.2; omega⟩,
            fun i j hij ↦ Fin.le_def.mpr (by
              have := Fin.le_def.mp (p.2.1 (Fin.le_def.mpr hij :
                (⟨i.1, by omega⟩ : Fin (a₀.succ.1 - b₀.succ.1)) ≤ ⟨j.1, by omega⟩))
              dsimp only; omega),
            fun i ↦ by have := (Finset.mem_filter.mp hp).2 ⟨i.1, by omega⟩
                       have := p.2.2 ⟨i.1, by omega⟩; simp only [Fin.val_succ] at this ⊢; omega⟩)
          (fun q _ ↦ ⟨fun i ↦ ⟨(q.1 ⟨i.1, by omega⟩).1 + 1, by
              have := (q.1 ⟨i.1, by omega⟩).2; omega⟩,
            fun i j hij ↦ Fin.le_def.mpr (by have := Fin.le_def.mp (q.2.1 (Fin.le_def.mpr hij :
              (⟨i.1, by omega⟩ : Fin (a₀.1 - b₀.1)) ≤ ⟨j.1, by omega⟩)); dsimp only; omega),
            fun i ↦ by have := q.2.2 ⟨i.1, by omega⟩; simp only [Fin.val_succ]; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Nat.succ_pos _⟩)
          (fun p hp ↦ by
            ext i; have hi : (⟨i.1, by omega⟩ : Fin (a₀.succ.1 - b₀.succ.1)) = i := Fin.ext rfl
            dsimp only; rw [hi]; exact Nat.sub_add_cancel ((Finset.mem_filter.mp hp).2 i))
          (fun _ _ ↦ by ext i; simp)
          (fun p hp ↦ (Fintype.prod_equiv (finCongr hsub_eq) _ _ fun i ↦ by
            have hle : p.1 i ≤ ⟨b₀.succ.1 + i.1, by omega⟩ :=
              Fin.le_def.mpr ((p.2.2 i).trans (Nat.le_add_right _ _))
            rw [hinner _ _ ((Finset.mem_filter.mp hp).2 i) hle]
            refine congrArg₂ (origArray f' g') (Fin.ext ?_) (Fin.ext rfl)
            simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_succ]; omega).trans rfl)

private lemma gridPathMatrix_congr_dim {n₁ n₂ : ℕ} (h : n₁ = n₂) {R : Type*} [CommRing R]
    (A₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ : Matrix (Fin n₂) (Fin n₂) R)
    (hA : ∀ i j : Fin n₁, A₁ i j = A₂ ⟨i.1, h ▸ i.2⟩ ⟨j.1, h ▸ j.2⟩) (a b : Fin (n₁ + 1)) :
    gridPathMatrix A₁ a b = gridPathMatrix A₂ ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
  subst h; obtain rfl : A₁ = A₂ := Matrix.ext hA; rfl

private lemma basisChangeMatrix_congr_dim {n₁ n₂ : ℕ} (h : n₁ = n₂) {R : Type*} [CommRing R]
    (f₁ g₁ : Fin n₁ → R) (f₂ g₂ : Fin n₂ → R) (hf : ∀ i : Fin n₁, f₁ i = f₂ ⟨i.1, h ▸ i.2⟩)
    (hg : ∀ i : Fin n₁, g₁ i = g₂ ⟨i.1, h ▸ i.2⟩) (a b : Fin (n₁ + 1)) :
    basisChangeMatrix R f₁ g₁ a b = basisChangeMatrix R f₂ g₂ ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
  subst h; obtain rfl : f₁ = f₂ := funext hf; obtain rfl : g₁ = g₂ := funext hg; rfl

private lemma gridPathMatrix_subMatrix_pivot {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {m k : Fin n} {f g : Fin (n - m.1) → R}
    (hT : IsTriangleInstance A m k f g)
    (h0 : f ⟨0, Nat.sub_pos_of_lt m.isLt⟩ = g ⟨0, Nat.sub_pos_of_lt m.isLt⟩)
    (a b : Fin (n - m.1 + 1)) :
    gridPathMatrix (subMatrix (pivotArray A m k) hT.le) a b = basisChangeMatrix R f g a b := by
  obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt m.isLt).ne'
  let f₀ : Fin (N' + 1) → R := fun i ↦ f ⟨i.1, by omega⟩
  let g₀ : Fin (N' + 1) → R := fun i ↦ g ⟨i.1, by omega⟩
  let B : Matrix (Fin (N' + 1)) (Fin (N' + 1)) R :=
    Matrix.of fun i j ↦ subMatrix (pivotArray A m k) hT.le ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  rw [gridPathMatrix_congr_dim hN' (subMatrix (pivotArray A m k) hT.le) B (fun _ _ ↦ rfl) a b,
    basisChangeMatrix_congr_dim hN' f g f₀ g₀ (fun _ ↦ rfl) (fun _ ↦ rfl) a b]
  refine gridPathMatrix_eq_basisChangeMatrix_of_zeroCol
      B f₀ g₀ h0 (fun i ↦ ?_) (fun i j hj hij ↦ ?_) _ _
  · have hkm : k.1 ≤ m.1 := hT.le
    simp only [B, subMatrix, Matrix.of_apply, Fin.val_zero, Nat.add_zero]
    rw [hT.pivotArray_col_eq (Fin.le_def.mpr (by simp)), h0, sub_self]
  · have hkm : k.1 ≤ m.1 := hT.le; have hij' : j.1 ≤ i.1 := hij
    simp only [B, subMatrix, Matrix.of_apply]
    rw [hT.pivotArray_inner_eq (l₁ := ⟨i.1, by omega⟩) (l₂ := ⟨j.1, by omega⟩) hj hij',
      origArray_apply_of_le (f₀ ∘ Fin.succ) (g₀ ∘ Fin.succ) (by simp [Fin.le_def]; omega)]
    simp only [f₀, g₀, Function.comp_apply, Fin.val_succ]
    congr 1 <;> [congr 1; congr 1] <;> ext <;> simp <;> omega

/-- **Pivot invariance**: if the subtriangle of `A` headed at `(m, k)` is
an instance of `(f, g)` with `f 0 = g 0`, then
`gridPathMatrix (pivotArray A m k) = gridPathMatrix A`. -/
theorem gridPathMatrix_pivotArray {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {m k : Fin n} {f g : Fin (n - m.1) → R}
    (hT : IsTriangleInstance A m k f g)
    (h0 : f ⟨0, Nat.sub_pos_of_lt m.isLt⟩ = g ⟨0, Nat.sub_pos_of_lt m.isLt⟩) :
    gridPathMatrix (pivotArray A m k) = gridPathMatrix A := by
  ext r c
  rw [totalPathWeight_split_col (pivotArray A m k) k r c, totalPathWeight_split_col A k r c]
  refine Finset.sum_congr rfl fun r_in _ ↦ ?_
  rw [totalPathWeight_pivotArray_congr A m k (u := gridSource n r) (v := (r_in, ⟨k.1, by omega⟩))
    fun p a ha _ _ _ h ↦ by
      have hb : a.1.2.1 ≤ k.1 := (mem_vertices_arrowWalk_planarGrid_bounds
        (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p ha)).2.2.2
      have hkj : k.1 ≤ a.1.2.1 - 1 := h.2.2.1; omega]
  congr 1; by_cases hr : r_in.1 < m.1
  · exact totalPathWeight_pivotArray_congr A m k fun p a ha _ _ _ h ↦ by
      have hb : a.1.1 ≤ r_in.1 := (mem_vertices_arrowWalk_planarGrid_bounds
        (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p ha)).2.1
      have hmi : m.1 ≤ a.2.1.1 := h.2.1; omega
  · let a : Fin (n - m.1 + 1) := ⟨r_in.1 - m.1, by omega⟩
    have hr_eq : (⟨m.1 + a.1, by omega⟩ : Fin (n + 1)) = r_in := Fin.ext (by simp [a]; omega)
    rw [← hr_eq, totalPathWeight_split_diag (pivotArray A m k) hT.le a c,
      totalPathWeight_split_diag A hT.le a c]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [totalPathWeight_pivotArray_congr A m k (u := exitV hT.le b) (v := gridSink n c)
        fun q arr ha _ _ _ h ↦ by
          have hb := mem_vertices_arrowWalk_planarGrid_bounds
            (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows q ha)
          simp only [exitV, Fin.le_def] at hb; have := h.2.2.2; omega,
      totalPathWeight_shiftHom_eq (pivotArray A m k) hT.le a b,
      totalPathWeight_shiftHom_eq A hT.le a b, totalPathWeight_subgrid_eq_gridPathMatrix,
      totalPathWeight_subgrid_eq_gridPathMatrix, gridPathMatrix_subMatrix_pivot hT h0 a b,
      gridPathMatrix_subMatrix_orig hT a b]

/-- Pivot invariance phrased directly in terms of the vanishing pivot entry `A m k = 0`. -/
theorem gridPathMatrix_pivotArray_of_entry_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {m k : Fin n} {f g : Fin (n - m.1) → R}
    (hT : IsTriangleInstance A m k f g) (hmk : A m k = 0) :
    gridPathMatrix (pivotArray A m k) = gridPathMatrix A := by
  have he := hT.entry_eq (l₁ := ⟨0, Nat.sub_pos_of_lt m.isLt⟩)
    (l₂ := ⟨0, Nat.sub_pos_of_lt m.isLt⟩) le_rfl
  rw [show (⟨m.1 + 0, by omega⟩ : Fin n) = m from Fin.ext (by simp),
    show (⟨k.1 + 0, by have := hT.le; omega⟩ : Fin n) = k from Fin.ext (by simp), hmk] at he
  exact gridPathMatrix_pivotArray hT (sub_eq_zero.mp he.symm)

end PivotInvariance

section SanityChecksAndSharpness

/-- Concrete 6×6 `origArray` sanity check matching the initial network
for `a = ![3, 8, 7, 5, 2, 7]` and `e = ![2, 1, 3, 7, 3, 4]`. -/
theorem origArray_example_finSix :
    let a : Fin 6 → ℤ := ![3, 8, 7, 5, 2, 7]; let e : Fin 6 → ℤ := ![2, 1, 3, 7, 3, 4]
    origArray a e = Matrix.of
      ![![1, 0, 0, 0, 0, 0], ![2, 6, 0, 0, 0, 0], ![0, 7, 5, 0, 0, 0],
        ![-4, 5, 6, 3, 0, 0], ![0, 1, 4, 4, 0, 0], ![-1, 5, 0, 2, 1, 5]] := by decide

/-- Concrete 6×6 pivot step 1 (`\label{good-network-2-ex}`, pivot at `(2, 0)`). -/
theorem pivotArray_example_finSix_step1 :
    let a : Fin 6 → ℤ := ![3, 8, 7, 5, 2, 7]; let e : Fin 6 → ℤ := ![2, 1, 3, 7, 3, 4]
    pivotArray (origArray a e) 2 0 = Matrix.of
      ![![1, 0, 0, 0, 0, 0], ![2, 6, 0, 0, 0, 0], ![0, 7, 5, 0, 0, 0],
        ![0, 1, 6, 3, 0, 0], ![0, 5, 0, 4, 0, 0], ![0, 4, 4, -2, 1, 5]] := by decide

/-- Concrete 6×6 pivot step 2 (`\label{good-network-3-ex}`, pivot at `(4, 2)`). -/
theorem pivotArray_example_finSix_step2 :
    let a : Fin 6 → ℤ := ![3, 8, 7, 5, 2, 7]; let e : Fin 6 → ℤ := ![2, 1, 3, 7, 3, 4]
    pivotArray (pivotArray (origArray a e) 2 0) 4 2 = Matrix.of
      ![![1, 0, 0, 0, 0, 0], ![2, 6, 0, 0, 0, 0], ![0, 7, 5, 0, 0, 0],
        ![0, 1, 6, 3, 0, 0], ![0, 5, 0, 4, 0, 0], ![0, 4, 0, 2, 1, 5]] := by decide

/-- Concrete path-matrix preservation across the two pivots on the 6×6 example, plus explicit
`(3, 1)` entry evaluation. -/
theorem gridPathMatrix_example_finSix :
    let a : Fin 6 → ℤ := ![3, 8, 7, 5, 2, 7]; let e : Fin 6 → ℤ := ![2, 1, 3, 7, 3, 4]
    let A₀ := origArray a e; let A₁ := pivotArray A₀ 2 0; let A₂ := pivotArray A₁ 4 2
    gridPathMatrix A₂ = gridPathMatrix A₁ ∧ gridPathMatrix A₁ = gridPathMatrix A₀ ∧
      gridPathMatrix A₀ = basisChangeMatrix ℤ a e ∧ gridPathMatrix A₂ 3 1 = 42 := by
  intro a e A₀ A₁ A₂
  have hT0 := origArray_isTriangleInstance_zero a e (by decide)
  have hsub := hT0.pivotArray_subtriangle (m := 2) (by decide : (0 : Fin 6) ≤ 2) (by decide)
  refine ⟨gridPathMatrix_pivotArray_of_entry_eq_zero ((hsub.2.succ (by decide)).restrict_row
      (by decide : (2 : Fin 6) ≤ 4)) (by decide),
    gridPathMatrix_pivotArray_of_entry_eq_zero (hT0.restrict_row (by decide : (0 : Fin 6) ≤ 2))
      (by decide), gridPathMatrix_origArray a e, ?_⟩
  change gridPathMatrix A₂ ⟨3, by omega⟩ ⟨1, by omega⟩ = 42
  rw [gridPathMatrix_three_one A₂ (by decide)]; decide

private lemma gridPathMatrix_finTwo_two_zero (M : Matrix (Fin 2) (Fin 2) ℤ) :
    gridPathMatrix M 2 0 = M 0 0 * M 1 0 := by
  rw [gridPathMatrix_eq_sum_antitone M (Fin.zero_le 2),
    Fintype.sum_eq_single ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩ fun g hg ↦
      absurd (Subtype.ext (funext fun i ↦ Fin.ext (Nat.eq_zero_of_le_zero (g.2.2 i)))) hg]
  change ∏ i : Fin 2, M ⟨i.1, i.2⟩ 0 = M 0 0 * M 1 0; rw [Fin.prod_univ_two]

/-- Sharpness witness for `gridPathMatrix_pivotArray`: when `f 0 ≠ g 0` (`n = 2`,
`a = ![2, 5]`, `e = ![1, 3]`, pivoting at `(0, 0)`), `gridPathMatrix (pivotArray A 0 0)` does
not equal `gridPathMatrix A`. -/
theorem exists_pivotArray_gridPathMatrix_ne_of_ne :
    ∃ (a e : Fin 2 → ℤ),
      a 0 ≠ e 0 ∧ IsTriangleInstance (origArray a e) 0 0 a e ∧
      gridPathMatrix (pivotArray (origArray a e) 0 0) ≠
        gridPathMatrix (origArray a e) := by
  refine ⟨![2, 5], ![1, 3], by decide,
    origArray_isTriangleInstance_zero ![2, 5] ![1, 3] (by decide), fun hEq ↦ ?_⟩
  have h20 := congrFun (congrFun hEq 2) 0
  rw [gridPathMatrix_finTwo_two_zero, gridPathMatrix_finTwo_two_zero] at h20; revert h20; decide

end SanityChecksAndSharpness

end Papers.arxiv_2208_12375
