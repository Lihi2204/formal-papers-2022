/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zequn Lv, Ervin Győri, Zhen He, Nika Salia,
   Casey Tompkins, Xiutao Zhu, "The maximum number of copies of an even cycle in a planar
   graph", arXiv:2205.15810, https://arxiv.org/abs/2205.15810, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import PaperLib.Combinatorics.PlanarExtremal.EdgeWeights

/-!
# Path Weights and Inductive Degree Inequalities (Section 3 of `arXiv:2205.15810v2`)

This module formalizes the path-weight functions $f_H(j, u, v)$ and $f_H(j, u)$ and the
weighted vertex degree $d_H(v)$ from Section 3 of Lv, Győri, He, Salia, Tompkins, and Zhu
(`arXiv:2205.15810v2`), together with:
- Lemma 3 (`\ref{thm2}`, `exists_greedy_vertex_seq_pathWeight_le`): greedy choice of vertices
  $v_2, \dots, v_{r-1}$ bounding $f_{G_1}(r, v_1, u)$ by products of residual weighted degrees;
- Lemma 4 (`\ref{thm3}`, `pathWeightFrom_le_pow`): the inductive AM--GM upper bound
  $f_H(r, v) \le (W(H, w) / (r - 1))^{r - 1}$.
-/

namespace Papers.arxiv_2205_15810

open SimpleGraph Finset

@[expose] public section

section GraphDeletions

variable {V : Type*}

/-- Vertex deletion `H \ S` on the ambient vertex type `V`, removing all edges incident to `S`. -/
def deleteVerts (H : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := a ∉ S ∧ b ∉ S ∧ H.Adj a b
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.2.2⟩

@[simp] lemma deleteVerts_adj (H : SimpleGraph V) (S : Finset V) (a b : V) :
    (deleteVerts H S).Adj a b ↔ a ∉ S ∧ b ∉ S ∧ H.Adj a b := Iff.rfl

/-- Edge deletion `H \ e` on the ambient vertex type `V`. -/
def deleteEdge (H : SimpleGraph V) (e : Sym2 V) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ s(a, b) ≠ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.1⟩

@[simp] lemma deleteEdge_adj (H : SimpleGraph V) (e : Sym2 V) (a b : V) :
    (deleteEdge H e).Adj a b ↔ H.Adj a b ∧ s(a, b) ≠ e := Iff.rfl

lemma deleteVerts_le (H : SimpleGraph V) (S : Finset V) : deleteVerts H S ≤ H :=
  fun _ _ h ↦ h.2.2

lemma deleteEdge_le (H : SimpleGraph V) (e : Sym2 V) : deleteEdge H e ≤ H :=
  fun _ _ h ↦ h.1

/-- Weighted degree $d_H(v) := \sum_{u \sim_H v} w(vu)$ of a vertex `v` in `H`. -/
noncomputable def weightedDegree [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) : ℝ :=
  by classical exact ∑ u ∈ Finset.univ.filter (fun u ↦ H.Adj v u), w s(v, u)

lemma weightedDegree_def [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) :
    weightedDegree H w v =
      by classical exact ∑ u ∈ Finset.univ.filter (fun u ↦ H.Adj v u), w s(v, u) := rfl

lemma weightedDegree_nonneg [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (v : V) : 0 ≤ weightedDegree H w v := by
  classical
  unfold weightedDegree
  refine Finset.sum_nonneg fun u hu ↦ hw s(v, u) ?_
  exact (Finset.mem_filter.mp hu).2

lemma weightedDegree_le_totalEdgeWeight [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (v : V) :
    weightedDegree H w v ≤ totalEdgeWeight H w := by
  classical
  unfold weightedDegree
  rw [totalEdgeWeight_eq_sum_edgeFinset]
  let N := Finset.univ.filter (fun u : V ↦ H.Adj v u)
  have hinj : Set.InjOn (fun u : V ↦ s(v, u)) ↑N := by
    intro u₁ _ u₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h₁, h₂⟩
    · exact h'
    · exact h₂.trans h₁
  have hsub : N.image (fun u : V ↦ s(v, u)) ⊆ H.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    rw [mem_edgeFinset]
    exact (Finset.mem_filter.mp hu).2
  calc
    ∑ u ∈ N, w s(v, u)
      = ∑ e ∈ N.image (fun u : V ↦ s(v, u)), w e := (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ H.edgeFinset, w e := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
          hw e (mem_edgeFinset.mp he)

end GraphDeletions

section PathWeights

variable {V : Type*} [Fintype V]

/-- The finite set of $j$-vertex simple paths in `H` starting at `u` and ending at `v`. -/
noncomputable def validPathsBetween (H : SimpleGraph V) (j : ℕ) (u v : V) :
    Finset (Fin j → V) :=
  by classical exact Finset.univ.filter fun x : Fin j → V ↦
    2 ≤ j ∧ Function.Injective x ∧
      (∃ hj : 0 < j, x ⟨0, hj⟩ = u) ∧
      (∃ hj : j - 1 < j, x ⟨j - 1, hj⟩ = v) ∧
      ∀ i : Fin (j - 1), H.Adj (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)

lemma validPathsBetween_def (H : SimpleGraph V) (j : ℕ) (u v : V) :
    validPathsBetween H j u v =
      by classical exact Finset.univ.filter fun x : Fin j → V ↦
        2 ≤ j ∧ Function.Injective x ∧
          (∃ hj : 0 < j, x ⟨0, hj⟩ = u) ∧
          (∃ hj : j - 1 < j, x ⟨j - 1, hj⟩ = v) ∧
          ∀ i : Fin (j - 1), H.Adj (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) := rfl

/-- Path weight $f_H(j, u, v) := \sum_{u P_{j-2} v \subseteq H} p_w(u P_{j-2} v)$ over $j$-vertex
paths in `H` with terminal vertices `u` and `v`. -/
noncomputable def pathWeightBetween (H : SimpleGraph V) (w : Sym2 V → ℝ) (j : ℕ) (u v : V) : ℝ :=
  ∑ x ∈ validPathsBetween H j u v,
    ∏ i : Fin (j - 1), w s(x ⟨i.val, by omega⟩, x ⟨i.val + 1, by omega⟩)

lemma pathWeightBetween_def (H : SimpleGraph V) (w : Sym2 V → ℝ) (j : ℕ) (u v : V) :
    pathWeightBetween H w j u v =
      ∑ x ∈ validPathsBetween H j u v,
        ∏ i : Fin (j - 1), w s(x ⟨i.val, by omega⟩, x ⟨i.val + 1, by omega⟩) := rfl

/-- Total $j$-vertex path weight $f_H(j, u) := \sum_{v \in V \setminus \{u\}} f_H(j, u, v)$
from `u` in `H`. -/
noncomputable def pathWeightFrom (H : SimpleGraph V) (w : Sym2 V → ℝ) (j : ℕ) (u : V) : ℝ :=
  by classical exact ∑ v ∈ Finset.univ.erase u, pathWeightBetween H w j u v

lemma pathWeightFrom_def (H : SimpleGraph V) (w : Sym2 V → ℝ) (j : ℕ) (u : V) :
    pathWeightFrom H w j u =
      by classical exact ∑ v ∈ Finset.univ.erase u, pathWeightBetween H w j u v := rfl

lemma pathWeightBetween_of_lt_two (H : SimpleGraph V) (w : Sym2 V → ℝ) {j : ℕ} (hj : j < 2)
    (u v : V) : pathWeightBetween H w j u v = 0 := by
  classical
  have hempty : validPathsBetween H j u v = ∅ := by
    ext x
    simp only [validPathsBetween, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    omega
  simp [pathWeightBetween, hempty]

lemma pathWeightBetween_self (H : SimpleGraph V) (w : Sym2 V → ℝ) (j : ℕ) (u : V) :
    pathWeightBetween H w j u u = 0 := by
  classical
  have hempty : validPathsBetween H j u u = ∅ := by
    ext x
    simp only [validPathsBetween, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨hj2, hinj, ⟨h0, hx0⟩, ⟨h1, hx1⟩, _⟩
    have heq : (⟨0, h0⟩ : Fin j) = ⟨j - 1, h1⟩ := hinj (hx0.trans hx1.symm)
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  simp [pathWeightBetween, hempty]

lemma pathWeightBetween_nonneg {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (j : ℕ) (u v : V) :
    0 ≤ pathWeightBetween H w j u v := by
  classical
  unfold pathWeightBetween
  refine Finset.sum_nonneg fun x hx ↦ Finset.prod_nonneg fun i _ ↦ ?_
  have hmem := (Finset.mem_filter.mp hx).2
  exact hw _ (hmem.2.2.2.2 i)

lemma pathWeightFrom_nonneg {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (j : ℕ) (u : V) :
    0 ≤ pathWeightFrom H w j u :=
  Finset.sum_nonneg fun v _ ↦ pathWeightBetween_nonneg hw j u v

lemma pathWeightBetween_mono {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H₂.edgeSet, 0 ≤ w e) (j : ℕ) (u v : V) :
    pathWeightBetween H₁ w j u v ≤ pathWeightBetween H₂ w j u v := by
  classical
  unfold pathWeightBetween
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x hx _ ↦ ?_)
  · rw [validPathsBetween, Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, fun i ↦ ?_⟩
    exact hle (hx.2.2.2.2.2 i)
  · rw [validPathsBetween, Finset.mem_filter] at hx
    exact Finset.prod_nonneg fun i _ ↦ hw _ (hx.2.2.2.2.2 i)

lemma pathWeightBetween_two (H : SimpleGraph V) (w : Sym2 V → ℝ) {u v : V} (huv : u ≠ v) :
    pathWeightBetween H w 2 u v = by
      classical exact if H.Adj u v then w s(u, v) else 0 := by
  classical
  by_cases hadj : H.Adj u v
  · rw [ite_eq_left hadj]
    let x₀ : Fin 2 → V := ![u, v]
    have huniq : validPathsBetween H 2 u v = {x₀} := by
      ext x
      simp only [validPathsBetween, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, ⟨_, hx0⟩, ⟨_, hx1⟩, _⟩
        ext i; fin_cases i
        · exact hx0
        · exact hx1
      · rintro rfl
        refine ⟨le_rfl, ?_, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, fun i ↦ ?_⟩
        · intro a b h; fin_cases a <;> fin_cases b <;> simp_all [x₀]
        · fin_cases i; exact hadj
    simp [pathWeightBetween, huniq, x₀]
  · rw [ite_eq_right hadj]
    have hempty : validPathsBetween H 2 u v = ∅ := by
      ext x
      simp only [validPathsBetween, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨_, _, ⟨_, hx0⟩, ⟨_, hx1⟩, hstep⟩
      have h0 : x 0 = u := hx0
      have h1 : x 1 = v := hx1
      have ha := hstep ⟨0, by omega⟩
      dsimp at ha
      rw [h0, h1] at ha
      exact hadj ha
    simp [pathWeightBetween, hempty]

lemma pathWeightFrom_two_eq_weightedDegree (H : SimpleGraph V) (w : Sym2 V → ℝ) (u : V) :
    pathWeightFrom H w 2 u = weightedDegree H w u := by
  classical
  unfold pathWeightFrom weightedDegree
  rw [Finset.sum_filter]
  have herase : ∑ v ∈ Finset.univ.erase u, pathWeightBetween H w 2 u v =
      ∑ v ∈ Finset.univ.erase u, if H.Adj u v then w s(u, v) else 0 :=
    Finset.sum_congr rfl fun v hv ↦ pathWeightBetween_two H w (Finset.ne_of_mem_erase hv).symm
  rw [herase, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ u),
    ite_eq_right (H.loopless.irrefl u), add_zero]

lemma pathWeightBetween_symm (H : SimpleGraph V) (w : Sym2 V → ℝ) (j : ℕ) (u v : V) :
    pathWeightBetween H w j u v = pathWeightBetween H w j v u := by
  classical
  by_cases hj : j < 2
  · rw [pathWeightBetween_of_lt_two H w hj u v, pathWeightBetween_of_lt_two H w hj v u]
  · have hj2 : 2 ≤ j := by omega
    let revP : (Fin j → V) → (Fin j → V) := fun x i ↦ x ⟨j - 1 - i.val, by omega⟩
    have hrev_inv : ∀ x, revP (revP x) = x := fun x ↦ by
      ext i; dsimp [revP]; congr 1; ext; dsimp; omega
    have hmem_rev : ∀ (a b : V) (x : Fin j → V),
        x ∈ validPathsBetween H j a b → revP x ∈ validPathsBetween H j b a := by
      intro a b x hx
      rw [validPathsBetween, Finset.mem_filter] at hx ⊢
      rcases hx with ⟨_, _, hinj, ⟨_, hx0⟩, ⟨_, hx1⟩, hadj⟩
      refine ⟨Finset.mem_univ _, hj2, fun c d hab ↦ ?_,
        ⟨by omega, by dsimp [revP]; convert hx1 using 2⟩,
        ⟨by omega, by dsimp [revP]; convert hx0 using 2; ext; dsimp; omega⟩,
        fun i ↦ ?_⟩
      · have hidx := hinj hab
        have hval := congrArg Fin.val hidx
        dsimp at hval
        exact Fin.ext (by omega)
      · dsimp [revP]
        have hstep := hadj ⟨j - 2 - i.val, by omega⟩
        have h1 : (⟨j - 1 - i.val, by omega⟩ : Fin j) = ⟨(j - 2 - i.val) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨j - 1 - (i.val + 1), by omega⟩ : Fin j) = ⟨j - 2 - i.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2]
        exact hstep.symm
    unfold pathWeightBetween
    refine Finset.sum_bij (fun x _ ↦ revP x)
      (fun x hx ↦ hmem_rev u v x hx)
      (fun x₁ _ x₂ _ h ↦ by
        have := congrArg revP h
        rwa [hrev_inv, hrev_inv] at this)
      (fun y hy ↦ ⟨revP y, hmem_rev v u y hy, hrev_inv y⟩)
      (fun x _ ↦ ?_)
    let idxRev : Fin (j - 1) ≃ Fin (j - 1) :=
      { toFun := fun i ↦ ⟨j - 2 - i.val, by omega⟩
        invFun := fun i ↦ ⟨j - 2 - i.val, by omega⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; omega)
        right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
    rw [← Equiv.prod_comp idxRev
      (fun i : Fin (j - 1) ↦ w s(x ⟨i.val, by omega⟩, x ⟨i.val + 1, by omega⟩))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [revP, idxRev]
    have h1 : (⟨j - 1 - i.val, by omega⟩ : Fin j) = ⟨(j - 2 - i.val) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨j - 1 - (i.val + 1), by omega⟩ : Fin j) = ⟨j - 2 - i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, Sym2.eq_swap]

lemma pathWeightBetween_succ (H : SimpleGraph V) (w : Sym2 V → ℝ) {m : ℕ} (hm : 2 ≤ m)
    (u v : V) :
    pathWeightBetween H w (m + 1) u v =
      by classical exact (∑ x ∈ Finset.univ.filter (fun x ↦ H.Adj u x),
        w s(u, x) * pathWeightBetween (deleteVerts H {u}) w m x v) := by
  classical
  let N := Finset.univ.filter (fun x : V ↦ H.Adj u x)
  let T := N.sigma fun x ↦ validPathsBetween (deleteVerts H {u}) m x v
  let splitP : (Fin (m + 1) → V) → (Σ _ : V, Fin m → V) :=
    fun p ↦ ⟨p ⟨1, by omega⟩, fun i ↦ p ⟨i.val + 1, by omega⟩⟩
  let joinP : V → (Fin m → V) → (Fin (m + 1) → V) :=
    fun _ q i ↦ if h : i.val = 0 then u else q ⟨i.val - 1, by omega⟩
  have hmem_split : ∀ p ∈ validPathsBetween H (m + 1) u v, splitP p ∈ T := by
    intro p hp
    rw [validPathsBetween, Finset.mem_filter] at hp
    rcases hp with ⟨_, _, hinj, ⟨_, hp0⟩, ⟨_, hpm⟩, hadj⟩
    rw [Finset.mem_sigma, Finset.mem_filter, validPathsBetween, Finset.mem_filter]
    have hp0' : p ⟨0, by omega⟩ = u := hp0
    have hp0'' : p 0 = u := hp0
    have hstep0 : H.Adj u (p ⟨1, by omega⟩) := by
      have ha := hadj ⟨0, by omega⟩
      dsimp at ha
      rw [hp0''] at ha
      exact ha
    refine ⟨⟨Finset.mem_univ _, hstep0⟩, Finset.mem_univ _, hm, ?_,
      ⟨by omega, rfl⟩,
      ⟨by omega, by dsimp [splitP]; convert hpm using 2; ext; dsimp; omega⟩,
      fun i ↦ ?_⟩
    · intro a b hab
      have hidx := hinj hab
      exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; omega)
    · dsimp [splitP, deleteVerts]
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, hadj ⟨i.val + 1, by omega⟩⟩
      · rw [Finset.mem_singleton] at h1
        have := congrArg Fin.val (hinj (h1.trans hp0'.symm)); dsimp at this; omega
      · rw [Finset.mem_singleton] at h2
        have := congrArg Fin.val (hinj (h2.trans hp0'.symm)); dsimp at this; omega
  have hq_ne_u : ∀ x ∈ N, ∀ q ∈ validPathsBetween (deleteVerts H {u}) m x v,
      ∀ i : Fin m, q i ≠ u := by
    intro x _ q hq i
    rw [validPathsBetween, Finset.mem_filter] at hq
    have hadj := hq.2.2.2.2.2
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      have h0 := (hadj ⟨0, by omega⟩).1
      simpa [Finset.mem_singleton] using h0
    · have hi_eq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]
      have h1 := (hadj ⟨i.val - 1, by omega⟩).2.1
      simpa [Finset.mem_singleton] using h1
  have hmem_join : ∀ z ∈ T, joinP z.1 z.2 ∈ validPathsBetween H (m + 1) u v := by
    rintro ⟨x, q⟩ hz
    rw [Finset.mem_sigma] at hz
    have hux : H.Adj u x := (Finset.mem_filter.mp hz.1).2
    have hq_mem := hz.2
    have hq_not_u := hq_ne_u x hz.1 q hq_mem
    rw [validPathsBetween, Finset.mem_filter] at hq_mem ⊢
    rcases hq_mem with ⟨_, _, hinjq, ⟨_, hq0⟩, ⟨_, hqm⟩, hadjq⟩
    have hq0' : q ⟨0, by omega⟩ = x := hq0
    refine ⟨Finset.mem_univ _, by omega, ?_,
      ⟨by omega, by simp [joinP]⟩,
      ⟨by omega, by dsimp [joinP]; rw [ite_eq_right (by omega : m ≠ 0)]; exact hqm⟩,
      fun i ↦ ?_⟩
    · intro a b hab
      dsimp [joinP] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (by omega)
      · exact (hq_not_u _ hab.symm).elim
      · exact (hq_not_u _ hab).elim
      · have hidx := hinjq hab
        have hval := congrArg Fin.val hidx
        dsimp at hval
        exact Fin.ext (by omega)
    · dsimp [joinP]
      split_ifs with hi0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, hq0']
        exact hux
      · have hs := (hadjq ⟨i.val - 1, by omega⟩).2.2
        convert hs using 2; ext; dsimp; omega
  have hleft_inv : ∀ p ∈ validPathsBetween H (m + 1) u v,
      joinP (splitP p).1 (splitP p).2 = p := by
    intro p hp
    rw [validPathsBetween, Finset.mem_filter] at hp
    have hp0 : p ⟨0, by omega⟩ = u := hp.2.2.2.1.2
    ext i
    dsimp [joinP, splitP]
    split_ifs with hi
    · have hi0 : (⟨0, by omega⟩ : Fin (m + 1)) = i := Fin.ext hi.symm
      rw [← hi0, hp0]
    · congr 1; ext; dsimp; omega
  have hright_inv : ∀ z ∈ T, splitP (joinP z.1 z.2) = z := by
    rintro ⟨x, q⟩ hz
    rw [Finset.mem_sigma] at hz
    have hq_mem := hz.2
    rw [validPathsBetween, Finset.mem_filter] at hq_mem
    have hq0 : q ⟨0, by omega⟩ = x := hq_mem.2.2.2.1.2
    ext
    · dsimp [splitP, joinP]; exact hq0
    · refine heq_of_eq (funext fun i ↦ ?_)
      dsimp [splitP, joinP]
  unfold pathWeightBetween
  calc
    ∑ p ∈ validPathsBetween H (m + 1) u v,
        ∏ i : Fin m, w s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩)
      = ∑ z ∈ T, w s(u, z.1) *
          ∏ i : Fin (m - 1), w s(z.2 ⟨i.val, by omega⟩, z.2 ⟨i.val + 1, by omega⟩) := by
          refine Finset.sum_bij (fun p _ ↦ splitP p)
            (fun p hp ↦ hmem_split p hp)
            (fun p₁ hp₁ p₂ hp₂ h ↦ by
              rw [← hleft_inv p₁ hp₁, ← hleft_inv p₂ hp₂, h])
            (fun z hz ↦ ⟨joinP z.1 z.2, hmem_join z hz, hright_inv z hz⟩)
            (fun p hp ↦ ?_)
          rw [validPathsBetween, Finset.mem_filter] at hp
          have hp0 : p ⟨0, by omega⟩ = u := hp.2.2.2.1.2
          have hm_eq : m = (m - 1) + 1 := by omega
          have hprod := Fin.prod_univ_succ
            (fun i : Fin ((m - 1) + 1) ↦ w s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩))
          convert hprod using 1
          · exact Finset.prod_equiv (finCongr hm_eq) (fun _ ↦ by simp) (fun i _ ↦ rfl)
          · congr 1
            dsimp [splitP]
            have hp0' : p (0 : Fin (m + 1)) = u := hp0
            rw [hp0']
    _ = ∑ x ∈ N, ∑ q ∈ validPathsBetween (deleteVerts H {u}) m x v,
          w s(u, x) * ∏ i : Fin (m - 1), w s(q ⟨i.val, by omega⟩, q ⟨i.val + 1, by omega⟩) :=
          Finset.sum_sigma _ _ _
    _ = ∑ x ∈ N, w s(u, x) *
          ∑ q ∈ validPathsBetween (deleteVerts H {u}) m x v,
            ∏ i : Fin (m - 1), w s(q ⟨i.val, by omega⟩, q ⟨i.val + 1, by omega⟩) :=
          Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm

lemma pathWeightFrom_succ (H : SimpleGraph V) (w : Sym2 V → ℝ) {m : ℕ} (hm : 2 ≤ m) (u : V) :
    pathWeightFrom H w (m + 1) u =
      by classical exact (∑ x ∈ Finset.univ.filter (fun x ↦ H.Adj u x),
        w s(u, x) * pathWeightFrom (deleteVerts H {u}) w m x) := by
  classical
  unfold pathWeightFrom
  simp_rw [pathWeightBetween_succ H w hm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hxu : x ≠ u := (H.ne_of_adj (Finset.mem_filter.mp hx).2).symm
  have h_at_u : pathWeightBetween (deleteVerts H {u}) w m x u = 0 := by
    have hempty : validPathsBetween (deleteVerts H {u}) m x u = ∅ := by
      ext q
      simp only [validPathsBetween, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨_, _, _, ⟨_, hqm⟩, hadj⟩
      have hs := (hadj ⟨m - 2, by omega⟩).2.1
      have h1 : (⟨(m - 2) + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, hqm] at hs
      exact hs (Finset.mem_singleton_self u)
    simp [pathWeightBetween, hempty]
  have h1 : ∑ v ∈ Finset.univ.erase u, pathWeightBetween (deleteVerts H {u}) w m x v =
      ∑ v : V, pathWeightBetween (deleteVerts H {u}) w m x v := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ u), h_at_u, add_zero]
  have h2 : ∑ v ∈ Finset.univ.erase x, pathWeightBetween (deleteVerts H {u}) w m x v =
      ∑ v : V, pathWeightBetween (deleteVerts H {u}) w m x v := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ x),
      pathWeightBetween_self, add_zero]
  rw [h1, h2]

end PathWeights

section AMGMHelpers

/-- Weighted two-term AM--GM inequality in power form:
$a b^m \le \left(\frac{a + m b}{m + 1}\right)^{m + 1}$ for $a, b \ge 0$ and $m \ge 1$. -/
lemma weighted_am_gm_two_pow {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ m ≤ ((a + (m : ℝ) * b) / ((m : ℝ) + 1)) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_mul, zero_add]; positivity
  · by_cases hb0 : b = 0
    · subst hb0; rw [zero_pow (by omega), mul_zero]; positivity
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hw1 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      have hw2 : (0 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
      have hw_sum : 1 / ((m : ℝ) + 1) + (m : ℝ) / ((m : ℝ) + 1) = 1 := by field_simp; ring
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hw_sum
      have hpow := Real.rpow_le_rpow (by positivity) hamgm hm1_pos.le
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ha, ← Real.rpow_mul hb,
        one_div_mul_cancel hm1_pos.ne', div_mul_cancel₀ _ hm1_pos.ne',
        Real.rpow_one, Real.rpow_natCast] at hpow
      have hrhs : (1 / ((m : ℝ) + 1) * a + (m : ℝ) / ((m : ℝ) + 1) * b) =
          (a + (m : ℝ) * b) / ((m : ℝ) + 1) := by ring
      have hexp : ((a + (m : ℝ) * b) / ((m : ℝ) + 1)) ^ ((m : ℝ) + 1) =
          ((a + (m : ℝ) * b) / ((m : ℝ) + 1)) ^ (m + 1) := by
        rw [← Nat.cast_add_one, Real.rpow_natCast]
      rw [hrhs, hexp] at hpow
      exact hpow

/-- Uniform AM--GM inequality over a nonempty finite set `s`:
$\prod_{i \in s} f(i) \le \left(\frac{\sum_{i \in s} f(i)}{|s|}\right)^{|s|}$. -/
lemma uniform_am_gm_finset {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  classical
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hw_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ 1 / (s.card : ℝ) := fun _ _ ↦ by positivity
  have hw_sum : ∑ _i ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted s
    (fun _ ↦ 1 / (s.card : ℝ)) f hw_nonneg hw_sum hf
  have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) _)
    hamgm hc_pos.le
  have hprod_rpow : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ f i) →
      (∏ i ∈ t, f i ^ (1 / (s.card : ℝ))) ^ (s.card : ℝ) = ∏ i ∈ t, f i := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hft
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (Real.rpow_nonneg (hft a (Finset.mem_insert_self a t)) _)
          (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hft i (Finset.mem_insert_of_mem hi)) _),
        ← Real.rpow_mul (hft a (Finset.mem_insert_self a t)),
        one_div_mul_cancel hc_pos.ne', Real.rpow_one,
        ih (fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))]
  rw [hprod_rpow s hf, Real.rpow_natCast] at hpow
  have hrhs : ∑ i ∈ s, (1 / (s.card : ℝ)) * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hrhs] at hpow
  exact hpow

end AMGMHelpers

section PathWeightBounds

variable {V : Type*} [Fintype V]

lemma weightedDegree_add_totalEdgeWeight_deleteVerts_le {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (v : V) :
    weightedDegree H w v + totalEdgeWeight (deleteVerts H {v}) w ≤ totalEdgeWeight H w := by
  classical
  unfold weightedDegree
  rw [totalEdgeWeight_eq_sum_edgeFinset, totalEdgeWeight_eq_sum_edgeFinset]
  let N := Finset.univ.filter (fun u : V ↦ H.Adj v u)
  let E_v := N.image (fun u : V ↦ s(v, u))
  have hinj : Set.InjOn (fun u : V ↦ s(v, u)) ↑N := by
    intro u₁ _ u₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h₁, h₂⟩
    · exact h'
    · exact h₂.trans h₁
  have hsum_Ev : ∑ u ∈ N, w s(v, u) = ∑ e ∈ E_v, w e := (Finset.sum_image hinj).symm
  have hdisj : Disjoint E_v (deleteVerts H {v}).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨u, _, rfl⟩
    rw [mem_edgeFinset] at he2
    exact he2.1 (Finset.mem_singleton_self v)
  have hsub : E_v ∪ (deleteVerts H {v}).edgeFinset ⊆ H.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · rcases Finset.mem_image.mp he1 with ⟨u, hu, rfl⟩
      rw [mem_edgeFinset]; exact (Finset.mem_filter.mp hu).2
    · rw [mem_edgeFinset] at he2 ⊢
      induction e using Sym2.ind with | _ a b =>
      exact he2.2.2
  rw [hsum_Ev, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hw e (mem_edgeFinset.mp he)

/-- **Lemma 4 (`\ref{thm3}` in `arXiv:2205.15810v2`)**: for every graph `H`, non-negative edge
weight `w`, vertex `v`, and integer `r ≥ 2`,
$$f_H(r, v) \le \left(\frac{\sum_{e \in E(H)} w(e)}{r - 1}\right)^{r - 1}.$$ -/
theorem pathWeightFrom_le_pow {r : ℕ} (hr : 2 ≤ r) (H : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (v : V) :
    pathWeightFrom H w r v ≤ (totalEdgeWeight H w / ((r : ℝ) - 1)) ^ (r - 1) := by
  match r, hr, H, hw, v with
  | 0, hr, _, _, _ => omega
  | 1, hr, _, _, _ => omega
  | 2, _, H, hw, v =>
    rw [pathWeightFrom_two_eq_weightedDegree]
    have hnorm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hnorm, div_one, show 2 - 1 = 1 by omega, pow_one]
    exact weightedDegree_le_totalEdgeWeight hw v
  | m + 3, _, H, hw, v =>
    have hm2 : 2 ≤ m + 2 := by omega
    classical
    rw [pathWeightFrom_succ H w hm2 v]
    let H' := deleteVerts H {v}
    have hw' : ∀ e ∈ H'.edgeSet, 0 ≤ w e := fun e he ↦
      hw e (SimpleGraph.edgeSet_mono (deleteVerts_le H {v}) he)
    have hih : ∀ x ∈ Finset.univ.filter (fun x : V ↦ H.Adj v x),
        w s(v, x) * pathWeightFrom H' w (m + 2) x ≤
          w s(v, x) * (totalEdgeWeight H' w / (((m + 2 : ℕ) : ℝ) - 1)) ^ ((m + 2) - 1) := by
      intro x hx
      refine mul_le_mul_of_nonneg_left (pathWeightFrom_le_pow hm2 H' hw' x) ?_
      exact hw s(v, x) (Finset.mem_filter.mp hx).2
    have hsum_le :
        (∑ x ∈ Finset.univ.filter (fun x : V ↦ H.Adj v x),
          w s(v, x) * pathWeightFrom H' w (m + 2) x) ≤
          weightedDegree H w v *
            (totalEdgeWeight H' w / (((m + 2 : ℕ) : ℝ) - 1)) ^ ((m + 2) - 1) := by
      calc
        ∑ x ∈ Finset.univ.filter (fun x : V ↦ H.Adj v x),
            w s(v, x) * pathWeightFrom H' w (m + 2) x
          ≤ ∑ x ∈ Finset.univ.filter (fun x : V ↦ H.Adj v x),
              w s(v, x) * (totalEdgeWeight H' w / (((m + 2 : ℕ) : ℝ) - 1)) ^ ((m + 2) - 1) :=
              Finset.sum_le_sum hih
        _ = weightedDegree H w v *
              (totalEdgeWeight H' w / (((m + 2 : ℕ) : ℝ) - 1)) ^ ((m + 2) - 1) := by
              rw [← Finset.sum_mul]; rfl
    have hW'_nonneg : 0 ≤ totalEdgeWeight H' w := by
      rw [totalEdgeWeight_eq_sum_edgeFinset]
      exact Finset.sum_nonneg fun e he ↦ hw' e (mem_edgeFinset.mp he)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsub1 : ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 := by push_cast; ring
    have hamgm := weighted_am_gm_two_pow (m := m + 1) (by omega)
      (weightedDegree_nonneg hw v) (div_nonneg hW'_nonneg hm1_pos.le)
    rw [Nat.cast_add_one, mul_div_cancel₀ _ hm1_pos.ne'] at hamgm
    rw [hsub1, show (m + 2) - 1 = m + 1 by omega] at hsum_le
    have htot := weightedDegree_add_totalEdgeWeight_deleteVerts_le hw v
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hdiv_le : (weightedDegree H w v + totalEdgeWeight H' w) / ((m : ℝ) + 1 + 1) ≤
        totalEdgeWeight H w / (((m + 3 : ℕ) : ℝ) - 1) := by
      have hden : (((m + 3 : ℕ) : ℝ) - 1) = (m : ℝ) + 1 + 1 := by push_cast; ring
      rw [hden]
      exact div_le_div_of_nonneg_right htot hm2_pos.le
    have hpow_le : ((weightedDegree H w v + totalEdgeWeight H' w) / ((m : ℝ) + 1 + 1)) ^ (m + 2) ≤
        (totalEdgeWeight H w / (((m + 3 : ℕ) : ℝ) - 1)) ^ ((m + 3) - 1) := by
      rw [show (m + 3) - 1 = m + 2 by omega]
      exact pow_le_pow_left₀
        (div_nonneg (add_nonneg (weightedDegree_nonneg hw v) hW'_nonneg) hm2_pos.le)
        hdiv_le (m + 2)
    exact hsum_le.trans (hamgm.trans hpow_le)

/-- Safe 0-based indexing into a `(r - 1)`-tuple `v`, defaulting to `u` out of range. -/
def seqAt {V : Type*} {r : ℕ} (v : Fin (r - 1) → V) (u : V) (i : ℕ) : V :=
  if h : i < r - 1 then v ⟨i, h⟩ else u

lemma seqAt_def {V : Type*} {r : ℕ} (v : Fin (r - 1) → V) (u : V) (i : ℕ) :
    seqAt v u i = if h : i < r - 1 then v ⟨i, h⟩ else u := rfl

lemma seqAt_of_lt {V : Type*} {r : ℕ} (v : Fin (r - 1) → V) (u : V) {i : ℕ} (hi : i < r - 1) :
    seqAt v u i = v ⟨i, hi⟩ :=
  dite_eq_left_of_eq_true (eq_true hi)

/-- Residual graph $G_i$ along a vertex sequence $v_1, v_2, \dots, v_{r-1}$ avoiding $u$:
$G_1 = K_n \setminus v_1 u$ and $G_i = G_1 \setminus \{v_1, \dots, v_{i-1}\}$ for $i \ge 2$. -/
noncomputable def residualGraph {r : ℕ} (v₁ u : V)
    (v : Fin (r - 1) → V) (i : ℕ) : SimpleGraph V :=
  by classical exact (deleteVerts (deleteEdge (⊤ : SimpleGraph V) s(v₁, u))
      (Finset.univ.filter fun x : V ↦ ∃ j : Fin (r - 1), j.val + 1 < i ∧ v j = x))

lemma residualGraph_def {r : ℕ} (v₁ u : V)
    (v : Fin (r - 1) → V) (i : ℕ) :
    residualGraph v₁ u v i =
      by classical exact (deleteVerts (deleteEdge (⊤ : SimpleGraph V) s(v₁, u))
        (Finset.univ.filter fun x : V ↦ ∃ j : Fin (r - 1), j.val + 1 < i ∧ v j = x)) := rfl

lemma residualGraph_one {r : ℕ} (v₁ u : V) (v : Fin (r - 1) → V) :
    residualGraph v₁ u v 1 = deleteEdge (⊤ : SimpleGraph V) s(v₁, u) := by
  classical
  ext a b
  unfold residualGraph deleteVerts
  simp

lemma residualGraph_le_top {r : ℕ} (v₁ u : V)
    (v : Fin (r - 1) → V) (i : ℕ) :
    residualGraph v₁ u v i ≤ (⊤ : SimpleGraph V) := by
  classical
  intro _ _ h
  unfold residualGraph deleteVerts deleteEdge at h
  exact h.2.2.1

lemma residualGraph_succ {r : ℕ} (v₁ u : V) (v : Fin (r - 1) → V) {j : ℕ}
    (hj1 : 1 ≤ j) (hjr : j ≤ r - 1) :
    residualGraph v₁ u v (j + 1) =
      deleteVerts (residualGraph v₁ u v j) {v ⟨j - 1, by omega⟩} := by
  classical
  ext a b
  unfold residualGraph deleteVerts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hb, hadj⟩
    refine ⟨fun h ↦ ha ⟨⟨j - 1, by omega⟩, by dsimp; omega, h.symm⟩,
      fun h ↦ hb ⟨⟨j - 1, by omega⟩, by dsimp; omega, h.symm⟩,
      fun ⟨m, hm, hvm⟩ ↦ ha ⟨m, by omega, hvm⟩,
      fun ⟨m, hm, hvm⟩ ↦ hb ⟨m, by omega, hvm⟩, hadj⟩
  · rintro ⟨ha1, hb1, ha2, hb2, hadj⟩
    refine ⟨?_, ?_, hadj⟩
    · rintro ⟨m, hm, rfl⟩
      by_cases hmeq : m.val = j - 1
      · exact ha1 (congrArg v (Fin.ext hmeq))
      · exact ha2 ⟨m, by omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      by_cases hmeq : m.val = j - 1
      · exact hb1 (congrArg v (Fin.ext hmeq))
      · exact hb2 ⟨m, by omega, rfl⟩

lemma residualGraph_budget_le {r : ℕ} (hr : 3 ≤ r) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, 0 ≤ w e) {v₁ u : V} (hv₁u : v₁ ≠ u)
    (v : Fin (r - 1) → V) (hv0 : v ⟨0, by omega⟩ = v₁) :
    ∀ {t : ℕ}, t ≤ r - 1 →
      w s(v₁, u) +
        (∑ i ∈ Finset.Ico 1 (t + 1),
          weightedDegree (residualGraph v₁ u v i) w (seqAt v u (i - 1))) +
        totalEdgeWeight (residualGraph v₁ u v (t + 1)) w ≤ totalEdgeWeight (⊤ : SimpleGraph V) w
  | 0, _ => by
    classical
    simp only [Finset.Ico_eq_empty (by omega : ¬ 1 < 0 + 1), Finset.sum_empty, add_zero, zero_add]
    rw [residualGraph_one, totalEdgeWeight_eq_sum_edgeFinset, totalEdgeWeight_eq_sum_edgeFinset]
    have hnot_mem : s(v₁, u) ∉ (deleteEdge (⊤ : SimpleGraph V) s(v₁, u)).edgeFinset := by
      rw [mem_edgeFinset]
      intro h
      exact h.2 rfl
    have hsub : insert s(v₁, u) (deleteEdge (⊤ : SimpleGraph V) s(v₁, u)).edgeFinset ⊆
        (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [mem_edgeFinset]; exact hv₁u
      · rw [mem_edgeFinset] at he' ⊢
        exact SimpleGraph.edgeSet_mono (deleteEdge_le _ _) he'
    rw [← Finset.sum_insert hnot_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hw e (mem_edgeFinset.mp he)
  | m + 1, hm => by
    have hih := residualGraph_budget_le hr hw hv₁u v hv0 (by omega : m ≤ r - 1)
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    have hsucc := residualGraph_succ v₁ u v (j := m + 1) (by omega) hm
    have hidx : (⟨(m + 1) - 1, by omega⟩ : Fin (r - 1)) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp)
    rw [hidx] at hsucc
    have hstep := weightedDegree_add_totalEdgeWeight_deleteVerts_le
      (H := residualGraph v₁ u v (m + 1))
      (fun e he ↦ hw e (SimpleGraph.edgeSet_mono (residualGraph_le_top v₁ u v (m + 1)) he))
      (v ⟨m, by omega⟩)
    rw [← hsucc] at hstep
    have hseq : seqAt v u ((m + 1) - 1) = v ⟨m, by omega⟩ := by
      rw [seqAt_of_lt v u (by omega : (m + 1) - 1 < r - 1)]
      exact congrArg v hidx
    rw [hseq]
    linarith

private lemma exists_partial_greedy_seq {r : ℕ} (hr : 3 ≤ r) (hrn : r ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, 0 ≤ w e) {v₁ u : V}
    (hv₁u : v₁ ≠ u) :
    ∀ {m : ℕ} (_hm1 : 1 ≤ m), m ≤ r - 1 →
      ∃ v : Fin (r - 1) → V,
        v ⟨0, by omega⟩ = v₁ ∧
        (∀ i j : Fin (r - 1), i.val < m → j.val < m → v i = v j → i = j) ∧
        (∀ i : Fin (r - 1), i.val < m → v i ≠ u) ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ m →
          pathWeightBetween (residualGraph v₁ u v 1) w r v₁ u ≤
            (∏ i ∈ Finset.Ico 1 t,
              weightedDegree (residualGraph v₁ u v i) w (seqAt v u (i - 1))) *
              pathWeightBetween (residualGraph v₁ u v t) w (r - t + 1) (seqAt v u (t - 1)) u
  | 0, hm1, _ => by omega
  | 1, _, hm_le => by
    refine ⟨fun _ ↦ v₁, rfl, fun i j hi hj _ ↦ Fin.ext (by omega), fun _ _ ↦ hv₁u, ?_⟩
    intro t ht1 htm
    have ht_eq : t = 1 := by omega
    subst ht_eq
    simp only [Finset.Ico_self, Finset.prod_empty, one_mul, Nat.sub_self,
      seqAt_of_lt _ u (by omega : 0 < r - 1), show r - 1 + 1 = r by omega]
    exact le_rfl
  | m + 2, _, hm_le => by
    classical
    have hm1 : 1 ≤ m + 1 := by omega
    obtain ⟨vp, hvp0, hvpinj, hvpu, hvp_ineq⟩ :=
      exists_partial_greedy_seq hr hrn hw hv₁u hm1 (by omega : m + 1 ≤ r - 1)
    let S : Finset V :=
      insert u ((Finset.univ.filter fun j : Fin (r - 1) ↦ j.val < m + 1).image vp)
    have hS_card : S.card ≤ m + 2 := by
      have hsub : (Finset.univ.filter fun j : Fin (r - 1) ↦ j.val < m + 1).card ≤ m + 1 := by
        let emb : Fin (m + 1) ↪ Fin (r - 1) :=
          ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ by injection h with h'; exact Fin.ext h'⟩
        have hsub' : (Finset.univ.filter fun j : Fin (r - 1) ↦ j.val < m + 1) ⊆
            Finset.univ.map emb := by
          intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_map.mpr ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        exact (Finset.card_le_card hsub').trans (by simp)
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans hsub) 1)
    have hR_nonempty : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff]
      have hSU : S ⊆ Finset.univ := Finset.subset_univ S
      rw [Finset.inter_eq_left.mpr hSU, Finset.card_univ]
      omega
    obtain ⟨vnext, hvnext_mem, hvnext_max⟩ := Finset.exists_max_image (Finset.univ \ S)
      (fun x ↦ pathWeightBetween (residualGraph v₁ u vp (m + 2)) w (r - (m + 1)) x u) hR_nonempty
    let v : Fin (r - 1) → V := fun i ↦ if i.val = m + 1 then vnext else vp i
    have hv_lt : ∀ i : Fin (r - 1), i.val < m + 1 → v i = vp i :=
      fun i hi ↦ ite_eq_right (by omega : ¬ i.val = m + 1)
    have hv_eq : ∀ i : Fin (r - 1), i.val = m + 1 → v i = vnext :=
      fun i hi ↦ ite_eq_left hi
    have hv_graph : ∀ i : ℕ, i ≤ m + 2 → residualGraph v₁ u v i = residualGraph v₁ u vp i := by
      intro i hi
      ext a b
      unfold residualGraph deleteVerts
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hex : (∃ j : Fin (r - 1), j.val + 1 < i ∧ v j = a) ↔
          (∃ j : Fin (r - 1), j.val + 1 < i ∧ vp j = a) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hv_lt j (by omega)).symm⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hv_lt j (by omega)⟩
      have hex_b : (∃ j : Fin (r - 1), j.val + 1 < i ∧ v j = b) ↔
          (∃ j : Fin (r - 1), j.val + 1 < i ∧ vp j = b) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hv_lt j (by omega)).symm⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hv_lt j (by omega)⟩
      simp only [hex, hex_b]
    have hvnext_not_u : vnext ≠ u := by
      have hns : vnext ∉ S := (Finset.mem_sdiff.mp hvnext_mem).2
      exact fun h ↦ hns (Finset.mem_insert.mpr (Or.inl h))
    have hvnext_not_prev : ∀ j : Fin (r - 1), j.val < m + 1 → vnext ≠ vp j := by
      intro j hj heq
      have hns : vnext ∉ S := (Finset.mem_sdiff.mp hvnext_mem).2
      refine hns (Finset.mem_insert.mpr (Or.inr ?_))
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, heq.symm⟩
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · rw [hv_lt (⟨0, by omega⟩ : Fin (r - 1)) (by dsimp; omega), hvp0]
    · intro i j hi hj heq
      by_cases him : i.val = m + 1 <;> by_cases hjm : j.val = m + 1
      · exact Fin.ext (by omega)
      · rw [hv_eq i him, hv_lt j (by omega)] at heq
        exact (hvnext_not_prev j (by omega) heq).elim
      · rw [hv_lt i (by omega), hv_eq j hjm] at heq
        exact (hvnext_not_prev i (by omega) heq.symm).elim
      · rw [hv_lt i (by omega), hv_lt j (by omega)] at heq
        exact hvpinj i j (by omega) (by omega) heq
    · intro i hi
      by_cases him : i.val = m + 1
      · rw [hv_eq i him]; exact hvnext_not_u
      · rw [hv_lt i (by omega)]; exact hvpu i (by omega)
    · intro t ht1 htm
      by_cases htle : t ≤ m + 1
      · have hprod_eq :
            (∏ i ∈ Finset.Ico 1 t,
              weightedDegree (residualGraph v₁ u v i) w (seqAt v u (i - 1))) =
            (∏ i ∈ Finset.Ico 1 t,
              weightedDegree (residualGraph v₁ u vp i) w (seqAt vp u (i - 1))) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          rw [hv_graph i (by omega), seqAt_of_lt v u (by omega : i - 1 < r - 1),
            seqAt_of_lt vp u (by omega : i - 1 < r - 1), hv_lt ⟨i - 1, by omega⟩ (by dsimp; omega)]
        rw [hv_graph 1 (by omega), hprod_eq, hv_graph t (by omega),
          seqAt_of_lt v u (by omega : t - 1 < r - 1),
          hv_lt ⟨t - 1, by omega⟩ (by dsimp; omega),
          ← seqAt_of_lt vp u (by omega : t - 1 < r - 1)]
        exact hvp_ineq t ht1 htle
      · have ht_eq : t = m + 2 := by omega
        subst ht_eq
        have hstep_m := hvp_ineq (m + 1) hm1 le_rfl
        have hprod_eq :
            (∏ i ∈ Finset.Ico 1 (m + 2),
              weightedDegree (residualGraph v₁ u v i) w (seqAt v u (i - 1))) =
            (∏ i ∈ Finset.Ico 1 (m + 1),
              weightedDegree (residualGraph v₁ u vp i) w (seqAt vp u (i - 1))) *
              weightedDegree (residualGraph v₁ u vp (m + 1)) w (vp ⟨m, by omega⟩) := by
          rw [Finset.prod_Ico_succ_top hm1]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Ico] at hi
            rw [hv_graph i (by omega), seqAt_of_lt v u (by omega : i - 1 < r - 1),
              seqAt_of_lt vp u (by omega : i - 1 < r - 1),
              hv_lt ⟨i - 1, by omega⟩ (by dsimp; omega)]
          · have hidx_m : (⟨(m + 1) - 1, by omega⟩ : Fin (r - 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp)
            rw [hv_graph (m + 1) (by omega), seqAt_of_lt v u (by omega : (m + 1) - 1 < r - 1),
              hv_lt ⟨(m + 1) - 1, by omega⟩ (by dsimp; omega)]
            exact congrArg (weightedDegree (residualGraph v₁ u vp (m + 1)) w ∘ vp) hidx_m
        have hseq_v_end : seqAt v u ((m + 2) - 1) = vnext := by
          rw [seqAt_of_lt v u (by omega : (m + 2) - 1 < r - 1)]
          exact hv_eq _ (by dsimp)
        rw [hv_graph 1 (by omega), hprod_eq, hv_graph (m + 2) le_rfl, hseq_v_end,
          show r - (m + 2) + 1 = r - (m + 1) by omega, mul_assoc]
        refine hstep_m.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ ?_))
        · have hrm2 : 2 ≤ r - (m + 1) := by omega
          have hrm_succ : r - (m + 1) + 1 = (r - (m + 1)) + 1 := rfl
          have hseq_m : seqAt vp u ((m + 1) - 1) = vp ⟨m, by omega⟩ := by
            rw [seqAt_of_lt vp u (by omega : (m + 1) - 1 < r - 1)]
            exact congrArg vp (Fin.ext (by dsimp))
          rw [hseq_m] at hstep_m ⊢
          rw [hrm_succ, pathWeightBetween_succ (residualGraph v₁ u vp (m + 1)) w hrm2]
          have hdel_eq : deleteVerts (residualGraph v₁ u vp (m + 1)) {vp ⟨m, by omega⟩} =
              residualGraph v₁ u vp (m + 2) := by
            have hs := residualGraph_succ v₁ u vp hm1 (by omega : m + 1 ≤ r - 1)
            have hidx_s : (⟨(m + 1) - 1, by omega⟩ : Fin (r - 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp)
            rw [hidx_s] at hs
            exact hs.symm
          rw [hdel_eq]
          let Gm := residualGraph v₁ u vp (m + 1)
          let Gm1 := residualGraph v₁ u vp (m + 2)
          calc
            ∑ x ∈ Finset.univ.filter (fun x : V ↦ Gm.Adj (vp ⟨m, by omega⟩) x),
                w s(vp ⟨m, by omega⟩, x) * pathWeightBetween Gm1 w (r - (m + 1)) x u
              ≤ ∑ x ∈ Finset.univ.filter (fun x : V ↦ Gm.Adj (vp ⟨m, by omega⟩) x),
                  w s(vp ⟨m, by omega⟩, x) * pathWeightBetween Gm1 w (r - (m + 1)) vnext u := by
                  refine Finset.sum_le_sum fun x hx ↦ ?_
                  have hadj_x : Gm.Adj (vp ⟨m, by omega⟩) x := (Finset.mem_filter.mp hx).2
                  refine mul_le_mul_of_nonneg_left ?_
                    (hw _ (residualGraph_le_top v₁ u vp (m + 1) hadj_x))
                  by_cases hxu : x = u
                  · subst hxu
                    rw [pathWeightBetween_self]
                    exact pathWeightBetween_nonneg
                      (fun e he ↦ hw e (SimpleGraph.edgeSet_mono
                        (residualGraph_le_top v₁ x vp (m + 2)) he))
                      (r - (m + 1)) vnext x
                  · refine hvnext_max x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS ↦ ?_⟩)
                    rcases Finset.mem_insert.mp hxS with rfl | hx_img
                    · exact hxu rfl
                    · rcases Finset.mem_image.mp hx_img with ⟨j, hj, rfl⟩
                      have hj_lt : j.val < m + 1 := (Finset.mem_filter.mp hj).2
                      by_cases hjm : j.val < m
                      · have hadj_del :
                            (residualGraph v₁ u vp (m + 1)).Adj (vp ⟨m, by omega⟩) (vp j) :=
                          hadj_x
                        unfold residualGraph deleteVerts at hadj_del
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hadj_del
                        exact hadj_del.2.1 ⟨j, by omega, rfl⟩
                      · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                        rw [hj_eq] at hadj_x
                        exact Gm.loopless.irrefl _ hadj_x
            _ = weightedDegree Gm w (vp ⟨m, by omega⟩) *
                  pathWeightBetween Gm1 w (r - (m + 1)) vnext u := by
                  rw [← Finset.sum_mul]; rfl
        · exact weightedDegree_nonneg
            (fun e he ↦ hw e (SimpleGraph.edgeSet_mono (residualGraph_le_top v₁ u vp i) he)) _

/-- **Lemma 3 (`\ref{thm2}` in `arXiv:2205.15810v2`)**: for `3 ≤ r ≤ |V|` and distinct vertices
`v₁ ≠ u`, there exists a sequence `v_1, v_2, ..., v_{r-1}` of distinct vertices avoiding `u` with
`v_1 = v₁` such that for every `1 ≤ t ≤ r - 1`,
$$f_{G_1}(r, v_1, u) \le d_{G_1}(v_1) \cdots d_{G_{t-1}}(v_{t-1}) f_{G_t}(r - t + 1, v_t, u).$$ -/
theorem exists_greedy_vertex_seq_pathWeight_le {r : ℕ} (hr : 3 ≤ r) (hrn : r ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, 0 ≤ w e) {v₁ u : V}
    (hv₁u : v₁ ≠ u) :
    ∃ v : Fin (r - 1) → V,
      v ⟨0, by omega⟩ = v₁ ∧
      Function.Injective v ∧
      (∀ i : Fin (r - 1), v i ≠ u) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ r - 1 →
        pathWeightBetween (residualGraph v₁ u v 1) w r v₁ u ≤
          (∏ i ∈ Finset.Ico 1 t,
            weightedDegree (residualGraph v₁ u v i) w (seqAt v u (i - 1))) *
            pathWeightBetween (residualGraph v₁ u v t) w (r - t + 1) (seqAt v u (t - 1)) u := by
  obtain ⟨v, hv0, hvinj, hvu, hineq⟩ :=
    exists_partial_greedy_seq hr hrn hw hv₁u (by omega : 1 ≤ r - 1) le_rfl
  exact ⟨v, hv0, fun i j h ↦ hvinj i j i.isLt j.isLt h, fun i ↦ hvu i i.isLt, hineq⟩

end PathWeightBounds

end

end Papers.arxiv_2205_15810
