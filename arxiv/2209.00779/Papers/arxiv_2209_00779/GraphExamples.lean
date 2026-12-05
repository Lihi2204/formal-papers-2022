module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
public import Papers.arxiv_2209_00779.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Degree-Sequence Examples and Alternating Path/Cycle Decomposition

This module formalizes Section 1.3 Example 1.3 (`ex:02`, `main.tex:235-245`) of Kobayashi,
*Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`), on canonical
edge-indexed multigraphs `Combinatorics.Multigraph` (allowing parallel edges and self-loops) and
Mathlib's `SimpleGraph`:

* `degreeVec` and `degreeSeqSet`: degree sequence `d_F ∈ ℤ^V` of an edge subset `F ⊆ E`.
* `exists_alternating_path_cycle_decomp`: decomposes any pair `(R, B)` of edge subsets into
  pairwise disjoint alternating paths forming a `2`-step decomposition of `d_B - d_R` together with
  a balanced cycle remainder `(R₀, B₀)` satisfying `d_{B₀} - d_{R₀} = 0` (reused in Section 6 for
  the weighted general factor problem).
* `isSBOJumpSystem_degreeSeqSet` and `isSBOJumpSystem_simpleGraph_degreeSeqSet`: Example 1.3
  (`ex:02`).
-/

public section

namespace Papers.arxiv_2209_00779

section Example3

variable {V E : Type*}

/-- Degree sequence `d_F ∈ ℤ^V` of an edge subset `F ⊆ E` in a multigraph
`G : Combinatorics.Multigraph V E`, counting each non-loop incident edge once and each self-loop
twice (`main.tex:101, 237`). -/
def degreeVec [DecidableEq V] (G : Combinatorics.Multigraph V E) (F : Finset E) : V → ℤ :=
  fun v ↦ ∑ e ∈ F, if G.ends e = s(v, v) then 2 else if v ∈ G.ends e then 1 else 0

theorem degreeVec_apply [DecidableEq V] (G : Combinatorics.Multigraph V E) (F : Finset E) (v : V) :
    degreeVec G F v =
      ∑ e ∈ F, if G.ends e = s(v, v) then 2 else if v ∈ G.ends e then 1 else 0 := by rfl

theorem degreeVec_eq_sum_edgeIncidenceCount [DecidableEq V]
    (G : Combinatorics.Multigraph V E) (F : Finset E) (v : V) :
    degreeVec G F v = ∑ e ∈ F, (G.edgeIncidenceCount v e : ℤ) := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [G.edgeIncidenceCount_def v e]
  split_ifs <;> rfl

@[simp]
theorem degreeVec_empty [DecidableEq V] (G : Combinatorics.Multigraph V E) :
    degreeVec G ∅ = 0 := by
  ext v; simp [degreeVec]

theorem degreeVec_singleton_of_isLink [DecidableEq V] (G : Combinatorics.Multigraph V E)
    {e : E} {u w : V} (h : G.IsLink e u w) :
    degreeVec G {e} = charVec u + charVec w := by
  ext v
  rw [degreeVec_eq_sum_edgeIncidenceCount, Finset.sum_singleton, G.edgeIncidenceCount_of_isLink h v]
  simp only [Pi.add_apply, charVec_apply, Nat.cast_add]
  by_cases hu : v = u <;> by_cases hw : v = w
  · subst hu; subst hw; simp
  · subst hu; simp [hw, Ne.symm hw]
  · subst hw; simp [hu, Ne.symm hu]
  · simp [hu, hw, Ne.symm hu, Ne.symm hw]

theorem degreeVec_insert [DecidableEq V] [DecidableEq E] (G : Combinatorics.Multigraph V E)
    {F : Finset E} {e : E} (he : e ∉ F) :
    degreeVec G (insert e F) = degreeVec G F + degreeVec G {e} := by
  ext v
  simp only [degreeVec, Finset.sum_insert he, Finset.sum_singleton, Pi.add_apply]; ring

theorem degreeVec_union [DecidableEq V] [DecidableEq E] (G : Combinatorics.Multigraph V E)
    {F₁ F₂ : Finset E} (h : Disjoint F₁ F₂) :
    degreeVec G (F₁ ∪ F₂) = degreeVec G F₁ + degreeVec G F₂ := by
  ext v
  simp only [degreeVec, Finset.sum_union h, Pi.add_apply]

theorem degreeVec_sdiff_add [DecidableEq V] [DecidableEq E] (G : Combinatorics.Multigraph V E)
    {F₁ F₂ : Finset E} (h : F₂ ⊆ F₁) :
    degreeVec G (F₁ \ F₂) + degreeVec G F₂ = degreeVec G F₁ := by
  ext v
  simp only [degreeVec, Pi.add_apply]
  exact Finset.sum_sdiff h

theorem degreeVec_symmDiff_sub [DecidableEq V] [DecidableEq E] (G : Combinatorics.Multigraph V E)
    (M N : Finset E) :
    degreeVec G N - degreeVec G M = degreeVec G (N \ M) - degreeVec G (M \ N) := by
  have hdisj1 : Disjoint (M ∩ N) (M \ N) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint (N ∩ M) (N \ M) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have h1 : degreeVec G M = degreeVec G (M ∩ N) + degreeVec G (M \ N) := by
    have hun : (M ∩ N) ∪ (M \ N) = M := by ext e; simp
    rw [← degreeVec_union G hdisj1, hun]
  have h2 : degreeVec G N = degreeVec G (M ∩ N) + degreeVec G (N \ M) := by
    have hun : (N ∩ M) ∪ (N \ M) = N := by ext e; simp
    rw [Finset.inter_comm M N, ← degreeVec_union G hdisj2, hun]
  ext v
  have h1v := congrFun h1 v
  have h2v := congrFun h2 v
  simp only [Pi.sub_apply, Pi.add_apply] at h1v h2v ⊢
  linarith

theorem degreeVec_nonneg [DecidableEq V] (G : Combinatorics.Multigraph V E)
    (F : Finset E) (v : V) :
    0 ≤ degreeVec G F v := by
  rw [degreeVec_eq_sum_edgeIncidenceCount]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The set of degree sequences of all subgraphs `F ⊆ E` of `G` (`main.tex:237`). -/
def degreeSeqSet [DecidableEq V] (G : Combinatorics.Multigraph V E) : Set (V → ℤ) :=
  {x | ∃ F : Finset E, degreeVec G F = x}

theorem mem_degreeSeqSet_iff [DecidableEq V] (G : Combinatorics.Multigraph V E) (x : V → ℤ) :
    x ∈ degreeSeqSet G ↔ ∃ F : Finset E, degreeVec G F = x := Iff.rfl

/-- Signed degree difference `d_B - d_R` of a pair of edge subsets `(R, B)`. -/
def signedDeg [DecidableEq V] (G : Combinatorics.Multigraph V E) (R B : Finset E) : V → ℤ :=
  degreeVec G B - degreeVec G R

theorem signedDeg_eq [DecidableEq V] (G : Combinatorics.Multigraph V E) (R B : Finset E) :
    signedDeg G R B = degreeVec G B - degreeVec G R := by rfl

private theorem exists_inc_of_degreeVec_pos [DecidableEq V] (G : Combinatorics.Multigraph V E)
    {F : Finset E} {v : V} (h : 0 < degreeVec G F v) :
    ∃ e ∈ F, ∃ w : V, G.IsLink e v w := by
  have hex : ∃ e ∈ F, 0 < (G.edgeIncidenceCount v e : ℤ) := by
    by_contra hno
    push Not at hno
    have hle : degreeVec G F v ≤ 0 := by
      rw [degreeVec_eq_sum_edgeIncidenceCount]
      exact Finset.sum_nonpos hno
    omega
  obtain ⟨e, heF, hpos⟩ := hex
  have hinc : G.Inc e v := by
    rw [G.edgeIncidenceCount_def v e] at hpos
    by_contra hni
    have hnm : v ∉ G.ends e := fun hm ↦ hni (G.inc_iff.mpr hm)
    have hnl : G.ends e ≠ s(v, v) := fun hEq ↦ hnm (by rw [hEq]; simp)
    simp only [hnl, hnm, ↓reduceIte] at hpos
    omega
  obtain ⟨w, hw⟩ := (G.inc_iff_exists_isLink).mp hinc
  exact ⟨e, heF, w, hw⟩

private theorem l1Norm_drop_two_of_twoStep [Fintype V] [DecidableEq V]
    {d : V → ℤ} {u₀ cur : V} {s₀ ws : ℤ}
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hws : ws = 1 ∨ ws = -1)
    (hdu₀ : 0 < s₀ * d u₀)
    (hmatch : (cur ≠ u₀ ∧ 0 < ws * d cur) ∨ (cur = u₀ ∧ ws = s₀ ∧ 2 ≤ s₀ * d u₀)) :
    let p : V → ℤ := s₀ • charVec u₀ + ws • charVec cur
    l1Norm p = 2 ∧ l1Norm d = l1Norm (d - p) + 2 := by
  intro p
  rcases hmatch with ⟨hne, hdcur⟩ | ⟨hcu, rfl, hge2⟩
  · have hp2 : l1Norm p = 2 := by
      rw [l1Norm_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
      have hcur_er : cur ∈ (Finset.univ : Finset V).erase u₀ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ cur⟩
      rw [← Finset.add_sum_erase _ _ hcur_er]
      have h0 : ∑ v ∈ ((Finset.univ : Finset V).erase u₀).erase cur, (p v).natAbs = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hv1 : v ≠ cur := (Finset.mem_erase.mp hv).1
          have hv2 : v ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [p, hv1, hv2]
      have hpu : (p u₀).natAbs = 1 := by
        simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, ↓reduceIte,
          hne.symm, mul_one, mul_zero, add_zero]
        rcases hs₀ with rfl | rfl <;> decide
      have hpc : (p cur).natAbs = 1 := by
        simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, ↓reduceIte,
          hne, mul_one, mul_zero, zero_add]
        rcases hws with rfl | rfl <;> decide
      omega
    have hdrop : l1Norm d = l1Norm (d - p) + 2 := by
      rw [l1Norm_eq_sum, l1Norm_eq_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase Finset.univ (fun v ↦ ((d - p) v).natAbs) (Finset.mem_univ u₀)]
      have hcur_er : cur ∈ (Finset.univ : Finset V).erase u₀ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ cur⟩
      rw [← Finset.add_sum_erase _ _ hcur_er,
        ← Finset.add_sum_erase (Finset.univ.erase u₀) (fun v ↦ ((d - p) v).natAbs) hcur_er]
      have hrest : ∑ v ∈ ((Finset.univ : Finset V).erase u₀).erase cur, (d v).natAbs =
          ∑ v ∈ ((Finset.univ : Finset V).erase u₀).erase cur, ((d - p) v).natAbs :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hv1 : v ≠ cur := (Finset.mem_erase.mp hv).1
          have hv2 : v ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [p, hv1, hv2]
      have hu_eq : (d u₀).natAbs = ((d - p) u₀).natAbs + 1 := by
        simp only [p, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply,
          ↓reduceIte, hne.symm, mul_one, mul_zero, add_zero]
        rcases hs₀ with rfl | rfl <;> omega
      have hc_eq : (d cur).natAbs = ((d - p) cur).natAbs + 1 := by
        simp only [p, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply,
          ↓reduceIte, hne, mul_one, mul_zero, zero_add]
        rcases hws with rfl | rfl <;> omega
      omega
    exact ⟨hp2, hdrop⟩
  · subst cur
    have hp2 : l1Norm p = 2 := by
      rw [l1Norm_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
      have h0 : ∑ v ∈ (Finset.univ : Finset V).erase u₀, (p v).natAbs = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hv1 : v ≠ u₀ := (Finset.mem_erase.mp hv).1
          simp [p, hv1]
      have hpu : (p u₀).natAbs = 2 := by
        simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, ↓reduceIte, mul_one]
        rcases hs₀ with rfl | rfl <;> decide
      omega
    have hdrop : l1Norm d = l1Norm (d - p) + 2 := by
      rw [l1Norm_eq_sum, l1Norm_eq_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase Finset.univ (fun v ↦ ((d - p) v).natAbs) (Finset.mem_univ u₀)]
      have hrest : ∑ v ∈ (Finset.univ : Finset V).erase u₀, (d v).natAbs =
          ∑ v ∈ (Finset.univ : Finset V).erase u₀, ((d - p) v).natAbs :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hv1 : v ≠ u₀ := (Finset.mem_erase.mp hv).1
          simp [p, hv1]
      have hu_eq : (d u₀).natAbs = ((d - p) u₀).natAbs + 2 := by
        simp only [p, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply,
          ↓reduceIte, mul_one]
        rcases hs₀ with rfl | rfl <;> omega
      omega
    exact ⟨hp2, hdrop⟩

private theorem exists_alt_trail_or_cycle [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Combinatorics.Multigraph V E) (R B : Finset E)
    {u₀ : V} (hu₀ : signedDeg G R B u₀ ≠ 0) :
    (∃ Rp Bp : Finset E, Rp ⊆ R ∧ Bp ⊆ B ∧ (Rp.Nonempty ∨ Bp.Nonempty) ∧
        l1Norm (signedDeg G Rp Bp) = 2 ∧
        l1Norm (signedDeg G R B) = l1Norm (signedDeg G (R \ Rp) (B \ Bp)) + 2) ∨
    (∃ Rc Bc : Finset E, Rc ⊆ R ∧ Bc ⊆ B ∧ (Rc.Nonempty ∨ Bc.Nonempty) ∧
        signedDeg G Rc Bc = 0) := by
  let d := signedDeg G R B
  let s₀ : ℤ := if 0 < d u₀ then 1 else -1
  have hs₀ : s₀ = 1 ∨ s₀ = -1 := by dsimp only [s₀]; split_ifs <;> simp
  have hdu₀ : 0 < s₀ * d u₀ := by
    dsimp only [s₀]
    split_ifs with h
    · omega
    · have : d u₀ ≠ 0 := hu₀; omega
  have hwalk : ∀ k (uR uB : Finset E) (cur : V) (ws : ℤ),
      uR ⊆ R → uB ⊆ B → (uR.Nonempty ∨ uB.Nonempty) →
      (ws = 1 ∨ ws = -1) →
      (R.card + B.card) - (uR.card + uB.card) ≤ k →
      signedDeg G uR uB = s₀ • charVec u₀ + ws • charVec cur →
      (∃ Rp Bp : Finset E, Rp ⊆ R ∧ Bp ⊆ B ∧ (Rp.Nonempty ∨ Bp.Nonempty) ∧
          l1Norm (signedDeg G Rp Bp) = 2 ∧
          l1Norm d = l1Norm (signedDeg G (R \ Rp) (B \ Bp)) + 2) ∨
      (∃ Rc Bc : Finset E, Rc ⊆ R ∧ Bc ⊆ B ∧ (Rc.Nonempty ∨ Bc.Nonempty) ∧
          signedDeg G Rc Bc = 0) := by
    intro k
    induction k with
    | zero =>
      intro uR uB cur ws hR hB hne hws hle hsig
      have hcR := Finset.card_le_card hR
      have hcB := Finset.card_le_card hB
      have hReq : uR = R := Finset.eq_of_subset_of_card_le hR (by omega)
      have hBeq : uB = B := Finset.eq_of_subset_of_card_le hB (by omega)
      subst hReq; subst hBeq
      have hd_eq : d = s₀ • charVec u₀ + ws • charVec cur := hsig
      have hzero_rem : l1Norm (signedDeg G (uR \ uR) (uB \ uB)) = 0 := by
        rw [Finset.sdiff_self, Finset.sdiff_self]
        have h0 : signedDeg G ∅ ∅ = 0 := by simp [signedDeg]
        rw [h0, l1Norm_eq_sum]; simp
      by_cases hcu : cur = u₀
      · subst cur
        rcases hs₀ with hs1 | hs1 <;> rcases hws with hw1 | hw1
        · left
          have hge2 : 2 ≤ s₀ * d u₀ := by
            have hv := congrFun hd_eq u₀
            dsimp only [d] at hv ⊢
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_self, hs1, hw1] at hv
            rw [hs1]; omega
          have h2 := l1Norm_drop_two_of_twoStep (Or.inl hs1) (Or.inl hw1) hdu₀
            (Or.inr ⟨rfl, hs1 ▸ hw1, hge2⟩)
          refine ⟨uR, uB, Finset.Subset.rfl, Finset.Subset.rfl, hne, ?_, ?_⟩
          · rw [hsig]; exact h2.1
          · rw [hzero_rem, zero_add, hd_eq]; exact h2.1
        · exfalso
          have hv := congrFun hd_eq u₀
          simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_self, hs1, hw1] at hv
          omega
        · exfalso
          have hv := congrFun hd_eq u₀
          simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_self, hs1, hw1] at hv
          omega
        · left
          have hge2 : 2 ≤ s₀ * d u₀ := by
            have hv := congrFun hd_eq u₀
            dsimp only [d] at hv ⊢
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_self, hs1, hw1] at hv
            rw [hs1]; omega
          have h2 := l1Norm_drop_two_of_twoStep (Or.inr hs1) (Or.inr hw1) hdu₀
            (Or.inr ⟨rfl, hs1 ▸ hw1, hge2⟩)
          refine ⟨uR, uB, Finset.Subset.rfl, Finset.Subset.rfl, hne, ?_, ?_⟩
          · rw [hsig]; exact h2.1
          · rw [hzero_rem, zero_add, hd_eq]; exact h2.1
      · left
        have hdcur : 0 < ws * d cur := by
          have hv := congrFun hd_eq cur
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, ↓reduceIte,
            hcu, mul_one, mul_zero, zero_add] at hv
          rcases hws with rfl | rfl <;> omega
        have h2 := l1Norm_drop_two_of_twoStep hs₀ hws hdu₀ (Or.inl ⟨hcu, hdcur⟩)
        refine ⟨uR, uB, Finset.Subset.rfl, Finset.Subset.rfl, hne, ?_, ?_⟩
        · rw [hsig]; exact h2.1
        · rw [hzero_rem, zero_add, hd_eq]; exact h2.1
    | succ k ih =>
      intro uR uB cur ws hR hB hne hws hle hsig
      have hrem_eq : signedDeg G (R \ uR) (B \ uB) = d - signedDeg G uR uB := by
        ext v
        have h1 := congrFun (degreeVec_sdiff_add G hR) v
        have h2 := congrFun (degreeVec_sdiff_add G hB) v
        simp only [signedDeg, d, Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
        linarith
      by_cases hcyc : cur = u₀ ∧ ws = -s₀
      · right
        refine ⟨uR, uB, hR, hB, hne, ?_⟩
        rw [hsig, hcyc.1, hcyc.2]
        ext v; simp
      · by_cases hmatch : (cur ≠ u₀ ∧ 0 < ws * d cur) ∨ (cur = u₀ ∧ ws = s₀ ∧ 2 ≤ s₀ * d u₀)
        · left
          have h2 := l1Norm_drop_two_of_twoStep hs₀ hws hdu₀ hmatch
          refine ⟨uR, uB, hR, hB, hne, ?_, ?_⟩
          · rw [hsig]; exact h2.1
          · rw [hrem_eq, hsig]; exact h2.2
        · have hrem_sign : ws * signedDeg G (R \ uR) (B \ uB) cur < 0 := by
            rw [hrem_eq, Pi.sub_apply, hsig]
            by_cases hcu : cur = u₀
            · subst cur
              have hws_eq : ws = s₀ := by
                rcases hs₀ with hs1 | hs1 <;> rcases hws with hw1 | hw1 <;> simp_all
              subst hws_eq
              have hlt2 : ¬ 2 ≤ s₀ * d u₀ := fun h ↦ hmatch (Or.inr ⟨rfl, rfl, h⟩)
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, ↓reduceIte,
                mul_one]
              rcases hs₀ with hs1 | hs1 <;> [rw [hs1] at hdu₀ hlt2 ⊢; rw [hs1] at hdu₀ hlt2 ⊢]
              all_goals omega
            · have hle0 : ¬ 0 < ws * d cur := fun h ↦ hmatch (Or.inl ⟨hcu, h⟩)
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, ↓reduceIte,
                hcu, mul_one, mul_zero, zero_add]
              rcases hws with rfl | rfl <;> omega
          rcases hws with rfl | rfl
          · have hR_pos : 0 < degreeVec G (R \ uR) cur := by
              have hB_nn := degreeVec_nonneg G (B \ uB) cur
              simp only [signedDeg, Pi.sub_apply, one_mul] at hrem_sign; omega
            obtain ⟨e, he, next, hlink⟩ := exists_inc_of_degreeVec_pos G hR_pos
            have heR : e ∈ R := (Finset.mem_sdiff.mp he).1
            have he_nu : e ∉ uR := (Finset.mem_sdiff.mp he).2
            have hR' : insert e uR ⊆ R := Finset.insert_subset heR hR
            have hsig' : signedDeg G (insert e uR) uB =
                s₀ • charVec u₀ + (-1 : ℤ) • charVec next := by
              rw [signedDeg, degreeVec_insert G he_nu, degreeVec_singleton_of_isLink G hlink]
              ext v
              have hv := congrFun hsig v
              simp only [signedDeg, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                at hv ⊢
              linarith
            have hcard' : (insert e uR).card = uR.card + 1 := Finset.card_insert_of_notMem he_nu
            have hcR' := Finset.card_le_card hR'
            have hcB := Finset.card_le_card hB
            exact ih (insert e uR) uB next (-1) hR' hB (Or.inl (Finset.insert_nonempty e uR))
              (Or.inr rfl) (by omega) hsig'
          · have hB_pos : 0 < degreeVec G (B \ uB) cur := by
              have hR_nn := degreeVec_nonneg G (R \ uR) cur
              simp only [signedDeg, Pi.sub_apply, neg_one_mul] at hrem_sign; omega
            obtain ⟨e, he, next, hlink⟩ := exists_inc_of_degreeVec_pos G hB_pos
            have heB : e ∈ B := (Finset.mem_sdiff.mp he).1
            have he_nu : e ∉ uB := (Finset.mem_sdiff.mp he).2
            have hB' : insert e uB ⊆ B := Finset.insert_subset heB hB
            have hsig' : signedDeg G uR (insert e uB) =
                s₀ • charVec u₀ + (1 : ℤ) • charVec next := by
              rw [signedDeg, degreeVec_insert G he_nu, degreeVec_singleton_of_isLink G hlink]
              ext v
              have hv := congrFun hsig v
              simp only [signedDeg, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                at hv ⊢
              linarith
            have hcard' : (insert e uB).card = uB.card + 1 := Finset.card_insert_of_notMem he_nu
            have hcR := Finset.card_le_card hR
            have hcB' := Finset.card_le_card hB'
            exact ih uR (insert e uB) next 1 hR hB' (Or.inr (Finset.insert_nonempty e uB))
              (Or.inl rfl) (by omega) hsig'
  rcases hs₀ with hs1 | hs1
  · have hB_pos : 0 < degreeVec G B u₀ := by
      have hR_nn := degreeVec_nonneg G R u₀
      simp only [d, signedDeg, Pi.sub_apply, hs1, one_mul] at hdu₀; omega
    obtain ⟨e₁, he₁, v₁, hlink⟩ := exists_inc_of_degreeVec_pos G hB_pos
    have hsig₁ : signedDeg G ∅ {e₁} = s₀ • charVec u₀ + (1 : ℤ) • charVec v₁ := by
      rw [signedDeg, degreeVec_empty, sub_zero, degreeVec_singleton_of_isLink G hlink, hs1]
      ext v; simp
    exact hwalk (R.card + B.card) ∅ {e₁} v₁ 1 (Finset.empty_subset R)
      (Finset.singleton_subset_iff.mpr he₁) (Or.inr (Finset.singleton_nonempty e₁))
      (Or.inl rfl) (by omega) hsig₁
  · have hR_pos : 0 < degreeVec G R u₀ := by
      have hB_nn := degreeVec_nonneg G B u₀
      simp only [d, signedDeg, Pi.sub_apply, hs1, neg_one_mul] at hdu₀; omega
    obtain ⟨e₁, he₁, v₁, hlink⟩ := exists_inc_of_degreeVec_pos G hR_pos
    have hsig₁ : signedDeg G {e₁} ∅ = s₀ • charVec u₀ + (-1 : ℤ) • charVec v₁ := by
      rw [signedDeg, degreeVec_empty, zero_sub, degreeVec_singleton_of_isLink G hlink, hs1]
      ext v; simp; ring
    exact hwalk (R.card + B.card) {e₁} ∅ v₁ (-1) (Finset.singleton_subset_iff.mpr he₁)
      (Finset.empty_subset B) (Or.inl (Finset.singleton_nonempty e₁))
      (Or.inr rfl) (by omega) hsig₁

/-- Alternating path-and-cycle decomposition of a pair of edge subsets `(R, B)` in any finite
multigraph `G` (`main.tex:240-241, 1195-1196`): decomposes `(R, B)` into pairwise disjoint
alternating path pairs `(Rp i, Bp i)` whose signed degree changes form a `2`-step decomposition of
`d_B - d_R`, plus a balanced cycle remainder `(R₀, B₀)` with `d_{B₀} - d_{R₀} = 0`. -/
theorem exists_alternating_path_cycle_decomp [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Combinatorics.Multigraph V E) (R B : Finset E) :
    ∃ (ℓ : ℕ) (Rp Bp : Fin ℓ → Finset E) (R₀ B₀ : Finset E),
      (∀ i, Rp i ⊆ R) ∧ (∀ i, Bp i ⊆ B) ∧ R₀ ⊆ R ∧ B₀ ⊆ B ∧
      Pairwise (fun i j ↦ Disjoint (Rp i) (Rp j)) ∧
      Pairwise (fun i j ↦ Disjoint (Bp i) (Bp j)) ∧
      (∀ i, Disjoint (Rp i) R₀) ∧ (∀ i, Disjoint (Bp i) B₀) ∧
      (R₀ ∪ Finset.univ.biUnion Rp = R) ∧ (B₀ ∪ Finset.univ.biUnion Bp = B) ∧
      (signedDeg G R₀ B₀ = 0) ∧
      IsTwoStepDecomp 0 (signedDeg G R B) (fun i ↦ signedDeg G (Rp i) (Bp i)) := by
  have hind : ∀ n (R B : Finset E), R.card + B.card ≤ n →
      ∃ (ℓ : ℕ) (Rp Bp : Fin ℓ → Finset E) (R₀ B₀ : Finset E),
        (∀ i, Rp i ⊆ R) ∧ (∀ i, Bp i ⊆ B) ∧ R₀ ⊆ R ∧ B₀ ⊆ B ∧
        Pairwise (fun i j ↦ Disjoint (Rp i) (Rp j)) ∧
        Pairwise (fun i j ↦ Disjoint (Bp i) (Bp j)) ∧
        (∀ i, Disjoint (Rp i) R₀) ∧ (∀ i, Disjoint (Bp i) B₀) ∧
        (R₀ ∪ Finset.univ.biUnion Rp = R) ∧ (B₀ ∪ Finset.univ.biUnion Bp = B) ∧
        (signedDeg G R₀ B₀ = 0) ∧
        IsTwoStepDecomp 0 (signedDeg G R B) (fun i ↦ signedDeg G (Rp i) (Bp i)) := by
    intro n
    induction n with
    | zero =>
      intro R B hcard
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hR0; subst hB0
      refine ⟨0, Fin.elim0, Fin.elim0, ∅, ∅, fun i ↦ i.elim0, fun i ↦ i.elim0,
        Finset.Subset.rfl, Finset.Subset.rfl, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, by simp, by simp [signedDeg], ?_⟩
      rw [isTwoStepDecomp_iff]
      exact ⟨fun i ↦ i.elim0, by simp [signedDeg, l1Norm_eq_sum], by simp [signedDeg]⟩
    | succ n ih =>
      intro R B hcard
      by_cases h0 : signedDeg G R B = 0
      · refine ⟨0, Fin.elim0, Fin.elim0, R, B, fun i ↦ i.elim0, fun i ↦ i.elim0,
          Finset.Subset.rfl, Finset.Subset.rfl, fun i ↦ i.elim0, fun i ↦ i.elim0,
          fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, by simp, h0, ?_⟩
        rw [isTwoStepDecomp_iff]
        exact ⟨fun i ↦ i.elim0, by rw [h0, sub_zero]; simp [l1Norm_eq_sum],
          by rw [h0, sub_zero]; simp⟩
      · have hex : ∃ u₀ : V, signedDeg G R B u₀ ≠ 0 := by
          by_contra hno; push Not at hno; exact h0 (funext hno)
        obtain ⟨u₀, hu₀⟩ := hex
        rcases exists_alt_trail_or_cycle G R B hu₀ with
          ⟨P_R, P_B, hPR, hPB, hPne, hPl1, hdrop⟩ | ⟨C_R, C_B, hCR, hCB, hCne, hC0⟩
        · have hlt : (R \ P_R).card + (B \ P_B).card ≤ n := by
            have h1 := Finset.card_sdiff_add_card_eq_card hPR
            have h2 := Finset.card_sdiff_add_card_eq_card hPB
            rcases hPne with h | h <;>
              [have := Finset.card_pos.mpr h; have := Finset.card_pos.mpr h]
            all_goals omega
          obtain ⟨ℓ', Rp', Bp', R₀, B₀, hRp'sub, hBp'sub, hR₀sub, hB₀sub,
            hRp'disj, hBp'disj, hRp'0, hBp'0, hRcov, hBcov, h0eq, hdec'⟩ :=
            ih (R \ P_R) (B \ P_B) hlt
          let Rp : Fin (ℓ' + 1) → Finset E := Fin.cons P_R Rp'
          let Bp : Fin (ℓ' + 1) → Finset E := Fin.cons P_B Bp'
          have hsum_add : signedDeg G (R \ P_R) (B \ P_B) + signedDeg G P_R P_B =
              signedDeg G R B := by
            ext v
            have h1 := congrFun (degreeVec_sdiff_add G hPR) v
            have h2 := congrFun (degreeVec_sdiff_add G hPB) v
            simp only [signedDeg, Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢; linarith
          refine ⟨ℓ' + 1, Rp, Bp, R₀, B₀, ?_, ?_, hR₀sub.trans Finset.sdiff_subset,
            hB₀sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_, h0eq, ?_⟩
          · exact Fin.cases hPR fun k ↦ (hRp'sub k).trans Finset.sdiff_subset
          · exact Fin.cases hPB fun k ↦ (hBp'sub k).trans Finset.sdiff_subset
          · intro i j hij
            revert hij
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
              refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
            · exact absurd rfl hij
            · exact Finset.disjoint_of_subset_right (hRp'sub j') Finset.sdiff_disjoint.symm
            · exact Finset.disjoint_of_subset_left (hRp'sub i') Finset.sdiff_disjoint
            · exact hRp'disj fun h ↦ hij (congrArg Fin.succ h)
          · intro i j hij
            revert hij
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
              refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
            · exact absurd rfl hij
            · exact Finset.disjoint_of_subset_right (hBp'sub j') Finset.sdiff_disjoint.symm
            · exact Finset.disjoint_of_subset_left (hBp'sub i') Finset.sdiff_disjoint
            · exact hBp'disj fun h ↦ hij (congrArg Fin.succ h)
          · exact Fin.cases (Finset.disjoint_of_subset_right hR₀sub Finset.sdiff_disjoint.symm)
              hRp'0
          · exact Fin.cases (Finset.disjoint_of_subset_right hB₀sub Finset.sdiff_disjoint.symm)
              hBp'0
          · ext e
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Fin.exists_fin_succ, Rp, Fin.cons_zero, Fin.cons_succ]
            have he_cov : (e ∈ R₀ ∨ ∃ i, e ∈ Rp' i) ↔ e ∈ R \ P_R := by
              simpa [Finset.mem_union, Finset.mem_biUnion] using congrArg (e ∈ ·) hRcov
            simp only [Finset.mem_sdiff] at he_cov
            constructor
            · rintro (h | h | ⟨i, h⟩)
              · exact (hR₀sub.trans Finset.sdiff_subset) h
              · exact hPR h
              · exact ((hRp'sub i).trans Finset.sdiff_subset) h
            · intro heR
              by_cases heP : e ∈ P_R
              · exact Or.inr (Or.inl heP)
              · rcases he_cov.mpr ⟨heR, heP⟩ with h | ⟨i, h⟩
                · exact Or.inl h
                · exact Or.inr (Or.inr ⟨i, h⟩)
          · ext e
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Fin.exists_fin_succ, Bp, Fin.cons_zero, Fin.cons_succ]
            have he_cov : (e ∈ B₀ ∨ ∃ i, e ∈ Bp' i) ↔ e ∈ B \ P_B := by
              simpa [Finset.mem_union, Finset.mem_biUnion] using congrArg (e ∈ ·) hBcov
            simp only [Finset.mem_sdiff] at he_cov
            constructor
            · rintro (h | h | ⟨i, h⟩)
              · exact (hB₀sub.trans Finset.sdiff_subset) h
              · exact hPB h
              · exact ((hBp'sub i).trans Finset.sdiff_subset) h
            · intro heB
              by_cases heP : e ∈ P_B
              · exact Or.inr (Or.inl heP)
              · rcases he_cov.mpr ⟨heB, heP⟩ with h | ⟨i, h⟩
                · exact Or.inl h
                · exact Or.inr (Or.inr ⟨i, h⟩)
          · rw [isTwoStepDecomp_iff]
            refine ⟨Fin.cases hPl1 (fun k ↦ hdec'.norm_eq k), ?_, ?_⟩
            · have h2 := hdec'.l1Norm_eq
              rw [sub_zero] at h2 ⊢
              omega
            · rw [sub_zero, Fin.sum_univ_succ]
              simp only [Rp, Bp, Fin.cons_zero, Fin.cons_succ]
              have h3 := hdec'.sum_eq
              rw [sub_zero] at h3
              rw [← h3, add_comm, hsum_add]
        · have hlt : (R \ C_R).card + (B \ C_B).card ≤ n := by
            have h1 := Finset.card_sdiff_add_card_eq_card hCR
            have h2 := Finset.card_sdiff_add_card_eq_card hCB
            rcases hCne with h | h <;>
              [have := Finset.card_pos.mpr h; have := Finset.card_pos.mpr h]
            all_goals omega
          obtain ⟨ℓ', Rp', Bp', R₀', B₀', hRp'sub, hBp'sub, hR₀sub, hB₀sub,
            hRp'disj, hBp'disj, hRp'0, hBp'0, hRcov, hBcov, h0eq, hdec'⟩ :=
            ih (R \ C_R) (B \ C_B) hlt
          have hsig_eq : signedDeg G (R \ C_R) (B \ C_B) = signedDeg G R B := by
            ext v
            have h1 := congrFun (degreeVec_sdiff_add G hCR) v
            have h2 := congrFun (degreeVec_sdiff_add G hCB) v
            have h3 := congrFun hC0 v
            simp only [signedDeg, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
            linarith
          rw [hsig_eq] at hdec'
          have hdisj_R : Disjoint R₀' C_R :=
            Finset.disjoint_of_subset_left hR₀sub Finset.sdiff_disjoint
          have hdisj_B : Disjoint B₀' C_B :=
            Finset.disjoint_of_subset_left hB₀sub Finset.sdiff_disjoint
          refine ⟨ℓ', Rp', Bp', R₀' ∪ C_R, B₀' ∪ C_B,
            fun i ↦ (hRp'sub i).trans Finset.sdiff_subset,
            fun i ↦ (hBp'sub i).trans Finset.sdiff_subset,
            Finset.union_subset (hR₀sub.trans Finset.sdiff_subset) hCR,
            Finset.union_subset (hB₀sub.trans Finset.sdiff_subset) hCB,
            hRp'disj, hBp'disj,
            fun i ↦ Finset.disjoint_union_right.mpr
              ⟨hRp'0 i, Finset.disjoint_of_subset_left (hRp'sub i) Finset.sdiff_disjoint⟩,
            fun i ↦ Finset.disjoint_union_right.mpr
              ⟨hBp'0 i, Finset.disjoint_of_subset_left (hBp'sub i) Finset.sdiff_disjoint⟩,
            ?_, ?_, ?_, hdec'⟩
          · rw [Finset.union_right_comm, hRcov, Finset.sdiff_union_of_subset hCR]
          · rw [Finset.union_right_comm, hBcov, Finset.sdiff_union_of_subset hCB]
          · ext v
            simp only [signedDeg, degreeVec_union G hdisj_R, degreeVec_union G hdisj_B,
              Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
            have h1 := congrFun h0eq v
            have h2 := congrFun hC0 v
            simp only [signedDeg, Pi.sub_apply, Pi.zero_apply] at h1 h2
            linarith
  exact hind (R.card + B.card) R B le_rfl

/-- **Example 1.3 (`ex:02`, `main.tex:235-245`)**: The set of degree sequences of subgraphs of any
finite multigraph `G` satisfies `(SBO-JUMP)`. -/
theorem isSBOJumpSystem_degreeSeqSet [Fintype V] [DecidableEq V]
    (G : Combinatorics.Multigraph V E) :
    IsSBOJumpSystem (degreeSeqSet G) := by
  classical
  rw [isSBOJumpSystem_iff]
  refine ⟨⟨0, ∅, degreeVec_empty G⟩, ?_⟩
  rintro x ⟨M, rfl⟩ y ⟨N, rfl⟩
  obtain ⟨ℓ, Rp, Bp, _, _, hRpSub, hBpSub, _, _, hRpDisj, hBpDisj, _, _, _, _, _, hdec0⟩ :=
    exists_alternating_path_cycle_decomp G (M \ N) (N \ M)
  have hdec : IsTwoStepDecomp (degreeVec G M) (degreeVec G N)
      (fun i ↦ signedDeg G (Rp i) (Bp i)) := by
    rw [isTwoStepDecomp_iff] at hdec0 ⊢
    rw [signedDeg, ← degreeVec_symmDiff_sub G M N, sub_zero] at hdec0
    exact hdec0
  refine ⟨ℓ, fun i ↦ signedDeg G (Rp i) (Bp i), hdec, fun I ↦ ?_⟩
  let UR := I.biUnion Rp
  let UB := I.biUnion Bp
  have hUR_sub : UR ⊆ M :=
    Finset.biUnion_subset.mpr fun i _ ↦ (hRpSub i).trans Finset.sdiff_subset
  have hUB_disj : Disjoint M UB := Finset.disjoint_right.mpr fun e he ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_sdiff.mp (hBpSub i hi)).2
  have hdisj : Disjoint (M \ UR) UB := Finset.disjoint_of_subset_left Finset.sdiff_subset hUB_disj
  refine ⟨(M \ UR) ∪ UB, ?_⟩
  rw [degreeVec_union G hdisj]
  have hsum_R : degreeVec G UR = ∑ i ∈ I, degreeVec G (Rp i) := by
    ext v
    simp only [degreeVec, Finset.sum_apply, UR]
    exact Finset.sum_biUnion fun i _ j _ hij ↦ hRpDisj hij
  have hsum_B : degreeVec G UB = ∑ i ∈ I, degreeVec G (Bp i) := by
    ext v
    simp only [degreeVec, Finset.sum_apply, UB]
    exact Finset.sum_biUnion fun i _ j _ hij ↦ hBpDisj hij
  ext v
  have hsdiff := congrFun (degreeVec_sdiff_add G hUR_sub) v
  have hRv := congrFun hsum_R v
  have hBv := congrFun hsum_B v
  simp only [Pi.add_apply, Finset.sum_apply, signedDeg, Pi.sub_apply, Finset.sum_sub_distrib]
    at hsdiff hRv hBv ⊢
  linarith

/-- Specialization of **Example 1.3 (`ex:02`, `main.tex:235-245`)** to Mathlib's `SimpleGraph V`
via `Combinatorics.Multigraph.ofSimpleGraph`. -/
theorem isSBOJumpSystem_simpleGraph_degreeSeqSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    IsSBOJumpSystem (degreeSeqSet (Combinatorics.Multigraph.ofSimpleGraph G)) :=
  isSBOJumpSystem_degreeSeqSet (Combinatorics.Multigraph.ofSimpleGraph G)

end Example3

end Papers.arxiv_2209_00779
