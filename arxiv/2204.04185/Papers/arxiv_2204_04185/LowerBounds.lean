module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.Graphs
public import Papers.arxiv_2204_04185.TeleCompilation

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Routing Lower Bounds: Vertex-Expansion Cut Bound and Diameter Bound

Formalizes Section 3 lower bounds of *Quantum Routing with Teleportation* (`arXiv:2204.04185`)
together with the sharpened form of Lemma 6.1 and the counterexample to the literal statement of
Lemma 6.1 (`main.tex` L629–631):

* **Theorem 3.2 (`cut_bound`)**: `2 / c(G) - 1 ≤ rt_LOCC(G) ≤ rt_tele(G) ≤ rt_swap(G)`, proved
  directly on genuine adaptive Hilbert-space `LOCCProtocol`s via the Choi–Jamiołkowski cut-matrix
  Schmidt rank across the two concentric cuts `X` and `X ∪ δ X`.
* **Theorem 3.3 (`diam_bound`)**: `diam(G) ≤ rt_swap(G)`.
* **Lemma 6.1 (sharpened repair & counterexample)**: proves
  `max (2 / c(G) - 1) (diam(G)) ≤ rt_swap(G)` and refutes the literal inequality
  `max (2 / c(G)) (diam(G)) ≤ rt_swap(G)` on `K₂` (`c(K₂) = 1`, `diam(K₂) = 1`, `rt_swap(K₂) = 1`).
* **Three-vertex lower bound**: `2 ≤ rt_LOCC(G)` for every connected graph on `N ≥ 3` vertices.

## Main results

* `Papers.arxiv_2204_04185.two_cut_lower_bound`: two-cut crossing bound for any `S`, `π`, and
  adaptive `LOCCProtocol`.
* `Papers.arxiv_2204_04185.two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime`:
  Theorem 3.2 (`cut_bound`).
* `Papers.arxiv_2204_04185.diam_le_worstSwapRoutingTime`: Theorem 3.3 (`diam_bound`).
* `Papers.arxiv_2204_04185.max_cut_diam_le_worstSwapRoutingTime`,
  `lemma_6_1_literal_counterexample`: repaired Lemma 6.1 and `K₂` counterexample.
* `Papers.arxiv_2204_04185.two_le_worstLOCCRoutingTime_of_three_le_card`: `2 ≤ rt_LOCC(G)` for
  `N ≥ 3`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph
open scoped Matrix

/-! ### 1. Cut-matrix Schmidt rank for adaptive LOCC protocols -/

section CutRank

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- Combine two half-register assignments on `S` and `Sᶜ` into a full `Reg V a`. -/
private def combineReg (S : Finset V) (yA : {v : V // v ∈ S} → LocalBasis a)
    (yB : {v : V // v ∈ Sᶜ} → LocalBasis a) : Reg V a :=
  fun v ↦ if h : v ∈ S then yA ⟨v, h⟩ else yB ⟨v, Finset.mem_compl.mpr h⟩

/-- Combine two half-data assignments on `S` and `Sᶜ` into a full `V → Bool`. -/
private def combineData (S : Finset V) (xA : {v : V // v ∈ S} → Bool)
    (xB : {v : V // v ∈ Sᶜ} → Bool) : V → Bool :=
  fun v ↦ if h : v ∈ S then xA ⟨v, h⟩ else xB ⟨v, Finset.mem_compl.mpr h⟩

/-- Equivalence splitting `Reg V a` across the bipartition `(S, Sᶜ)`. -/
private def regSplitEquiv (S : Finset V) :
    (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → LocalBasis a)) ≃ Reg V a where
  toFun p := combineReg S p.1 p.2
  invFun y := (fun v ↦ y v.1, fun v ↦ y v.1)
  left_inv p := by
    ext v k
    · simp [combineReg, v.2]
    · have hv : v.1 ∉ S := Finset.mem_compl.mp v.2
      simp [combineReg, hv]
  right_inv y := by
    funext v k
    by_cases h : v ∈ S <;> simp [combineReg, h]

/-- Choi–Jamiołkowski cut matrix of `M : Matrix (Reg V a) (V → Bool) ℂ` across bipartition
`(S, Sᶜ)`. -/
private def cutMatrix (S : Finset V) (M : Matrix (Reg V a) (V → Bool) ℂ) :
    Matrix (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool))
      (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool)) ℂ :=
  Matrix.of fun r c ↦ M (combineReg S r.1 c.1) (combineData S r.2 c.2)

private theorem rank_sum_le {ι m n : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n ℂ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem cutMatrix_embedZero_rank_le_one (S : Finset V) :
    (cutMatrix (a := a) S (LOCCProtocol.embedZero V a)).rank ≤ 1 := by
  let u : (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool)) → ℂ := fun r ↦
    if (∀ v : {v : V // v ∈ S}, r.1 v 0 = r.2 v) ∧
       (∀ v : {v : V // v ∈ S}, ∀ k : Fin a, r.1 v k.succ = false) then 1 else 0
  let w : (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool)) → ℂ := fun c ↦
    if (∀ v : {v : V // v ∈ Sᶜ}, c.1 v 0 = c.2 v) ∧
       (∀ v : {v : V // v ∈ Sᶜ}, ∀ k : Fin a, c.1 v k.succ = false) then 1 else 0
  let U : Matrix _ Unit ℂ := Matrix.of fun r _ ↦ u r
  let W : Matrix Unit _ ℂ := Matrix.of fun _ c ↦ w c
  have hfac : cutMatrix (a := a) S (LOCCProtocol.embedZero V a) = U * W := by
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_unique]
    change LOCCProtocol.embedZero V a (combineReg S r.1 c.1) (combineData S r.2 c.2) = u r * w c
    rw [LOCCProtocol.embedZero_apply]
    have hiff :
        ((∀ v : V, combineReg S r.1 c.1 v 0 = combineData S r.2 c.2 v) ∧
          ∀ v : V, ∀ k : Fin a, combineReg S r.1 c.1 v k.succ = false) ↔
        (((∀ v : {v : V // v ∈ S}, r.1 v 0 = r.2 v) ∧
            ∀ v : {v : V // v ∈ S}, ∀ k : Fin a, r.1 v k.succ = false) ∧
         ((∀ v : {v : V // v ∈ Sᶜ}, c.1 v 0 = c.2 v) ∧
            ∀ v : {v : V // v ∈ Sᶜ}, ∀ k : Fin a, c.1 v k.succ = false)) := by
      constructor
      · rintro ⟨h0, ha⟩
        refine ⟨⟨fun v ↦ by simpa [combineReg, combineData, v.2] using h0 v.1,
            fun v k ↦ by simpa [combineReg, v.2] using ha v.1 k⟩,
          ⟨fun v ↦ by
              have hv : v.1 ∉ S := Finset.mem_compl.mp v.2
              simpa [combineReg, combineData, hv] using h0 v.1,
            fun v k ↦ by
              have hv : v.1 ∉ S := Finset.mem_compl.mp v.2
              simpa [combineReg, hv] using ha v.1 k⟩⟩
      · rintro ⟨⟨hA0, hAa⟩, ⟨hB0, hBa⟩⟩
        refine ⟨fun v ↦ ?_, fun v k ↦ ?_⟩
        · by_cases hv : v ∈ S
          · simpa [combineReg, combineData, hv] using hA0 ⟨v, hv⟩
          · simpa [combineReg, combineData, hv] using hB0 ⟨v, Finset.mem_compl.mpr hv⟩
        · by_cases hv : v ∈ S
          · simpa [combineReg, hv] using hAa ⟨v, hv⟩ k
          · simpa [combineReg, hv] using hBa ⟨v, Finset.mem_compl.mpr hv⟩ k
    simp only [u, w]
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    · ring
    · exact (h3 (hiff.mp h1).2).elim
    · exact (h2 (hiff.mp h1).1).elim
    · exact (h2 (hiff.mp h1).1).elim
    · exact (h1 (hiff.mpr ⟨h2, h3⟩)).elim
    · simp
    · simp
    · simp
  rw [hfac]
  exact (Matrix.rank_mul_le_left U W).trans (by simpa using Matrix.rank_le_card_width U)

private theorem cutMatrix_vertexTensor_mul_rank_le (S : Finset V)
    (K : V → Matrix (LocalBasis a) (LocalBasis a) ℂ) (M : Matrix (Reg V a) (V → Bool) ℂ) :
    (cutMatrix S (vertexTensorMatrix K * M)).rank ≤ (cutMatrix S M).rank := by
  let L : Matrix (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool))
      (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool)) ℂ :=
    Matrix.of fun r r' ↦ if r.2 = r'.2 then ∏ v : {v : V // v ∈ S}, K v.1 (r.1 v) (r'.1 v) else 0
  let R : Matrix (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool))
      (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool)) ℂ :=
    Matrix.of fun c' c ↦ if c'.2 = c.2 then ∏ v : {v : V // v ∈ Sᶜ}, K v.1 (c.1 v) (c'.1 v) else 0
  have hfac : cutMatrix S (vertexTensorMatrix K * M) = L * cutMatrix S M * R := by
    ext r c
    change (vertexTensorMatrix K * M) (combineReg S r.1 c.1) (combineData S r.2 c.2) = _
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp (regSplitEquiv S), Fintype.sum_prod_type]
    have hRHS :
        ∑ c' : ({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool),
            (L * cutMatrix S M) r c' * R c' c =
          ∑ zA : {v : V // v ∈ S} → LocalBasis a, ∑ zB : {v : V // v ∈ Sᶜ} → LocalBasis a,
            (∏ v : {v : V // v ∈ S}, K v.1 (r.1 v) (zA v)) *
              (∏ v : {v : V // v ∈ Sᶜ}, K v.1 (c.1 v) (zB v)) *
              M (combineReg S zA zB) (combineData S r.2 c.2) := by
      rw [Fintype.sum_prod_type]
      have hcol : ∀ zB : {v : V // v ∈ Sᶜ} → LocalBasis a,
          ∑ xB' : {v : V // v ∈ Sᶜ} → Bool, (L * cutMatrix S M) r (zB, xB') * R (zB, xB') c =
            (L * cutMatrix S M) r (zB, c.2) *
              ∏ v : {v : V // v ∈ Sᶜ}, K v.1 (c.1 v) (zB v) := by
        intro zB
        rw [Finset.sum_eq_single c.2]
        · simp [R]
        · intro xB' _ hne; simp [R, hne]
        · simp
      simp_rw [hcol]
      have hrow : ∀ zB : {v : V // v ∈ Sᶜ} → LocalBasis a,
          (L * cutMatrix S M) r (zB, c.2) =
            ∑ zA : {v : V // v ∈ S} → LocalBasis a,
              (∏ v : {v : V // v ∈ S}, K v.1 (r.1 v) (zA v)) *
                M (combineReg S zA zB) (combineData S r.2 c.2) := by
        intro zB
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun zA _ ↦ ?_
        rw [Finset.sum_eq_single r.2]
        · simp [L, cutMatrix]
        · intro xA' _ hne; simp [L, Ne.symm hne]
        · simp
      simp_rw [hrow, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zA _ ↦ Finset.sum_congr rfl fun zB _ ↦ ?_
      ring
    rw [hRHS]
    refine Finset.sum_congr rfl fun zA _ ↦ Finset.sum_congr rfl fun zB _ ↦ ?_
    congr 1
    rw [vertexTensorMatrix_apply]
    change ∏ v : V, K v (combineReg S r.1 c.1 v) (combineReg S zA zB v) = _
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun v _ ↦ by simp [combineReg, v.2]
    · rw [← Finset.prod_coe_sort Sᶜ]
      refine Finset.prod_congr rfl fun v _ ↦ by
        have hv : v.1 ∉ S := Finset.mem_compl.mp v.2
        simp [combineReg, hv]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Predicate indicating that an edge gate `g` crosses the bipartition `(S, Sᶜ)`. -/
def EdgeGate.crosses (S : Finset V) (g : EdgeGate G) : Prop :=
  (g.u ∈ S ∧ g.v ∉ S) ∨ (g.u ∉ S ∧ g.v ∈ S)

instance instDecidableEdgeGateCrosses (S : Finset V) (g : EdgeGate G) :
    Decidable (g.crosses S) :=
  inferInstanceAs (Decidable ((g.u ∈ S ∧ g.v ∉ S) ∨ (g.u ∉ S ∧ g.v ∈ S)))

private theorem cutMatrix_edgeGate_nonCrossing_rank_le (S : Finset V) (g : EdgeGate G)
    (hnc : ¬g.crosses S) (M : Matrix (Reg V a) (V → Bool) ℂ) :
    (cutMatrix S (g.toMatrix a * M)).rank ≤ (cutMatrix S M).rank := by
  have hsame : (g.u ∈ S ∧ g.v ∈ S) ∨ (g.u ∉ S ∧ g.v ∉ S) := by
    by_cases hu : g.u ∈ S <;> by_cases hv : g.v ∈ S
    · exact Or.inl ⟨hu, hv⟩
    · exact (hnc (Or.inl ⟨hu, hv⟩)).elim
    · exact (hnc (Or.inr ⟨hu, hv⟩)).elim
    · exact Or.inr ⟨hu, hv⟩
  rcases hsame with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · -- Both endpoints inside `S`: acts strictly on row index `r.1`
    let uS : {v : V // v ∈ S} := ⟨g.u, hu⟩
    let vS : {v : V // v ∈ S} := ⟨g.v, hv⟩
    let updA (yA : {v : V // v ∈ S} → LocalBasis a) (p : Bool × Bool) :
        {v : V // v ∈ S} → LocalBasis a :=
      fun w k ↦ if w = uS ∧ k = 0 then p.1 else if w = vS ∧ k = 0 then p.2 else yA w k
    have hupd_eq : ∀ yA yB p,
        updatePair g (combineReg S yA yB) p = combineReg S (updA yA p) yB := by
      intro yA yB p
      funext w k
      by_cases hw : w ∈ S
      · by_cases h1 : w = g.u ∧ k = 0
        · rcases h1 with ⟨rfl, rfl⟩
          rw [updatePair_u]
          simp [combineReg, updA, hu, uS]
        · by_cases h2 : w = g.v ∧ k = 0
          · rcases h2 with ⟨rfl, rfl⟩
            have hvu : vS ≠ uS := fun h ↦ g.adj.ne.symm (congrArg Subtype.val h)
            rw [updatePair_v]
            have hv_eq : (⟨g.v, hw⟩ : {v : V // v ∈ S}) = vS := rfl
            simp [combineReg, updA, hv, hv_eq, hvu]
          · have h1' : ¬(⟨w, hw⟩ = uS ∧ k = 0) := fun ⟨ha, hb⟩ ↦ h1 ⟨congrArg Subtype.val ha, hb⟩
            have h2' : ¬(⟨w, hw⟩ = vS ∧ k = 0) := fun ⟨ha, hb⟩ ↦ h2 ⟨congrArg Subtype.val ha, hb⟩
            have hnot : ¬((w = g.u ∨ w = g.v) ∧ k = 0) := by
              rintro ⟨rfl | rfl, rfl⟩
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, rfl⟩
            rw [updatePair_other g _ p hnot]
            simp [combineReg, updA, hw, h1', h2']
      · have hnot : ¬((w = g.u ∨ w = g.v) ∧ k = 0) := by
          rintro ⟨rfl | rfl, _⟩
          · exact hw hu
          · exact hw hv
        rw [updatePair_other g _ p hnot]
        simp [combineReg, hw]
    let L : Matrix (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool))
        (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool)) ℂ :=
      Matrix.of fun r r' ↦
        if r.2 = r'.2 ∧ ∀ w : {v : V // v ∈ S}, ∀ k : Fin (a + 1),
            ¬((w = uS ∨ w = vS) ∧ k = 0) → r.1 w k = r'.1 w k then
          (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ)
            (r.1 uS 0, r.1 vS 0) (r'.1 uS 0, r'.1 vS 0)
        else 0
    have hfac : cutMatrix S (g.toMatrix a * M) = L * cutMatrix S M := by
      ext r c
      change (g.toMatrix a * M) (combineReg S r.1 c.1) (combineData S r.2 c.2) = _
      rw [edgeGate_toMatrix_mul_apply, Matrix.mul_apply]
      conv_rhs => rw [Fintype.sum_prod_type]
      simp_rw [hupd_eq]
      have hcol : ∀ zA : {v : V // v ∈ S} → LocalBasis a,
          ∑ xA' : {v : V // v ∈ S} → Bool, L r (zA, xA') * cutMatrix S M (zA, xA') c =
            L r (zA, r.2) * M (combineReg S zA c.1) (combineData S r.2 c.2) := by
        intro zA
        rw [Finset.sum_eq_single r.2]
        · rfl
        · intro xA' _ hne; simp [L, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hcol]
      let T : Finset ({v : V // v ∈ S} → LocalBasis a) := Finset.univ.image (updA r.1)
      have hupd_inj : Function.Injective (updA r.1) := by
        intro p q hpq
        have h1 : p.1 = q.1 := by
          have := congrFun (congrFun hpq uS) 0; simpa [updA] using this
        have h2 : p.2 = q.2 := by
          have hvu : vS ≠ uS := fun h ↦ g.adj.ne.symm (congrArg Subtype.val h)
          have := congrFun (congrFun hpq vS) 0; simpa [updA, hvu] using this
        exact Prod.ext h1 h2
      have hzero : ∀ zA ∈ Finset.univ, zA ∉ T →
          L r (zA, r.2) * M (combineReg S zA c.1) (combineData S r.2 c.2) = 0 := by
        intro zA _ hzT
        have hnot : ¬∀ w : {v : V // v ∈ S}, ∀ k : Fin (a + 1),
            ¬((w = uS ∨ w = vS) ∧ k = 0) → r.1 w k = zA w k := by
          intro hall
          apply hzT
          rw [Finset.mem_image]
          refine ⟨(zA uS 0, zA vS 0), Finset.mem_univ _, ?_⟩
          funext w k
          by_cases h1 : w = uS ∧ k = 0
          · rcases h1 with ⟨rfl, rfl⟩; simp [updA]
          · by_cases h2 : w = vS ∧ k = 0
            · rcases h2 with ⟨rfl, rfl⟩
              have hvu : vS ≠ uS := fun h ↦ g.adj.ne.symm (congrArg Subtype.val h)
              simp [updA, hvu]
            · have hnot' : ¬((w = uS ∨ w = vS) ∧ k = 0) := by
                rintro ⟨rfl | rfl, rfl⟩ <;> tauto
              simp [updA, h1, h2, hall w k hnot']
        simp only [L, Matrix.of_apply]
        split_ifs with hc
        · exact (hnot hc.2).elim
        · exact zero_mul _
      rw [← Finset.sum_subset (Finset.subset_univ T) hzero,
        Finset.sum_image (fun p _ q _ h ↦ hupd_inj h)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hvu : vS ≠ uS := fun h ↦ g.adj.ne.symm (congrArg Subtype.val h)
      have hcond : ∀ w : {v : V // v ∈ S}, ∀ k : Fin (a + 1),
          ¬((w = uS ∨ w = vS) ∧ k = 0) → r.1 w k = updA r.1 p w k := by
        intro w k hnot
        have h1 : ¬(w = uS ∧ k = 0) := fun ⟨a1, b1⟩ ↦ hnot ⟨Or.inl a1, b1⟩
        have h2 : ¬(w = vS ∧ k = 0) := fun ⟨a2, b2⟩ ↦ hnot ⟨Or.inr a2, b2⟩
        simp [updA, h1, h2]
      simp only [L, Matrix.of_apply, combineReg, hu, hv, ↓reduceDIte]
      split_ifs with hc
      · simp [updA, hvu, uS, vS]
      · exact (hc ⟨trivial, hcond⟩).elim
    rw [hfac]
    exact Matrix.rank_mul_le_right L (cutMatrix S M)
  · -- Both endpoints outside `S`: acts strictly on column index `c.1`
    let uB : {v : V // v ∈ Sᶜ} := ⟨g.u, Finset.mem_compl.mpr hu⟩
    let vB : {v : V // v ∈ Sᶜ} := ⟨g.v, Finset.mem_compl.mpr hv⟩
    let updB (yB : {v : V // v ∈ Sᶜ} → LocalBasis a) (p : Bool × Bool) :
        {v : V // v ∈ Sᶜ} → LocalBasis a :=
      fun w k ↦ if w = uB ∧ k = 0 then p.1 else if w = vB ∧ k = 0 then p.2 else yB w k
    have hupd_eq : ∀ yA yB p,
        updatePair g (combineReg S yA yB) p = combineReg S yA (updB yB p) := by
      intro yA yB p
      funext w k
      by_cases hw : w ∈ S
      · have hnot : ¬((w = g.u ∨ w = g.v) ∧ k = 0) := by
          rintro ⟨rfl | rfl, _⟩
          · exact hu hw
          · exact hv hw
        rw [updatePair_other g _ p hnot]
        simp [combineReg, hw]
      · by_cases h1 : w = g.u ∧ k = 0
        · rcases h1 with ⟨rfl, rfl⟩
          rw [updatePair_u]
          simp [combineReg, updB, hu, uB]
        · by_cases h2 : w = g.v ∧ k = 0
          · rcases h2 with ⟨rfl, rfl⟩
            have hvu : vB ≠ uB := fun h ↦ g.adj.ne.symm (congrArg Subtype.val h)
            rw [updatePair_v]
            have hv_eq : (⟨g.v, Finset.mem_compl.mpr hw⟩ : {v : V // v ∈ Sᶜ}) = vB := rfl
            simp [combineReg, updB, hv, hv_eq, hvu]
          · have h1' : ¬(⟨w, Finset.mem_compl.mpr hw⟩ = uB ∧ k = 0) :=
              fun ⟨ha, hb⟩ ↦ h1 ⟨congrArg Subtype.val ha, hb⟩
            have h2' : ¬(⟨w, Finset.mem_compl.mpr hw⟩ = vB ∧ k = 0) :=
              fun ⟨ha, hb⟩ ↦ h2 ⟨congrArg Subtype.val ha, hb⟩
            have hnot : ¬((w = g.u ∨ w = g.v) ∧ k = 0) := by
              rintro ⟨rfl | rfl, rfl⟩
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, rfl⟩
            rw [updatePair_other g _ p hnot]
            simp [combineReg, updB, hw, h1', h2']
    let R : Matrix (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool))
        (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool)) ℂ :=
      Matrix.of fun c' c ↦
        if c'.2 = c.2 ∧ ∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
            ¬((w = uB ∨ w = vB) ∧ k = 0) → c.1 w k = c'.1 w k then
          (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ)
            (c.1 uB 0, c.1 vB 0) (c'.1 uB 0, c'.1 vB 0)
        else 0
    have hfac : cutMatrix S (g.toMatrix a * M) = cutMatrix S M * R := by
      ext r c
      change (g.toMatrix a * M) (combineReg S r.1 c.1) (combineData S r.2 c.2) = _
      rw [edgeGate_toMatrix_mul_apply, Matrix.mul_apply]
      conv_rhs => rw [Fintype.sum_prod_type]
      simp_rw [hupd_eq]
      have hrow : ∀ zB : {v : V // v ∈ Sᶜ} → LocalBasis a,
          ∑ xB' : {v : V // v ∈ Sᶜ} → Bool, cutMatrix S M r (zB, xB') * R (zB, xB') c =
            M (combineReg S r.1 zB) (combineData S r.2 c.2) * R (zB, c.2) c := by
        intro zB
        rw [Finset.sum_eq_single c.2]
        · rfl
        · intro xB' _ hne; simp [R, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hrow]
      let T : Finset ({v : V // v ∈ Sᶜ} → LocalBasis a) := Finset.univ.image (updB c.1)
      have hupd_inj : Function.Injective (updB c.1) := by
        intro p q hpq
        have h1 : p.1 = q.1 := by
          have := congrFun (congrFun hpq uB) 0; simpa [updB] using this
        have h2 : p.2 = q.2 := by
          have hvu : vB ≠ uB := fun h ↦ g.adj.ne.symm (congrArg Subtype.val h)
          have := congrFun (congrFun hpq vB) 0; simpa [updB, hvu] using this
        exact Prod.ext h1 h2
      have hzero : ∀ zB ∈ Finset.univ, zB ∉ T →
          M (combineReg S r.1 zB) (combineData S r.2 c.2) * R (zB, c.2) c = 0 := by
        intro zB _ hzT
        have hnot : ¬∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
            ¬((w = uB ∨ w = vB) ∧ k = 0) → c.1 w k = zB w k := by
          intro hall
          apply hzT
          rw [Finset.mem_image]
          refine ⟨(zB uB 0, zB vB 0), Finset.mem_univ _, ?_⟩
          funext w k
          by_cases h1 : w = uB ∧ k = 0
          · rcases h1 with ⟨rfl, rfl⟩; simp [updB]
          · by_cases h2 : w = vB ∧ k = 0
            · rcases h2 with ⟨rfl, rfl⟩
              have hvu : vB ≠ uB := fun h ↦ g.adj.ne.symm (congrArg Subtype.val h)
              simp [updB, hvu]
            · have hnot' : ¬((w = uB ∨ w = vB) ∧ k = 0) := by
                rintro ⟨rfl | rfl, rfl⟩ <;> tauto
              simp [updB, h1, h2, hall w k hnot']
        simp only [R, Matrix.of_apply]
        split_ifs with hc
        · exact (hnot hc.2).elim
        · exact mul_zero _
      rw [← Finset.sum_subset (Finset.subset_univ T) hzero,
        Finset.sum_image (fun p _ q _ h ↦ hupd_inj h)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hvu : vB ≠ uB := fun h ↦ g.adj.ne.symm (congrArg Subtype.val h)
      have hcond : ∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
          ¬((w = uB ∨ w = vB) ∧ k = 0) → c.1 w k = updB c.1 p w k := by
        intro w k hnot
        have h1 : ¬(w = uB ∧ k = 0) := fun ⟨a1, b1⟩ ↦ hnot ⟨Or.inl a1, b1⟩
        have h2 : ¬(w = vB ∧ k = 0) := fun ⟨a2, b2⟩ ↦ hnot ⟨Or.inr a2, b2⟩
        simp [updB, h1, h2]
      simp only [R, Matrix.of_apply, combineReg, hu, hv, ↓reduceDIte]
      split_ifs with hc
      · simp [updB, hvu, uB, vB, mul_comm]
      · exact (hc ⟨trivial, hcond⟩).elim
    rw [hfac]
    exact Matrix.rank_mul_le_left (cutMatrix S M) R

private def upd1 {ι : Type*} [DecidableEq ι] {a : ℕ} (y : ι → LocalBasis a) (w₀ : ι) (b : Bool) :
    ι → LocalBasis a :=
  fun w k ↦ if w = w₀ ∧ k = 0 then b else y w k

private theorem upd1_inj {ι : Type*} [DecidableEq ι] {a : ℕ} (y : ι → LocalBasis a) (w₀ : ι) :
    Function.Injective (upd1 y w₀) := by
  intro b₁ b₂ h
  have := congrFun (congrFun h w₀) 0
  simpa [upd1] using this

private theorem cutMatrix_edgeGate_crossing_rank_le (S : Finset V) (g : EdgeGate G)
    (hc : g.crosses S) (M : Matrix (Reg V a) (V → Bool) ℂ) :
    (cutMatrix S (g.toMatrix a * M)).rank ≤ 4 * (cutMatrix S M).rank := by
  rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · -- `g.u ∈ S`, `g.v ∉ S`: decompose into 4 rank-preserving terms indexed by `α : Bool × Bool`
    let uA : {v : V // v ∈ S} := ⟨g.u, hu⟩
    let vB : {v : V // v ∈ Sᶜ} := ⟨g.v, Finset.mem_compl.mpr hv⟩
    let L (α : Bool × Bool) :
        Matrix (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool))
          (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool)) ℂ :=
      Matrix.of fun r r' ↦
        if r.2 = r'.2 ∧ r.1 uA 0 = α.1 ∧ r'.1 = upd1 r.1 uA α.2 then 1 else 0
    let R (α : Bool × Bool) :
        Matrix (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool))
          (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool)) ℂ :=
      Matrix.of fun c' c ↦
        if c'.2 = c.2 ∧ ∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
            ¬(w = vB ∧ k = 0) → c.1 w k = c'.1 w k then
          (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) (α.1, c.1 vB 0) (α.2, c'.1 vB 0)
        else 0
    have hsum : cutMatrix S (g.toMatrix a * M) = ∑ α : Bool × Bool, L α * cutMatrix S M * R α := by
      ext r c
      rw [Matrix.sum_apply]
      change (g.toMatrix a * M) (combineReg S r.1 c.1) (combineData S r.2 c.2) = _
      rw [edgeGate_toMatrix_mul_apply]
      have hterm : ∀ α : Bool × Bool,
          (L α * cutMatrix S M * R α) r c =
            if r.1 uA 0 = α.1 then
              ∑ b₂ : Bool,
                (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) (α.1, c.1 vB 0) (α.2, b₂) *
                  M (combineReg S (upd1 r.1 uA α.2) (upd1 c.1 vB b₂)) (combineData S r.2 c.2)
            else 0 := by
        intro α
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hcol : ∀ zB : {v : V // v ∈ Sᶜ} → LocalBasis a,
            ∑ xB' : {v : V // v ∈ Sᶜ} → Bool,
                (L α * cutMatrix S M) r (zB, xB') * R α (zB, xB') c =
              (L α * cutMatrix S M) r (zB, c.2) * R α (zB, c.2) c := by
          intro zB
          rw [Finset.sum_eq_single c.2]
          · intro xB' _ hne; simp [R, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hcol]
        have hrow : ∀ zB : {v : V // v ∈ Sᶜ} → LocalBasis a,
            (L α * cutMatrix S M) r (zB, c.2) =
              if r.1 uA 0 = α.1 then
                M (combineReg S (upd1 r.1 uA α.2) zB) (combineData S r.2 c.2)
              else 0 := by
          intro zB
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single (upd1 r.1 uA α.2, r.2)]
          · simp [L, cutMatrix]
          · intro ⟨zA, xA'⟩ _ hne
            have hnot : ¬(r.2 = xA' ∧ r.1 uA 0 = α.1 ∧ zA = upd1 r.1 uA α.2) := by
              rintro ⟨hx, _, hz⟩; exact hne (Prod.ext hz hx.symm)
            simp [L, hnot]
          · simp
        simp_rw [hrow]
        by_cases hr1 : r.1 uA 0 = α.1
        · simp only [hr1, ↓reduceIte]
          let TB : Finset ({v : V // v ∈ Sᶜ} → LocalBasis a) := Finset.univ.image (upd1 c.1 vB)
          have hzero : ∀ zB ∈ Finset.univ, zB ∉ TB →
              M (combineReg S (upd1 r.1 uA α.2) zB) (combineData S r.2 c.2) *
                R α (zB, c.2) c = 0 := by
            intro zB _ hzB
            have hnot : ¬∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
                ¬(w = vB ∧ k = 0) → c.1 w k = zB w k := by
              intro hall
              apply hzB
              rw [Finset.mem_image]
              refine ⟨zB vB 0, Finset.mem_univ _, ?_⟩
              funext w k
              by_cases hw : w = vB ∧ k = 0
              · rcases hw with ⟨rfl, rfl⟩; simp [upd1]
              · simp [upd1, hw, hall w k hw]
            simp only [R, Matrix.of_apply]
            split_ifs with h
            · exact (hnot h.2).elim
            · exact mul_zero _
          rw [← Finset.sum_subset (Finset.subset_univ TB) hzero,
            Finset.sum_image (fun b₁ _ b₂ _ h ↦ upd1_inj c.1 vB h)]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          have hcond : ∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
              ¬(w = vB ∧ k = 0) → c.1 w k = upd1 c.1 vB b₂ w k := fun w k h ↦ by simp [upd1, h]
          simp only [R, Matrix.of_apply]
          split_ifs with h
          · simp [upd1, mul_comm]
          · exact (h ⟨trivial, hcond⟩).elim
        · simp [hr1]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single (r.1 uA 0)]
      · simp only [↓reduceIte, combineReg, hu, hv, ↓reduceDIte]
        refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
        congr 2
        funext w k
        by_cases hw : w ∈ S
        · by_cases h1 : w = g.u ∧ k = 0
          · rcases h1 with ⟨rfl, rfl⟩; rw [updatePair_u]; simp [combineReg, upd1, hu, uA]
          · have hnot : ¬((w = g.u ∨ w = g.v) ∧ k = 0) :=
              fun ⟨huv, hk⟩ ↦ huv.elim (fun hu' ↦ h1 ⟨hu', hk⟩) (fun hv' ↦ hv (hv' ▸ hw))
            have h1' : ¬(⟨w, hw⟩ = uA ∧ k = 0) := fun ⟨ha, hb⟩ ↦ h1 ⟨congrArg Subtype.val ha, hb⟩
            rw [updatePair_other g _ _ hnot]; simp [combineReg, upd1, hw, h1']
        · by_cases h2 : w = g.v ∧ k = 0
          · rcases h2 with ⟨rfl, rfl⟩; rw [updatePair_v]; simp [combineReg, upd1, hv, vB]
          · have hnot : ¬((w = g.u ∨ w = g.v) ∧ k = 0) :=
              fun ⟨huv, hk⟩ ↦ huv.elim (fun hu' ↦ hw (hu' ▸ hu)) (fun hv' ↦ h2 ⟨hv', hk⟩)
            have h2' : ¬(⟨w, Finset.mem_compl.mpr hw⟩ = vB ∧ k = 0) :=
              fun ⟨ha, hb⟩ ↦ h2 ⟨congrArg Subtype.val ha, hb⟩
            rw [updatePair_other g _ _ hnot]; simp [combineReg, upd1, hw, h2']
      · intro a₁ _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    calc (∑ α : Bool × Bool, L α * cutMatrix S M * R α).rank
        ≤ ∑ α : Bool × Bool, (L α * cutMatrix S M * R α).rank := rank_sum_le _ _
      _ ≤ ∑ _α : Bool × Bool, (cutMatrix S M).rank :=
          Finset.sum_le_sum fun α _ ↦
            (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      _ = 4 * (cutMatrix S M).rank := by simp
  · -- Symmetric case `g.u ∉ S`, `g.v ∈ S`: group on `v ∈ S` via `α : Bool × Bool`
    let uB : {v : V // v ∈ Sᶜ} := ⟨g.u, Finset.mem_compl.mpr hu⟩
    let vA : {v : V // v ∈ S} := ⟨g.v, hv⟩
    let L (α : Bool × Bool) :
        Matrix (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool))
          (({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool)) ℂ :=
      Matrix.of fun r r' ↦
        if r.2 = r'.2 ∧ r.1 vA 0 = α.1 ∧ r'.1 = upd1 r.1 vA α.2 then 1 else 0
    let R (α : Bool × Bool) :
        Matrix (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool))
          (({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool)) ℂ :=
      Matrix.of fun c' c ↦
        if c'.2 = c.2 ∧ ∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
            ¬(w = uB ∧ k = 0) → c.1 w k = c'.1 w k then
          (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) (c.1 uB 0, α.1) (c'.1 uB 0, α.2)
        else 0
    have hsum : cutMatrix S (g.toMatrix a * M) = ∑ α : Bool × Bool, L α * cutMatrix S M * R α := by
      ext r c
      rw [Matrix.sum_apply]
      change (g.toMatrix a * M) (combineReg S r.1 c.1) (combineData S r.2 c.2) = _
      rw [edgeGate_toMatrix_mul_apply]
      have hterm : ∀ α : Bool × Bool,
          (L α * cutMatrix S M * R α) r c =
            if r.1 vA 0 = α.1 then
              ∑ a₂ : Bool,
                (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) (c.1 uB 0, α.1) (a₂, α.2) *
                  M (combineReg S (upd1 r.1 vA α.2) (upd1 c.1 uB a₂)) (combineData S r.2 c.2)
            else 0 := by
        intro α
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hcol : ∀ zB : {v : V // v ∈ Sᶜ} → LocalBasis a,
            ∑ xB' : {v : V // v ∈ Sᶜ} → Bool,
                (L α * cutMatrix S M) r (zB, xB') * R α (zB, xB') c =
              (L α * cutMatrix S M) r (zB, c.2) * R α (zB, c.2) c := by
          intro zB
          rw [Finset.sum_eq_single c.2]
          · intro xB' _ hne; simp [R, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hcol]
        have hrow : ∀ zB : {v : V // v ∈ Sᶜ} → LocalBasis a,
            (L α * cutMatrix S M) r (zB, c.2) =
              if r.1 vA 0 = α.1 then
                M (combineReg S (upd1 r.1 vA α.2) zB) (combineData S r.2 c.2)
              else 0 := by
          intro zB
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single (upd1 r.1 vA α.2, r.2)]
          · simp [L, cutMatrix]
          · intro ⟨zA, xA'⟩ _ hne
            have hnot : ¬(r.2 = xA' ∧ r.1 vA 0 = α.1 ∧ zA = upd1 r.1 vA α.2) := by
              rintro ⟨hx, _, hz⟩; exact hne (Prod.ext hz hx.symm)
            simp [L, hnot]
          · simp
        simp_rw [hrow]
        by_cases hr1 : r.1 vA 0 = α.1
        · simp only [hr1, ↓reduceIte]
          let TB : Finset ({v : V // v ∈ Sᶜ} → LocalBasis a) := Finset.univ.image (upd1 c.1 uB)
          have hzero : ∀ zB ∈ Finset.univ, zB ∉ TB →
              M (combineReg S (upd1 r.1 vA α.2) zB) (combineData S r.2 c.2) *
                R α (zB, c.2) c = 0 := by
            intro zB _ hzB
            have hnot : ¬∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
                ¬(w = uB ∧ k = 0) → c.1 w k = zB w k := by
              intro hall
              apply hzB
              rw [Finset.mem_image]
              refine ⟨zB uB 0, Finset.mem_univ _, ?_⟩
              funext w k
              by_cases hw : w = uB ∧ k = 0
              · rcases hw with ⟨rfl, rfl⟩; simp [upd1]
              · simp [upd1, hw, hall w k hw]
            simp only [R, Matrix.of_apply]
            split_ifs with h
            · exact (hnot h.2).elim
            · exact mul_zero _
          rw [← Finset.sum_subset (Finset.subset_univ TB) hzero,
            Finset.sum_image (fun b₁ _ b₂ _ h ↦ upd1_inj c.1 uB h)]
          refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
          have hcond : ∀ w : {v : V // v ∈ Sᶜ}, ∀ k : Fin (a + 1),
              ¬(w = uB ∧ k = 0) → c.1 w k = upd1 c.1 uB a₂ w k := fun w k h ↦ by simp [upd1, h]
          simp only [R, Matrix.of_apply]
          split_ifs with h
          · simp [upd1, mul_comm]
          · exact (h ⟨trivial, hcond⟩).elim
        · simp [hr1]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single (r.1 vA 0)]
      · simp only [↓reduceIte, combineReg, hu, hv, ↓reduceDIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
        congr 2
        funext w k
        by_cases hw : w ∈ S
        · by_cases h2 : w = g.v ∧ k = 0
          · rcases h2 with ⟨rfl, rfl⟩; rw [updatePair_v]; simp [combineReg, upd1, hv, vA]
          · have hnot : ¬((w = g.u ∨ w = g.v) ∧ k = 0) :=
              fun ⟨huv, hk⟩ ↦ huv.elim (fun hu' ↦ hu (hu' ▸ hw)) (fun hv' ↦ h2 ⟨hv', hk⟩)
            have h2' : ¬(⟨w, hw⟩ = vA ∧ k = 0) := fun ⟨ha, hb⟩ ↦ h2 ⟨congrArg Subtype.val ha, hb⟩
            rw [updatePair_other g _ _ hnot]; simp [combineReg, upd1, hw, h2']
        · by_cases h1 : w = g.u ∧ k = 0
          · rcases h1 with ⟨rfl, rfl⟩; rw [updatePair_u]; simp [combineReg, upd1, hu, uB]
          · have hnot : ¬((w = g.u ∨ w = g.v) ∧ k = 0) :=
              fun ⟨huv, hk⟩ ↦ huv.elim (fun hu' ↦ h1 ⟨hu', hk⟩) (fun hv' ↦ hw (hv' ▸ hv))
            have h1' : ¬(⟨w, Finset.mem_compl.mpr hw⟩ = uB ∧ k = 0) :=
              fun ⟨ha, hb⟩ ↦ h1 ⟨congrArg Subtype.val ha, hb⟩
            rw [updatePair_other g _ _ hnot]; simp [combineReg, upd1, hw, h1']
      · intro a₁ _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    calc (∑ α : Bool × Bool, L α * cutMatrix S M * R α).rank
        ≤ ∑ α : Bool × Bool, (L α * cutMatrix S M * R α).rank := rank_sum_le _ _
      _ ≤ ∑ _α : Bool × Bool, (cutMatrix S M).rank :=
          Finset.sum_le_sum fun α _ ↦
            (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      _ = 4 * (cutMatrix S M).rank := by simp

/-- Number of 2-qubit gates in a `GateLayer` crossing bipartition `(S, Sᶜ)`. -/
def GateLayer.crossingCount (S : Finset V) (L : GateLayer G) : ℕ :=
  (L.gates.filter fun g ↦ decide (g.crosses S)).length

private theorem cutMatrix_gateLayer_mul_rank_le (S : Finset V) (L : GateLayer G)
    (M : Matrix (Reg V a) (V → Bool) ℂ) :
    (cutMatrix S (L.toMatrix a * M)).rank ≤ 4 ^ (L.crossingCount S) * (cutMatrix S M).rank := by
  rw [GateLayer.toMatrix_eq_foldl, GateLayer.crossingCount]
  suffices h : ∀ (gs : List (EdgeGate G)) (N : Matrix (Reg V a) (V → Bool) ℂ),
      (cutMatrix S (gs.foldl (fun acc g ↦ g.toMatrix a * acc) 1 * N)).rank ≤
        4 ^ ((gs.filter fun g ↦ decide (g.crosses S)).length) * (cutMatrix S N).rank by
    exact h L.gates M
  intro gs
  induction gs with
  | nil => intro N; simp
  | cons g tl ih =>
    intro N
    have hfold_step : ∀ (l : List (EdgeGate G)) (U : Matrix (Reg V a) (Reg V a) ℂ),
        l.foldl (fun acc e ↦ e.toMatrix a * acc) U =
          l.foldl (fun acc e ↦ e.toMatrix a * acc) 1 * U := by
      intro l
      induction l with
      | nil => intro U; simp
      | cons e rest ihe =>
        intro U
        simp only [List.foldl_cons, Matrix.mul_one]
        rw [ihe, ihe (e.toMatrix a), Matrix.mul_assoc]
    simp only [List.foldl_cons, Matrix.mul_one]
    rw [hfold_step, Matrix.mul_assoc]
    have h1 := ih (g.toMatrix a * N)
    by_cases hcr : g.crosses S
    · simp only [List.filter_cons, decide_eq_true hcr, ↓reduceIte, List.length_cons, pow_succ]
      calc (cutMatrix S _).rank
          ≤ 4 ^ (tl.filter fun g ↦ decide (g.crosses S)).length *
              (cutMatrix S (g.toMatrix a * N)).rank := h1
        _ ≤ 4 ^ (tl.filter fun g ↦ decide (g.crosses S)).length *
              (4 * (cutMatrix S N).rank) :=
            Nat.mul_le_mul_left _ (cutMatrix_edgeGate_crossing_rank_le S g hcr N)
        _ = 4 ^ (tl.filter fun g ↦ decide (g.crosses S)).length * 4 * (cutMatrix S N).rank := by
            ring
    · simp only [List.filter_cons, decide_eq_false hcr, Bool.false_eq_true, ↓reduceIte]
      exact h1.trans (Nat.mul_le_mul_left _ (cutMatrix_edgeGate_nonCrossing_rank_le S g hcr N))

private theorem cutMatrix_branch_rank_le (S : Finset V) :
    ∀ {d : ℕ} (P : LOCCProtocol G a d) {b : LOCCBranch G a}, b ∈ P.branches →
      (cutMatrix S (b.op * LOCCProtocol.embedZero V a)).rank ≤
        4 ^ ((b.layers.map fun L ↦ L.crossingCount S).sum)
  | 0, .base loc, b, hb => by
    rw [LOCCProtocol.branches_base, List.mem_map] at hb
    rcases hb with ⟨ω, _, rfl⟩
    simp only [List.map_nil, List.sum_nil, pow_zero]
    exact (cutMatrix_vertexTensor_mul_rank_le S _ _).trans (cutMatrix_embedZero_rank_le_one S)
  | _ + 1, .step loc layer next, b, hb => by
    rw [LOCCProtocol.branches_step, List.mem_flatMap] at hb
    rcases hb with ⟨ω, _, hb'⟩
    rw [List.mem_map] at hb'
    rcases hb' with ⟨b', hb', rfl⟩
    -- Factor `b'.op * (layer ω).toMatrix a * vertexTensorMatrix (loc.kraus ω) * embedZero`
    -- Induction on `next ω` proves the general multiplicative bound on arbitrary input matrix `M`.
    have hgen : ∀ {k : ℕ} (Q : LOCCProtocol G a k) {c : LOCCBranch G a}, c ∈ Q.branches →
        ∀ M : Matrix (Reg V a) (V → Bool) ℂ,
          (cutMatrix S (c.op * M)).rank ≤
            4 ^ ((c.layers.map fun L ↦ L.crossingCount S).sum) * (cutMatrix S M).rank := by
      intro k Q
      induction Q with
      | base l =>
        intro c hc M
        rw [LOCCProtocol.branches_base, List.mem_map] at hc
        rcases hc with ⟨ω', _, rfl⟩
        simpa using cutMatrix_vertexTensor_mul_rank_le S (l.kraus ω') M
      | step l lay nxt ih =>
        intro c hc M
        rw [LOCCProtocol.branches_step, List.mem_flatMap] at hc
        rcases hc with ⟨ω', _, hc'⟩
        rw [List.mem_map] at hc'
        rcases hc' with ⟨c', hc', rfl⟩
        simp only [List.map_cons, List.sum_cons, pow_add, Matrix.mul_assoc]
        calc (cutMatrix S _).rank
            ≤ 4 ^ (c'.layers.map fun L ↦ L.crossingCount S).sum *
                (cutMatrix S ((lay ω').toMatrix a *
                  (vertexTensorMatrix (l.kraus ω') * M))).rank := ih ω' hc' _
          _ ≤ 4 ^ (c'.layers.map fun L ↦ L.crossingCount S).sum *
                (4 ^ (lay ω').crossingCount S *
                  (cutMatrix S (vertexTensorMatrix (l.kraus ω') * M)).rank) :=
              Nat.mul_le_mul_left _ (cutMatrix_gateLayer_mul_rank_le S _ _)
          _ ≤ 4 ^ (c'.layers.map fun L ↦ L.crossingCount S).sum *
                (4 ^ (lay ω').crossingCount S * (cutMatrix S M).rank) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (cutMatrix_vertexTensor_mul_rank_le S _ _))
          _ = 4 ^ (lay ω').crossingCount S *
                4 ^ (c'.layers.map fun L ↦ L.crossingCount S).sum * (cutMatrix S M).rank := by
              ring
    simp only [List.map_cons, List.sum_cons, pow_add, Matrix.mul_assoc]
    calc (cutMatrix S _).rank
        ≤ 4 ^ (b'.layers.map fun L ↦ L.crossingCount S).sum *
            (cutMatrix S ((layer ω).toMatrix a *
              (vertexTensorMatrix (loc.kraus ω) * LOCCProtocol.embedZero V a))).rank :=
          hgen (next ω) hb' _
      _ ≤ 4 ^ (b'.layers.map fun L ↦ L.crossingCount S).sum *
            (4 ^ (layer ω).crossingCount S *
              (cutMatrix S (vertexTensorMatrix (loc.kraus ω) *
                LOCCProtocol.embedZero V a)).rank) :=
          Nat.mul_le_mul_left _ (cutMatrix_gateLayer_mul_rank_le S _ _)
      _ ≤ 4 ^ (b'.layers.map fun L ↦ L.crossingCount S).sum *
            (4 ^ (layer ω).crossingCount S * 1) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            ((cutMatrix_vertexTensor_mul_rank_le S _ _).trans (cutMatrix_embedZero_rank_le_one S)))
      _ = 4 ^ (layer ω).crossingCount S * 4 ^ (b'.layers.map fun L ↦ L.crossingCount S).sum := by
          ring

private theorem card_crossing_out_eq_in (S : Finset V) (π : Equiv.Perm V) :
    (S.filter fun v ↦ π v ∉ S).card = (Sᶜ.filter fun v ↦ π v ∈ S).card := by
  have h1 : S.card = (S.filter fun v ↦ π v ∈ S).card + (S.filter fun v ↦ π v ∉ S).card := by
    rw [Finset.card_filter_add_card_filter_not]
  have hpre : (Finset.univ.filter fun v ↦ π v ∈ S).card = S.card := by
    refine Finset.card_bij (fun v _ ↦ π v) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ π.injective h) (fun w hw ↦ ⟨π.symm w, by simp [hw], by simp⟩)
  have h2 : (Finset.univ.filter fun v ↦ π v ∈ S).card =
      (S.filter fun v ↦ π v ∈ S).card + (Sᶜ.filter fun v ↦ π v ∈ S).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_compl]; tauto
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hv2).1) (Finset.mem_filter.mp hv1).1
  omega

/-- Key single-cut entanglement lower bound: on any nonzero-ancilla branch `b` of an adaptive
`LOCCProtocol` implementing `π`, at least `|{v ∈ S | π v ∉ S}|` 2-qubit gates must cross `S`. -/
theorem card_crossing_le_branch_crossings {d : ℕ} {P : LOCCProtocol G a d} {π : Equiv.Perm V}
    {b : LOCCBranch G a} (hb : b ∈ P.branches)
    {φ : (V → Fin a → Bool) → ℂ} {z₀ : V → Fin a → Bool} (hz₀ : φ z₀ ≠ 0)
    (hφ : ∀ (y : Reg V a) (x : V → Bool),
      (b.op * LOCCProtocol.embedZero V a) y x =
        LOCCProtocol.permMatrix π (fun v ↦ y v 0) x * φ (fun v k ↦ y v k.succ))
    (S : Finset V) :
    (S.filter fun v ↦ π v ∉ S).card ≤ (b.layers.map fun L ↦ L.crossingCount S).sum := by
  let Cout : Finset V := S.filter fun v ↦ π v ∉ S
  let Cin : Finset V := Sᶜ.filter fun v ↦ π v ∈ S
  let I := ({v : V // v ∈ Cout} → Bool) × ({v : V // v ∈ Cin} → Bool)
  let rowIdx : I → ({v : V // v ∈ S} → LocalBasis a) × ({v : V // v ∈ S} → Bool) := fun p ↦
    (fun w k ↦ Fin.cases
        (if h : π.symm w.1 ∈ Cin then p.2 ⟨π.symm w.1, h⟩ else false)
        (fun j ↦ z₀ w.1 j) k,
     fun v ↦ if h : v.1 ∈ Cout then p.1 ⟨v.1, h⟩ else false)
  let colIdx : I → ({v : V // v ∈ Sᶜ} → LocalBasis a) × ({v : V // v ∈ Sᶜ} → Bool) := fun q ↦
    (fun w k ↦ Fin.cases
        (if h : π.symm w.1 ∈ Cout then q.1 ⟨π.symm w.1, h⟩ else false)
        (fun j ↦ z₀ w.1 j) k,
     fun v ↦ if h : v.1 ∈ Cin then q.2 ⟨v.1, h⟩ else false)
  have hsub : (cutMatrix S (b.op * LOCCProtocol.embedZero V a)).submatrix rowIdx colIdx =
      φ z₀ • (1 : Matrix I I ℂ) := by
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    change (b.op * LOCCProtocol.embedZero V a)
        (combineReg S (rowIdx p).1 (colIdx q).1) (combineData S (rowIdx p).2 (colIdx q).2) = _
    rw [hφ]
    have hanc : (fun v k ↦ combineReg S (rowIdx p).1 (colIdx q).1 v k.succ) = z₀ := by
      funext v k
      by_cases hv : v ∈ S <;> simp [combineReg, rowIdx, colIdx, hv]
    rw [hanc, LOCCProtocol.permMatrix_apply]
    have hiff :
        (∀ v : V, combineReg S (rowIdx p).1 (colIdx q).1 (π v) 0 =
          combineData S (rowIdx p).2 (colIdx q).2 v) ↔ p = q := by
      constructor
      · intro hall
        apply Prod.ext
        · funext ⟨v, hv⟩
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          have hπv : π v ∉ S := (Finset.mem_filter.mp hv).2
          have h := hall v
          simpa [combineReg, combineData, rowIdx, colIdx, hvS, hπv, hv] using h.symm
        · funext ⟨v, hv⟩
          have hvS : v ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hv).1
          have hπv : π v ∈ S := (Finset.mem_filter.mp hv).2
          have h := hall v
          simpa [combineReg, combineData, rowIdx, colIdx, hvS, hπv, hv] using h
      · rintro rfl v
        by_cases hv : v ∈ S <;> by_cases hπv : π v ∈ S
        · have hn1 : v ∉ Cout := fun h ↦ (Finset.mem_filter.mp h).2 hπv
          have hn2 : v ∉ Cin := fun h ↦ Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hv
          simp [combineReg, combineData, rowIdx, hv, hπv, hn1, hn2]
        · have hvout : v ∈ Cout := Finset.mem_filter.mpr ⟨hv, hπv⟩
          simp [combineReg, combineData, rowIdx, colIdx, hv, hπv, hvout]
        · have hvin : v ∈ Cin := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hv, hπv⟩
          simp [combineReg, combineData, rowIdx, colIdx, hv, hπv, hvin]
        · have hn1 : v ∉ Cout := fun h ↦ hv (Finset.mem_filter.mp h).1
          have hn2 : v ∉ Cin := fun h ↦ hπv (Finset.mem_filter.mp h).2
          simp [combineReg, combineData, colIdx, hv, hπv, hn1, hn2]
    split_ifs with h1 h2 h2
    · ring
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · ring
  have hrank_lo : Fintype.card I ≤ (cutMatrix S (b.op * LOCCProtocol.embedZero V a)).rank := by
    have h1 : (φ z₀ • (1 : Matrix I I ℂ)).rank = Fintype.card I := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hz₀),
        Matrix.rank_one]
    rw [← h1, ← hsub]
    exact Matrix.rank_submatrix_le _ rowIdx colIdx
  have hcardI : Fintype.card I = 4 ^ Cout.card := by
    have hcin : Cin.card = Cout.card := (card_crossing_out_eq_in S π).symm
    simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hcin]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hpow : 4 ^ Cout.card ≤ 4 ^ (b.layers.map fun L ↦ L.crossingCount S).sum := by
    rw [← hcardI]
    exact hrank_lo.trans (cutMatrix_branch_rank_le S P hb)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp hpow

/-- In any single disjoint gate layer `L`, the sum of gates crossing `X` and gates crossing
`X ∪ δ X` is at most `|δ X|` because every such gate touches a unique vertex of `δ X` and no gate
can cross both cuts. -/
theorem GateLayer.crossingCount_add_boundary_le [DecidableRel G.Adj] (X : Finset V)
    (L : GateLayer G) :
    L.crossingCount X + L.crossingCount (X ∪ vertexBoundary G X) ≤ (vertexBoundary G X).card := by
  let S₂ := X ∪ vertexBoundary G X
  let bd := vertexBoundary G X
  -- Every gate crossing `X` has an endpoint in `bd` and does NOT cross `S₂`
  have hcr1 : ∀ g : EdgeGate G, g.crosses X → (g.u ∈ bd ∨ g.v ∈ bd) ∧ ¬g.crosses S₂ := by
    intro g hg
    rcases hg with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hvbd : g.v ∈ bd := mem_vertexBoundary_iff.mpr ⟨hv, g.u, hu, g.adj⟩
      have hu2 : g.u ∈ S₂ := Finset.mem_union_left _ hu
      have hv2 : g.v ∈ S₂ := Finset.mem_union_right _ hvbd
      exact ⟨Or.inr hvbd, fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ h' hv2) (fun ⟨h', _⟩ ↦ h' hu2)⟩
    · have hubd : g.u ∈ bd := mem_vertexBoundary_iff.mpr ⟨hu, g.v, hv, g.adj.symm⟩
      have hu2 : g.u ∈ S₂ := Finset.mem_union_right _ hubd
      have hv2 : g.v ∈ S₂ := Finset.mem_union_left _ hv
      exact ⟨Or.inl hubd, fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ h' hv2) (fun ⟨h', _⟩ ↦ h' hu2)⟩
  -- Every gate crossing `S₂` has an endpoint in `bd` (since `X` has no edges to `S₂ᶜ`)
  have hcr2 : ∀ g : EdgeGate G, g.crosses S₂ → g.u ∈ bd ∨ g.v ∈ bd := by
    intro g hg
    rcases hg with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rcases Finset.mem_union.mp hu with huX | hubd
      · exfalso
        have hvX : g.v ∉ X := fun h ↦ hv (Finset.mem_union_left _ h)
        exact hv (Finset.mem_union_right _ (mem_vertexBoundary_iff.mpr ⟨hvX, g.u, huX, g.adj⟩))
      · exact Or.inl hubd
    · rcases Finset.mem_union.mp hv with hvX | hvbd
      · exfalso
        have huX : g.u ∉ X := fun h ↦ hu (Finset.mem_union_left _ h)
        exact hu (Finset.mem_union_right _ (mem_vertexBoundary_iff.mpr ⟨huX, g.v, hvX, g.adj.symm⟩))
      · exact Or.inr hvbd
  -- Map each gate `g` crossing either `X` or `S₂` to an endpoint in `bd`
  let pick (g : EdgeGate G) : V := if g.u ∈ bd then g.u else g.v
  have hgen : ∀ (gs : List (EdgeGate G)), (gs.flatMap fun g ↦ [g.u, g.v]).Nodup →
      (gs.filter fun g ↦ decide (g.crosses X)).length +
        (gs.filter fun g ↦ decide (g.crosses S₂)).length ≤
      ((gs.filter fun g ↦ decide (g.crosses X ∨ g.crosses S₂)).map pick).length ∧
      ((gs.filter fun g ↦ decide (g.crosses X ∨ g.crosses S₂)).map pick).Nodup ∧
      ∀ v ∈ (gs.filter fun g ↦ decide (g.crosses X ∨ g.crosses S₂)).map pick, v ∈ bd := by
    intro gs
    induction gs with
    | nil => intro _; exact ⟨by simp, List.nodup_nil, by simp⟩
    | cons g tl ih =>
      intro hnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at hnd
      obtain ⟨hlen, hnd_tl, hmem_tl⟩ := ih hnd.2.2
      have hpick_not_tl :
          pick g ∉ (tl.filter fun e ↦ decide (e.crosses X ∨ e.crosses S₂)).map pick := by
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨e, he, hpe⟩
        have hetl : e ∈ tl := (List.mem_filter.mp he).1
        have hpick_in : ∀ f : EdgeGate G, pick f = f.u ∨ pick f = f.v := fun f ↦ by
          dsimp [pick]; split_ifs <;> simp
        rcases hpick_in g with hgu | hgv <;> rcases hpick_in e with heu | hev
        · exact hnd.1.2 (List.mem_flatMap.mpr ⟨e, hetl, by simp [← hgu, ← hpe, heu]⟩)
        · exact hnd.1.2 (List.mem_flatMap.mpr ⟨e, hetl, by simp [← hgu, ← hpe, hev]⟩)
        · exact hnd.2.1 (List.mem_flatMap.mpr ⟨e, hetl, by simp [← hgv, ← hpe, heu]⟩)
        · exact hnd.2.1 (List.mem_flatMap.mpr ⟨e, hetl, by simp [← hgv, ← hpe, hev]⟩)
      by_cases h1 : g.crosses X
      · have h2 : ¬g.crosses S₂ := (hcr1 g h1).2
        have hbd_g : pick g ∈ bd := by
          rcases (hcr1 g h1).1 with hu | hv <;> dsimp [pick]
          · simp [hu]
          · split_ifs with h <;> assumption
        have hor : g.crosses X ∨ g.crosses S₂ := Or.inl h1
        simp only [List.filter_cons, decide_eq_true h1, decide_eq_false h2, decide_eq_true hor,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.map_cons, List.nodup_cons]
        refine ⟨by omega, ⟨hpick_not_tl, hnd_tl⟩, fun v hv ↦ ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hbd_g
        · exact hmem_tl v hv'
      · by_cases h2 : g.crosses S₂
        · have hbd_g : pick g ∈ bd := by
            rcases hcr2 g h2 with hu | hv <;> dsimp [pick]
            · simp [hu]
            · split_ifs with h <;> assumption
          have hor : g.crosses X ∨ g.crosses S₂ := Or.inr h2
          simp only [List.filter_cons, decide_eq_false h1, decide_eq_true h2, decide_eq_true hor,
            Bool.false_eq_true, ↓reduceIte, List.length_cons, List.map_cons, List.nodup_cons]
          refine ⟨by omega, ⟨hpick_not_tl, hnd_tl⟩, fun v hv ↦ ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hbd_g
          · exact hmem_tl v hv'
        · have hnor : ¬(g.crosses X ∨ g.crosses S₂) := by tauto
          simp only [List.filter_cons, decide_eq_false h1, decide_eq_false h2,
            decide_eq_false hnor, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hlen, hnd_tl, hmem_tl⟩
  obtain ⟨hlen, hnd_m, hmem_m⟩ := hgen L.gates L.nodup_endpoints
  have hcard_le : ((L.gates.filter fun g ↦ decide (g.crosses X ∨ g.crosses S₂)).map pick).length ≤
      bd.card := by
    have hsub : ((L.gates.filter fun g ↦ decide (g.crosses X ∨ g.crosses S₂)).map pick).toFinset ⊆
        bd := fun v hv ↦ hmem_m v (List.mem_toFinset.mp hv)
    calc ((L.gates.filter fun g ↦ decide (g.crosses X ∨ g.crosses S₂)).map pick).length
        = ((L.gates.filter fun g ↦ decide (g.crosses X ∨ g.crosses S₂)).map pick).toFinset.card :=
          (List.toFinset_card_of_nodup hnd_m).symm
      _ ≤ bd.card := Finset.card_le_card hsub
  exact hlen.trans hcard_le

/-- General two-cut lower bound for any cut `X`, permutation `π`, and adaptive LOCC protocol `P`.
-/
theorem two_cut_lower_bound [DecidableRel G.Adj] {d : ℕ} {P : LOCCProtocol G a d} {π : Equiv.Perm V}
    (hP : P.Implements π) (X : Finset V) :
    (X.filter fun v ↦ π v ∉ X).card +
        ((X ∪ vertexBoundary G X).filter fun v ↦ π v ∉ X ∪ vertexBoundary G X).card ≤
      d * (vertexBoundary G X).card := by
  obtain ⟨b, hb, φ, ⟨z₀, hz₀⟩, hφ⟩ := LOCCProtocol.exists_branch_nonzero hP
  have h1 := card_crossing_le_branch_crossings hb hz₀ hφ X
  have h2 := card_crossing_le_branch_crossings hb hz₀ hφ (X ∪ vertexBoundary G X)
  have hsum : (b.layers.map fun L ↦ L.crossingCount X).sum +
        (b.layers.map fun L ↦ L.crossingCount (X ∪ vertexBoundary G X)).sum ≤
      b.layers.length * (vertexBoundary G X).card := by
    induction b.layers with
    | nil => simp
    | cons L tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hL := GateLayer.crossingCount_add_boundary_le X L
      linarith
  rw [LOCCProtocol.length_layers_of_mem_branches P hb] at hsum
  omega

/-- Single-cut lower bound for any cut `X` and permutation `π` under adaptive LOCC routing. -/
theorem single_cut_locc_lower_bound [DecidableRel G.Adj] (hconn : G.Connected) (a : ℕ)
    (π : Equiv.Perm V) (X : Finset V) :
    (X.filter fun v ↦ π v ∉ X).card ≤ loccRoutingTime G a π * (vertexBoundary G X).card := by
  obtain ⟨P, hP⟩ := exists_loccProtocol_eq_loccRoutingTime hconn a π
  have h := two_cut_lower_bound hP X
  omega

/-! ### 2. Theorem 3.2 (`cut_bound`): `2 / c(G) - 1 ≤ rt_LOCC(G)` -/

/-- Build an involution swapping disjoint equal-cardinality finsets `A` and `B` via any bijection
between them, fixing all other vertices. -/
private noncomputable def swapDisjointFinsets (A B : Finset V) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) : Equiv.Perm V := by
  classical
  have hbij : Nonempty ({v : V // v ∈ A} ≃ {v : V // v ∈ B}) := by
    rw [← Fintype.card_eq]
    simpa using hcard
  let e := hbij.some
  refine
    { toFun := fun v ↦
        if hA : v ∈ A then (e ⟨v, hA⟩).1
        else if hB : v ∈ B then (e.symm ⟨v, hB⟩).1
        else v
      invFun := fun v ↦
        if hA : v ∈ A then (e ⟨v, hA⟩).1
        else if hB : v ∈ B then (e.symm ⟨v, hB⟩).1
        else v
      left_inv := ?_
      right_inv := ?_ }
  · intro v
    by_cases hA : v ∈ A
    · have hB : (e ⟨v, hA⟩).1 ∈ B := (e ⟨v, hA⟩).2
      have hnotA : (e ⟨v, hA⟩).1 ∉ A := Finset.disjoint_right.mp hdisj hB
      simp [hA, hnotA, hB]
    · by_cases hB : v ∈ B
      · have hA' : (e.symm ⟨v, hB⟩).1 ∈ A := (e.symm ⟨v, hB⟩).2
        simp [hA, hB, hA']
      · simp [hA, hB]
  · intro v
    by_cases hA : v ∈ A
    · have hB : (e ⟨v, hA⟩).1 ∈ B := (e ⟨v, hA⟩).2
      have hnotA : (e ⟨v, hA⟩).1 ∉ A := Finset.disjoint_right.mp hdisj hB
      simp [hA, hnotA, hB]
    · by_cases hB : v ∈ B
      · have hA' : (e.symm ⟨v, hB⟩).1 ∈ A := (e.symm ⟨v, hB⟩).2
        simp [hA, hB, hA']
      · simp [hA, hB]

omit [Fintype V] in
private theorem swapDisjointFinsets_mem_right {A B : Finset V} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) {v : V} (hv : v ∈ A) :
    swapDisjointFinsets A B hcard hdisj v ∈ B := by
  simp only [swapDisjointFinsets, Equiv.coe_fn_mk, hv, ↓reduceDIte]
  exact Subtype.prop _

omit [Fintype V] in
private theorem swapDisjointFinsets_mem_left {A B : Finset V} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) {v : V} (hv : v ∈ B) :
    swapDisjointFinsets A B hcard hdisj v ∈ A := by
  have hnotA : v ∉ A := Finset.disjoint_right.mp hdisj hv
  simp only [swapDisjointFinsets, Equiv.coe_fn_mk, hnotA, hv, ↓reduceDIte]
  exact Subtype.prop _

/-- **Theorem 3.2 (`cut_bound`)**: For any connected graph `G` on `N ≥ 2` vertices and any number
`a` of local ancillas, `2 / c(G) - 1 ≤ rt_LOCC(G)`. -/
theorem two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (a : ℕ) :
    (2 : ℝ) / vertexExpansion G - 1 ≤ (worstLOCCRoutingTime G a : ℝ) := by
  obtain ⟨X, hX, hXc, hEq⟩ := exists_vertexExpansion_eq G hcard
  have hbd_pos : 0 < (vertexBoundary G X).card :=
    (vertexBoundary_nonempty_of_connected hconn hX hXc).card_pos
  let bd := vertexBoundary G X
  let Y : Finset V := Xᶜ \ bd
  have hbd_sub : bd ⊆ Xᶜ := vertexBoundary_subset_compl G X
  have hY_card : Y.card + bd.card = Xᶜ.card := by
    have := Finset.card_sdiff_add_card_eq_card hbd_sub
    exact this
  -- Construct a worst-case permutation `π` with
  -- `|C_out(X)| = m` and `|C_out(X ∪ bd)| + |bd| ≥ m`, where `m = min(|X|, |Xᶜ|)`.
  have hex_pi : ∃ π : Equiv.Perm V,
      (X.filter fun v ↦ π v ∉ X).card = min X.card Xᶜ.card ∧
      min X.card Xᶜ.card ≤ ((X ∪ bd).filter fun v ↦ π v ∉ X ∪ bd).card + bd.card := by
    by_cases hle : X.card ≤ Xᶜ.card
    · -- Swap `X` with a subset `B ⊆ Xᶜ` of size `|X|` maximizing `|B ∩ Y|`
      have hmin : min X.card Xᶜ.card = X.card := min_eq_left hle
      by_cases hXY : X.card ≤ Y.card
      · obtain ⟨B, hBY, hBcard⟩ := Finset.exists_subset_card_eq hXY
        have hdisj : Disjoint X B :=
          (disjoint_compl_right (a := X)).mono_right (hBY.trans Finset.sdiff_subset)
        let π := swapDisjointFinsets X B hBcard.symm hdisj
        refine ⟨π, ?_, ?_⟩
        · rw [hmin]
          have hfilt : X.filter (fun v ↦ π v ∉ X) = X := by
            rw [Finset.filter_eq_self]
            intro v hv
            exact Finset.disjoint_right.mp hdisj (swapDisjointFinsets_mem_right _ _ hv)
          rw [hfilt]
        · rw [hmin]
          have hsub : X ⊆ (X ∪ bd).filter fun v ↦ π v ∉ X ∪ bd := by
            intro v hv
            refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hv, ?_⟩
            have hvY : π v ∈ Y := hBY (swapDisjointFinsets_mem_right _ _ hv)
            have hvXc : π v ∈ Xᶜ := (Finset.mem_sdiff.mp hvY).1
            have hvnbd : π v ∉ bd := (Finset.mem_sdiff.mp hvY).2
            exact fun h ↦ (Finset.mem_union.mp h).elim (Finset.mem_compl.mp hvXc) hvnbd
          exact (Finset.card_le_card hsub).trans (Nat.le_add_right _ _)
      · have hrem : X.card - Y.card ≤ bd.card := by omega
        obtain ⟨D, hDbd, hDcard⟩ := Finset.exists_subset_card_eq hrem
        have hYD : Disjoint Y D :=
          (Finset.sdiff_disjoint (s := bd) (t := Xᶜ)).mono_right hDbd
        let B := Y ∪ D
        have hBcard : X.card = B.card := by
          rw [Finset.card_union_of_disjoint hYD, hDcard]; omega
        have hBXc : B ⊆ Xᶜ := Finset.union_subset Finset.sdiff_subset (hDbd.trans hbd_sub)
        have hdisj : Disjoint X B := (disjoint_compl_right (a := X)).mono_right hBXc
        let π := swapDisjointFinsets X B hBcard hdisj
        refine ⟨π, ?_, ?_⟩
        · rw [hmin]
          have hfilt : X.filter (fun v ↦ π v ∉ X) = X := by
            rw [Finset.filter_eq_self]
            intro v hv
            exact Finset.disjoint_right.mp hdisj (swapDisjointFinsets_mem_right _ _ hv)
          rw [hfilt]
        · rw [hmin]
          have hsub : Y ⊆ (X ∪ bd)ᶜ.filter fun w ↦ π w ∈ X ∪ bd := by
            intro w hw
            have hwX : w ∉ X := Finset.mem_compl.mp (Finset.mem_sdiff.mp hw).1
            have hwnbd : w ∉ bd := (Finset.mem_sdiff.mp hw).2
            have hwc : w ∈ (X ∪ bd)ᶜ := by
              rw [Finset.mem_compl, Finset.mem_union]; tauto
            have hwB : w ∈ B := Finset.mem_union_left _ hw
            exact Finset.mem_filter.mpr
              ⟨hwc, Finset.mem_union_left _ (swapDisjointFinsets_mem_left _ _ hwB)⟩
          have hcin := card_crossing_out_eq_in (X ∪ bd) π
          have hYle : Y.card ≤ ((X ∪ bd).filter fun v ↦ π v ∉ X ∪ bd).card := by
            rw [hcin]; exact Finset.card_le_card hsub
          omega
    · have hmin : min X.card Xᶜ.card = Xᶜ.card := min_eq_right (le_of_not_ge hle)
      obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq (le_of_not_ge hle)
      have hdisj : Disjoint A Xᶜ := (disjoint_compl_right (a := X)).mono_left hAX
      let π := swapDisjointFinsets A Xᶜ hAcard hdisj
      refine ⟨π, ?_, ?_⟩
      · rw [hmin, card_crossing_out_eq_in X π]
        have hfilt : Xᶜ.filter (fun v ↦ π v ∈ X) = Xᶜ := by
          rw [Finset.filter_eq_self]
          intro v hv
          exact hAX (swapDisjointFinsets_mem_left _ _ hv)
        rw [hfilt]
      · rw [hmin, card_crossing_out_eq_in (X ∪ bd) π]
        have hsub : Y ⊆ (X ∪ bd)ᶜ.filter fun w ↦ π w ∈ X ∪ bd := by
          intro w hw
          have hwXc : w ∈ Xᶜ := (Finset.mem_sdiff.mp hw).1
          have hwX : w ∉ X := Finset.mem_compl.mp hwXc
          have hwnbd : w ∉ bd := (Finset.mem_sdiff.mp hw).2
          have hwc : w ∈ (X ∪ bd)ᶜ := by
            rw [Finset.mem_compl, Finset.mem_union]; tauto
          exact Finset.mem_filter.mpr
            ⟨hwc, Finset.mem_union_left _ (hAX (swapDisjointFinsets_mem_left _ _ hwXc))⟩
        have hYle := Finset.card_le_card hsub
        omega
  rcases hex_pi with ⟨π, h1, h2⟩
  obtain ⟨P, hP⟩ := exists_loccProtocol_eq_loccRoutingTime hconn a π
  have htwo := two_cut_lower_bound hP X
  have hle_worst : loccRoutingTime G a π ≤ worstLOCCRoutingTime G a := loccRoutingTime_le_worst a π
  have hnat : 2 * min X.card Xᶜ.card ≤ (worstLOCCRoutingTime G a + 1) * bd.card := by
    have hmul : loccRoutingTime G a π * bd.card ≤ worstLOCCRoutingTime G a * bd.card :=
      Nat.mul_le_mul_right _ hle_worst
    have hexp : (worstLOCCRoutingTime G a + 1) * bd.card =
        worstLOCCRoutingTime G a * bd.card + bd.card := by ring
    dsimp only [bd] at h2 hmul hexp ⊢
    omega
  have hbd_r : (0 : ℝ) < (bd.card : ℝ) := by exact_mod_cast hbd_pos
  have hmin_r : (0 : ℝ) < ((min X.card Xᶜ.card : ℕ) : ℝ) := by
    exact_mod_cast lt_min hX.card_pos hXc.card_pos
  rw [hEq, div_div_eq_mul_div]
  have hdiv : (2 : ℝ) * ((min X.card Xᶜ.card : ℕ) : ℝ) / (bd.card : ℝ) ≤
      (worstLOCCRoutingTime G a : ℝ) + 1 := by
    rw [div_le_iff₀ hbd_r]
    exact_mod_cast hnat
  linarith

/-- Corollary of Theorem 3.2 for teleportation routing: `2 / c(G) - 1 ≤ rt_tele(G)`. -/
theorem two_div_vertexExpansion_sub_one_le_worstTeleRoutingTime [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (a : ℕ) :
    (2 : ℝ) / vertexExpansion G - 1 ≤ (worstTeleRoutingTime G a : ℝ) := by
  have h1 := two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime hconn hcard a
  have h2 : (worstLOCCRoutingTime G a : ℝ) ≤ (worstTeleRoutingTime G a : ℝ) := by
    exact_mod_cast worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a
  exact h1.trans h2

/-- Corollary of Theorem 3.2 for swap routing: `2 / c(G) - 1 ≤ rt_swap(G)`. -/
theorem two_div_vertexExpansion_sub_one_le_worstSwapRoutingTime [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (a : ℕ) :
    (2 : ℝ) / vertexExpansion G - 1 ≤ (worstSwapRoutingTime G a : ℝ) := by
  have h1 := two_div_vertexExpansion_sub_one_le_worstTeleRoutingTime hconn hcard a
  have h2 : (worstTeleRoutingTime G a : ℝ) ≤ (worstSwapRoutingTime G a : ℝ) := by
    exact_mod_cast worstTeleRoutingTime_le_worstSwapRoutingTime hconn a
  exact h1.trans h2

/-- Every connected graph on `N ≥ 3` vertices satisfies `2 ≤ rt_LOCC(G)` (since any 3-cycle cannot
be routed in a single disjoint 2-qubit gate layer). -/
theorem two_le_worstLOCCRoutingTime_of_three_le_card
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) (a : ℕ) :
    2 ≤ worstLOCCRoutingTime G a := by
  -- Extract three pairwise distinct vertices `v₀, v₁, v₂`
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let v₀ : V := e.symm ⟨0, by omega⟩
  let v₁ : V := e.symm ⟨1, by omega⟩
  let v₂ : V := e.symm ⟨2, by omega⟩
  have h01 : v₀ ≠ v₁ := fun h ↦ by have := e.symm.injective h; simp at this
  have h12 : v₁ ≠ v₂ := fun h ↦ by have := e.symm.injective h; simp at this
  have h02 : v₀ ≠ v₂ := fun h ↦ by have := e.symm.injective h; simp at this
  let π : Equiv.Perm V := (Equiv.swap v₀ v₁).trans (Equiv.swap v₁ v₂)
  have hπ_v0 : π v₀ = v₂ := by simp [π, Equiv.swap_apply_left]
  have hπ_v2 : π v₂ = v₁ := by
    simp [π, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
  have hπ_v1 : π v₁ = v₀ := by
    simp [π, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02]
  suffices h2 : 2 ≤ loccRoutingTime G a π from h2.trans (loccRoutingTime_le_worst a π)
  obtain ⟨P, hP⟩ := exists_loccProtocol_eq_loccRoutingTime hconn a π
  obtain ⟨b, hb, φ, ⟨z₀, hz₀⟩, hφ⟩ := LOCCProtocol.exists_branch_nonzero hP
  have hlen := LOCCProtocol.length_layers_of_mem_branches P hb
  by_contra hlt
  have hle1 : b.layers.length ≤ 1 := by omega
  cases hls : b.layers with
  | nil =>
    have hcr := card_crossing_le_branch_crossings hb hz₀ hφ ({v₀} : Finset V)
    rw [hls, List.map_nil, List.sum_nil] at hcr
    have hmem : v₀ ∈ ({v₀} : Finset V).filter fun v ↦ π v ∉ ({v₀} : Finset V) := by
      simp [hπ_v0, h02.symm]
    have hpos : 0 < (({v₀} : Finset V).filter fun v ↦ π v ∉ ({v₀} : Finset V)).card :=
      Finset.card_pos.mpr ⟨v₀, hmem⟩
    omega
  | cons L tl =>
    have htl : tl = [] := by
      rw [hls] at hle1
      cases tl with
      | nil => rfl
      | cons _ _ => simp at hle1
    subst htl
    by_cases hex : ∃ g ∈ L.gates, g.u = v₀ ∨ g.v = v₀
    · rcases hex with ⟨g₀, hg₀, hv₀⟩
      let w : V := if g₀.u = v₀ then g₀.v else g₀.u
      let S : Finset V := {v₀, w}
      have hg₀_eq : (g₀.u = v₀ ∧ g₀.v = w) ∨ (g₀.u = w ∧ g₀.v = v₀) := by
        rcases hv₀ with hu | hv
        · exact Or.inl ⟨hu, by simp [w, hu]⟩
        · exact Or.inr ⟨by simp [w, hv], hv⟩
      have hcr0 : L.crossingCount S = 0 := by
        rw [GateLayer.crossingCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g hg
        simp only [decide_eq_true_eq]
        by_cases hgg : g = g₀
        · subst hgg
          rcases hg₀_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> apply h <;> simp [S, hu, hv]
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> apply h <;> simp [S, hu, hv]
        · -- `g ≠ g₀`, so by `L.nodup_endpoints`, neither `g.u` nor `g.v` lies in `{g₀.u, g₀.v} = S`
          have hdisj_ep : ∀ gs : List (EdgeGate G), (gs.flatMap fun e ↦ [e.u, e.v]).Nodup →
              ∀ e₁ ∈ gs, ∀ e₂ ∈ gs, e₁ ≠ e₂ →
                e₁.u ≠ e₂.u ∧ e₁.u ≠ e₂.v ∧ e₁.v ≠ e₂.u ∧ e₁.v ≠ e₂.v := by
            intro gs
            induction gs with
            | nil => intro _ _ h; cases h
            | cons hd rest ih =>
              intro hnd e₁ he₁ e₂ he₂ hne
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
                List.mem_cons, not_or] at hnd
              rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
                rcases List.mem_cons.mp he₂ with rfl | he₂'
              · exact (hne rfl).elim
              · refine ⟨?_, ?_, ?_, ?_⟩
                · intro h; exact hnd.1.2 (List.mem_flatMap.mpr ⟨e₂, he₂', by simp [h]⟩)
                · intro h; exact hnd.1.2 (List.mem_flatMap.mpr ⟨e₂, he₂', by simp [h]⟩)
                · intro h; exact hnd.2.1 (List.mem_flatMap.mpr ⟨e₂, he₂', by simp [h]⟩)
                · intro h; exact hnd.2.1 (List.mem_flatMap.mpr ⟨e₂, he₂', by simp [h]⟩)
              · refine ⟨?_, ?_, ?_, ?_⟩
                · intro h; exact hnd.1.2 (List.mem_flatMap.mpr ⟨e₁, he₁', by simp [h]⟩)
                · intro h; exact hnd.2.1 (List.mem_flatMap.mpr ⟨e₁, he₁', by simp [h]⟩)
                · intro h; exact hnd.1.2 (List.mem_flatMap.mpr ⟨e₁, he₁', by simp [h]⟩)
                · intro h; exact hnd.2.1 (List.mem_flatMap.mpr ⟨e₁, he₁', by simp [h]⟩)
              · exact ih hnd.2.2 e₁ he₁' e₂ he₂' hne
          have hd := hdisj_ep L.gates L.nodup_endpoints g hg g₀ hg₀ hgg
          have hgu : g.u ∉ S := by
            rcases hg₀_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [S, ← hu, ← hv, hd.1, hd.2.1]
          have hgv : g.v ∉ S := by
            rcases hg₀_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [S, ← hu, ← hv, hd.2.2.1, hd.2.2.2]
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact hgu h
          · exact hgv h
      have hcr := card_crossing_le_branch_crossings hb hz₀ hφ S
      rw [hls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcr0] at hcr
      -- Yet `S = {v₀, w}` is NOT `π`-invariant!
      have hpos : 0 < (S.filter fun v ↦ π v ∉ S).card := by
        by_cases hw2 : w = v₂
        · refine Finset.card_pos.mpr ⟨v₂, Finset.mem_filter.mpr ⟨by simp [S, hw2], ?_⟩⟩
          simp [S, hw2, hπ_v2, h01.symm, h12]
        · refine Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨by simp [S], ?_⟩⟩
          simp [S, hπ_v0, h02.symm, Ne.symm hw2]
      omega
    · -- `v₀` appears in NO gate of `L`, so `L.crossingCount {v₀} = 0`
      have hcr0 : L.crossingCount ({v₀} : Finset V) = 0 := by
        rw [GateLayer.crossingCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g hg
        simp only [decide_eq_true_eq]
        rintro (⟨hu, _⟩ | ⟨_, hv⟩)
        · exact hex ⟨g, hg, Or.inl (Finset.mem_singleton.mp hu)⟩
        · exact hex ⟨g, hg, Or.inr (Finset.mem_singleton.mp hv)⟩
      have hcr := card_crossing_le_branch_crossings hb hz₀ hφ ({v₀} : Finset V)
      rw [hls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcr0] at hcr
      have hpos : 0 < (({v₀} : Finset V).filter fun v ↦ π v ∉ ({v₀} : Finset V)).card :=
        Finset.card_pos.mpr ⟨v₀, by simp [hπ_v0, h02.symm]⟩
      omega

end CutRank

/-! ### 3. Theorem 3.3 (`diam_bound`): `diam(G) ≤ rt_swap(G)` and Lemma 6.1 -/

section DiameterBound

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

/-- Every token moves by graph distance at most `P.depth` during any swap protocol `P`. -/
theorem SwapProtocol.dist_eval_le_depth (hconn : G.Connected) (P : SwapProtocol G a)
    (v : V) (k : Fin (a + 1)) :
    G.dist v (P.eval (v, k)).1 ≤ P.depth := by
  rw [SwapProtocol.eval_eq, SwapProtocol.depth_eq, Equiv.trans_apply, SwapLayer.localSitePerm_apply]
  suffices h : ∀ (s : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))))
      (u : V) (j : Fin (a + 1)),
      G.dist u (SwapProtocol.evalSteps s (u, j)).1 ≤ s.length by
    exact h P.steps v (P.initLocal v k)
  intro s
  induction s with
  | nil => intro u j; simp [SwapProtocol.evalSteps_nil]
  | cons hd tl ih =>
    rcases hd with ⟨L, post⟩
    intro u j
    rw [SwapProtocol.evalSteps_cons, Equiv.trans_apply, Equiv.trans_apply, List.length_cons]
    let p₁ := L.toSitePerm a (u, j)
    have hstep1 : G.dist u p₁.1 ≤ 1 := by
      by_cases hj : j = 0
      · subst hj
        simp only [p₁, SwapLayer.toSitePerm_zero]
        by_cases hfix : L.perm u = u
        · rw [hfix, SimpleGraph.dist_self]; exact Nat.zero_le 1
        · exact (G.dist_eq_one_iff_adj.mpr (L.adj_of_ne u hfix)).le
      · simp only [p₁, SwapLayer.toSitePerm_ne_zero _ _ _ hj, SimpleGraph.dist_self]
        exact Nat.zero_le 1
    have hre : SwapLayer.localSitePerm post p₁ = (p₁.1, post p₁.1 p₁.2) := by
      rcases p₁ with ⟨w, l⟩; exact SwapLayer.localSitePerm_apply post w l
    have h2 := ih p₁.1 (post p₁.1 p₁.2)
    have htri : G.dist u (SwapProtocol.evalSteps tl (p₁.1, post p₁.1 p₁.2)).1 ≤
        G.dist u p₁.1 + G.dist p₁.1 (SwapProtocol.evalSteps tl (p₁.1, post p₁.1 p₁.2)).1 := by
      obtain ⟨w₁, hw₁⟩ := hconn.exists_walk_length_eq_dist u p₁.1
      obtain ⟨w₂, hw₂⟩ := hconn.exists_walk_length_eq_dist p₁.1
        (SwapProtocol.evalSteps tl (p₁.1, post p₁.1 p₁.2)).1
      have hlen := G.dist_le (w₁.append w₂)
      rw [Walk.length_append, hw₁, hw₂] at hlen
      exact hlen
    rw [hre]
    omega

/-- Per-vertex distance lower bound on swap routing time (`main.tex` Theorem 3.3). -/
theorem dist_le_swapRoutingTime [Finite V] (hconn : G.Connected) (a : ℕ)
    (π : Equiv.Perm V) (v : V) :
    G.dist v (π v) ≤ swapRoutingTime G a π := by
  obtain ⟨P, hd, hP⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π
  have hP' := (SwapProtocol.implements_iff P π).mp hP v
  have h := SwapProtocol.dist_eval_le_depth hconn P v 0
  rw [hP', hd] at h
  exact h

/-- **Theorem 3.3 (`diam_bound`)**: For every connected finite graph `G` and any `a : ℕ`,
`diam(G) ≤ rt_swap(G)`. -/
theorem diam_le_worstSwapRoutingTime [Fintype V] [DecidableEq V] (hconn : G.Connected) (a : ℕ) :
    G.diam ≤ worstSwapRoutingTime G a := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [← huv]
  have h := dist_le_swapRoutingTime hconn a (Equiv.swap u v) u
  rw [Equiv.swap_apply_left] at h
  exact h.trans (swapRoutingTime_le_worst a (Equiv.swap u v))

/-- **Sharpened Lemma 6.1** (repairing the omitted `- 1` in `main.tex` L629–631):
combining Theorem 3.2 (`cut_bound`) and Theorem 3.3 (`diam_bound`) yields
`max (2 / c(G) - 1) (diam(G)) ≤ rt_swap(G)`. -/
theorem max_cut_diam_le_worstSwapRoutingTime [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (a : ℕ) :
    max ((2 : ℝ) / vertexExpansion G - 1) (G.diam : ℝ) ≤ (worstSwapRoutingTime G a : ℝ) := by
  apply max_le
  · exact two_div_vertexExpansion_sub_one_le_worstSwapRoutingTime hconn hcard a
  · exact_mod_cast diam_le_worstSwapRoutingTime hconn a

/-- **Disproof of literal Lemma 6.1 (`main.tex` L629–631)**:
The paper writes `rt_swap(G) ≥ max {2 / c(G), diam(G)}`, inadvertently dropping `- 1` from
Theorem 3.2 (`2 / c(G) - 1`). On the complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`),
`c(K₂) = 1`, `diam(K₂) = 1`, and `rt_swap(K₂) = 1 < 2 = max {2 / c(K₂), diam(K₂)}`. -/
theorem lemma_6_1_literal_counterexample (a : ℕ) :
    let K₂ : SimpleGraph (Fin 2) := ⊤
    K₂.Connected ∧
      vertexExpansion K₂ = 1 ∧
      K₂.diam = 1 ∧
      worstSwapRoutingTime K₂ a = 1 ∧
      (worstSwapRoutingTime K₂ a : ℝ) < max ((2 : ℝ) / vertexExpansion K₂) (K₂.diam : ℝ) := by
  let K₂ : SimpleGraph (Fin 2) := ⊤
  have hconn : K₂.Connected := SimpleGraph.connected_top
  have hc : vertexExpansion K₂ = 1 := by
    apply le_antisymm (vertexExpansion_le_one K₂ (by simp))
    exact (two_div_card_le_vertexExpansion hconn (by simp)).trans_eq' (by norm_num)
  have hdiam : K₂.diam = 1 := SimpleGraph.diam_top
  have hrt : worstSwapRoutingTime K₂ a = 1 := by
    apply le_antisymm
    · apply worstSwapRoutingTime_le
      intro π
      by_cases h1 : π = 1
      · subst h1
        exact (swapRoutingTime_le_of_implements (SwapProtocol.id K₂ a)
          SwapProtocol.implements_id).trans (by simp)
      · have hswap : π = Equiv.swap (0 : Fin 2) 1 := by
          ext i
          fin_cases i
          · change (π 0).1 = (Equiv.swap (0 : Fin 2) 1 0).1
            rw [Equiv.swap_apply_left]
            by_contra h0
            have hp0 : π 0 = 0 := by have := (π 0).isLt; exact Fin.ext (by omega)
            have hp1 : π 1 = 1 := by
              have hne : π 1 ≠ π 0 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (π.injective h)
              rw [hp0] at hne; have := (π 1).isLt; exact Fin.ext (by omega)
            exact h1 (Equiv.ext fun j ↦ by fin_cases j <;> assumption)
          · change (π 1).1 = (Equiv.swap (0 : Fin 2) 1 1).1
            rw [Equiv.swap_apply_right]
            by_contra h1'
            have hp1 : π 1 = 1 := by have := (π 1).isLt; exact Fin.ext (by omega)
            have hp0 : π 0 = 0 := by
              have hne : π 0 ≠ π 1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (π.injective h)
              rw [hp1] at hne; have := (π 0).isLt; exact Fin.ext (by omega)
            exact h1 (Equiv.ext fun j ↦ by fin_cases j <;> assumption)
        subst hswap
        have hadj : K₂.Adj (0 : Fin 2) 1 := by simp [K₂]
        have hP := SwapProtocol.implements_ofLayer (SwapLayer.single hadj) (a := a)
        rw [SwapLayer.single_perm] at hP
        exact (swapRoutingTime_le_of_implements _ hP).trans (by simp)
    · have h := diam_le_worstSwapRoutingTime hconn a
      rwa [hdiam] at h
  refine ⟨hconn, hc, hdiam, hrt, ?_⟩
  rw [hc, hdiam, hrt]
  norm_num

end DiameterBound

end Papers.arxiv_2204_04185
