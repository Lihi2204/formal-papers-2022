module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09800.AnalyticBounds
public import Papers.arxiv_2209_09800.PlaneFaceExistence

import PaperLib.Geometry.Polygon.EarClipping
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Harborth's Penny Graph Edge Bound (Theorem 1)

Formalization of Harborth's 1974 sharp upper bound on the number of edges of a finite penny graph,
`e ≤ 3n - √(12n - 3)` (Theorem 1 / `\label{thm0}`, `main.tex:56–59`),
proved directly by strong induction on `n = Nat.card V` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with a `7`-vertex $2$-connected tightness witness
`unitWheelSixGraph` (`12 = 3 * 7 - √(12 * 7 - 3)`).

## Main declarations

- **Harborth's penny graph bound**: `IsPennyDrawing.natCard_edgeSet_le`,
  `IsPennyGraph.natCard_edgeSet_le`, `IsPennyGraph.card_edgeFinset_le`,
  `IsPennyGraph.card_edgeFinset_le_floor`.
- **Concrete `> 4` vertex $2$-connected tightness witness**: `unitWheelSixGraph`,
  `unitWheelSixPlacement`, `isPennyDrawing_unitWheelSixGraph`, `isPennyGraph_unitWheelSixGraph`,
  `isVertexConnected_two_unitWheelSixGraph`, `card_edgeFinset_unitWheelSixGraph`,
  `unitWheelSixGraph_tightness`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Section 1 (`main.tex:54–60`), Theorem `\label{thm0}`: `IsPennyDrawing.natCard_edgeSet_le`,
  `IsPennyGraph.natCard_edgeSet_le`, `IsPennyGraph.card_edgeFinset_le`,
  `IsPennyGraph.card_edgeFinset_le_floor`, and tightness witness `unitWheelSixGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function Set SimpleGraph
open scoped Real

/-! ### 1. Induced edge-set splitting and separated finite-set counting -/

section Helpers

private lemma edgeSet_ncard_split {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hAB : ∀ u v : V, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hno : ∀ u v : V, G.Adj u v → ¬ ((u ∈ A ∧ v ∈ A) ∧ (u ∈ B ∧ v ∈ B))) :
    G.edgeSet.ncard = (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
  let EA : Set (Sym2 V) := Sym2.map Subtype.val '' (G.induce A).edgeSet
  let EB : Set (Sym2 V) := Sym2.map Subtype.val '' (G.induce B).edgeSet
  have hEA : EA.ncard = (G.induce A).edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hEB : EB.ncard = (G.induce B).edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hdisj : Disjoint EA EB := by
    refine Set.disjoint_left.mpr fun e heA heB ↦ ?_
    obtain ⟨eA, heA', rfl⟩ := heA
    obtain ⟨eB, heB', heq⟩ := heB
    revert heA' heB' heq
    refine Sym2.ind (fun x y ↦ ?_) eA
    refine Sym2.ind (fun x' y' ↦ ?_) eB
    intro hadjA hadjB heq
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
    have hG : G.Adj x.1 y.1 := hadjA
    rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hno x.1 y.1 hG ⟨⟨x.2, y.2⟩, ⟨hx ▸ x'.2, hy ▸ y'.2⟩⟩
    · exact hno x.1 y.1 hG ⟨⟨x.2, y.2⟩, ⟨hy ▸ y'.2, hx ▸ x'.2⟩⟩
  have hun : EA ∪ EB = G.edgeSet := by
    ext e
    constructor
    · rintro (⟨eA, heA, rfl⟩ | ⟨eB, heB, rfl⟩)
      · revert heA; refine Sym2.ind (fun x y h ↦ ?_) eA
        exact G.mem_edgeSet.mpr h
      · revert heB; refine Sym2.ind (fun x y h ↦ ?_) eB
        exact G.mem_edgeSet.mpr h
    · intro huv; revert huv
      refine Sym2.ind (fun u v huv ↦ ?_) e
      rcases hAB u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact .inl ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, by simp⟩
      · exact .inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, by simp⟩
  rw [← hun, Set.ncard_union_eq hdisj (Set.toFinite EA) (Set.toFinite EB), hEA, hEB]

private lemma card_le_of_separated_Icc {α : Type*} :
    ∀ k : ℕ, ∀ (s : Finset α) (f : α → ℝ) {lo hi δ : ℝ},
      s.card = k → s.Nonempty → 0 ≤ δ →
      (∀ a ∈ s, lo ≤ f a ∧ f a ≤ hi) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ ≤ |f a - f b|) →
      ((s.card : ℝ) - 1) * δ ≤ hi - lo
  | 0, s, _, _, _, _, hcard, hs, _, _, _ => by
      exfalso; rw [Finset.card_eq_zero.mp hcard] at hs; exact Finset.not_nonempty_empty hs
  | 1, s, f, lo, hi, δ, hcard, hs, _, hbd, _ => by
      obtain ⟨a, ha⟩ := hs
      have hlo := (hbd a ha).1
      have hhi := (hbd a ha).2
      rw [hcard]; norm_num; linarith
  | k + 2, s, f, lo, hi, δ, hcard, hs, hδ, hbd, hsep => by
      classical
      obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image s f hs
      let s' := s.erase m
      have hs'_card : s'.card = k + 1 := by
        dsimp only [s']; have := Finset.card_erase_add_one hm_mem; omega
      have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
      have hbd' : ∀ a ∈ s', lo + δ ≤ f a ∧ f a ≤ hi := by
        intro a ha
        obtain ⟨hne, ha_mem⟩ := Finset.mem_erase.mp ha
        have hma : f m ≤ f a := hm_min a ha_mem
        have hdiff : δ ≤ |f a - f m| := hsep a ha_mem m hm_mem hne
        rw [abs_of_nonneg (sub_nonneg.mpr hma)] at hdiff
        exact ⟨by linarith [(hbd m hm_mem).1], (hbd a ha_mem).2⟩
      have hsep' : ∀ a ∈ s', ∀ b ∈ s', a ≠ b → δ ≤ |f a - f b| := fun a ha b hb hab ↦
        hsep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
      have hih := card_le_of_separated_Icc (k + 1) s' f hs'_card hs'_ne hδ hbd' hsep'
      rw [hs'_card] at hih
      rw [hcard]
      push_cast at hih ⊢
      linarith

private lemma le_abs_sub_ccwAngle_of_one_le_dist {u v₁ v₂ : ℂ}
    (hu : u ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hn₁ : ‖v₁‖ = 1) (hn₂ : ‖v₂‖ = 1) (hdist : 1 ≤ ‖v₂ - v₁‖) :
    π / 3 ≤ |Polygon.ccwAngle u v₁ - Polygon.ccwAngle u v₂| := by
  have hord : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → ‖a‖ = 1 → ‖b‖ = 1 → 1 ≤ ‖b - a‖ →
      Polygon.ccwAngle u a ≤ Polygon.ccwAngle u b →
      π / 3 ≤ Polygon.ccwAngle u b - Polygon.ccwAngle u a := by
    intro a b ha hb hna hnb hba hab
    have hadd := Polygon.ccwAngle_add_ccwAngle hu hb ha hab
    set θ : ℝ := Polygon.ccwAngle a b
    have hθ_nonneg : 0 ≤ θ := Polygon.ccwAngle_nonneg a b
    have hθ_eq : θ = Polygon.ccwAngle u b - Polygon.ccwAngle u a := by linarith
    rw [← hθ_eq]
    set w : ℂ := b / a
    have hw_norm : ‖w‖ = 1 := by simp [w, hna, hnb]
    have hw_sub : 1 ≤ ‖w - 1‖ := by
      have h1 : w - 1 = (b - a) / a := by dsimp [w]; rw [sub_div, div_self ha]
      rw [h1, norm_div, hna, div_one]; exact hba
    have hw_sq : w.re * w.re + w.im * w.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw_norm, one_pow]
    have hw_sub_sq : 1 ≤ (w.re - 1) * (w.re - 1) + w.im * w.im := by
      have hsq : 1 ≤ ‖w - 1‖ ^ 2 := by nlinarith
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero] at hsq
    have hre_le : w.re ≤ 1 / 2 := by linarith
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = w := by
      have hpol := Polygon.norm_mul_exp_ccwAngle_mul_I a b
      change (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = w at hpol
      rwa [hw_norm, Complex.ofReal_one, one_mul] at hpol
    have hcos : Real.cos θ ≤ 1 / 2 := by
      have hcongr := congrArg Complex.re hexp
      rw [Complex.exp_ofReal_mul_I_re] at hcongr
      linarith
    rcases le_or_gt θ π with hle_pi | hgt_pi
    · by_contra hlt
      push Not at hlt
      have hcos_lt : Real.cos (π / 3) < Real.cos θ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hθ_nonneg (by linarith [Real.pi_pos]) hlt
      rw [Real.cos_pi_div_three] at hcos_lt
      linarith
    · linarith [Real.pi_pos]
  rcases le_total (Polygon.ccwAngle u v₁) (Polygon.ccwAngle u v₂) with h12 | h21
  · have h := hord hv₁ hv₂ hn₁ hn₂ hdist h12
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]; exact h
  · have hdist' : 1 ≤ ‖v₁ - v₂‖ := by rwa [norm_sub_rev]
    have h := hord hv₂ hv₁ hn₂ hn₁ hdist' h21
    rw [abs_of_nonneg (sub_nonneg.mpr h21)]; exact h

end Helpers

/-! ### 2. Boundary degree sum and outer-cycle peeling for 2-connected drawings -/

section BoundaryDegreeAndPeel

private lemma val_finRotate_eq_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k => rw [finRotate_apply, Fin.val_add]; simp

private lemma adj_cycle_step {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (i : Fin C.length) :
    G.Adj C[i.1] (C[(finRotate C.length i).1]'(finRotate C.length i).2) := by
  simpa only [val_finRotate_eq_mod hC.length_pos i] using hC.2.2 i.1 i.2

private lemma sym2_cycle_step_injective {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    Function.Injective (fun i : Fin C.length ↦
      s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)) := by
  intro i j heq
  have hn : 3 ≤ C.length := hC.2.1
  have hmod_i := val_finRotate_eq_mod hC.length_pos i
  have hmod_j := val_finRotate_eq_mod hC.length_pos j
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
  · exfalso
    have hi : i.1 = (j.1 + 1) % C.length :=
      ((List.Nodup.getElem_inj_iff hC.1).mp h1).trans hmod_j
    have hj : (i.1 + 1) % C.length = j.1 :=
      hmod_i.symm.trans ((List.Nodup.getElem_inj_iff hC.1).mp h2)
    by_cases hij1 : i.1 + 1 < C.length <;> by_cases hjj1 : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hij1] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
    · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
      rw [Nat.mod_eq_of_lt hij1] at hj; rw [hj_eq, Nat.mod_self] at hi; omega
    · have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
      rw [hi_eq, Nat.mod_self] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
    · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
      have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
      rw [hj_eq, Nat.mod_self] at hi; omega

private lemma ncard_cycleEdgeSet_eq {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    (ChenYuPlanar.cycleEdgeSet C).ncard = C.length := by
  let f : Fin C.length → Sym2 V :=
    fun i ↦ s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)
  have hrange : range f = ChenYuPlanar.cycleEdgeSet C := by
    ext e
    refine ⟨fun ⟨i, he⟩ ↦ ⟨i.1, i.2, ?_⟩, fun ⟨k, hk, he⟩ ↦ ⟨⟨k, hk⟩, ?_⟩⟩
    · have hf : f i = s(C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos i]
      exact hf ▸ he.symm
    · have hf :
          f ⟨k, hk⟩ = s(C[k], C[(k + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos ⟨k, hk⟩]
      exact hf.symm ▸ he.symm
  rw [← hrange, Set.ncard_range_of_injective (sym2_cycle_step_injective hC), Nat.card_fin]

private lemma mem_cycleEdgeSet_adj_eq {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (j : Fin C.length) (w : V)
    (he : s(C[j.1], w) ∈ ChenYuPlanar.cycleEdgeSet C) :
    w = C[(finRotate C.length j).1]'(finRotate C.length j).2 ∨
      w = C[((finRotate C.length).symm j).1]'((finRotate C.length).symm j).2 := by
  obtain ⟨k, hk, heq⟩ := he
  have hmod : C[(k + 1) % C.length]'(Nat.mod_lt _ hC.length_pos) =
      C[(finRotate C.length ⟨k, hk⟩).1]'(finRotate C.length ⟨k, hk⟩).2 := by
    simp only [val_finRotate_eq_mod hC.length_pos]
  rw [hmod] at heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hjk : j = ⟨k, hk⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
    subst hjk; exact .inl h2
  · have hjk : j = finRotate C.length ⟨k, hk⟩ :=
      Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
    have hkj : ⟨k, hk⟩ = (finRotate C.length).symm j := by rw [hjk, Equiv.symm_apply_apply]
    right; rw [h2, ← hkj]

private lemma sum_ncard_neighborSet_of_posOriented {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hP : IsPennyDrawing G p) (D : MatchstickFaceDecomp G p)
    (Q : Polygon ℂ D.outerCycle.length) (hQ : Q.IsPositivelyOriented)
    (vOf : Fin D.outerCycle.length → V)
    (hQ_eq : ∀ i : Fin D.outerCycle.length, Q i = planeToComplexL2 (p (vOf i)))
    (hQ_int : Q.interiorRegion =
      TauCeti.jordanInside (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) D.outerCycle))
    (hQ_out : ∀ i : Fin D.outerCycle.length,
      G.Adj (vOf i) (vOf (finRotate D.outerCycle.length i)))
    (hQ_other : ∀ i : Fin D.outerCycle.length, ∀ w : V, G.Adj (vOf i) w →
      w ≠ vOf (finRotate D.outerCycle.length i) →
      w ≠ vOf ((finRotate D.outerCycle.length).symm i) →
      s(vOf i, w) ∉ ChenYuPlanar.cycleEdgeSet D.outerCycle) :
    ∑ i : Fin D.outerCycle.length, (G.neighborSet (vOf i)).ncard ≤
      4 * D.outerCycle.length - 6 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hb : 3 ≤ D.outerCycle.length := by
    have := D.three_le_outerLength; rwa [D.outerLength_def] at this
  have hdeg_le : ∀ i : Fin D.outerCycle.length,
      (((G.neighborSet (vOf i)).ncard : ℝ) - 1) * (π / 3) ≤ Q.interiorAngle i := by
    intro i
    let v := vOf i
    let z : V → ℂ := fun w ↦ planeToComplexL2 (p w) - planeToComplexL2 (p v)
    let θ : V → ℝ := fun w ↦ Polygon.ccwAngle (Q.outVec i) (z w)
    let Nv : Finset V := G.neighborFinset v
    have hNv_card : Nv.card = (G.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset Nv, G.coe_neighborFinset]
    have hNv_ne : Nv.Nonempty :=
      ⟨vOf (finRotate D.outerCycle.length i), by simpa [Nv] using hQ_out i⟩
    have hz_norm : ∀ {w : V}, G.Adj v w → ‖z w‖ = 1 := fun {w} hadj ↦ by
      have hsub : z w = planeToComplexL2 (p w - p v) := by dsimp [z]; rw [map_sub]
      rw [hsub, planeToComplexL2.norm_map, ← dist_eq_norm, _root_.dist_comm]
      exact hP.isMatchstickDrawing.dist_eq_one hadj
    have hθ_bd : ∀ w ∈ Nv, 0 ≤ θ w ∧ θ w ≤ Q.interiorAngle i := fun w hw ↦ by
      have hadj : G.Adj v w := by simpa [Nv] using hw
      refine ⟨Polygon.ccwAngle_nonneg _ _, ?_⟩
      by_cases hw_out : w = vOf (finRotate D.outerCycle.length i)
      · subst hw_out
        have hz_out : z (vOf (finRotate D.outerCycle.length i)) = Q.outVec i := by
          dsimp [z, v]; rw [Polygon.outVec_def, hQ_eq, hQ_eq]
        rw [show θ (vOf (finRotate D.outerCycle.length i)) =
            Polygon.ccwAngle (Q.outVec i) (Q.outVec i) from by dsimp [θ]; rw [hz_out],
          Polygon.ccwAngle_self, Polygon.interiorAngle_def]
        exact Polygon.ccwAngle_nonneg _ _
      · by_cases hw_in : w = vOf ((finRotate D.outerCycle.length).symm i)
        · subst hw_in
          have hz_in : z (vOf ((finRotate D.outerCycle.length).symm i)) = Q.inVec i := by
            dsimp [z, v]; rw [Polygon.inVec_def, hQ_eq, hQ_eq]
          rw [show θ (vOf ((finRotate D.outerCycle.length).symm i)) =
              Polygon.ccwAngle (Q.outVec i) (Q.inVec i) from by dsimp [θ]; rw [hz_in],
            ← Polygon.interiorAngle_def]
        · have hs_not := hQ_other i w hadj hw_out hw_in
          have hsub_in := D.outer_isOuterCycle.edge_image_Ioo_subset_jordanInside hadj hs_not
          rw [← hQ_int, image_Ioo_straightLineArc,
            image_openSegment_of_isometry planeToComplexL2.isometry] at hsub_in
          have hsub_seg : openSegment ℝ (Q i) (planeToComplexL2 (p w)) ⊆ Q.interiorRegion := by
            simpa [hQ_eq i, v] using hsub_in
          have hq_ne : planeToComplexL2 (p w) ≠ Q i := by
            rw [hQ_eq i, ← sub_ne_zero]
            exact norm_ne_zero_iff.mp (by rw [hz_norm hadj]; norm_num)
          have hsec := hQ.inOpenCCWSector_of_openSegment_subset i hq_ne hsub_seg
          rw [Polygon.inOpenCCWSector_iff, ← Polygon.interiorAngle_def] at hsec
          exact (by simpa [θ, z, v, hQ_eq i] using hsec.2.2.le)
    have hθ_sep : ∀ w₁ ∈ Nv, ∀ w₂ ∈ Nv, w₁ ≠ w₂ → π / 3 ≤ |θ w₁ - θ w₂| :=
      fun w₁ hw₁ w₂ hw₂ hne ↦ by
        have hadj₁ : G.Adj v w₁ := by simpa [Nv] using hw₁
        have hadj₂ : G.Adj v w₂ := by simpa [Nv] using hw₂
        have hn₁ : ‖z w₁‖ = 1 := hz_norm hadj₁
        have hn₂ : ‖z w₂‖ = 1 := hz_norm hadj₂
        have hz₁ : z w₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hn₁]; norm_num)
        have hz₂ : z w₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hn₂]; norm_num)
        have hdist : 1 ≤ ‖z w₂ - z w₁‖ := by
          have hdiff : z w₂ - z w₁ = planeToComplexL2 (p w₂ - p w₁) := by
            dsimp [z]; rw [sub_sub_sub_cancel_right, ← map_sub]
          rw [hdiff, planeToComplexL2.norm_map, ← dist_eq_norm, _root_.dist_comm]
          exact hP.one_le_dist hne
        exact le_abs_sub_ccwAngle_of_one_le_dist
          (hQ.isSimple.outVec_ne_zero i) hz₁ hz₂ hn₁ hn₂ hdist
    have hbound := card_le_of_separated_Icc Nv.card Nv θ rfl hNv_ne (by positivity [Real.pi_pos])
      hθ_bd hθ_sep
    rwa [hNv_card, sub_zero] at hbound
  have hsum_angle :
      ((∑ i : Fin D.outerCycle.length, ((G.neighborSet (vOf i)).ncard : ℝ)) -
          (D.outerCycle.length : ℝ)) * (π / 3) ≤
        ((D.outerCycle.length : ℝ) - 2) * π := by
    calc ((∑ i : Fin D.outerCycle.length, ((G.neighborSet (vOf i)).ncard : ℝ)) -
            (D.outerCycle.length : ℝ)) * (π / 3)
        = ∑ i : Fin D.outerCycle.length,
            (((G.neighborSet (vOf i)).ncard : ℝ) - 1) * (π / 3) := by
            rw [← Finset.sum_mul]; congr 1
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin D.outerCycle.length, Q.interiorAngle i :=
          Finset.sum_le_sum fun i _ ↦ hdeg_le i
      _ = ((D.outerCycle.length : ℝ) - 2) * π := hQ.sum_interiorAngle_eq
  have hsum_angle' :
      ((∑ i : Fin D.outerCycle.length, ((G.neighborSet (vOf i)).ncard : ℝ)) -
          (D.outerCycle.length : ℝ)) * (π / 3) ≤
        (3 * ((D.outerCycle.length : ℝ) - 2)) * (π / 3) :=
    hsum_angle.trans_eq (by ring)
  have hreal :
      (∑ i : Fin D.outerCycle.length, ((G.neighborSet (vOf i)).ncard : ℝ)) -
          (D.outerCycle.length : ℝ) ≤
        3 * ((D.outerCycle.length : ℝ) - 2) :=
    le_of_mul_le_mul_right hsum_angle' (by positivity [Real.pi_pos])
  have hcast :
      ((∑ i : Fin D.outerCycle.length, (G.neighborSet (vOf i)).ncard : ℕ) : ℝ) ≤
        ((4 * D.outerCycle.length - 6 : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith
  exact_mod_cast hcast

private lemma sum_ncard_neighborSet_outerCycle_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hP : IsPennyDrawing G p) (D : MatchstickFaceDecomp G p) :
    ∑ i : Fin D.outerCycle.length, (G.neighborSet D.outerCycle[i.1]).ncard ≤
      4 * D.outerCycle.length - 6 := by
  have hC : ChenYuPlanar.IsSimpleCycle G D.outerCycle := D.outer_isOuterCycle.cycle
  have : NeZero D.outerCycle.length := neZero_length_of_isSimpleCycle hC
  let P : Polygon ℂ D.outerCycle.length := (cyclePolygon p D.outerCycle).map planeToComplexL2
  have hP_simple : P.IsSimple ℝ := D.isSimple_outerCycle.map_planeToComplexL2
  have hP_int : P.interiorRegion =
      TauCeti.jordanInside (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) D.outerCycle) := by
    have h1 := D.matchstick.openEnclosedRegion_cyclePolygon hC
    rw [Polygon.openEnclosedRegion_def] at h1
    ext z; simpa using Set.ext_iff.mp h1 (planeToComplexL2.symm z)
  rcases hP_simple.isPositivelyOriented_or_reverse with hpos | hrev
  · exact sum_ncard_neighborSet_of_posOriented hP D P hpos (fun i ↦ D.outerCycle[i.1])
      (fun i ↦ by simp [P, Polygon.map_apply, cyclePolygon_apply])
      hP_int (fun i ↦ adj_cycle_step hC i)
      (fun i w hadj hw_out hw_in he ↦ by
        rcases mem_cycleEdgeSet_adj_eq hC i w he with h1 | h2
        · exact hw_out h1
        · exact hw_in h2)
  · let vOf : Fin D.outerCycle.length → V := fun i ↦ D.outerCycle[(-i : Fin D.outerCycle.length).1]
    have hneg_rot : ∀ i : Fin D.outerCycle.length,
        -(finRotate D.outerCycle.length i) = (finRotate D.outerCycle.length).symm (-i) := fun i ↦
      ((finRotate D.outerCycle.length).symm_apply_eq.mpr (Fin.finRotate_neg_finRotate i).symm).symm
    have hneg_symm : ∀ i : Fin D.outerCycle.length,
        -((finRotate D.outerCycle.length).symm i) = finRotate D.outerCycle.length (-i) := fun i ↦ by
      have h := hneg_rot ((finRotate D.outerCycle.length).symm i)
      rw [Equiv.apply_symm_apply] at h
      exact (finRotate D.outerCycle.length).symm_apply_eq.mp h.symm
    have hsum := sum_ncard_neighborSet_of_posOriented hP D P.reverse hrev vOf
      (fun i ↦ by simp [P, Polygon.reverse_apply, Polygon.map_apply, cyclePolygon_apply, vOf])
      (by rw [Polygon.interiorRegion_reverse, hP_int])
      (fun i ↦ by
        have hadj_rev := adj_cycle_step hC ((finRotate D.outerCycle.length).symm (-i))
        rw [Equiv.apply_symm_apply] at hadj_rev
        simpa only [vOf, hneg_rot i] using hadj_rev.symm)
      (fun i w hadj hw_out hw_in he ↦ by
        rcases mem_cycleEdgeSet_adj_eq hC (-i) w he with h1 | h2
        · exact hw_in (by simpa only [vOf, hneg_symm i] using h1)
        · exact hw_out (by simpa only [vOf, hneg_rot i] using h2))
    have hsum' :
        ∑ i : Fin D.outerCycle.length, (G.neighborSet D.outerCycle[i.1]).ncard =
          ∑ i : Fin D.outerCycle.length, (G.neighborSet (vOf i)).ncard := by
      dsimp only [vOf]
      exact (Equiv.sum_comp (Equiv.neg (Fin D.outerCycle.length))
        fun j : Fin D.outerCycle.length ↦ (G.neighborSet D.outerCycle[j.1]).ncard).symm
    exact hsum'.le.trans hsum

private lemma edgeSet_ncard_peel_outerCycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hP : IsPennyDrawing G p)
    (D : MatchstickFaceDecomp G p) :
    G.edgeSet.ncard + 6 ≤
      (G.induce {v : V | v ∉ D.outerCycle}).edgeSet.ncard + 3 * D.outerCycle.length := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set C := D.outerCycle
  let S : Set V := {v : V | v ∉ C}
  have hC : ChenYuPlanar.IsSimpleCycle G C := D.outer_isOuterCycle.cycle
  have hb : 3 ≤ C.length := hC.2.1
  have hdeg := sum_ncard_neighborSet_outerCycle_le hP D
  let EG : Finset (Sym2 V) := G.edgeFinset
  let ES : Finset (Sym2 V) := EG.filter (fun e ↦ ∀ x ∈ e, x ∈ S)
  let EC : Finset (Sym2 V) := EG.filter (fun e ↦ ¬ (∀ x ∈ e, x ∈ S))
  have hEG_card : EG.card = G.edgeSet.ncard := by
    rw [← G.card_edgeSet, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hEG_split : EG.card = ES.card + EC.card :=
    (Finset.card_filter_add_card_filter_not (fun e ↦ ∀ x ∈ e, x ∈ S)).symm
  have hES_card : ES.card = (G.induce S).edgeSet.ncard := by
    have himg : Sym2.map Subtype.val '' (G.induce S).edgeSet = (ES : Set (Sym2 V)) := by
      ext e
      constructor
      · rintro ⟨e', he', rfl⟩
        revert he'
        refine Sym2.ind (fun x y hadj ↦ ?_) e'
        simp only [Finset.mem_coe, ES, Finset.mem_filter, EG, mem_edgeFinset, Sym2.map_mk]
        refine ⟨hadj, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.prop _
      · refine Sym2.ind (fun x y ↦ ?_) e
        intro hxy
        simp only [Finset.mem_coe, ES, Finset.mem_filter, EG, mem_edgeFinset] at hxy
        refine ⟨s(⟨x, hxy.2 x (Sym2.mem_mk_left _ _)⟩,
          ⟨y, hxy.2 y (Sym2.mem_mk_right _ _)⟩), hxy.1, by simp⟩
    rw [← Set.ncard_coe_finset ES, ← himg,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  let Ecyc := EC.filter (· ∈ ChenYuPlanar.cycleEdgeSet C)
  have hEcyc_card : Ecyc.card = C.length := by
    have hset : (Ecyc : Set (Sym2 V)) = ChenYuPlanar.cycleEdgeSet C := by
      ext e
      constructor
      · intro he; exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      · intro he
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, he⟩)
        · revert he; refine Sym2.ind (fun u v huv ↦ ?_) e
          exact mem_edgeFinset.mpr (hC.adj_of_mem_cycleEdgeSet huv)
        · revert he; refine Sym2.ind (fun u v huv hall ↦ ?_) e
          exact hall u (Sym2.mem_mk_left u v) (ChenYuPlanar.mem_of_mem_cycleEdgeSet huv).1
    rw [← Set.ncard_coe_finset Ecyc, hset, ncard_cycleEdgeSet_eq hC]
  have hpt : ∀ e ∈ EC,
      1 + (if e ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 0) ≤
        (Finset.univ.filter (fun i : Fin C.length ↦ C[i.1] ∈ e)).card := by
    intro e he
    have heEC := (Finset.mem_filter.mp he).2
    push Not at heEC
    obtain ⟨x, hx_e, hx_notS⟩ := heEC
    have hxC : x ∈ C := by simpa [S] using hx_notS
    split_ifs with he_cyc
    · revert he_cyc
      refine Sym2.ind (fun u v huv ↦ ?_) e
      have hadj : G.Adj u v := hC.adj_of_mem_cycleEdgeSet huv
      obtain ⟨huC, hvC⟩ := ChenYuPlanar.mem_of_mem_cycleEdgeSet huv
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp huC
      obtain ⟨iv, hiv, hveq⟩ := List.mem_iff_getElem.mp hvC
      rw [← hveq] at hadj ⊢
      let ju : Fin C.length := ⟨iu, hiu⟩
      let jv : Fin C.length := ⟨iv, hiv⟩
      have hne : ju ≠ jv := fun heq ↦ hadj.ne (congrArg (fun j : Fin C.length ↦ C[j.1]) heq)
      have hsub : ({ju, jv} : Finset (Fin C.length)) ⊆
          Finset.univ.filter (fun i : Fin C.length ↦ C[i.1] ∈ s(C[iu], C[iv])) := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left _ _⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right _ _⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at hle
    · obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hxC
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr
        ⟨⟨ix, hix⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_e⟩⟩)
  have hsum_EC :
      EC.card + C.length ≤ ∑ i : Fin C.length, (G.neighborSet C[i.1]).ncard := by
    have h1 : EC.card + Ecyc.card =
        ∑ e ∈ EC, (1 + if e ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.card_filter]
    have h2 : ∑ e ∈ EC, (1 + if e ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 0) ≤
        ∑ e ∈ EC, (Finset.univ.filter (fun i : Fin C.length ↦ C[i.1] ∈ e)).card :=
      Finset.sum_le_sum hpt
    have h3 : ∑ e ∈ EC, (Finset.univ.filter (fun i : Fin C.length ↦ C[i.1] ∈ e)).card =
        ∑ i : Fin C.length, (EC.filter (C[i.1] ∈ ·)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have h4 : ∀ i : Fin C.length, (EC.filter (C[i.1] ∈ ·)).card ≤ (G.neighborSet C[i.1]).ncard := by
      intro i
      let v := C[i.1]
      have himg : (G.neighborFinset v).image (fun w ↦ s(v, w)) = EG.filter (v ∈ ·) := by
        ext e
        simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_filter, EG, mem_edgeFinset]
        constructor
        · rintro ⟨w, hvw, rfl⟩; exact ⟨hvw, Sym2.mem_mk_left _ _⟩
        · refine Sym2.ind (fun x y ⟨hxy, hv⟩ ↦ ?_) e
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact ⟨y, hxy, rfl⟩
          · exact ⟨x, hxy.symm, Sym2.eq_swap⟩
      have hinj : Function.Injective (fun w : V ↦ s(v, w)) := fun a b hab ↦ by
        rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hcard_nb : (EG.filter (v ∈ ·)).card = (G.neighborSet v).ncard := by
        rw [← himg, Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset,
          G.coe_neighborFinset]
      rw [← hcard_nb]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    calc EC.card + C.length = EC.card + Ecyc.card := by rw [hEcyc_card]
      _ ≤ ∑ i : Fin C.length, (EC.filter (C[i.1] ∈ ·)).card := by linarith [h1, h2, h3]
      _ ≤ ∑ i : Fin C.length, (G.neighborSet C[i.1]).ncard := Finset.sum_le_sum fun i _ ↦ h4 i
  dsimp only [C, S] at *
  omega

end BoundaryDegreeAndPeel

/-! ### 3. Harborth's penny graph edge bound (Theorem 1) -/

section MainBound

private lemma natCard_edgeSet_le_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] {G : SimpleGraph V}
      {p : V → EuclideanSpace ℝ (Fin 2)},
      Nat.card V = n → IsPennyDrawing G p →
      (Nat.card G.edgeSet : ℝ) ≤ 3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G p hn hP
    classical
    rcases eq_or_ne n 0 with rfl | _
    · have hempty : IsEmpty V := Finite.card_eq_zero_iff.mp hn
      have hempE : G.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        revert he; refine Sym2.ind (fun u _ _ ↦ hempty.false u) e
      have hcard0 : Nat.card G.edgeSet = 0 := by rw [hempE]; simp
      have hsqrt0 : Real.sqrt (12 * ((0 : ℕ) : ℝ) - 3) = 0 :=
        Real.sqrt_eq_zero'.mpr (by norm_num)
      rw [hcard0, hsqrt0]; norm_num
    · have hne_V : Nonempty V := by
        let _ : Fintype V := Fintype.ofFinite V
        exact Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card, hn]; omega)
      by_cases hle4 : n ≤ 4
      · let _ : Fintype V := Fintype.ofFinite V
        have hsmall := hP.isMatchstickDrawing.isMatchstickGraph.natCard_edgeSet_le_of_card_le_four
          (by rw [← Nat.card_eq_fintype_card, hn]; exact hle4)
        rwa [← Nat.card_eq_fintype_card, hn] at hsmall
      · have hn5 : 5 ≤ n := by omega
        by_contra hlt
        push Not at hlt
        rw [Nat.card_coe_set_eq] at hlt
        by_cases hconn : G.Connected
        · by_cases hcut : ∃ v : V, G.IsCutVertex v
          · obtain ⟨v, hv⟩ := hcut
            obtain ⟨u, w, huv, hwv, _, hwalk⟩ :=
              SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
            let Vv : Set V := ({v} : Set V)ᶜ
            have hu_mem : u ∈ Vv := huv
            have hw_mem : w ∈ Vv := hwv
            let C₀ := (G.induce Vv).connectedComponentMk ⟨u, hu_mem⟩
            have hnot_reach : ¬ (G.induce Vv).Reachable ⟨u, hu_mem⟩ ⟨w, hw_mem⟩ := by
              rintro ⟨q⟩
              have hmap := hwalk (q.map (SimpleGraph.Embedding.induce _).toHom)
              erw [SimpleGraph.Walk.support_map, List.mem_map] at hmap
              rcases hmap with ⟨z, _, hz⟩
              exact z.2 (Set.mem_singleton_iff.mpr hz)
            let A : Set V := insert v (Subtype.val '' C₀.supp)
            let B : Set V := insert v (Subtype.val '' C₀.suppᶜ)
            have huA : u ∈ A := .inr ⟨⟨u, hu_mem⟩, rfl, rfl⟩
            have hwB : w ∈ B := .inr ⟨⟨w, hw_mem⟩, by
              rw [Set.mem_compl_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
                SimpleGraph.ConnectedComponent.eq]
              exact fun h ↦ hnot_reach h.symm, rfl⟩
            have hvA : v ∈ A := .inl rfl
            have hvB : v ∈ B := .inl rfl
            have hunAB : A ∪ B = Set.univ := by
              ext x
              simp only [Set.mem_union, Set.mem_univ, iff_true]
              by_cases hxv : x = v
              · exact .inl (hxv ▸ hvA)
              · by_cases hxC : (⟨x, hxv⟩ : Vv) ∈ C₀.supp
                · exact .inl (.inr ⟨⟨x, hxv⟩, hxC, rfl⟩)
                · exact .inr (.inr ⟨⟨x, hxv⟩, hxC, rfl⟩)
            have hinterAB : A ∩ B = {v} := by
              ext x
              simp only [Set.mem_inter_iff, Set.mem_singleton_iff, A, B, Set.mem_insert_iff,
                Set.mem_image, Subtype.exists]
              constructor
              · rintro ⟨hx1 | ⟨a, ha, haC, rfl⟩, hx2 | ⟨b, hb, hbC, hab⟩⟩
                · exact hx1
                · exact hx1
                · exact hx2
                · exfalso
                  have heq : (⟨a, ha⟩ : Vv) = ⟨b, hb⟩ := Subtype.ext hab.symm
                  exact hbC (heq ▸ haC)
              · rintro rfl; exact ⟨.inl rfl, .inl rfl⟩
            have hnA_ge : 2 ≤ Nat.card A := by
              rw [Nat.card_coe_set_eq]
              have hsub : ({v, u} : Set V) ⊆ A := fun z hz ↦ by
                rcases hz with rfl | rfl <;> [exact hvA; exact huA]
              have hle := Set.ncard_le_ncard hsub (Set.toFinite A)
              rwa [Set.ncard_pair huv.symm] at hle
            have hnB_ge : 2 ≤ Nat.card B := by
              rw [Nat.card_coe_set_eq]
              have hsub : ({v, w} : Set V) ⊆ B := fun z hz ↦ by
                rcases hz with rfl | rfl <;> [exact hvB; exact hwB]
              have hle := Set.ncard_le_ncard hsub (Set.toFinite B)
              rwa [Set.ncard_pair hwv.symm] at hle
            have hsum_AB : Nat.card A + Nat.card B = n + 1 := by
              rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
                ← Set.ncard_union_add_ncard_inter A B (Set.toFinite A) (Set.toFinite B),
                hunAB, hinterAB, Set.ncard_univ, Set.ncard_singleton, hn]
            have hnA_lt : Nat.card A < n := by omega
            have hnB_lt : Nat.card B < n := by omega
            have hsplit : G.edgeSet.ncard =
                (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
              refine edgeSet_ncard_split (fun x y hadj ↦ ?_)
                (fun x y hadj ⟨⟨hxA, hyA⟩, ⟨hxB, hyB⟩⟩ ↦ ?_)
              · by_cases hxv : x = v
                · have hyv : y ≠ v := hxv ▸ hadj.ne.symm
                  by_cases hyC : (⟨y, hyv⟩ : Vv) ∈ C₀.supp
                  · exact .inl ⟨hxv ▸ hvA, .inr ⟨⟨y, hyv⟩, hyC, rfl⟩⟩
                  · exact .inr ⟨hxv ▸ hvB, .inr ⟨⟨y, hyv⟩, hyC, rfl⟩⟩
                · by_cases hyv : y = v
                  · by_cases hxC : (⟨x, hxv⟩ : Vv) ∈ C₀.supp
                    · exact .inl ⟨.inr ⟨⟨x, hxv⟩, hxC, rfl⟩, hyv ▸ hvA⟩
                    · exact .inr ⟨.inr ⟨⟨x, hxv⟩, hxC, rfl⟩, hyv ▸ hvB⟩
                  · have hadj' : (G.induce Vv).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := hadj
                    have heqv : (⟨x, hxv⟩ : Vv) ∈ C₀.supp ↔ (⟨y, hyv⟩ : Vv) ∈ C₀.supp := by
                      have hcomp : (G.induce Vv).connectedComponentMk ⟨x, hxv⟩ =
                          (G.induce Vv).connectedComponentMk ⟨y, hyv⟩ :=
                        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj')
                      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, hcomp]
                    by_cases hxC : (⟨x, hxv⟩ : Vv) ∈ C₀.supp
                    · exact .inl ⟨.inr ⟨⟨x, hxv⟩, hxC, rfl⟩, .inr ⟨⟨y, hyv⟩, heqv.mp hxC, rfl⟩⟩
                    · exact .inr ⟨.inr ⟨⟨x, hxv⟩, hxC, rfl⟩,
                        .inr ⟨⟨y, hyv⟩, fun h ↦ hxC (heqv.mpr h), rfl⟩⟩
              · have hx_eq : x = v := by
                  have h : x ∈ A ∩ B := ⟨hxA, hxB⟩; rw [hinterAB] at h; exact h
                have hy_eq : y = v := by
                  have h : y ∈ A ∩ B := ⟨hyA, hyB⟩; rw [hinterAB] at h; exact h
                exact hadj.ne (hx_eq.trans hy_eq.symm)
            have ihA := ih (Nat.card A) hnA_lt rfl (hP.induce A)
            have ihB := ih (Nat.card B) hnB_lt rfl (hP.induce B)
            rw [Nat.card_coe_set_eq] at ihA ihB
            have hbound := claim2_cutVertex_edge_bound hnA_ge hnB_ge
              (by omega : n = Nat.card A + Nat.card B - 1) ihA ihB
            have hcast : (G.edgeSet.ncard : ℝ) =
                ((G.induce A).edgeSet.ncard : ℝ) + ((G.induce B).edgeSet.ncard : ℝ) := by
              exact_mod_cast hsplit
            linarith
          · push Not at hcut
            have h2 : G.IsVertexConnected 2 := SimpleGraph.isVertexConnected_two_iff.mpr
              ⟨by rw [ENat.card_eq_coe_natCard, hn]; exact_mod_cast (by omega : 3 ≤ n), hconn, hcut⟩
            let D := hP.isMatchstickDrawing.faceDecomp h2
            set b := D.outerCycle.length
            have hb3 : 3 ≤ b := D.outer_isOuterCycle.cycle.2.1
            have hb_lt_sqrt : (b : ℝ) + 3 < Real.sqrt (12 * (n : ℝ) - 3) := by
              have hcast := D.cast_ncard_edgeSet_eq
              rw [hn, D.outerLength_def] at hcast
              have hF0 : (0 : ℝ) ≤ (D.faceExcess : ℝ) := Nat.cast_nonneg _
              linarith
            have hpeel := edgeSet_ncard_peel_outerCycle hP D
            let S : Set V := {v : V | v ∉ D.outerCycle}
            have hC_ncard : ({v : V | v ∈ D.outerCycle} : Set V).ncard = b := by
              have hrange : Set.range (fun i : Fin D.outerCycle.length ↦ D.outerCycle[i.1]) =
                  {v : V | v ∈ D.outerCycle} := by
                ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
                exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨k, hk, he⟩ ↦ ⟨⟨k, hk⟩, he⟩⟩
              have hinj : Function.Injective
                  (fun i : Fin D.outerCycle.length ↦ D.outerCycle[i.1]) := fun i j hij ↦
                Fin.ext ((List.Nodup.getElem_inj_iff D.outer_isOuterCycle.cycle.1).mp hij)
              rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
            have hS_card : Nat.card S = n - b := by
              have hcomp := Set.ncard_compl_add_ncard ({v : V | v ∈ D.outerCycle} : Set V)
                (Set.toFinite _) (Set.toFinite _)
              have hS_eq : ({v : V | v ∈ D.outerCycle} : Set V)ᶜ = S := rfl
              rw [hS_eq, hC_ncard, ← Nat.card_coe_set_eq S, hn] at hcomp
              omega
            have hb_le_n : b ≤ n := by
              rw [← hC_ncard, ← hn, ← Set.ncard_univ]
              exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            have hb_lt_n : b < n := by
              by_contra hge
              have hbn : b = n := by omega
              subst hbn
              have hsq : ((b : ℝ) + 3) ^ 2 < 12 * (b : ℝ) - 3 := by
                have hpos : 0 ≤ (b : ℝ) + 3 := by positivity
                nlinarith [Real.sq_sqrt (by
                  have : (5 : ℝ) ≤ b := by exact_mod_cast hn5
                  linarith : 0 ≤ 12 * (b : ℝ) - 3)]
              nlinarith [sq_nonneg ((b : ℝ) - 3)]
            have hS_lt : Nat.card S < n := by omega
            have ihS := ih (Nat.card S) hS_lt rfl (hP.induce S)
            rw [Nat.card_coe_set_eq, hS_card] at ihS
            have hpeel_real : (G.edgeSet.ncard : ℝ) + 6 ≤
                ((G.induce S).edgeSet.ncard : ℝ) + 3 * (b : ℝ) := by exact_mod_cast hpeel
            have hsub_cast : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := Nat.cast_sub hb_le_n
            rw [hsub_cast] at ihS
            set radS : ℝ := Real.sqrt (12 * (n : ℝ) - 3)
            set radR : ℝ := Real.sqrt (12 * ((n : ℝ) - (b : ℝ)) - 3)
            have h6sqrt : 6 + radR < radS := by linarith only [hlt, hpeel_real, ihS]
            have hR_nonneg : 0 ≤ radR := Real.sqrt_nonneg _
            have hn_real : (5 : ℝ) ≤ n := by exact_mod_cast hn5
            have hnb_real : (1 : ℝ) ≤ (n : ℝ) - (b : ℝ) := by
              have : 1 ≤ n - b := by omega
              rw [← hsub_cast]; exact_mod_cast this
            have hS_sq : radS ^ 2 = 12 * (n : ℝ) - 3 := Real.sq_sqrt (by linarith only [hn_real])
            have hR_sq : radR ^ 2 = 12 * ((n : ℝ) - (b : ℝ)) - 3 :=
              Real.sq_sqrt (by linarith only [hnb_real])
            have hsq_ineq : radR ^ 2 < (radS - 6) ^ 2 := by nlinarith only [h6sqrt, hR_nonneg]
            linarith only [hS_sq, hR_sq, hsq_ineq, hb_lt_sqrt]
        · obtain ⟨u₀, v₀, hnot⟩ : ∃ u₀ v₀ : V, ¬ G.Reachable u₀ v₀ := by
            by_contra hreach
            push Not at hreach
            exact hconn ⟨hreach⟩
          let C₀ := G.connectedComponentMk u₀
          let A : Set V := C₀.supp
          let B : Set V := Aᶜ
          have huA : u₀ ∈ A := by
            simp only [A, C₀, SimpleGraph.ConnectedComponent.mem_supp_iff]
          have hvB : v₀ ∈ B := by
            simp only [B, A, C₀, Set.mem_compl_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
              SimpleGraph.ConnectedComponent.eq]
            exact fun h ↦ hnot h.symm
          have hnA_ge : 1 ≤ Nat.card A := by
            rw [Nat.card_coe_set_eq]
            exact (Set.ncard_pos (Set.toFinite A)).mpr ⟨u₀, huA⟩
          have hnB_ge : 1 ≤ Nat.card B := by
            rw [Nat.card_coe_set_eq]
            exact (Set.ncard_pos (Set.toFinite B)).mpr ⟨v₀, hvB⟩
          have hsum_AB : Nat.card A + Nat.card B = n := by
            rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, add_comm]
            have hc := Set.ncard_compl_add_ncard A (Set.toFinite A) (Set.toFinite B)
            simpa only [B, hn] using hc
          have hnA_lt : Nat.card A < n := by omega
          have hnB_lt : Nat.card B < n := by omega
          have hsplit : G.edgeSet.ncard =
              (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
            refine edgeSet_ncard_split (fun x y hadj ↦ ?_)
              (fun x y _ ⟨⟨hxA, _⟩, ⟨hxB, _⟩⟩ ↦ hxB hxA)
            have heqv : x ∈ A ↔ y ∈ A := by
              simp only [A, C₀, SimpleGraph.ConnectedComponent.mem_supp_iff,
                SimpleGraph.ConnectedComponent.eq]
              exact ⟨fun h ↦ hadj.symm.reachable.trans h, fun h ↦ hadj.reachable.trans h⟩
            by_cases hxA : x ∈ A
            · exact .inl ⟨hxA, heqv.mp hxA⟩
            · exact .inr ⟨hxA, fun h ↦ hxA (heqv.mpr h)⟩
          have ihA := ih (Nat.card A) hnA_lt rfl (hP.induce A)
          have ihB := ih (Nat.card B) hnB_lt rfl (hP.induce B)
          rw [Nat.card_coe_set_eq] at ihA ihB
          have hnA_real : (1 : ℝ) ≤ Nat.card A := by exact_mod_cast hnA_ge
          have hnB_real : (1 : ℝ) ≤ Nat.card B := by exact_mod_cast hnB_ge
          have hn_cast : (n : ℝ) = (Nat.card A : ℝ) + (Nat.card B : ℝ) := by
            exact_mod_cast hsum_AB.symm
          set rA : ℝ := Real.sqrt (12 * (Nat.card A : ℝ) - 3)
          set rB : ℝ := Real.sqrt (12 * (Nat.card B : ℝ) - 3)
          set rN : ℝ := Real.sqrt (12 * (n : ℝ) - 3)
          have hsqA : rA ^ 2 = 12 * (Nat.card A : ℝ) - 3 :=
            Real.sq_sqrt (by linarith only [hnA_real])
          have hsqB : rB ^ 2 = 12 * (Nat.card B : ℝ) - 3 :=
            Real.sq_sqrt (by linarith only [hnB_real])
          have h3A : (3 : ℝ) ≤ rA := by
            rw [Real.le_sqrt (by norm_num) (by linarith only [hnA_real])]; linarith only [hnA_real]
          have h3B : (3 : ℝ) ≤ rB := by
            rw [Real.le_sqrt (by norm_num) (by linarith only [hnB_real])]; linarith only [hnB_real]
          have hsq_n : rN ^ 2 = 12 * (n : ℝ) - 3 :=
            Real.sq_sqrt (by linarith only [hn_cast, hnA_real, hnB_real])
          have hsum_sq : 12 * (n : ℝ) - 3 < (rA + rB) ^ 2 := by
            nlinarith only [hsqA, hsqB, h3A, h3B, hn_cast]
          have hsqrt_le : rN ≤ rA + rB := by
            nlinarith only [Real.sqrt_nonneg (12 * (n : ℝ) - 3), hsq_n, hsum_sq, h3A, h3B]
          have hcast_e : (G.edgeSet.ncard : ℝ) =
              ((G.induce A).edgeSet.ncard : ℝ) + ((G.induce B).edgeSet.ncard : ℝ) := by
            exact_mod_cast hsplit
          linarith only [hlt, hcast_e, ihA, ihB, hn_cast, hsqrt_le]

/-- **Harborth's penny graph edge bound (`\label{thm0}`, `main.tex:56–59`, `IsPennyDrawing` form)**:
every finite penny drawing `(G, p)` satisfies `|E(G)| ≤ 3 |V| - √(12 |V| - 3)`. -/
theorem IsPennyDrawing.natCard_edgeSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hP : IsPennyDrawing G p) :
    (Nat.card G.edgeSet : ℝ) ≤
      3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) :=
  natCard_edgeSet_le_aux (Nat.card V) rfl hP

/-- **Harborth's penny graph edge bound (`\label{thm0}`, `main.tex:56–59`, `Nat.card` form)**:
every finite penny graph `G` satisfies `|E(G)| ≤ 3 |V| - √(12 |V| - 3)`. -/
theorem IsPennyGraph.natCard_edgeSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPennyGraph G) :
    (Nat.card G.edgeSet : ℝ) ≤
      3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) := by
  rw [isPennyGraph_iff] at hG
  rcases hG with ⟨_, hp⟩
  exact hp.natCard_edgeSet_le

/-- **Harborth's penny graph edge bound (`\label{thm0}`, `main.tex:56–59`, `edgeFinset` form)**:
every finite penny graph `G` satisfies
`(G.edgeFinset.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) - √(12 * (Fintype.card V : ℝ) - 3)`. -/
theorem IsPennyGraph.card_edgeFinset_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsPennyGraph G) :
    (G.edgeFinset.card : ℝ) ≤
      3 * (Fintype.card V : ℝ) - Real.sqrt (12 * (Fintype.card V : ℝ) - 3) := by
  have h := hG.natCard_edgeSet_le
  rwa [Nat.card_eq_fintype_card, G.card_edgeSet, Nat.card_eq_fintype_card] at h

/-- **Harborth's penny graph floor bound (`main.tex:60`)**: every finite penny graph `G`
satisfies `G.edgeFinset.card ≤ ⌊3 * (Fintype.card V : ℝ) - √(12 * (Fintype.card V : ℝ) - 3)⌋₊`.
-/
theorem IsPennyGraph.card_edgeFinset_le_floor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsPennyGraph G) :
    G.edgeFinset.card ≤
      ⌊3 * (Fintype.card V : ℝ) - Real.sqrt (12 * (Fintype.card V : ℝ) - 3)⌋₊ := by
  have h := hG.card_edgeFinset_le
  have hnonneg : (0 : ℝ) ≤ 3 * (Fintype.card V : ℝ) - Real.sqrt (12 * (Fintype.card V : ℝ) - 3) :=
    le_trans (Nat.cast_nonneg _) h
  exact (Nat.le_floor_iff hnonneg).mpr h

end MainBound

/-! ### 4. Concrete `7`-vertex $2$-connected tightness witness (`W_6`) -/

section TightnessWitness

/-- The $7$-vertex wheel graph $W_6$ on `Fin 7`: center `0` adjacent to rim vertices `1, …, 6` and
$6$-cycle rim `1 - 2 - 3 - 4 - 5 - 6 - 1`. -/
def unitWheelSixGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧
      (u = 0 ∨ v = 0 ∨
        (u.1 + 1 = v.1 ∧ u ≠ 0) ∨
        (v.1 + 1 = u.1 ∧ v ≠ 0) ∨
        (u = 1 ∧ v = 6) ∨ (u = 6 ∧ v = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with rfl | rfl | h1 | h2 | h3 | h4 <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `unitWheelSixGraph`. -/
@[simp, grind =]
theorem unitWheelSixGraph_adj (u v : Fin 7) :
    unitWheelSixGraph.Adj u v ↔
      u ≠ v ∧
        (u = 0 ∨ v = 0 ∨
          (u.1 + 1 = v.1 ∧ u ≠ 0) ∨
          (v.1 + 1 = u.1 ∧ v ≠ 0) ∨
          (u = 1 ∧ v = 6) ∨ (u = 6 ∧ v = 1)) := Iff.rfl

/-- Decidability of adjacency in the $7$-vertex wheel graph `unitWheelSixGraph`. -/
instance instDecidableRelUnitWheelSixGraphAdj : DecidableRel unitWheelSixGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (unitWheelSixGraph_adj u v)

/-- Unit-distance penny placement of `unitWheelSixGraph` as center `0` surrounded by the unit
regular hexagon `1, …, 6`. -/
noncomputable def unitWheelSixPlacement : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => !₂[(1 : ℝ), 0]
  | 2 => !₂[1 / 2, Real.sqrt 3 / 2]
  | 3 => !₂[-1 / 2, Real.sqrt 3 / 2]
  | 4 => !₂[(-1 : ℝ), 0]
  | 5 => !₂[-1 / 2, -Real.sqrt 3 / 2]
  | 6 => !₂[1 / 2, -Real.sqrt 3 / 2]

/-- Explicit unfolding of `unitWheelSixPlacement`. -/
theorem unitWheelSixPlacement_def (i : Fin 7) : unitWheelSixPlacement i =
    match i with
    | 0 => 0
    | 1 => !₂[(1 : ℝ), 0]
    | 2 => !₂[1 / 2, Real.sqrt 3 / 2]
    | 3 => !₂[-1 / 2, Real.sqrt 3 / 2]
    | 4 => !₂[(-1 : ℝ), 0]
    | 5 => !₂[-1 / 2, -Real.sqrt 3 / 2]
    | 6 => !₂[1 / 2, -Real.sqrt 3 / 2] := by
  fin_cases i <;> rfl

private lemma unitWheelSixPlacement_coord (i : Fin 7) :
    unitWheelSixPlacement i =
      !₂[(((![0, 2, 1, -1, -2, -1, 1] : Fin 7 → ℤ) i : ℝ) / 2),
        (((![0, 0, 1, 1, 0, -1, -1] : Fin 7 → ℤ) i : ℝ) / 2) * Real.sqrt 3] := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp [unitWheelSixPlacement] <;> ring

private lemma dist_sq_unitWheelSixPlacement (i j : Fin 7) :
    4 * Dist.dist (unitWheelSixPlacement i) (unitWheelSixPlacement j) ^ 2 =
      ((((![0, 2, 1, -1, -2, -1, 1] : Fin 7 → ℤ) i -
          (![0, 2, 1, -1, -2, -1, 1] : Fin 7 → ℤ) j) ^ 2 +
        3 * ((![0, 0, 1, 1, 0, -1, -1] : Fin 7 → ℤ) i -
          (![0, 0, 1, 1, 0, -1, -1] : Fin 7 → ℤ) j) ^ 2 : ℤ) : ℝ) := by
  rw [unitWheelSixPlacement_coord i, unitWheelSixPlacement_coord j, EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_sub]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq]; ring

/-- `unitWheelSixPlacement` forms a penny drawing of `unitWheelSixGraph`. -/
theorem isPennyDrawing_unitWheelSixGraph :
    IsPennyDrawing unitWheelSixGraph unitWheelSixPlacement := by
  refine IsPennyDrawing.of_dist_eq_one_of_pairwise_one_le_dist
    (fun u v hadj ↦ ?_) (fun u v huv ↦ ?_)
  · have hdec : ∀ a b : Fin 7, unitWheelSixGraph.Adj a b →
        ((![0, 2, 1, -1, -2, -1, 1] : Fin 7 → ℤ) a -
          (![0, 2, 1, -1, -2, -1, 1] : Fin 7 → ℤ) b) ^ 2 +
        3 * ((![0, 0, 1, 1, 0, -1, -1] : Fin 7 → ℤ) a -
          (![0, 0, 1, 1, 0, -1, -1] : Fin 7 → ℤ) b) ^ 2 = 4 := by decide
    have h4 : 4 * Dist.dist (unitWheelSixPlacement u) (unitWheelSixPlacement v) ^ 2 = 4 := by
      rw [dist_sq_unitWheelSixPlacement, hdec u v hadj]; norm_num
    nlinarith [dist_nonneg (x := unitWheelSixPlacement u) (y := unitWheelSixPlacement v)]
  · have hdec : ∀ a b : Fin 7, a ≠ b →
        (4 : ℤ) ≤ ((![0, 2, 1, -1, -2, -1, 1] : Fin 7 → ℤ) a -
          (![0, 2, 1, -1, -2, -1, 1] : Fin 7 → ℤ) b) ^ 2 +
        3 * ((![0, 0, 1, 1, 0, -1, -1] : Fin 7 → ℤ) a -
          (![0, 0, 1, 1, 0, -1, -1] : Fin 7 → ℤ) b) ^ 2 := by decide
    have h4 : (4 : ℝ) ≤ 4 * Dist.dist (unitWheelSixPlacement u) (unitWheelSixPlacement v) ^ 2 := by
      rw [dist_sq_unitWheelSixPlacement]; exact_mod_cast hdec u v huv
    nlinarith [dist_nonneg (x := unitWheelSixPlacement u) (y := unitWheelSixPlacement v)]

/-- `unitWheelSixGraph` is a penny graph. -/
theorem isPennyGraph_unitWheelSixGraph : IsPennyGraph unitWheelSixGraph :=
  isPennyDrawing_unitWheelSixGraph.isPennyGraph

/-- `unitWheelSixGraph` is $2$-vertex-connected. -/
theorem isVertexConnected_two_unitWheelSixGraph : unitWheelSixGraph.IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard, Nat.card_fin]; norm_num, fun s hs x y ↦ ?_⟩
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hs)
  have hreach : ∀ {a b : Fin 7} (ha : a ∈ sᶜ) (hb : b ∈ sᶜ),
      unitWheelSixGraph.Adj a b → (unitWheelSixGraph.induce sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun _ _ hab ↦ Adj.reachable hab
  by_cases h0 : (0 : Fin 7) ∈ s
  · have hmem : ∀ z : Fin 7, z ≠ 0 → z ∉ s := fun z hz0 hzs ↦ hz0 (hsub hzs h0)
    have hto1 : ∀ z : (sᶜ : Set (Fin 7)),
        (unitWheelSixGraph.induce sᶜ).Reachable z ⟨1, hmem 1 (by decide)⟩ := by
      rintro ⟨z, hz⟩
      have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ h0)
      fin_cases z
      · exact (hz0 rfl).elim
      · exact Reachable.refl _
      · exact hreach hz (hmem 1 (by decide)) (by decide)
      · exact (hreach hz (hmem 2 (by decide)) (by decide)).trans
          (hreach (hmem 2 (by decide)) (hmem 1 (by decide)) (by decide))
      · exact (hreach hz (hmem 3 (by decide)) (by decide)).trans
          ((hreach (hmem 3 (by decide)) (hmem 2 (by decide)) (by decide)).trans
            (hreach (hmem 2 (by decide)) (hmem 1 (by decide)) (by decide)))
      · exact (hreach hz (hmem 6 (by decide)) (by decide)).trans
          (hreach (hmem 6 (by decide)) (hmem 1 (by decide)) (by decide))
      · exact hreach hz (hmem 1 (by decide)) (by decide)
    exact (hto1 x).trans (hto1 y).symm
  · have hto0 : ∀ z : (sᶜ : Set (Fin 7)),
        (unitWheelSixGraph.induce sᶜ).Reachable z ⟨0, h0⟩ := by
      rintro ⟨z, hz⟩
      by_cases hz0 : z = 0
      · subst hz0; exact Reachable.refl _
      · exact hreach hz h0 (by simp [unitWheelSixGraph_adj, hz0])
    exact (hto0 x).trans (hto0 y).symm

/-- `unitWheelSixGraph` has `12` edges. -/
theorem card_edgeFinset_unitWheelSixGraph : unitWheelSixGraph.edgeFinset.card = 12 := by
  decide

/-- Exact tightness of Harborth's bound on `unitWheelSixGraph` (`7` vertices, `12` edges):
`(unitWheelSixGraph.edgeFinset.card : ℝ) = 3 * 7 - √(12 * 7 - 3) = 12`. -/
theorem unitWheelSixGraph_tightness :
    (unitWheelSixGraph.edgeFinset.card : ℝ) =
      3 * (Fintype.card (Fin 7) : ℝ) - Real.sqrt (12 * (Fintype.card (Fin 7) : ℝ) - 3) ∧
    (unitWheelSixGraph.edgeFinset.card : ℝ) = 12 := by
  rw [card_edgeFinset_unitWheelSixGraph, Fintype.card_fin]
  have hsq : Real.sqrt (12 * (7 : ℝ) - 3) = 9 := by
    rw [show (12 : ℝ) * 7 - 3 = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, by norm_num⟩
  rw [show (12 : ℝ) * ((7 : ℕ) : ℝ) - 3 = 12 * 7 - 3 by norm_num, hsq]
  norm_num

end TightnessWitness

end Papers.arxiv_2209_09800
