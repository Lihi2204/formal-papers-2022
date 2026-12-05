module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.SmoothLabelCoverDefs
public import Papers.lipics_itcs_2022_22.SmoothLabelCoverStage3
public import CslibFrontier.Computability.Complexity.Problems.SAT
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Smooth Label Cover Hardness Reduction (Theorem 2.7)

This module proves full structural validity (`IsValid`), completeness (`OPT = 1`), soundness
(`OPT ≤ ξ`), and Theorem 2.7 (`smoothLabelCover_hardness`) of Bhattiprolu–Lee–Tulsiani (ITCS 2022)
for the executable polynomial-time SAT-to-Smooth-Label-Cover reduction `smoothLabelCoverReduction`.

## Main definitions

* `Papers.lipics_itcs_2022_22.smoothLabelCoverReduction`: end-to-end executable SAT-to-SLC
  reduction.

## Main results

* `Papers.lipics_itcs_2022_22.SLCStage.isValid_smoothTwoStep`: full 7-property structural
  validity (well-formed, self-loop trivial, regular, connected, `D`-to-1, `J`-smooth, weak
  expansion).
* `Papers.lipics_itcs_2022_22.SLCStage.completeness_smoothTwoStep`: completeness `OPT = 1`.
* `Papers.lipics_itcs_2022_22.SLCStage.soundness_smoothTwoStep`: soundness preservation.
* `Papers.lipics_itcs_2022_22.smoothLabelCover_hardness`: Theorem 2.7 with `D = D(ξ)`
  independent of `J`, full structural validity `IsValid`, completeness `1`, soundness `≤ ξ`, and
  certified `ComputableInPolyTime` from `Cslib.Complexity.encCNF`.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Cslib.Logic.PL Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

namespace SLCStage

/-! ### Structural validity `IsValid` of `smoothTwoStep` -/

/-- Full structural validity `IsValid` of `smoothTwoStep k J' U B` for bi-regular,
parallel-edge-free, 2-step-connected `B`. -/
theorem isValid_smoothTwoStep {k J' U W dL dR : ℕ} (hU : 0 < U) (_hW : 0 < W)
    (hdL : 0 < dL) (hdR : 0 < dR) {B : Graph (BaseLeft k → BaseRight k)}
    (hB : ∀ e ∈ B.edges, e.src < U ∧ e.dst < W) (hpar : B.NoParallelEdges)
    (hL : ∀ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) = dL)
    (hR : ∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = dR)
    (hconn : ∀ u v : Fin U, Relation.ReflTransGen (fun a b : Fin U =>
      ∃ e₁ ∈ B.edges, ∃ e₂ ∈ B.edges, e₁.src = a.val ∧ e₂.src = b.val ∧ e₁.dst = e₂.dst) u v) :
    (smoothTwoStep k J' U B).IsValid ((J' + 1) * (dL * dR)) (smoothD k) (J' + 1 : ℝ) := by
  have hlenB := edges_length_biregular hB hL hR
  have hmem_coord {r : Fin (J' + 1)} {e} (he : e ∈ smoothCoordEdges k J' r U B) :
      ∃ low < U ^ r.val, ∃ high < U ^ (J' - r.val), ∃ e₁ ∈ B.edges, ∃ e₂ ∈ B.edges,
        e₂.dst = e₁.dst ∧
        e = ⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
          (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :=
    mem_smoothCoordEdges_iff.mp he
  -- 1. WellFormed
  have hwf : (smoothTwoStep k J' U B).WellFormed := by
    refine ⟨Nat.pow_pos hU, ?_, ?_⟩
    · rw [length_edges_smoothTwoStep hB hR, hlenB.1]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.pow_pos hU)
        (Nat.mul_pos (Nat.mul_pos hU hdL) hdR))
    · intro e he
      obtain ⟨r, _, hrc⟩ := List.mem_flatMap.mp he
      obtain ⟨low, hlow, high, hhigh, e₁, he₁, e₂, he₂, _, rfl⟩ := hmem_coord hrc
      exact ⟨splitInsert_lt hlow hhigh (hB e₁ he₁).1, splitInsert_lt hlow hhigh (hB e₂ he₂).1⟩
  -- 2. IsSelfLoopTrivial
  have hloop : (smoothTwoStep k J' U B).IsSelfLoopTrivial := by
    intro e he hsd
    obtain ⟨r, _, hrc⟩ := List.mem_flatMap.mp he
    obtain ⟨low, hlow, high, _, e₁, he₁, e₂, he₂, hdst, rfl⟩ := hmem_coord hrc
    have hsrc : e₁.src = e₂.src :=
      (splitInsert_inj hU hlow hlow (hB e₁ he₁).1 (hB e₂ he₂).1 hsd).2.2
    have heq : e₁ = e₂ := by
      have hnd : (B.edges.map fun d => (d.src, d.dst)).Nodup := hpar
      have hpw := List.pairwise_map.mp hnd
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp he₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp he₂
      have hi : i₁ = i₂ := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ hlt)
            (Prod.ext hsrc hdst.symm)
        · exact (List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ hgt)
            (Prod.ext hsrc.symm hdst)
      subst hi; rfl
    subst heq; rfl
  -- 3. IsRegular
  have hreg : (smoothTwoStep k J' U B).IsRegular ((J' + 1) * (dL * dR)) := by
    refine ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hdL hdR), fun v => ?_⟩
    rw [smoothTwoStep_edges]
    constructor
    · rw [List.countP_flatMap]; simp only [Function.comp_def]
      have hpt (r : Fin (J' + 1)) := (countP_smoothCoordEdges_src_dst hU r hB hL hR v).1
      simp_rw [hpt, list_sum_map_const, List.length_finRange]
    · rw [List.countP_flatMap]; simp only [Function.comp_def]
      have hpt (r : Fin (J' + 1)) := (countP_smoothCoordEdges_src_dst hU r hB hL hR v).2
      simp_rw [hpt, list_sum_map_const, List.length_finRange]
  -- 4. IsConnected
  have hconnG : (smoothTwoStep k J' U B).IsConnected := by
    have hcoord (r : Fin (J' + 1)) (low high : ℕ) (hlow : low < U ^ r.val)
        (hhigh : high < U ^ (J' - r.val)) (u₁ u₂ : Fin U) :
        Relation.ReflTransGen (smoothTwoStep k J' U B).Adj
          ⟨splitInsert U r.val low high u₁.val, splitInsert_lt hlow hhigh u₁.2⟩
          ⟨splitInsert U r.val low high u₂.val, splitInsert_lt hlow hhigh u₂.2⟩ := by
      induction hconn u₁ u₂ with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        obtain ⟨e₁, he₁, e₂, he₂, hs₁, hs₂, hdst⟩ := hstep
        refine ih.tail ⟨⟨splitInsert U r.val low high e₁.src,
            splitInsert U r.val low high e₂.src,
            (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩, ?_,
          Or.inl ⟨by simp [hs₁], by simp [hs₂]⟩⟩
        refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩
        exact mem_smoothCoordEdges_iff.mpr
          ⟨low, hlow, high, hhigh, e₁, he₁, e₂, he₂, hdst.symm, rfl⟩
    have htoZero : ∀ (m : ℕ) (hm : m ≤ J' + 1) (x : Fin (U ^ (J' + 1))),
        x.val < U ^ m →
        Relation.ReflTransGen (smoothTwoStep k J' U B).Adj x ⟨0, Nat.pow_pos hU⟩ := by
      intro m
      induction m with
      | zero =>
        intro _ x hx
        have hx0 : x = ⟨0, Nat.pow_pos hU⟩ := Fin.ext (by simp at hx; omega)
        rw [hx0]; exact .refl
      | succ m ih =>
        intro hm x hx
        let r : Fin (J' + 1) := ⟨m, by omega⟩
        obtain ⟨hlow, hhigh, hval, hdec⟩ := splitInsert_decomp hU r x.2
        have hh0 : (x.val / U ^ m) / U = 0 := by
          apply Nat.div_eq_of_lt
          apply Nat.div_lt_of_lt_mul
          rwa [← pow_succ]
        have hstep := hcoord r (x.val % U ^ m) 0 hlow (Nat.pow_pos hU)
          ⟨(x.val / U ^ m) % U, hval⟩ ⟨0, hU⟩
        have hx_eq : x = ⟨splitInsert U m (x.val % U ^ m) 0 ((x.val / U ^ m) % U),
            splitInsert_lt (r := r) hlow (Nat.pow_pos hU) hval⟩ := by
          apply Fin.ext
          simpa [r, hh0] using hdec.symm
        have hrem_eq : (⟨splitInsert U m (x.val % U ^ m) 0 0,
            splitInsert_lt (r := r) hlow (Nat.pow_pos hU) hU⟩ :
              Fin (smoothTwoStep k J' U B).vertices) =
            ⟨x.val % U ^ m, lt_of_lt_of_le hlow (Nat.pow_le_pow_right hU (by omega))⟩ := by
          apply Fin.ext; exact splitInsert_zero_zero U m (x.val % U ^ m)
        change Relation.ReflTransGen (smoothTwoStep k J' U B).Adj x _
        rw [hx_eq]
        dsimp only [r] at hstep
        refine hstep.trans ?_
        rw [hrem_eq]
        exact ih (by omega) _ hlow
    have hsymm : ∀ {x y}, (smoothTwoStep k J' U B).Adj x y →
        (smoothTwoStep k J' U B).Adj y x := fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩
    have hsymm_rt : ∀ {x y}, Relation.ReflTransGen (smoothTwoStep k J' U B).Adj x y →
        Relation.ReflTransGen (smoothTwoStep k J' U B).Adj y x := by
      intro x y h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsymm hstep)).trans ih
    intro x y
    exact (htoZero (J' + 1) le_rfl x x.2).trans (hsymm_rt (htoZero (J' + 1) le_rfl y y.2))
  -- 5. IsDToOne
  have hD : (smoothTwoStep k J' U B).IsDToOne (smoothD k) := by
    intro e he y
    obtain ⟨r, _, hrc⟩ := List.mem_flatMap.mp he
    obtain ⟨_, _, _, _, e₁, _, e₂, _, _, rfl⟩ := hmem_coord hrc
    exact ⟨card_fiber_smoothProj_le k J' r e₁.constraint y,
      card_fiber_smoothProj_le k J' r e₂.constraint y⟩
  -- 6. IsSmooth (J' + 1)
  have hsmooth : (smoothTwoStep k J' U B).IsSmooth (J' + 1 : ℝ) := by
    refine ⟨by positivity, fun v i j hij => ?_⟩
    have hreg_v := hreg.2 v
    have hbound (proj1 : Bool) :
        ((smoothTwoStep k J' U B).edges.countP (fun e =>
          if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
          else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j)) : ℝ) ≤
        ((J' + 1) * (dL * dR) : ℝ) / (J' + 1 : ℝ) := by
      have hJpos : (0 : ℝ) < (J' + 1 : ℝ) := by positivity
      rw [mul_div_cancel_left₀ _ hJpos.ne']
      suffices hnat : (smoothTwoStep k J' U B).edges.countP (fun e =>
          if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
          else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j)) ≤ dL * dR by
        exact_mod_cast hnat
      rw [smoothTwoStep_edges, List.countP_flatMap]
      simp only [Function.comp_def]
      by_cases hex : ∃ r : Fin (J' + 1),
          0 < (smoothCoordEdges k J' r U B).countP (fun e =>
            if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
            else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j))
      · obtain ⟨r₀, hr₀⟩ := hex
        obtain ⟨e₀, he₀, hp₀⟩ := List.countP_pos_iff.mp hr₀
        obtain ⟨_, _, _, _, a₁, _, a₂, _, _, rfl⟩ := hmem_coord he₀
        have hcol₀ : ∃ π₀ : BaseLeft k → BaseRight k,
            smoothProj k J' r₀ π₀ i = smoothProj k J' r₀ π₀ j := by
          cases proj1
          · exact ⟨a₂.constraint, (of_decide_eq_true hp₀).2⟩
          · exact ⟨a₁.constraint, (of_decide_eq_true hp₀).2⟩
        obtain ⟨π₀, hπ₀⟩ := hcol₀
        have hother (r : Fin (J' + 1)) (hne : r ≠ r₀) :
            (smoothCoordEdges k J' r U B).countP (fun e =>
              if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
              else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j)) = 0 := by
          rw [List.countP_eq_zero]
          intro e he hp
          obtain ⟨_, _, _, _, b₁, _, b₂, _, _, rfl⟩ := hmem_coord he
          cases proj1
          · exact hne (eq_of_smoothProj_eq hij (of_decide_eq_true hp).2 hπ₀)
          · exact hne (eq_of_smoothProj_eq hij (of_decide_eq_true hp).2 hπ₀)
        have hsum_eq : ((List.finRange (J' + 1)).map fun r =>
            (smoothCoordEdges k J' r U B).countP (fun e =>
              if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
              else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j))).sum =
            (smoothCoordEdges k J' r₀ U B).countP (fun e =>
              if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
              else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j)) := by
          have hgen : ∀ (l : List (Fin (J' + 1))), l.Nodup → r₀ ∈ l →
              ∀ (f : Fin (J' + 1) → ℕ), (∀ r ≠ r₀, f r = 0) → (l.map f).sum = f r₀ := by
            intro l; induction l with
            | nil => intro _ h; simp at h
            | cons a as ih =>
              intro hnd hmem f hf
              simp only [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons]
              by_cases ha : a = r₀
              · subst ha
                have hz : (as.map f).sum = 0 := by
                  have : as.map f = as.map (fun _ => 0) :=
                    List.map_congr_left fun r hr => hf r (fun h => hnd.1 (h ▸ hr))
                  rw [this, list_sum_map_const, mul_zero]
                omega
              · rw [hf a ha, zero_add]
                exact ih hnd.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm ha)) f hf
          exact hgen (List.finRange (J' + 1)) (List.nodup_finRange _)
            (List.mem_finRange r₀) _ hother
        rw [hsum_eq]
        have hle : (smoothCoordEdges k J' r₀ U B).countP (fun e =>
            if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
            else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j)) ≤
            (smoothCoordEdges k J' r₀ U B).countP (fun e =>
              if proj1 then decide (e.src = v.val) else decide (e.dst = v.val)) := by
          refine List.countP_mono_left fun e _ hp => ?_
          cases proj1 <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hp ⊢
          · exact hp.1
          · exact hp.1
        cases proj1
        · exact hle.trans (countP_smoothCoordEdges_src_dst hU r₀ hB hL hR v).2.le
        · exact hle.trans (countP_smoothCoordEdges_src_dst hU r₀ hB hL hR v).1.le
      · push Not at hex
        have hz : ((List.finRange (J' + 1)).map fun r =>
            (smoothCoordEdges k J' r U B).countP (fun e =>
              if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
              else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j))).sum = 0 := by
          have : (List.finRange (J' + 1)).map (fun r =>
              (smoothCoordEdges k J' r U B).countP (fun e =>
                if proj1 then decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)
                else decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j))) =
              (List.finRange (J' + 1)).map (fun _ => 0) :=
            List.map_congr_left fun r _ => Nat.eq_zero_of_le_zero (hex r)
          rw [this, list_sum_map_const, mul_zero]
        omega
    constructor
    · have := hbound true
      simpa [hreg_v.1] using this
    · have := hbound false
      simpa [hreg_v.2] using this
  -- 7. HasWeakExpansion
  have hexp : (smoothTwoStep k J' U B).HasWeakExpansion := by
    intro V'
    let S := V'.image Fin.val
    let c (r : Fin (J' + 1)) (low high w : ℕ) : ℕ :=
      B.edges.countP (fun e => decide (e.dst = w ∧ splitInsert U r.val low high e.src ∈ S))
    have hsum_range (n : ℕ) (f : ℕ → ℕ) :
        ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
        simp
    have hE_eq : (smoothTwoStep k J' U B).edges.countP
        (fun e => decide (e.src ∈ S ∧ e.dst ∈ S)) =
        ∑ r : Fin (J' + 1), ∑ low : Fin (U ^ r.val), ∑ high : Fin (U ^ (J' - r.val)),
          ∑ w : Fin W, (c r low.val high.val w.val) ^ 2 := by
      have hcoord_eq (r : Fin (J' + 1)) (low : Fin (U ^ r.val)) (high : Fin (U ^ (J' - r.val))) :
          (B.edges.flatMap fun e₁ =>
            (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert U r.val low.val high.val e₁.src,
                splitInsert U r.val low.val high.val e₂.src,
                (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                Edge _)).countP (fun e => decide (e.src ∈ S ∧ e.dst ∈ S)) =
          ∑ w : Fin W, (c r low.val high.val w.val) ^ 2 := by
        rw [List.countP_flatMap]
        simp only [Function.comp_def]
        have hinner (e₁ : Edge (BaseLeft k → BaseRight k)) (_he₁ : e₁ ∈ B.edges) :
            ((B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert U r.val low.val high.val e₁.src,
                splitInsert U r.val low.val high.val e₂.src,
                (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                Edge _)).countP (fun e => decide (e.src ∈ S ∧ e.dst ∈ S)) =
            if splitInsert U r.val low.val high.val e₁.src ∈ S then
              c r low.val high.val e₁.dst else 0 := by
          rw [List.countP_map]
          by_cases hs₁ : splitInsert U r.val low.val high.val e₁.src ∈ S
          · simp only [hs₁, ↓reduceIte, c]
            have hfil_cnt : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
                (l.filter fun e₂ => e₂.dst == e₁.dst).countP
                  (fun e₂ => decide (splitInsert U r.val low.val high.val e₁.src ∈ S ∧
                    splitInsert U r.val low.val high.val e₂.src ∈ S)) =
                l.countP (fun e₂ => decide (e₂.dst = e₁.dst ∧
                  splitInsert U r.val low.val high.val e₂.src ∈ S)) := by
              intro l; induction l with
              | nil => simp
              | cons a as ih =>
                by_cases hd : a.dst = e₁.dst
                · rw [List.filter_cons, beq_iff_eq.mpr hd]
                  simp only [↓reduceIte, List.countP_cons, hd, hs₁, true_and] at ih ⊢
                  rw [ih]
                · rw [List.filter_cons, beq_eq_false_iff_ne.mpr hd]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons, hd, false_and,
                    decide_false, add_zero]
                  exact ih
            exact hfil_cnt B.edges
          · simp only [hs₁, ↓reduceIte]
            rw [List.countP_eq_zero]
            intro e₂ _
            simp [hs₁]
        rw [List.map_congr_left hinner]
        have hpart : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
            (∀ e ∈ l, e.dst < W) →
            (l.map fun e₁ =>
              if splitInsert U r.val low.val high.val e₁.src ∈ S then
                c r low.val high.val e₁.dst else 0).sum =
            ∑ w : Fin W, (l.countP (fun e₁ => decide (e₁.dst = w.val ∧
              splitInsert U r.val low.val high.val e₁.src ∈ S))) *
              c r low.val high.val w.val := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a as ih =>
            intro hlt
            have ha := hlt a (List.mem_cons_self ..)
            have has : ∀ e ∈ as, e.dst < W := fun e he => hlt e (List.mem_cons_of_mem _ he)
            simp only [List.map_cons, List.sum_cons, ih has, List.countP_cons]
            by_cases hs : splitInsert U r.val low.val high.val a.src ∈ S
            · simp only [hs, ↓reduceIte, and_true]
              have hdec (w : Fin W) :
                  (if decide (a.dst = w.val) = true then 1 else 0) =
                    if a.dst = w.val then 1 else 0 := by simp
              simp_rw [hdec, Nat.add_mul, Finset.sum_add_distrib]
              have hsing : ∑ w : Fin W, (if a.dst = w.val then 1 else 0) *
                  c r low.val high.val w.val = c r low.val high.val a.dst := by
                rw [Finset.sum_eq_single ⟨a.dst, ha⟩]
                · simp
                · intro w _ hne
                  have hne' : a.dst ≠ w.val := fun h => hne (Fin.ext h.symm)
                  simp [hne']
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsing, Nat.add_comm]
            · simp [hs]
        rw [hpart B.edges (fun e he => (hB e he).2)]
        exact Finset.sum_congr rfl fun w _ => (sq _).symm
      rw [smoothTwoStep_edges, List.countP_flatMap]; simp only [Function.comp_def]
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [countP_smoothCoordEdges, hsum_range]
      refine Finset.sum_congr rfl fun low _ => ?_
      rw [hsum_range]
      refine Finset.sum_congr rfl fun high _ => hcoord_eq r low high
    have hsum_c : (∑ r : Fin (J' + 1), ∑ low : Fin (U ^ r.val),
        ∑ high : Fin (U ^ (J' - r.val)), ∑ w : Fin W, c r low.val high.val w.val) =
        V'.card * ((J' + 1) * dL) := by
      have hcoord_sum (r : Fin (J' + 1)) :
          (∑ low : Fin (U ^ r.val), ∑ high : Fin (U ^ (J' - r.val)),
            ∑ w : Fin W, c r low.val high.val w.val) = V'.card * dL := by
        have hsum_w (low : Fin (U ^ r.val)) (high : Fin (U ^ (J' - r.val))) :
            (∑ w : Fin W, c r low.val high.val w.val) =
              B.edges.countP (fun e =>
                decide (splitInsert U r.val low.val high.val e.src ∈ S)) := by
          have hgen : ∀ (l : List (Edge (BaseLeft k → BaseRight k))), (∀ e ∈ l, e.dst < W) →
              (∑ w : Fin W, l.countP (fun e => decide (e.dst = w.val ∧
                splitInsert U r.val low.val high.val e.src ∈ S))) =
              l.countP (fun e => decide (splitInsert U r.val low.val high.val e.src ∈ S)) := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a as ih =>
              intro hlt
              have ha := hlt a (List.mem_cons_self ..)
              have has : ∀ e ∈ as, e.dst < W := fun e he => hlt e (List.mem_cons_of_mem _ he)
              simp only [List.countP_cons, Finset.sum_add_distrib, ih has]
              congr 1
              by_cases hs : splitInsert U r.val low.val high.val a.src ∈ S
              · simp only [hs, and_true, decide_true, ↓reduceIte]
                rw [Finset.sum_eq_single ⟨a.dst, ha⟩]
                · simp
                · intro w _ hne
                  have : a.dst ≠ w.val := fun h => hne (Fin.ext h.symm)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp [hs]
          exact hgen B.edges fun e he => (hB e he).2
        simp_rw [hsum_w]
        have hmem_S (low : Fin (U ^ r.val)) (high : Fin (U ^ (J' - r.val))) :
            B.edges.countP (fun e => decide (splitInsert U r.val low.val high.val e.src ∈ S)) =
            ∑ v ∈ V', B.edges.countP (fun e =>
              decide (splitInsert U r.val low.val high.val e.src = v.val)) := by
          have hgen : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
              l.countP (fun e => decide (splitInsert U r.val low.val high.val e.src ∈ S)) =
              ∑ v ∈ V', l.countP (fun e =>
                decide (splitInsert U r.val low.val high.val e.src = v.val)) := by
            intro l; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.countP_cons, Finset.sum_add_distrib, ih]
              congr 1
              by_cases hs : splitInsert U r.val low.val high.val a.src ∈ S
              · simp only [decide_eq_true hs, ↓reduceIte]
                obtain ⟨v₀, hv₀, heqv⟩ := Finset.mem_image.mp hs
                rw [Finset.sum_eq_single v₀]
                · simp [heqv]
                · intro v _ hne
                  have : splitInsert U r.val low.val high.val a.src ≠ v.val := fun h =>
                    hne (Fin.ext (h.symm.trans heqv.symm))
                  simp [this]
                · intro h; exact absurd hv₀ h
              · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
                symm
                refine Finset.sum_eq_zero fun v hv => ?_
                have hne : splitInsert U r.val low.val high.val a.src ≠ v.val := fun h =>
                  hs (Finset.mem_image.mpr ⟨v, hv, h.symm⟩)
                simp [hne]
          exact hgen B.edges
        simp_rw [hmem_S]
        have hswap2 : ∀ low : Fin (U ^ r.val),
            (∑ high : Fin (U ^ (J' - r.val)), ∑ v ∈ V', B.edges.countP (fun e =>
              decide (splitInsert U r.val low.val high.val e.src = v.val))) =
            ∑ v ∈ V', ∑ high : Fin (U ^ (J' - r.val)), B.edges.countP (fun e =>
              decide (splitInsert U r.val low.val high.val e.src = v.val)) := fun _ =>
          Finset.sum_comm
        simp_rw [hswap2]
        rw [Finset.sum_comm]
        have hv_cnt (v : Fin (smoothTwoStep k J' U B).vertices) :
            (∑ low : Fin (U ^ r.val), ∑ high : Fin (U ^ (J' - r.val)),
              B.edges.countP (fun e =>
                decide (splitInsert U r.val low.val high.val e.src = v.val))) = dL := by
          obtain ⟨hlow0, hhigh0, hval0, hdec⟩ := splitInsert_decomp hU r v.2
          rw [Finset.sum_eq_single ⟨v.val % U ^ r.val, hlow0⟩]
          · rw [Finset.sum_eq_single ⟨(v.val / U ^ r.val) / U, hhigh0⟩]
            · have heq_pred : ∀ e ∈ B.edges,
                  decide (splitInsert U r.val (v.val % U ^ r.val) ((v.val / U ^ r.val) / U)
                    e.src = v.val) = true ↔ decide (e.src = (v.val / U ^ r.val) % U) = true :=
                fun e he => by
                  simp only [decide_eq_true_eq]
                  constructor
                  · intro h
                    exact (splitInsert_inj hU hlow0 hlow0 (hB e he).1 hval0
                      (h.trans hdec.symm)).2.2
                  · intro h; rw [h]; exact hdec
              rw [List.countP_congr heq_pred]
              exact hL ⟨(v.val / U ^ r.val) % U, hval0⟩
            · intro high _ hne
              rw [List.countP_eq_zero]
              intro e he hdec'
              have := (splitInsert_inj hU hlow0 hlow0 (hB e he).1 hval0
                ((of_decide_eq_true hdec').trans hdec.symm)).2.1
              exact hne (Fin.ext this)
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro low _ hne
            refine Finset.sum_eq_zero fun high _ => ?_
            rw [List.countP_eq_zero]
            intro e he hdec'
            have := (splitInsert_inj hU low.2 hlow0 (hB e he).1 hval0
              ((of_decide_eq_true hdec').trans hdec.symm)).1
            exact hne (Fin.ext this)
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hv_cnt]
      simp_rw [hcoord_sum]
      simp [mul_assoc, mul_left_comm, mul_comm]
    let Idx := Σ r : Fin (J' + 1), Fin (U ^ r.val) × Fin (U ^ (J' - r.val)) × Fin W
    let f : Idx → ℝ := fun x => (c x.1 x.2.1.val x.2.2.1.val x.2.2.2.val : ℝ)
    have hcard : (Finset.univ (α := Idx)).card = (J' + 1) * (U ^ J' * W) := by
      simp only [Finset.card_univ, Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
      have hterm (r : Fin (J' + 1)) : U ^ r.val * (U ^ (J' - r.val) * W) = U ^ J' * W := by
        have hexp : r.val + (J' - r.val) = J' := by omega
        calc U ^ r.val * (U ^ (J' - r.val) * W)
            = (U ^ r.val * U ^ (J' - r.val)) * W := by ring
          _ = U ^ (r.val + (J' - r.val)) * W := by rw [pow_add]
          _ = U ^ J' * W := by rw [hexp]
      simp [hterm]
    have hcs : (∑ x : Idx, f x) ^ 2 ≤ ((Finset.univ (α := Idx)).card : ℝ) * ∑ x : Idx, f x ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Idx) (fun _ => (1 : ℝ)) f
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
    have hsum_f : ∑ x : Idx, f x = (V'.card : ℝ) * (((J' + 1 : ℕ) : ℝ) * (dL : ℝ)) := by
      have h1 : ∑ x : Idx, f x = ((∑ r : Fin (J' + 1), ∑ low : Fin (U ^ r.val),
          ∑ high : Fin (U ^ (J' - r.val)), ∑ w : Fin W, c r low.val high.val w.val : ℕ) : ℝ) := by
        simp only [Idx, f, Fintype.sum_sigma, Fintype.sum_prod_type, Nat.cast_sum]
      rw [h1, hsum_c]; push_cast; ring
    have hsum_f2 : ∑ x : Idx, f x ^ 2 =
        ((smoothTwoStep k J' U B).edges.countP
          (fun e => decide (e.src ∈ S ∧ e.dst ∈ S)) : ℝ) := by
      rw [hE_eq]
      simp only [Idx, f, Fintype.sum_sigma, Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_pow]
    rw [hsum_f, hcard, hsum_f2] at hcs
    have hlenG : ((smoothTwoStep k J' U B).edges.length : ℝ) =
        ((J' + 1 : ℕ) : ℝ) * ((U ^ J' : ℕ) : ℝ) * (B.edges.length : ℝ) * (dR : ℝ) := by
      rw [length_edges_smoothTwoStep hB hR]; push_cast; ring
    have hB_eq1 : (B.edges.length : ℝ) = (U : ℝ) * (dL : ℝ) := by exact_mod_cast hlenB.1
    have hB_eq2 : (B.edges.length : ℝ) = (W : ℝ) * (dR : ℝ) := by exact_mod_cast hlenB.2
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
    have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast _hW
    have hNR_pos : (0 : ℝ) < (((J' + 1) * (U ^ J' * W) : ℕ) : ℝ) := by
      push_cast; positivity
    have hV_eq : ((smoothTwoStep k J' U B).vertices : ℝ) = (U : ℝ) ^ (J' + 1) := by
      rw [smoothTwoStep_vertices]; push_cast; rfl
    rw [hV_eq, hlenG]
    have hstep : (((V'.card : ℝ) / (U : ℝ) ^ (J' + 1)) ^ 2) *
        (((J' + 1 : ℕ) : ℝ) * ((U ^ J' : ℕ) : ℝ) * (B.edges.length : ℝ) * (dR : ℝ)) ≤
        ((smoothTwoStep k J' U B).edges.countP
          (fun e => decide (e.src ∈ S ∧ e.dst ∈ S)) : ℝ) := by
      rw [← mul_le_mul_iff_right₀ hNR_pos]
      refine le_trans (le_of_eq ?_) hcs
      push_cast
      have hU_pow : (U : ℝ) ^ (J' + 1) = (U : ℝ) ^ J' * (U : ℝ) := pow_succ (U : ℝ) J'
      have hU_ne : (U : ℝ) ^ (J' + 1) ≠ 0 := by positivity
      field_simp [hU_ne]
      rw [hU_pow]
      have hUW : (U : ℝ) * (dL : ℝ) = (W : ℝ) * (dR : ℝ) := hB_eq1.symm.trans hB_eq2
      rw [hB_eq1]
      calc ((U : ℝ) ^ J') ^ 2 * (W : ℝ) * (V'.card : ℝ) ^ 2 * ((U : ℝ) * (dL : ℝ)) * (dR : ℝ)
          = ((U : ℝ) ^ J') ^ 2 * (V'.card : ℝ) ^ 2 * ((U : ℝ) * (dL : ℝ)) *
              ((W : ℝ) * (dR : ℝ)) := by ring
        _ = ((U : ℝ) ^ J') ^ 2 * (V'.card : ℝ) ^ 2 * ((U : ℝ) * (dL : ℝ)) *
              ((U : ℝ) * (dL : ℝ)) := by rw [← hUW]
        _ = (V'.card : ℝ) ^ 2 * ((U : ℝ) ^ J' * (U : ℝ)) ^ 2 * (dL : ℝ) ^ 2 := by ring
    have hhalf : (((V'.card : ℝ) / (U : ℝ) ^ (J' + 1)) ^ 2 / 2) *
        (((J' + 1 : ℕ) : ℝ) * ((U ^ J' : ℕ) : ℝ) * (B.edges.length : ℝ) * (dR : ℝ)) ≤
        (((V'.card : ℝ) / (U : ℝ) ^ (J' + 1)) ^ 2) *
        (((J' + 1 : ℕ) : ℝ) * ((U ^ J' : ℕ) : ℝ) * (B.edges.length : ℝ) * (dR : ℝ)) := by
      have hfac : 0 ≤ (((J' + 1 : ℕ) : ℝ) * ((U ^ J' : ℕ) : ℝ) *
          (B.edges.length : ℝ) * (dR : ℝ)) := by positivity
      have hsq : 0 ≤ ((V'.card : ℝ) / (U : ℝ) ^ (J' + 1)) ^ 2 := sq_nonneg _
      nlinarith
    exact hhalf.trans hstep
  exact ⟨hwf, hloop, hreg, hconnG, hD, hsmooth, hexp⟩

/-! ### Completeness and Soundness of `smoothTwoStep` -/

/-- Completeness of `smoothTwoStep`: a satisfying labeling `(ℓ₀, r₀)` of `B` lifts to a completely
satisfying labeling of `smoothTwoStep k J' U B`, giving `opt = 1`. -/
theorem completeness_smoothTwoStep {k J' U W dL dR : ℕ} (hU : 0 < U) (_hW : 0 < W)
    (hdL : 0 < dL) (hdR : 0 < dR) {B : Graph (BaseLeft k → BaseRight k)}
    (hB : ∀ e ∈ B.edges, e.src < U ∧ e.dst < W)
    (hL : ∀ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) = dL)
    (hR : ∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = dR)
    (hsat : ∃ (ℓ₀ : Fin U → BaseLeft k) (r₀ : Fin W → BaseRight k),
      ∀ e ∈ B.edges, ∀ (hu : e.src < U) (hw : e.dst < W),
        e.constraint (ℓ₀ ⟨e.src, hu⟩) = r₀ ⟨e.dst, hw⟩) :
    (smoothTwoStep k J' U B).opt = 1 := by
  have : NeZero (smoothR k J') := ⟨(smoothR_pos k J').ne'⟩
  have hlenB := edges_length_biregular hB hL hR
  have hwf : (smoothTwoStep k J' U B).WellFormed := by
    refine ⟨Nat.pow_pos hU, ?_, ?_⟩
    · rw [length_edges_smoothTwoStep hB hR, hlenB.1]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.pow_pos hU)
        (Nat.mul_pos (Nat.mul_pos hU hdL) hdR))
    · intro e he
      obtain ⟨r, _, hrc⟩ := List.mem_flatMap.mp he
      obtain ⟨low, hlow, high, hhigh, e₁, he₁, e₂, he₂, _, rfl⟩ := mem_smoothCoordEdges_iff.mp hrc
      exact ⟨splitInsert_lt hlow hhigh (hB e₁ he₁).1, splitInsert_lt hlow hhigh (hB e₂ he₂).1⟩
  rw [SmoothLabelCover.opt_eq_one_iff hwf]
  obtain ⟨ℓ₀, r₀, hsat⟩ := hsat
  refine ⟨fun x => equivR k J' fun i : Fin (J' + 1) =>
      ℓ₀ ⟨(x.val / U ^ i.val) % U, Nat.mod_lt _ hU⟩, ?_⟩
  intro e he hu hv
  obtain ⟨r, _, hrc⟩ := List.mem_flatMap.mp he
  obtain ⟨low, hlow, high, _, e₁, he₁, e₂, he₂, hdst, rfl⟩ := mem_smoothCoordEdges_iff.mp hrc
  simp only [smoothProj_apply, Equiv.symm_apply_apply]
  congr 1
  apply Prod.ext
  · funext s
    simp only [Fin.removeNth]
    have hne : (r.succAbove s).val ≠ r.val := fun h => r.succAbove_ne s (Fin.ext h)
    congr 1
    apply Fin.ext
    exact splitInsert_digit_ne hU hlow (hB e₁ he₁).1 (hB e₂ he₂).1 hne
  · have hd₁ : (splitInsert U r.val low high e₁.src / U ^ r.val) % U = e₁.src :=
      splitInsert_digit_self hU hlow (hB e₁ he₁).1
    have hd₂ : (splitInsert U r.val low high e₂.src / U ^ r.val) % U = e₂.src :=
      splitInsert_digit_self hU hlow (hB e₂ he₂).1
    have h1 : (⟨(splitInsert U r.val low high e₁.src / U ^ r.val) % U, Nat.mod_lt _ hU⟩ : Fin U) =
        ⟨e₁.src, (hB e₁ he₁).1⟩ := Fin.ext hd₁
    have h2 : (⟨(splitInsert U r.val low high e₂.src / U ^ r.val) % U, Nat.mod_lt _ hU⟩ : Fin U) =
        ⟨e₂.src, (hB e₂ he₂).1⟩ := Fin.ext hd₂
    rw [h1, h2, hsat e₁ he₁ (hB e₁ he₁).1 (hB e₁ he₁).2,
      hsat e₂ he₂ (hB e₂ he₂).1 (hB e₂ he₂).2]
    exact congrArg r₀ (Fin.ext hdst.symm)

/-- Soundness of `smoothTwoStep`: if every labeling of `B` satisfies at most an `s` fraction of
edges of `B`, then `(smoothTwoStep k J' U B).opt ≤ s`. -/
theorem soundness_smoothTwoStep {k J' U W dL dR : ℕ} (hU : 0 < U) (_hW : 0 < W)
    (hdL : 0 < dL) (hdR : 0 < dR) {B : Graph (BaseLeft k → BaseRight k)}
    (hB : ∀ e ∈ B.edges, e.src < U ∧ e.dst < W)
    (hL : ∀ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) = dL)
    (hR : ∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = dR)
    {s : ℝ}
    (hsound : ∀ (ℓ₀ : Fin U → BaseLeft k) (r₀ : Fin W → BaseRight k),
      (B.edges.countP (fun e =>
        if h : e.src < U ∧ e.dst < W then
          decide (e.constraint (ℓ₀ ⟨e.src, h.1⟩) = r₀ ⟨e.dst, h.2⟩)
        else false) : ℝ) / B.edges.length ≤ s) :
    (smoothTwoStep k J' U B).opt ≤ s := by
  have : NeZero (smoothR k J') := ⟨(smoothR_pos k J').ne'⟩
  have hlenB := edges_length_biregular hB hL hR
  have hBlen_pos : 0 < B.edges.length := by rw [hlenB.1]; exact Nat.mul_pos hU hdL
  have hGlen_eq := length_edges_smoothTwoStep (k := k) (J' := J') hB hR
  have hGlen_pos : (0 : ℝ) < (smoothTwoStep k J' U B).edges.length := by
    rw [hGlen_eq]; push_cast; positivity
  refine SmoothLabelCover.opt_le_of_forall _ fun ℓ => ?_
  rw [SmoothLabelCover.satFrac_eq]
  rw [div_le_iff₀ hGlen_pos]
  have hslice (r : Fin (J' + 1)) (low : Fin (U ^ r.val)) (high : Fin (U ^ (J' - r.val))) :
      ((B.edges.flatMap fun e₁ =>
          (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
            (⟨splitInsert U r.val low.val high.val e₁.src,
              splitInsert U r.val low.val high.val e₂.src,
              (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
              Edge _)).countP (fun e =>
        if h : e.src < U ^ (J' + 1) ∧ e.dst < U ^ (J' + 1) then
          decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
        else false) : ℝ) ≤ (dR : ℝ) * (s * (B.edges.length : ℝ)) := by
    let ℓ_s : Fin U → BaseLeft k := fun u =>
      ((equivR k J').symm (ℓ ⟨splitInsert U r.val low.val high.val u.val,
        splitInsert_lt low.2 high.2 u.2⟩)) r
    let m (w : Fin W) (y : BaseRight k) : ℕ :=
      B.edges.countP (fun e =>
        if hu : e.src < U then
          decide (e.dst = w.val ∧ e.constraint (ℓ_s ⟨e.src, hu⟩) = y)
        else false)
    have hdrop : (B.edges.flatMap fun e₁ =>
        (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
          (⟨splitInsert U r.val low.val high.val e₁.src,
            splitInsert U r.val low.val high.val e₂.src,
            (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
            Edge _)).countP (fun e =>
          if h : e.src < U ^ (J' + 1) ∧ e.dst < U ^ (J' + 1) then
            decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
          else false) ≤
        ∑ w : Fin W, ∑ y : BaseRight k, (m w y) ^ 2 := by
      rw [List.countP_flatMap]; simp only [Function.comp_def]
      have hstep1 (e₁ : Edge (BaseLeft k → BaseRight k)) (he₁ : e₁ ∈ B.edges) :
          ((B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
            (⟨splitInsert U r.val low.val high.val e₁.src,
              splitInsert U r.val low.val high.val e₂.src,
              (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
              Edge _)).countP (fun e =>
            if h : e.src < U ^ (J' + 1) ∧ e.dst < U ^ (J' + 1) then
              decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
            else false) ≤
          m ⟨e₁.dst, (hB e₁ he₁).2⟩ (e₁.constraint (ℓ_s ⟨e₁.src, (hB e₁ he₁).1⟩)) := by
        rw [List.countP_map]
        have hmono : ∀ (l : List (Edge (BaseLeft k → BaseRight k))), (∀ e ∈ l, e.src < U) →
            (l.filter fun e₂ => e₂.dst == e₁.dst).countP (fun e₂ =>
              if h : splitInsert U r.val low.val high.val e₁.src < U ^ (J' + 1) ∧
                  splitInsert U r.val low.val high.val e₂.src < U ^ (J' + 1) then
                decide (smoothProj k J' r e₁.constraint
                    (ℓ ⟨splitInsert U r.val low.val high.val e₁.src, h.1⟩) =
                  smoothProj k J' r e₂.constraint
                    (ℓ ⟨splitInsert U r.val low.val high.val e₂.src, h.2⟩))
              else false) ≤
            l.countP (fun e₂ =>
              if hu : e₂.src < U then
                decide (e₂.dst = e₁.dst ∧
                  e₂.constraint (ℓ_s ⟨e₂.src, hu⟩) = e₁.constraint (ℓ_s ⟨e₁.src, (hB e₁ he₁).1⟩))
              else false) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a as ih =>
            intro hlt
            have ha := hlt a (List.mem_cons_self ..)
            have has : ∀ e ∈ as, e.src < U := fun e he => hlt e (List.mem_cons_of_mem _ he)
            by_cases hd : a.dst = e₁.dst
            · rw [List.filter_cons, beq_iff_eq.mpr hd]
              have h1 := splitInsert_lt low.2 high.2 (hB e₁ he₁).1
              have h2 := splitInsert_lt low.2 high.2 ha
              have hih := ih has
              simp only [↓reduceIte, List.countP_cons, ha, ↓reduceDIte, hd, true_and, h1,
                h2] at hih ⊢
              have himp : smoothProj k J' r e₁.constraint
                    (ℓ ⟨splitInsert U r.val low.val high.val e₁.src, h1⟩) =
                  smoothProj k J' r a.constraint
                    (ℓ ⟨splitInsert U r.val low.val high.val a.src, h2⟩) →
                  a.constraint (ℓ_s ⟨a.src, ha⟩) =
                    e₁.constraint (ℓ_s ⟨e₁.src, (hB e₁ he₁).1⟩) := fun heq =>
                (congrArg Prod.snd ((equivL k J').injective heq)).symm
              by_cases hc : smoothProj k J' r e₁.constraint
                  (ℓ ⟨splitInsert U r.val low.val high.val e₁.src, h1⟩) =
                smoothProj k J' r a.constraint
                  (ℓ ⟨splitInsert U r.val low.val high.val a.src, h2⟩)
              · rw [decide_eq_true hc, decide_eq_true (himp hc)]
                simp only [↓reduceIte]; omega
              · rw [decide_eq_false hc]
                simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
                split_ifs <;> omega
            · rw [List.filter_cons, beq_eq_false_iff_ne.mpr hd]
              simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons, ha, ↓reduceDIte, hd,
                false_and, decide_false, add_zero]
              exact ih has
        exact hmono B.edges fun e he => (hB e he).1
      have hsum_le : ∀ (l : List (Edge (BaseLeft k → BaseRight k))) (f g : Edge _ → ℕ),
          (∀ e ∈ l, f e ≤ g e) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg; induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hfg a (List.mem_cons_self ..))
            (ih fun e he => hfg e (List.mem_cons_of_mem _ he))
      have hle1 := hsum_le B.edges _
        (fun e₁ => if h : e₁.src < U ∧ e₁.dst < W then
          m ⟨e₁.dst, h.2⟩ (e₁.constraint (ℓ_s ⟨e₁.src, h.1⟩)) else 0)
        (fun e₁ he₁ => by
          have ⟨hs, ht⟩ := hB e₁ he₁
          simp only [hs, ht, and_self, ↓reduceDIte]
          exact hstep1 e₁ he₁)
      refine hle1.trans (le_of_eq ?_)
      have hpart : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
          (∀ e ∈ l, e.src < U ∧ e.dst < W) →
          (l.map fun e₁ => if h : e₁.src < U ∧ e₁.dst < W then
            m ⟨e₁.dst, h.2⟩ (e₁.constraint (ℓ_s ⟨e₁.src, h.1⟩)) else 0).sum =
          ∑ w : Fin W, ∑ y : BaseRight k,
            (l.countP fun e₁ => if hu : e₁.src < U then
              decide (e₁.dst = w.val ∧ e₁.constraint (ℓ_s ⟨e₁.src, hu⟩) = y) else false) *
            m w y := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hlt
          have ⟨has, hat⟩ := hlt a (List.mem_cons_self ..)
          have hrest : ∀ e ∈ as, e.src < U ∧ e.dst < W := fun e he =>
            hlt e (List.mem_cons_of_mem _ he)
          simp only [List.map_cons, List.sum_cons, ih hrest, has, hat, and_self, ↓reduceDIte,
            List.countP_cons, Nat.add_mul, Finset.sum_add_distrib]
          rw [Nat.add_comm]
          congr 1
          rw [Finset.sum_eq_single ⟨a.dst, hat⟩]
          · rw [Finset.sum_eq_single (a.constraint (ℓ_s ⟨a.src, has⟩))]
            · simp
            · intro y _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro w _ hne
            refine Finset.sum_eq_zero fun y _ => ?_
            have hne' : a.dst ≠ w.val := fun h => hne (Fin.ext h.symm)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpart B.edges hB]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => (sq _).symm
    have : Nonempty (BaseRight k) := ⟨fun _ => a0⟩
    have hbest (w : Fin W) : ∃ y₀ : BaseRight k, ∀ y : BaseRight k, m w y ≤ m w y₀ := by
      obtain ⟨y₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (m w) Finset.univ_nonempty
      exact ⟨y₀, fun y => hmax y (Finset.mem_univ y)⟩
    choose r_s hr_s using hbest
    have hsum_m (w : Fin W) : ∑ y : BaseRight k, m w y = dR := by
      have hgen : ∀ (l : List (Edge (BaseLeft k → BaseRight k))), (∀ e ∈ l, e.src < U) →
          (∑ y : BaseRight k, l.countP fun e => if hu : e.src < U then
            decide (e.dst = w.val ∧ e.constraint (ℓ_s ⟨e.src, hu⟩) = y) else false) =
          l.countP (fun e => decide (e.dst = w.val)) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hlt
          have ha := hlt a (List.mem_cons_self ..)
          have has : ∀ e ∈ as, e.src < U := fun e he => hlt e (List.mem_cons_of_mem _ he)
          simp only [List.countP_cons, ha, ↓reduceDIte, Finset.sum_add_distrib, ih has]
          congr 1
          by_cases hd : a.dst = w.val
          · simp only [hd, true_and, decide_true, ↓reduceIte]
            rw [Finset.sum_eq_single (a.constraint (ℓ_s ⟨a.src, ha⟩))]
            · simp
            · intro y _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hd]
      rw [hgen B.edges (fun e he => (hB e he).1), hR w]
    have hsq_le (w : Fin W) : ∑ y : BaseRight k, (m w y) ^ 2 ≤ dR * m w (r_s w) := by
      calc ∑ y : BaseRight k, (m w y) ^ 2
          ≤ ∑ y : BaseRight k, m w y * m w (r_s w) :=
            Finset.sum_le_sum fun y _ => by
              rw [sq]; exact Nat.mul_le_mul_left _ (hr_s w y)
        _ = (∑ y : BaseRight k, m w y) * m w (r_s w) := (Finset.sum_mul _ _ _).symm
        _ = dR * m w (r_s w) := by rw [hsum_m w]
    have hsum_best : ∑ w : Fin W, m w (r_s w) =
        B.edges.countP (fun e =>
          if h : e.src < U ∧ e.dst < W then
            decide (e.constraint (ℓ_s ⟨e.src, h.1⟩) = r_s ⟨e.dst, h.2⟩)
          else false) := by
      have hgen : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
          (∀ e ∈ l, e.src < U ∧ e.dst < W) →
          (∑ w : Fin W, l.countP fun e => if hu : e.src < U then
            decide (e.dst = w.val ∧ e.constraint (ℓ_s ⟨e.src, hu⟩) = r_s w) else false) =
          l.countP fun e => if h : e.src < U ∧ e.dst < W then
            decide (e.constraint (ℓ_s ⟨e.src, h.1⟩) = r_s ⟨e.dst, h.2⟩) else false := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hlt
          have ⟨has, hat⟩ := hlt a (List.mem_cons_self ..)
          have hrest : ∀ e ∈ as, e.src < U ∧ e.dst < W := fun e he =>
            hlt e (List.mem_cons_of_mem _ he)
          simp only [List.countP_cons, has, hat, and_self, ↓reduceDIte, Finset.sum_add_distrib,
            ih hrest]
          congr 1
          rw [Finset.sum_eq_single ⟨a.dst, hat⟩]
          · simp
          · intro w _ hne
            have hne' : a.dst ≠ w.val := fun h => hne (Fin.ext h.symm)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
      exact hgen B.edges hB
    have hnat_le : (B.edges.flatMap fun e₁ =>
        (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
          (⟨splitInsert U r.val low.val high.val e₁.src,
            splitInsert U r.val low.val high.val e₂.src,
            (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
            Edge _)).countP (fun e =>
          if h : e.src < U ^ (J' + 1) ∧ e.dst < U ^ (J' + 1) then
            decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
          else false) ≤
        dR * B.edges.countP (fun e =>
          if h : e.src < U ∧ e.dst < W then
            decide (e.constraint (ℓ_s ⟨e.src, h.1⟩) = r_s ⟨e.dst, h.2⟩)
          else false) := by
      calc _ ≤ ∑ w : Fin W, ∑ y : BaseRight k, (m w y) ^ 2 := hdrop
        _ ≤ ∑ w : Fin W, dR * m w (r_s w) := Finset.sum_le_sum fun w _ => hsq_le w
        _ = dR * ∑ w : Fin W, m w (r_s w) := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [hsum_best]
    have hBposR : (0 : ℝ) < (B.edges.length : ℝ) := by exact_mod_cast hBlen_pos
    have hsb := (div_le_iff₀ hBposR).mp (hsound ℓ_s r_s)
    calc ((_ : ℕ) : ℝ) ≤ (dR : ℝ) * (B.edges.countP (fun e =>
          if h : e.src < U ∧ e.dst < W then
            decide (e.constraint (ℓ_s ⟨e.src, h.1⟩) = r_s ⟨e.dst, h.2⟩)
          else false) : ℝ) := by exact_mod_cast hnat_le
      _ ≤ (dR : ℝ) * (s * (B.edges.length : ℝ)) :=
          mul_le_mul_of_nonneg_left hsb (by positivity)
  have hsum_range_R (n : ℕ) (f : ℕ → ℕ) :
      (((List.range n).map f).sum : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
    have h1 : ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
        simp
    rw [h1, Nat.cast_sum]
  change ((smoothTwoStep k J' U B).edges.countP (fun e =>
      if h : e.src < U ^ (J' + 1) ∧ e.dst < U ^ (J' + 1) then
        decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
      else false) : ℝ) ≤ s * ((smoothTwoStep k J' U B).edges.length : ℝ)
  rw [smoothTwoStep_edges, List.countP_flatMap]; simp only [Function.comp_def]
  have hfin_sum (f : Fin (J' + 1) → ℕ) :
      (((List.finRange (J' + 1)).map f).sum : ℝ) = ∑ r : Fin (J' + 1), (f r : ℝ) := by
    rw [← Fin.sum_univ_def, Nat.cast_sum]
  rw [hfin_sum]
  have hcoord_le (r : Fin (J' + 1)) :
      ((smoothCoordEdges k J' r U B).countP (fun e =>
        if h : e.src < U ^ (J' + 1) ∧ e.dst < U ^ (J' + 1) then
          decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
        else false) : ℝ) ≤
      (U ^ J' : ℝ) * ((dR : ℝ) * (s * (B.edges.length : ℝ))) := by
    rw [countP_smoothCoordEdges, hsum_range_R]
    calc ∑ low : Fin (U ^ r.val),
          ((((List.range (U ^ (J' - r.val))).map fun high =>
            (B.edges.flatMap fun e₁ =>
              (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
                (⟨splitInsert U r.val low.val high e₁.src,
                  splitInsert U r.val low.val high e₂.src,
                  (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                  Edge _)).countP (fun e =>
            if h : e.src < U ^ (J' + 1) ∧ e.dst < U ^ (J' + 1) then
              decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
            else false)).sum) : ℝ)
        ≤ ∑ low : Fin (U ^ r.val),
            (U ^ (J' - r.val) : ℝ) * ((dR : ℝ) * (s * (B.edges.length : ℝ))) := by
          refine Finset.sum_le_sum fun low _ => ?_
          rw [hsum_range_R]
          calc ∑ high : Fin (U ^ (J' - r.val)), (_ : ℝ)
              ≤ ∑ _high : Fin (U ^ (J' - r.val)), ((dR : ℝ) * (s * (B.edges.length : ℝ))) :=
                Finset.sum_le_sum fun high _ => hslice r low high
            _ = (U ^ (J' - r.val) : ℝ) * ((dR : ℝ) * (s * (B.edges.length : ℝ))) := by
                simp
      _ = (U ^ r.val : ℝ) * ((U ^ (J' - r.val) : ℝ) * ((dR : ℝ) * (s * (B.edges.length : ℝ)))) := by
          simp
      _ = (U ^ J' : ℝ) * ((dR : ℝ) * (s * (B.edges.length : ℝ))) := by
          have hexp : r.val + (J' - r.val) = J' := by omega
          rw [← mul_assoc, ← pow_add, hexp]
  calc ∑ r : Fin (J' + 1), (_ : ℝ)
      ≤ ∑ _r : Fin (J' + 1), (U ^ J' : ℝ) * ((dR : ℝ) * (s * (B.edges.length : ℝ))) :=
        Finset.sum_le_sum fun r _ => hcoord_le r
    _ = ((J' + 1 : ℕ) : ℝ) * ((U ^ J' : ℝ) * ((dR : ℝ) * (s * (B.edges.length : ℝ)))) := by simp
    _ = s * ((smoothTwoStep k J' U B).edges.length : ℝ) := by
        rw [hGlen_eq]; push_cast; ring

end SLCStage

/-! ### End-to-end reduction and Theorem 2.7 -/

/-- End-to-end executable polynomial-time reduction `φ ↦ L(φ)` from `CNF ℕ` to
`SmoothLabelCover (smoothR k J') (smoothL k J')` parameterized by repetition rounds `k` and
smoothness parameter `J = J' + 1`. -/
noncomputable def smoothLabelCoverReduction (k J' : ℕ) (φ : CNF ℕ) :
    SmoothLabelCover (SLCStage.smoothR k J') (SLCStage.smoothL k J') :=
  let out := SLCStage.baseBipartite k φ
  SLCStage.smoothTwoStep k J' out.1.1 out.2

/-- Polynomial-time computability of `smoothLabelCoverReduction k J'` from
`Cslib.Complexity.encCNF`. -/
@[fun_prop]
theorem isPolyTime_smoothLabelCoverReduction (k J' : ℕ) :
    ComputableInPolyTime (smoothLabelCoverReduction k J')
      Cslib.Complexity.encCNF
      (SmoothLabelCover.enc (SLCStage.smoothR k J') (SLCStage.smoothL k J')) := by
  have hbase : ComputableInPolyTime (SLCStage.baseBipartite k)
      Cslib.Complexity.encCNF
      (encPair (encPair encUnary encUnary) (Graph.encoding (encPi (encPi SLCStage.encAlp)))) :=
    SLCStage.isPolyTime_baseBipartite k encNat
  exact (SLCStage.isPolyTime_smoothTwoStep k J').comp (hbase.fst'.fst'.prod hbase.snd')

/-- **Theorem 2.7 (Smooth Label Cover Hardness)**.
For every target soundness `ξ > 0`, there exists a fiber-size bound `D = D(ξ) > 0` (independent of
`J`) such that for every smoothness parameter `J ≥ 1`, there exist positive alphabet sizes `R, L`,
a positive degree `d`, and a polynomial-time reduction `red : CNF ℕ → SmoothLabelCover R L` from
`SAT` (`Cslib.Complexity.encCNF`) producing structurally valid (`IsValid d D J`) instances with
completeness `1` and soundness `≤ ξ`. -/
theorem smoothLabelCover_hardness {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ D : ℕ, 0 < D ∧ ∀ J : ℕ, 0 < J →
      ∃ (R L d : ℕ) (red : CNF ℕ → SmoothLabelCover R L),
        0 < R ∧ 0 < L ∧
        ComputableInPolyTime red Cslib.Complexity.encCNF (SmoothLabelCover.enc R L) ∧
        (∀ φ : CNF ℕ, (red φ).IsValid d D (J : ℝ)) ∧
        (∀ φ : CNF ℕ, φ.Satisfiable → (red φ).opt = 1) ∧
        (∀ φ : CNF ℕ, ¬ φ.Satisfiable → (red φ).opt ≤ ξ) := by
  let base : ℝ := 1 - SLCStage.εBase ^ 3 / 6000
  obtain ⟨hε_pos, hε_le⟩ := SLCStage.εBase_mem_Ioc
  have hbase_pos : 0 < base := by
    dsimp only [base]
    have : SLCStage.εBase ^ 3 ≤ 1 := by nlinarith [sq_nonneg SLCStage.εBase]
    linarith
  have hbase_lt : base < 1 := by
    dsimp only [base]
    have : 0 < SLCStage.εBase ^ 3 := pow_pos hε_pos 3
    linarith
  let r : ℝ := base ^ ((1 : ℝ) / 21)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hbase_pos.le _
  have hr_lt : r < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt (by norm_num)
  have htend : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend ξ hξ
  have hk_bound : base ^ ((k : ℝ) / 21) ≤ ξ := by
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nonneg k)] at h1
    have hpow : base ^ ((k : ℝ) / 21) = r ^ k := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      congr 1; ring
    rw [hpow]; exact h1.le
  refine ⟨SLCStage.smoothD k, SLCStage.smoothD_pos k, fun J hJ => ?_⟩
  let J' := J - 1
  have hJ_eq : (J' + 1 : ℕ) = J := by omega
  have hJ_real : (J' + 1 : ℝ) = (J : ℝ) := by exact_mod_cast hJ_eq
  refine ⟨SLCStage.smoothR k J', SLCStage.smoothL k J',
    (J' + 1) * (2 ^ k * (4 * SLCStage.d0) ^ k),
    smoothLabelCoverReduction k J',
    SLCStage.smoothR_pos k J', SLCStage.smoothL_pos k J',
    isPolyTime_smoothLabelCoverReduction k J', ?_, ?_, ?_⟩
  · intro φ
    obtain ⟨hU, hW, hB, hpar, hL, hR, hconn, _, _⟩ := SLCStage.baseBipartite_spec k φ
    have hval := SLCStage.isValid_smoothTwoStep (k := k) (J' := J') hU hW
      (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (by omega) SLCStage.d0_pos))
      hB hpar hL hR hconn
    simpa only [smoothLabelCoverReduction, hJ_real] using hval
  · intro φ hsat
    obtain ⟨hU, hW, hB, _, hL, hR, _, hcomp, _⟩ := SLCStage.baseBipartite_spec k φ
    exact SLCStage.completeness_smoothTwoStep (k := k) (J' := J') hU hW
      (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (by omega) SLCStage.d0_pos))
      hB hL hR (hcomp hsat)
  · intro φ hunsat
    obtain ⟨hU, hW, hB, _, hL, hR, _, _, hsound⟩ := SLCStage.baseBipartite_spec k φ
    have hs := SLCStage.soundness_smoothTwoStep (k := k) (J' := J') hU hW
      (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (by omega) SLCStage.d0_pos))
      hB hL hR (hsound hunsat)
    exact hs.trans hk_bound

end Papers.lipics_itcs_2022_22
