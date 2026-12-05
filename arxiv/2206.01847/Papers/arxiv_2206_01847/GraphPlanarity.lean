module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchai Tapanyo, Tanyaton Tongpikul,
   Suphansa Kaewpradit, "gcd-Pairs in $\mathbb{Z}_{n}$ and their graph representations",
   arXiv:2206.01847, https://arxiv.org/abs/2206.01847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2206_01847.Basic

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $K_5$ Subgraphs and Planarity of $G_n$ (Section 4)

Formalizes Theorem 4.6 and Corollary 4.7 of Tapanyo, Tongpikul, and Kaewpradit (`arXiv:2206.01847`)
under standard Lean axioms:

* `not_cliqueFree_five_gcdGraph_iff`, `completeGraph_fin5_isContained_gcdGraph_iff`,
  `five_le_cliqueNum_gcdGraph_iff`: $G_n$ contains $K_5$ if and only if $n \ge 6$ and $n \neq 7$
  (Theorem 4.6).
* `isStraightLinePlanar_gcdGraph_five`, `isStraightLinePlanar_gcdGraph_seven`: explicit
  straight-line planar drawings of $G_5$ and $G_7$ in $\mathbb{C}$.
* `isTopologicallyPlanar_gcdGraph_iff`, `isStraightLinePlanar_gcdGraph_iff`,
  `isWagnerPlanar_gcdGraph_iff`: $G_n$ is topologically planar (equivalently straight-line planar,
  equivalently Wagner-planar) if and only if $n \le 7$ and $n \neq 6$ (Corollary 4.7).
-/

public section

namespace Papers.arxiv_2206_01847

open SimpleGraph

/-! ### 1. $K_5$ Subgraphs in $G_n$ (Theorem 4.6) -/

private lemma gcdGraph_adj_of_natCast_planarity {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hne : a ≠ b) (hdvd : Nat.gcd a b ∣ n) :
    (gcdGraph n).Adj ((a : ℕ) : ZMod n) ((b : ℕ) : ZMod n) := by
  rw [gcdGraph_adj, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]
  refine ⟨fun h ↦ hne ?_, hdvd⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma natCast_injOn_lt_planarity (n : ℕ) :
    Set.InjOn (fun a : ℕ ↦ ((a : ℕ) : ZMod n)) {a | a < n} := by
  intro a ha b hb h
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma clique_gcdGraph_six_five :
    (gcdGraph 6).IsClique ({1, 2, 3, 4, 5} : Finset (ZMod 6)) ∧
      ({1, 2, 3, 4, 5} : Finset (ZMod 6)).card = 5 := by
  decide

private lemma clique_gcdGraph_ge_eight_five {n : ℕ} (hn : 8 ≤ n) :
    (gcdGraph n).IsClique ({1, 2, 3, 5, 7} : Finset (ZMod n)) ∧
      ({1, 2, 3, 5, 7} : Finset (ZMod n)).card = 5 := by
  let S : Finset ℕ := {1, 2, 3, 5, 7}
  have hS_lt : ∀ a ∈ S, a < n := by
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega
  have hS_card : S.card = 5 := by decide
  let C : Finset (ZMod n) := S.image (fun a : ℕ ↦ ((a : ℕ) : ZMod n))
  have hC_eq : C = {1, 2, 3, 5, 7} := by
    simp [C, S, Finset.image_insert, Finset.image_singleton]
  have hC_card : C.card = 5 := by
    rw [Finset.card_image_of_injOn
      (fun a ha b hb h ↦ natCast_injOn_lt_planarity n (hS_lt a ha) (hS_lt b hb) h), hS_card]
  refine ⟨?_, hC_eq ▸ hC_card⟩
  rw [← hC_eq]
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
  refine gcdGraph_adj_of_natCast_planarity (hS_lt a ha) (hS_lt b hb) hab ?_
  have hgcd1 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Nat.gcd u v = 1 := by decide
  have h1 : Nat.gcd a b = 1 := hgcd1 a ha b hb hab
  rw [h1]
  exact one_dvd n

private lemma cliqueFree_five_gcdGraph_of_small {n : ℕ} [hn0 : NeZero n] (hn : n ≤ 7)
    (hne6 : n ≠ 6) : (gcdGraph n).CliqueFree 5 := by
  have hn_pos := hn0.pos
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  any_goals (intro s hs; have hle := s.card_le_univ; rw [hs.2, ZMod.card] at hle; omega)
  · rcases Subsingleton.elim hn0 ⟨by decide⟩
    intro s hs
    have huniv := Finset.eq_univ_of_card s (by rw [hs.2, ZMod.card])
    have hadj : (gcdGraph 5).Adj 2 4 :=
      hs.1 (by simp [huniv]) (by simp [huniv]) (by decide)
    revert hadj; decide
  · rcases Subsingleton.elim hn0 ⟨by decide⟩
    intro s hs
    have hz7 : ∀ x : ZMod 7, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
      intro x; have hlt := ZMod.val_lt x
      have hc : ((x.val : ℕ) : ZMod 7) = x := ZMod.natCast_zmod_val x
      have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
          x.val = 4 ∨ x.val = 5 ∨ x.val = 6 := by omega
      rcases hv with h | h | h | h | h | h | h <;> rw [h] at hc <;> simp [← hc]
    by_cases h0 : (0 : ZMod 7) ∈ s
    · have hsub : s ⊆ ({0, 1} : Finset (ZMod 7)) := fun x hx ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hadj : (gcdGraph 7).Adj 0 x := hs.1 h0 hx (Ne.symm hx0)
          rcases hz7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] <;>
            first | decide | (revert hadj; decide)
      have hle := Finset.card_le_card hsub; rw [hs.2] at hle; revert hle; decide
    · let E : Finset (ZMod 7) := {2, 4, 6}
      have hE_le : (s ∩ E).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hab
        have hadj : (gcdGraph 7).Adj a b :=
          hs.1 (Finset.mem_of_mem_inter_left ha) (Finset.mem_of_mem_inter_left hb) hab
        have haE := Finset.mem_of_mem_inter_right ha; have hbE := Finset.mem_of_mem_inter_right hb
        simp only [E, Finset.mem_insert, Finset.mem_singleton] at haE hbE
        rcases haE with rfl | rfl | rfl <;> rcases hbE with rfl | rfl | rfl <;>
          first | exact hab rfl | (revert hadj; decide)
      have hO_sub : s \ E ⊆ ({1, 3, 5} : Finset (ZMod 7)) := fun x hx ↦ by
        obtain ⟨hxs, hxE⟩ := Finset.mem_sdiff.mp hx
        rcases hz7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] <;>
          first | exact absurd hxs h0 | decide | (exfalso; apply hxE; decide)
      have hO_le : (s \ E).card ≤ 3 := (Finset.card_le_card hO_sub).trans (by decide)
      have hsum := Finset.card_sdiff_add_card_inter s E; have hs5 := hs.2; omega

/-- The gcd-pair graph $G_n$ contains $K_5$ if and only if $n \ge 6$ and $n \neq 7$. -/
theorem not_cliqueFree_five_gcdGraph_iff (n : ℕ) [NeZero n] :
    ¬ (gcdGraph n).CliqueFree 5 ↔ 6 ≤ n ∧ n ≠ 7 := by
  constructor
  · intro hnot
    by_contra h
    push Not at h
    rcases lt_or_ge n 6 with hlt6 | hge6
    · exact hnot (cliqueFree_five_gcdGraph_of_small (by omega) (by omega))
    · have hn7 : n = 7 := h hge6
      exact hnot (cliqueFree_five_gcdGraph_of_small (by omega) (by omega))
  · rintro ⟨h6, hne7⟩ hcf
    rcases eq_or_ne n 6 with rfl | hne6
    · obtain ⟨hclq, hcard⟩ := clique_gcdGraph_six_five
      exact hcf _ ⟨hclq, hcard⟩
    · obtain ⟨hclq, hcard⟩ := clique_gcdGraph_ge_eight_five (by omega : 8 ≤ n)
      exact hcf _ ⟨hclq, hcard⟩

/-- Subgraph containment formulation of Theorem 4.6: $K_5 \sqsubseteq G_n$ if and only if
$n \ge 6$ and $n \neq 7$. -/
theorem completeGraph_fin5_isContained_gcdGraph_iff (n : ℕ) [NeZero n] :
    completeGraph (Fin 5) ⊑ gcdGraph n ↔ 6 ≤ n ∧ n ≠ 7 :=
  (SimpleGraph.not_cliqueFree_iff_top_isContained 5).symm.trans
    (not_cliqueFree_five_gcdGraph_iff n)

/-- Equivalent clique-number formulation: $5 \le \omega(G_n)$ if and only if
$n \ge 6$ and $n \neq 7$. -/
theorem five_le_cliqueNum_gcdGraph_iff (n : ℕ) [NeZero n] :
    5 ≤ (gcdGraph n).cliqueNum ↔ 6 ≤ n ∧ n ≠ 7 := by
  rw [← not_cliqueFree_five_gcdGraph_iff n]
  constructor
  · intro h5 hcf
    obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := gcdGraph n)
    obtain ⟨t, hts, ht5⟩ := Finset.exists_subset_card_eq (hs.2 ▸ h5)
    exact hcf t ⟨hs.1.subset hts, ht5⟩
  · intro hnot
    by_contra hlt5
    simp only [SimpleGraph.CliqueFree] at hnot
    push Not at hnot
    obtain ⟨s, hs⟩ := hnot
    have := hs.1.card_le_cliqueNum
    have := hs.2
    omega

/-! ### 2. Straight-Line Planar Drawings of $G_5$ and $G_7$ -/

private noncomputable def zmodFivePlanarVertex : Fin 5 → ℂ
  | 0 => (-1 : ℂ)
  | 1 => k4PlanarVertex 0
  | 2 => k4PlanarVertex 1
  | 3 => k4PlanarVertex 2
  | 4 => k4PlanarVertex 3

private def zmodFiveIdx : Fin 5 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3

private lemma zmodFivePlanarVertex_re_bounds (u : Fin 5) :
    (u = 0 ∧ zmodFivePlanarVertex u = (-1 : ℂ)) ∨
      (u ≠ 0 ∧ 0 ≤ (zmodFivePlanarVertex u).re ∧ (zmodFivePlanarVertex u).re ≤ 3) := by
  fin_cases u <;> simp [zmodFivePlanarVertex]

private lemma zmodFivePlanarVertex_eq_k4 (u : Fin 5) (hu : u ≠ 0) :
    zmodFivePlanarVertex u = k4PlanarVertex (zmodFiveIdx u) := by
  fin_cases u <;> simp [zmodFivePlanarVertex, zmodFiveIdx] at hu ⊢

private lemma zmodFiveIdx_inj :
    ∀ u v : Fin 5, u ≠ 0 → v ≠ 0 → zmodFiveIdx u = zmodFiveIdx v → u = v := by
  decide

/-- $G_5$ is straight-line planar in $\mathbb{C}$. -/
theorem isStraightLinePlanar_gcdGraph_five :
    (gcdGraph 5).IsStraightLinePlanar := by
  have hD4 := isPlanarDrawing_completeGraph_fin4
  have hk4_re : ∀ a : Fin 4, 0 ≤ (k4PlanarVertex a).re ∧ (k4PlanarVertex a).re ≤ 3 := by
    intro a; fin_cases a <;> simp
  have hinj : Function.Injective (zmodFivePlanarVertex : ZMod 5 → ℂ) := by
    intro u v heq
    rcases eq_or_ne u 0 with rfl | hu <;> rcases eq_or_ne v 0 with rfl | hv
    · rfl
    · exfalso
      have hre : (zmodFivePlanarVertex (0 : Fin 5)).re = (zmodFivePlanarVertex (v : Fin 5)).re :=
        congrArg Complex.re heq
      rcases zmodFivePlanarVertex_re_bounds v with ⟨h0, _⟩ | ⟨_, hre0, _⟩
      · exact hv h0
      · have h0re : (zmodFivePlanarVertex (0 : Fin 5)).re = -1 := by simp [zmodFivePlanarVertex]
        linarith
    · exfalso
      have hre : (zmodFivePlanarVertex (u : Fin 5)).re = (zmodFivePlanarVertex (0 : Fin 5)).re :=
        congrArg Complex.re heq
      rcases zmodFivePlanarVertex_re_bounds u with ⟨h0, _⟩ | ⟨_, hre0, _⟩
      · exact hu h0
      · have h0re : (zmodFivePlanarVertex (0 : Fin 5)).re = -1 := by simp [zmodFivePlanarVertex]
        linarith
    · change zmodFivePlanarVertex u = zmodFivePlanarVertex v at heq
      rw [zmodFivePlanarVertex_eq_k4 u hu, zmodFivePlanarVertex_eq_k4 v hv] at heq
      exact zmodFiveIdx_inj u v hu hv (hD4.injective_vertex heq)
  have hzero_adj : ∀ w : ZMod 5, (gcdGraph 5).Adj 0 w ↔ w = 1 := by
    decide
  refine ⟨zmodFivePlanarVertex, isPlanarDrawing_iff.mpr ⟨hinj,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v huv w ⟨t, ht, htw⟩
    rcases eq_or_ne u 0 with rfl | hu
    · obtain rfl := (hzero_adj v).mp huv
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      have hν0 : (zmodFivePlanarVertex (0 : ZMod 5)) = (-1 : ℂ) := rfl
      have hν1 : (zmodFivePlanarVertex (1 : ZMod 5)) = (0 : ℂ) := by
        change zmodFivePlanarVertex (1 : Fin 5) = 0
        simp [zmodFivePlanarVertex]
      rw [hν0, hν1, _root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
      have hre : ((1 - (t : ℝ)) • (-1 : ℂ) + (t : ℝ) • (0 : ℂ)).re =
          (zmodFivePlanarVertex (w : Fin 5)).re := congrArg Complex.re htw
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, zero_mul, sub_zero] at hre
      rcases zmodFivePlanarVertex_re_bounds w with ⟨rfl, _⟩ | ⟨_, hw0, _⟩
      · have h0re : (zmodFivePlanarVertex (0 : Fin 5)).re = -1 := by simp [zmodFivePlanarVertex]
        linarith
      · linarith
    · rcases eq_or_ne v 0 with rfl | hv
      · obtain rfl := (hzero_adj u).mp huv.symm
        have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
        have ht1 : (t : ℝ) < 1 := ht.2
        have hν0 : (zmodFivePlanarVertex (0 : ZMod 5)) = (-1 : ℂ) := rfl
        have hν1 : (zmodFivePlanarVertex (1 : ZMod 5)) = (0 : ℂ) := by
          change zmodFivePlanarVertex (1 : Fin 5) = 0
          simp [zmodFivePlanarVertex]
        rw [hν0, hν1, _root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
        have hre : ((1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • (-1 : ℂ)).re =
            (zmodFivePlanarVertex (w : Fin 5)).re := congrArg Complex.re htw
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
          Complex.zero_re, Complex.zero_im, zero_mul, sub_zero] at hre
        rcases zmodFivePlanarVertex_re_bounds w with ⟨rfl, _⟩ | ⟨_, hw0, _⟩
        · have h0re : (zmodFivePlanarVertex (0 : Fin 5)).re = -1 := by simp [zmodFivePlanarVertex]
          linarith
        · linarith
      · have hidx_adj : (completeGraph (Fin 4)).Adj (zmodFiveIdx u) (zmodFiveIdx v) :=
          fun h ↦ huv.ne (zmodFiveIdx_inj u v hu hv h)
        rcases eq_or_ne w 0 with rfl | hw
        · have hre := congrArg Complex.re htw
          change (_root_.Path.segment (zmodFivePlanarVertex (u : Fin 5))
            (zmodFivePlanarVertex (v : Fin 5)) t).re =
            (zmodFivePlanarVertex (0 : Fin 5)).re at hre
          rw [zmodFivePlanarVertex_eq_k4 u hu, zmodFivePlanarVertex_eq_k4 v hv,
            _root_.Path.segment_apply, AffineMap.lineMap_apply_module] at hre
          simp only [zmodFivePlanarVertex, Complex.neg_re, Complex.one_re,
            Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero] at hre
          have hu_b := hk4_re (zmodFiveIdx u)
          have hv_b := hk4_re (zmodFiveIdx v)
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := ht.1.le
          have ht1 : (t : ℝ) ≤ 1 := ht.2.le
          nlinarith
        · change _root_.Path.segment (zmodFivePlanarVertex (u : Fin 5))
            (zmodFivePlanarVertex (v : Fin 5)) t = zmodFivePlanarVertex (w : Fin 5) at htw
          rw [zmodFivePlanarVertex_eq_k4 u hu, zmodFivePlanarVertex_eq_k4 v hv,
            zmodFivePlanarVertex_eq_k4 w hw] at htw
          exact hD4.vertex_notMem_image_Ioo hidx_adj (zmodFiveIdx w) ⟨t, ht, htw⟩
  · intro u₁ v₁ u₂ v₂ huv₁ huv₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have h_zero_seg_re : ∀ {w : ZMod 5}, (gcdGraph 5).Adj 0 w →
        ∀ r : Set.Ioo (0 : ℝ) 1,
          (_root_.Path.segment (zmodFivePlanarVertex (0 : ZMod 5))
            (zmodFivePlanarVertex w) ⟨r.1, r.2.1.le, r.2.2.le⟩).re < 0 := by
      intro w hw r
      obtain rfl := (hzero_adj w).mp hw
      have hν0 : (zmodFivePlanarVertex (0 : ZMod 5)) = (-1 : ℂ) := rfl
      have hν1 : (zmodFivePlanarVertex (1 : ZMod 5)) = (0 : ℂ) := by
        change zmodFivePlanarVertex (1 : Fin 5) = 0
        simp [zmodFivePlanarVertex]
      rw [hν0, hν1, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, zero_mul, sub_zero]
      have hr0 := r.2.1; have hr1 := r.2.2; linarith
    have h_nonzero_seg_re : ∀ {a b : Fin 5}, a ≠ 0 → b ≠ 0 →
        ∀ r : Set.Ioo (0 : ℝ) 1,
          0 ≤ (_root_.Path.segment (zmodFivePlanarVertex a)
            (zmodFivePlanarVertex b) ⟨r.1, r.2.1.le, r.2.2.le⟩).re := by
      intro a b ha hb r
      rw [zmodFivePlanarVertex_eq_k4 a ha, zmodFivePlanarVertex_eq_k4 b hb,
        _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have ha_b := hk4_re (zmodFiveIdx a); have hb_b := hk4_re (zmodFiveIdx b)
      have hr0 := r.2.1.le; have hr1 := r.2.2.le; nlinarith
    by_cases h1_zero : u₁ = 0 ∨ v₁ = 0
    · have hz_neg : (_root_.Path.segment (zmodFivePlanarVertex u₁)
          (zmodFivePlanarVertex v₁) ⟨s, hs.1.le, hs.2.le⟩).re < 0 := by
        rcases h1_zero with rfl | rfl
        · exact h_zero_seg_re huv₁ ⟨s, hs⟩
        · have hsym : _root_.Path.segment (zmodFivePlanarVertex u₁) (zmodFivePlanarVertex 0)
              ⟨s, hs.1.le, hs.2.le⟩ =
              _root_.Path.segment (zmodFivePlanarVertex 0) (zmodFivePlanarVertex u₁)
                ⟨1 - s, by linarith, by linarith⟩ := by
            simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; ring
          exact hsym ▸ h_zero_seg_re huv₁.symm ⟨1 - s, by linarith, by linarith⟩
      by_cases h2_zero : u₂ = 0 ∨ v₂ = 0
      · apply hne
        rcases h1_zero with rfl | rfl <;> rcases h2_zero with rfl | rfl
        · obtain rfl := (hzero_adj v₁).mp huv₁; obtain rfl := (hzero_adj v₂).mp huv₂; rfl
        · obtain rfl := (hzero_adj v₁).mp huv₁; obtain rfl := (hzero_adj u₂).mp huv₂.symm
          exact Sym2.eq_swap
        · obtain rfl := (hzero_adj u₁).mp huv₁.symm; obtain rfl := (hzero_adj v₂).mp huv₂
          exact Sym2.eq_swap
        · obtain rfl := (hzero_adj u₁).mp huv₁.symm
          obtain rfl := (hzero_adj u₂).mp huv₂.symm
          rfl
      · push Not at h2_zero
        have hz_nonneg := h_nonzero_seg_re (a := (u₂ : Fin 5)) (b := (v₂ : Fin 5))
          h2_zero.1 h2_zero.2 ⟨t, ht⟩
        change 0 ≤ (_root_.Path.segment (zmodFivePlanarVertex u₂)
          (zmodFivePlanarVertex v₂) t).re at hz_nonneg
        rw [hst] at hz_nonneg
        linarith
    · push Not at h1_zero
      by_cases h2_zero : u₂ = 0 ∨ v₂ = 0
      · have hz_neg : (_root_.Path.segment (zmodFivePlanarVertex u₂)
            (zmodFivePlanarVertex v₂) ⟨t, ht.1.le, ht.2.le⟩).re < 0 := by
          rcases h2_zero with rfl | rfl
          · exact h_zero_seg_re huv₂ ⟨t, ht⟩
          · have hsym : _root_.Path.segment (zmodFivePlanarVertex u₂) (zmodFivePlanarVertex 0)
                ⟨t, ht.1.le, ht.2.le⟩ =
                _root_.Path.segment (zmodFivePlanarVertex 0) (zmodFivePlanarVertex u₂)
                  ⟨1 - t, by linarith, by linarith⟩ := by
              simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]; ring
            exact hsym ▸ h_zero_seg_re huv₂.symm ⟨1 - t, by linarith, by linarith⟩
        have hz_nonneg := h_nonzero_seg_re (a := (u₁ : Fin 5)) (b := (v₁ : Fin 5))
          h1_zero.1 h1_zero.2 ⟨s, hs⟩
        change 0 ≤ (_root_.Path.segment (zmodFivePlanarVertex u₁)
          (zmodFivePlanarVertex v₁) s).re at hz_nonneg
        rw [← hst] at hz_nonneg
        linarith
      · push Not at h2_zero
        have hidx1 : (completeGraph (Fin 4)).Adj (zmodFiveIdx u₁) (zmodFiveIdx v₁) :=
          fun h ↦ huv₁.ne (zmodFiveIdx_inj u₁ v₁ h1_zero.1 h1_zero.2 h)
        have hidx2 : (completeGraph (Fin 4)).Adj (zmodFiveIdx u₂) (zmodFiveIdx v₂) :=
          fun h ↦ huv₂.ne (zmodFiveIdx_inj u₂ v₂ h2_zero.1 h2_zero.2 h)
        have hne4 : s(zmodFiveIdx u₁, zmodFiveIdx v₁) ≠ s(zmodFiveIdx u₂, zmodFiveIdx v₂) := by
          intro heq
          apply hne
          rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [zmodFiveIdx_inj u₁ u₂ h1_zero.1 h2_zero.1 hu,
              zmodFiveIdx_inj v₁ v₂ h1_zero.2 h2_zero.2 hv]
          · rw [zmodFiveIdx_inj u₁ v₂ h1_zero.1 h2_zero.2 hu,
              zmodFiveIdx_inj v₁ u₂ h1_zero.2 h2_zero.1 hv]
            exact Sym2.eq_swap
        change _root_.Path.segment (zmodFivePlanarVertex (u₂ : Fin 5))
          (zmodFivePlanarVertex (v₂ : Fin 5)) t =
          _root_.Path.segment (zmodFivePlanarVertex (u₁ : Fin 5))
          (zmodFivePlanarVertex (v₁ : Fin 5)) s at hst
        rw [zmodFivePlanarVertex_eq_k4 u₁ h1_zero.1, zmodFivePlanarVertex_eq_k4 v₁ h1_zero.2,
          zmodFivePlanarVertex_eq_k4 u₂ h2_zero.1, zmodFivePlanarVertex_eq_k4 v₂ h2_zero.2] at hst
        exact Set.disjoint_left.mp (hD4.disjoint_image_Ioo hidx1 hidx2 hne4)
          ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩

private def zmodSevenPlanarZ : Fin 7 → ℤ × ℤ
  | 0 => (-2, 0)
  | 1 => (0, 0)
  | 2 => (3, 1)
  | 3 => (3, 3)
  | 4 => (3, 6)
  | 5 => (6, 0)
  | 6 => (3, -2)

private noncomputable def intPairToComplex (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℝ) + (p.2 : ℝ) * Complex.I

private lemma intPairToComplex_re (p : ℤ × ℤ) : (intPairToComplex p).re = (p.1 : ℝ) := by
  simp [intPairToComplex]

private lemma intPairToComplex_im (p : ℤ × ℤ) : (intPairToComplex p).im = (p.2 : ℝ) := by
  simp [intPairToComplex]

private def pointOnOpenSegZ (p₁ p₂ w : ℤ × ℤ) : Bool :=
  decide ((w.1 - p₁.1) * (p₂.2 - p₁.2) = (w.2 - p₁.2) * (p₂.1 - p₁.1) ∧
    min p₁.1 p₂.1 ≤ w.1 ∧ w.1 ≤ max p₁.1 p₂.1 ∧
    min p₁.2 p₂.2 ≤ w.2 ∧ w.2 ≤ max p₁.2 p₂.2 ∧
    w ≠ p₁ ∧ w ≠ p₂)

private lemma convex_combo_mem_Icc {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ max a b := by
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]; constructor <;> nlinarith
  · rw [min_eq_right hle, max_eq_left hle]; constructor <;> nlinarith

private lemma convex_combo_mem_Ioo {a b t : ℝ} (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    min a b < (1 - t) * a + t * b ∧ (1 - t) * a + t * b < max a b := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]; constructor <;> nlinarith
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]; constructor <;> nlinarith

private lemma pointOnOpenSegZ_of_eq {p₁ p₂ w : ℤ × ℤ} (hp : p₁ ≠ p₂) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (heq : (1 - t) • intPairToComplex p₁ + t • intPairToComplex p₂ = intPairToComplex w) :
    pointOnOpenSegZ p₁ p₂ w = true := by
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, intPairToComplex_re,
    intPairToComplex_im] at hre him
  have hwx : (w.1 : ℝ) - p₁.1 = t * ((p₂.1 : ℝ) - p₁.1) := by linarith
  have hwy : (w.2 : ℝ) - p₁.2 = t * ((p₂.2 : ℝ) - p₁.2) := by linarith
  have hcol : (w.1 - p₁.1) * (p₂.2 - p₁.2) = (w.2 - p₁.2) * (p₂.1 - p₁.1) := by
    have hr : ((w.1 : ℝ) - p₁.1) * ((p₂.2 : ℝ) - p₁.2) =
        ((w.2 : ℝ) - p₁.2) * ((p₂.1 : ℝ) - p₁.1) := by
      rw [hwx, hwy]; ring
    exact_mod_cast hr
  obtain ⟨hx_min_r, hx_max_r⟩ := convex_combo_mem_Icc (a := (p₁.1 : ℝ)) (b := p₂.1) ht0.le ht1.le
  obtain ⟨hy_min_r, hy_max_r⟩ := convex_combo_mem_Icc (a := (p₁.2 : ℝ)) (b := p₂.2) ht0.le ht1.le
  rw [hre] at hx_min_r hx_max_r
  rw [him] at hy_min_r hy_max_r
  have hx_min : min p₁.1 p₂.1 ≤ w.1 := by exact_mod_cast hx_min_r
  have hx_max : w.1 ≤ max p₁.1 p₂.1 := by exact_mod_cast hx_max_r
  have hy_min : min p₁.2 p₂.2 ≤ w.2 := by exact_mod_cast hy_min_r
  have hy_max : w.2 ≤ max p₁.2 p₂.2 := by exact_mod_cast hy_max_r
  have hw1 : w ≠ p₁ := by
    intro h
    have hx0 : t * ((p₂.1 : ℝ) - p₁.1) = 0 := by rw [← hwx, h, sub_self]
    have hy0 : t * ((p₂.2 : ℝ) - p₁.2) = 0 := by rw [← hwy, h, sub_self]
    have hpx : p₂.1 = p₁.1 := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left ht0.ne')
    have hpy : p₂.2 = p₁.2 := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left ht0.ne')
    exact hp (Prod.ext hpx.symm hpy.symm)
  have hw2 : w ≠ p₂ := by
    intro h
    have hx0 : (1 - t) * ((p₂.1 : ℝ) - p₁.1) = 0 := by
      have : (w.1 : ℝ) = p₂.1 := by rw [h]
      linarith
    have hy0 : (1 - t) * ((p₂.2 : ℝ) - p₁.2) = 0 := by
      have : (w.2 : ℝ) = p₂.2 := by rw [h]
      linarith
    have hpx : p₂.1 = p₁.1 := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left (by linarith))
    have hpy : p₂.2 = p₁.2 := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left (by linarith))
    exact hp (Prod.ext hpx.symm hpy.symm)
  exact decide_eq_true ⟨hcol, hx_min, hx_max, hy_min, hy_max, hw1, hw2⟩

private def openSegsCanIntersectZ (p₁ p₂ q₁ q₂ : ℤ × ℤ) : Bool :=
  let dx₁ := p₂.1 - p₁.1
  let dy₁ := p₂.2 - p₁.2
  let dx₂ := q₂.1 - q₁.1
  let dy₂ := q₂.2 - q₁.2
  let rx := q₁.1 - p₁.1
  let ry := q₁.2 - p₁.2
  let D := dx₁ * dy₂ - dy₁ * dx₂
  let numS := rx * dy₂ - ry * dx₂
  let numT := rx * dy₁ - ry * dx₁
  if D ≠ 0 then
    decide (((0 < D ∧ 0 < numS ∧ numS < D) ∨ (D < 0 ∧ D < numS ∧ numS < 0)) ∧
            ((0 < D ∧ 0 < numT ∧ numT < D) ∨ (D < 0 ∧ D < numT ∧ numT < 0)))
  else
    decide (numT = 0 ∧
      (max (min p₁.1 p₂.1) (min q₁.1 q₂.1) < min (max p₁.1 p₂.1) (max q₁.1 q₂.1) ∨
       max (min p₁.2 p₂.2) (min q₁.2 q₂.2) < min (max p₁.2 p₂.2) (max q₁.2 q₂.2)))

private lemma openSegsCanIntersectZ_of_eq {p₁ p₂ q₁ q₂ : ℤ × ℤ} (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (heq : (1 - s) • intPairToComplex p₁ + s • intPairToComplex p₂ =
           (1 - t) • intPairToComplex q₁ + t • intPairToComplex q₂) :
    openSegsCanIntersectZ p₁ p₂ q₁ q₂ = true := by
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, intPairToComplex_re,
    intPairToComplex_im] at hre him
  set dx₁ : ℤ := p₂.1 - p₁.1
  set dy₁ : ℤ := p₂.2 - p₁.2
  set dx₂ : ℤ := q₂.1 - q₁.1
  set dy₂ : ℤ := q₂.2 - q₁.2
  set rx : ℤ := q₁.1 - p₁.1
  set ry : ℤ := q₁.2 - p₁.2
  set D : ℤ := dx₁ * dy₂ - dy₁ * dx₂
  set numS : ℤ := rx * dy₂ - ry * dx₂
  set numT : ℤ := rx * dy₁ - ry * dx₁
  have eq1 : s * (dx₁ : ℝ) - t * (dx₂ : ℝ) = (rx : ℝ) := by
    simp only [dx₁, dx₂, rx, Int.cast_sub]
    linear_combination hre
  have eq2 : s * (dy₁ : ℝ) - t * (dy₂ : ℝ) = (ry : ℝ) := by
    simp only [dy₁, dy₂, ry, Int.cast_sub]
    linear_combination him
  have hD_cast : (D : ℝ) = (dx₁ : ℝ) * dy₂ - dy₁ * dx₂ := by simp [D]
  have hsD : s * (D : ℝ) = (numS : ℝ) := by
    have : (numS : ℝ) = (rx : ℝ) * dy₂ - ry * dx₂ := by simp [numS]
    rw [this]
    linear_combination (dy₂ : ℝ) * eq1 - (dx₂ : ℝ) * eq2 + s * hD_cast
  have htD : t * (D : ℝ) = (numT : ℝ) := by
    have : (numT : ℝ) = (rx : ℝ) * dy₁ - ry * dx₁ := by simp [numT]
    rw [this]
    linear_combination (dy₁ : ℝ) * eq1 - (dx₁ : ℝ) * eq2 + t * hD_cast
  unfold openSegsCanIntersectZ
  dsimp only
  split_ifs with hD
  · have hbounds : ∀ (u : ℝ) (N : ℤ), 0 < u → u < 1 → u * (D : ℝ) = (N : ℝ) →
        (0 < D ∧ 0 < N ∧ N < D) ∨ (D < 0 ∧ D < N ∧ N < 0) := by
      intro u N hu0 hu1 huN
      rcases lt_trichotomy D 0 with hneg | hz | hpos
      · right
        have hDr : (D : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
        have h1 : (D : ℝ) < (N : ℝ) := by nlinarith
        have h2 : (N : ℝ) < 0 := by nlinarith
        exact ⟨hneg, Int.cast_lt.mp h1, Int.cast_lt_zero.mp h2⟩
      · exact absurd hz hD
      · left
        have hDr : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hpos
        have h1 : (0 : ℝ) < (N : ℝ) := by nlinarith
        have h2 : (N : ℝ) < (D : ℝ) := by nlinarith
        exact ⟨hpos, Int.cast_pos.mp h1, Int.cast_lt.mp h2⟩
    exact decide_eq_true ⟨hbounds s numS hs0 hs1 hsD, hbounds t numT ht0 ht1 htD⟩
  · push Not at hD
    have hD_eq : D = 0 := hD
    have hD0 : (D : ℝ) = 0 := by rw [hD_eq, Int.cast_zero]
    have hcol : numT = 0 := by
      apply Int.cast_injective (α := ℝ)
      rw [← htD, hD0, mul_zero, Int.cast_zero]
    refine decide_eq_true ⟨hcol, ?_⟩
    by_cases hpx : p₁.1 ≠ p₂.1
    · left
      have hqx : q₁.1 ≠ q₂.1 := by
        intro hqx_eq
        have hdx1 : dx₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hpx)
        have hdx2 : dx₂ = 0 := sub_eq_zero.mpr hqx_eq.symm
        have hdy2 : dy₂ = 0 := by
          have : dx₁ * dy₂ = 0 := by
            have hD' : dx₁ * dy₂ - dy₁ * dx₂ = 0 := hD_eq
            rw [hdx2, mul_zero, sub_zero] at hD'
            exact hD'
          exact (mul_eq_zero.mp this).resolve_left hdx1
        exact hq (Prod.ext hqx_eq (sub_eq_zero.mp hdy2).symm)
      have hpxr : (p₁.1 : ℝ) ≠ p₂.1 := fun he ↦ hpx (Int.cast_injective (α := ℝ) he)
      have hqxr : (q₁.1 : ℝ) ≠ q₂.1 := fun he ↦ hqx (Int.cast_injective (α := ℝ) he)
      obtain ⟨hx_gt, hx_lt⟩ := convex_combo_mem_Ioo hpxr hs0 hs1
      obtain ⟨hqx_gt, hqx_lt⟩ := convex_combo_mem_Ioo hqxr ht0 ht1
      have hqx_gt' : min (q₁.1 : ℝ) q₂.1 < (1 - s) * (p₁.1 : ℝ) + s * p₂.1 := hre ▸ hqx_gt
      have hqx_lt' : (1 - s) * (p₁.1 : ℝ) + s * p₂.1 < max (q₁.1 : ℝ) q₂.1 := hre ▸ hqx_lt
      have h_real : max (min (p₁.1 : ℝ) p₂.1) (min q₁.1 q₂.1) <
          min (max (p₁.1 : ℝ) p₂.1) (max q₁.1 q₂.1) :=
        max_lt (lt_min (lt_trans hx_gt hx_lt) (lt_trans hx_gt hqx_lt'))
               (lt_min (lt_trans hqx_gt' hx_lt) (lt_trans hqx_gt' hqx_lt'))
      exact_mod_cast h_real
    · push Not at hpx
      right
      have hpy : p₁.2 ≠ p₂.2 := fun h ↦ hp (Prod.ext hpx h)
      have hqy : q₁.2 ≠ q₂.2 := by
        intro hqy_eq
        have hdy1 : dy₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hpy)
        have hdy2 : dy₂ = 0 := sub_eq_zero.mpr hqy_eq.symm
        have hdx2 : dx₂ = 0 := by
          have : -(dy₁ * dx₂) = 0 := by
            have hD' : dx₁ * dy₂ - dy₁ * dx₂ = 0 := hD_eq
            rw [hdy2, mul_zero, zero_sub] at hD'
            exact hD'
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hdy1
        exact hq (Prod.ext (sub_eq_zero.mp hdx2).symm hqy_eq)
      have hpyr : (p₁.2 : ℝ) ≠ p₂.2 := fun he ↦ hpy (Int.cast_injective (α := ℝ) he)
      have hqyr : (q₁.2 : ℝ) ≠ q₂.2 := fun he ↦ hqy (Int.cast_injective (α := ℝ) he)
      obtain ⟨hy_gt, hy_lt⟩ := convex_combo_mem_Ioo hpyr hs0 hs1
      obtain ⟨hqy_gt, hqy_lt⟩ := convex_combo_mem_Ioo hqyr ht0 ht1
      have hqy_gt' : min (q₁.2 : ℝ) q₂.2 < (1 - s) * (p₁.2 : ℝ) + s * p₂.2 := him ▸ hqy_gt
      have hqy_lt' : (1 - s) * (p₁.2 : ℝ) + s * p₂.2 < max (q₁.2 : ℝ) q₂.2 := him ▸ hqy_lt
      have h_real : max (min (p₁.2 : ℝ) p₂.2) (min q₁.2 q₂.2) <
          min (max (p₁.2 : ℝ) p₂.2) (max q₁.2 q₂.2) :=
        max_lt (lt_min (lt_trans hy_gt hy_lt) (lt_trans hy_gt hqy_lt'))
               (lt_min (lt_trans hqy_gt' hy_lt) (lt_trans hqy_gt' hqy_lt'))
      exact_mod_cast h_real

private def zmodSevenAdjZ (u v : Fin 7) : Bool :=
  decide (u ≠ v ∧ Nat.gcd u.val v.val ∣ 7)

private lemma gcdGraph_seven_adj_iff (u v : ZMod 7) :
    (gcdGraph 7).Adj u v ↔ zmodSevenAdjZ u v = true := by
  simp [gcdGraph_adj, zmodSevenAdjZ, ZMod.val]; tauto

private lemma zmodSevenPlanarZ_injective : Function.Injective zmodSevenPlanarZ := by
  decide

private lemma zmodSevenPlanarZ_no_vertex_on_edge :
    ∀ u v w : Fin 7, zmodSevenAdjZ u v = true →
      pointOnOpenSegZ (zmodSevenPlanarZ u) (zmodSevenPlanarZ v) (zmodSevenPlanarZ w) = false := by
  decide

private lemma zmodSevenPlanarZ_no_edge_crossing :
    ∀ u₁ v₁ u₂ v₂ : Fin 7,
      zmodSevenAdjZ u₁ v₁ = true →
      zmodSevenAdjZ u₂ v₂ = true →
      s(u₁, v₁) ≠ s(u₂, v₂) →
      openSegsCanIntersectZ (zmodSevenPlanarZ u₁) (zmodSevenPlanarZ v₁)
        (zmodSevenPlanarZ u₂) (zmodSevenPlanarZ v₂) = false := by
  decide

/-- $G_7$ is straight-line planar in $\mathbb{C}$. -/
theorem isStraightLinePlanar_gcdGraph_seven :
    (gcdGraph 7).IsStraightLinePlanar := by
  let ν : ZMod 7 → ℂ := fun u ↦ intPairToComplex (zmodSevenPlanarZ u)
  have hinj : Function.Injective ν := by
    intro u v heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [ν, intPairToComplex_re, intPairToComplex_im, Int.cast_inj] at hre him
    exact zmodSevenPlanarZ_injective (Prod.ext hre him)
  refine ⟨ν, isPlanarDrawing_iff.mpr ⟨hinj,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v huv w ⟨t, ht, htw⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
    have huv' : zmodSevenAdjZ u v = true := (gcdGraph_seven_adj_iff u v).mp huv
    have hp12 : zmodSevenPlanarZ u ≠ zmodSevenPlanarZ v :=
      fun h ↦ huv.ne (zmodSevenPlanarZ_injective h)
    have htrue := pointOnOpenSegZ_of_eq (p₁ := zmodSevenPlanarZ u) (p₂ := zmodSevenPlanarZ v)
      (w := zmodSevenPlanarZ w) hp12 ht.1 ht.2 htw
    have hfalse := zmodSevenPlanarZ_no_vertex_on_edge u v w huv'
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · intro u₁ v₁ u₂ v₂ huv₁ huv₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module,
      _root_.Path.segment_apply, AffineMap.lineMap_apply_module] at hst
    have huv₁' : zmodSevenAdjZ u₁ v₁ = true := (gcdGraph_seven_adj_iff u₁ v₁).mp huv₁
    have huv₂' : zmodSevenAdjZ u₂ v₂ = true := (gcdGraph_seven_adj_iff u₂ v₂).mp huv₂
    have hp12 : zmodSevenPlanarZ u₁ ≠ zmodSevenPlanarZ v₁ :=
      fun h ↦ huv₁.ne (zmodSevenPlanarZ_injective h)
    have hq12 : zmodSevenPlanarZ u₂ ≠ zmodSevenPlanarZ v₂ :=
      fun h ↦ huv₂.ne (zmodSevenPlanarZ_injective h)
    have htrue := openSegsCanIntersectZ_of_eq hp12 hq12 hs.1 hs.2 ht.1 ht.2 hst.symm
    have hfalse := zmodSevenPlanarZ_no_edge_crossing u₁ v₁ u₂ v₂ huv₁' huv₂' hne
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-! ### 3. Planarity Characterization of $G_n$ (Corollary 4.7) -/

private lemma isStraightLinePlanar_gcdGraph_of_le_seven {n : ℕ} [NeZero n]
    (hle7 : n ≤ 7) (hne6 : n ≠ 6) : (gcdGraph n).IsStraightLinePlanar := by
  rcases le_or_gt n 4 with hle4 | hgt4
  · exact SimpleGraph.isStraightLinePlanar_of_card_le_four (gcdGraph n)
      (by simp [Nat.card_eq_fintype_card, ZMod.card]; omega)
  · have h57 : n = 5 ∨ n = 7 := by omega
    rcases h57 with rfl | rfl
    · exact isStraightLinePlanar_gcdGraph_five
    · exact isStraightLinePlanar_gcdGraph_seven

/-- The gcd-pair graph $G_n$ is topologically planar if and only if $n \le 7$ and $n \neq 6$. -/
theorem isTopologicallyPlanar_gcdGraph_iff (n : ℕ) [NeZero n] :
    (gcdGraph n).IsTopologicallyPlanar ↔ n ≤ 7 ∧ n ≠ 6 := by
  constructor
  · intro hplan
    by_contra h
    push Not at h
    have hge6 : 6 ≤ n ∧ n ≠ 7 := by
      rcases lt_or_ge 7 n with hgt7 | hle7
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    have hcont : completeGraph (Fin 5) ⊑ gcdGraph n :=
      (completeGraph_fin5_isContained_gcdGraph_iff n).mpr hge6
    exact SimpleGraph.not_isTopologicallyPlanar_completeGraph_fin5
      (hcont.isTopologicallyPlanar hplan)
  · rintro ⟨hle7, hne6⟩
    exact (isStraightLinePlanar_gcdGraph_of_le_seven hle7 hne6).isTopologicallyPlanar

/-- The gcd-pair graph $G_n$ is straight-line planar if and only if $n \le 7$ and $n \neq 6$. -/
theorem isStraightLinePlanar_gcdGraph_iff (n : ℕ) [NeZero n] :
    (gcdGraph n).IsStraightLinePlanar ↔ n ≤ 7 ∧ n ≠ 6 :=
  ⟨fun h ↦ (isTopologicallyPlanar_gcdGraph_iff n).mp h.isTopologicallyPlanar,
   fun ⟨hle7, hne6⟩ ↦ isStraightLinePlanar_gcdGraph_of_le_seven hle7 hne6⟩

/-- The gcd-pair graph $G_n$ is Wagner-planar (avoids $K_5$ and $K_{3,3}$ minors) if and only if
$n \le 7$ and $n \neq 6$. -/
theorem isWagnerPlanar_gcdGraph_iff (n : ℕ) [NeZero n] :
    (gcdGraph n).IsWagnerPlanar ↔ n ≤ 7 ∧ n ≠ 6 := by
  constructor
  · intro hplan
    by_contra h
    push Not at h
    have hge6 : 6 ≤ n ∧ n ≠ 7 := by
      rcases lt_or_ge 7 n with hgt7 | hle7
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    obtain ⟨f⟩ := (completeGraph_fin5_isContained_gcdGraph_iff n).mpr hge6
    have hminor : IsMinor (completeGraph (Fin 5)) (gcdGraph n) :=
      IsMinor.of_injective_of_adj f.injective fun _ _ hij ↦ f.toHom.map_adj hij
    exact hplan.not_isMinor_completeGraph_fin5 hminor
  · rintro ⟨hle7, hne6⟩
    exact ((isTopologicallyPlanar_gcdGraph_iff n).mpr ⟨hle7, hne6⟩).isWagnerPlanar

end Papers.arxiv_2206_01847
