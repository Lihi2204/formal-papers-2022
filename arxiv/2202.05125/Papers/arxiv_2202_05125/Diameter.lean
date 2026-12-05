module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v1), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2202_05125.BlockStructure

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Graph Diameter and Fractal Scaling Exponent for the HDDM Visibility Graph

This module formalizes the graph diameter calculation  from Section II.B of
Jonas Berx, *"Hierarchical deposition and scale-free networks: a visibility algorithm approach"*
(`arXiv:2202.05125v1`), proved under standard Lean axioms:

1. **Connectedness**: `horizontalVisibilityGraph_connected` and `hddmGraph_connected`.
2. **Exact distances and recurrence**: `hddmGraph_dist_zero_center`, `hddmGraph_dist_center_last`,
   `hddmGraph_dist_zero_last`, `hddmGraph_dist_center_le`, and `hddmGraph_dist_le`.
3. **Exact diameter $D(n) = 2(2^n - 1)$**: `hddmGraph_diam`, together with
   $D(1) = 2$, $D(2) = 6$, $D(3) = 14$, the recurrence $D(n + 1) = 2 D(n) + 2$
   (`hddmGraph_diam_succ`), and the asymptotic fractal scaling exponent
   $\lim_{n \to \infty} \ln D(n) / \ln(3^n) = \ln 2 / \ln 3$
   (`tendsto_log_hddmGraph_diam_div_log_card`).

## Source correspondence

-  (`main.tex:159-166`): `hddmGraph_diam`, `hddmGraph_diam_one`,
  `hddmGraph_diam_two`, `hddmGraph_diam_three`, `hddmGraph_diam_succ`,
  `tendsto_log_hddmGraph_diam_div_log_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05125

open Filter Topology

/-! ### 1. Connectedness, Symmetry, and Block Distances -/

/-- Any nonempty finite horizontal visibility graph is connected via the nearest-neighbor path
$0, 1, \dots, N - 1$. -/
theorem horizontalVisibilityGraph_connected {N : ℕ} (hN : 1 ≤ N) {α : Type*} [Preorder α]
    (x : Fin N → α) : (horizontalVisibilityGraph x).Connected := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hreach0 : ∀ k (hk : k < N),
      (horizontalVisibilityGraph x).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (horizontalVisibilityGraph x).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
        horizontalVisibilityGraph_adj_succ x rfl
      exact (ih (by omega)).trans hadj.reachable
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)

/-- Generation-$n$ HDDM horizontal visibility graph `hddmGraph n` is connected for all $n$. -/
theorem hddmGraph_connected (n : ℕ) : (hddmGraph n).Connected := by
  rw [hddmGraph_def]
  exact horizontalVisibilityGraph_connected (Nat.one_le_pow n 3 (by decide)) _

private def reflectFin (n : ℕ) (u : Fin (3 ^ n)) : Fin (3 ^ n) :=
  ⟨3 ^ n - 1 - u.val, by omega⟩

private lemma reflectFin_involutive (n : ℕ) : Function.Involutive (reflectFin n) := by
  intro u; ext; dsimp [reflectFin]; have := u.isLt; omega

private lemma reflectFin_zero (n : ℕ) :
    reflectFin n ⟨0, Nat.one_le_pow n 3 (by decide)⟩ =
      ⟨3 ^ n - 1, Nat.sub_lt (Nat.one_le_pow n 3 (by decide)) (by decide)⟩ := by
  ext; simp [reflectFin]

private lemma reflectFin_center (n : ℕ) :
    reflectFin n ⟨hddmCenter n, hddmCenter_lt n⟩ = ⟨hddmCenter n, hddmCenter_lt n⟩ := by
  ext; dsimp [reflectFin]; have := two_mul_hddmCenter_add_one n; omega

private lemma hddmGraph_adj_reflect_imp (n : ℕ) {u v : Fin (3 ^ n)}
    (hadj : (hddmGraph n).Adj u v) :
    (hddmGraph n).Adj (reflectFin n u) (reflectFin n v) := by
  have href : ∀ w : Fin (3 ^ n),
      hddmScaledHeight n (reflectFin n w).val = hddmScaledHeight n w.val :=
    fun w ↦ hddmScaledHeight_reflect w.isLt
  rw [hddmGraph_adj, horizVisible_iff] at hadj ⊢
  rcases hadj with ⟨hne, hvis⟩
  refine ⟨fun h ↦ hne (by
    have := congrArg (reflectFin n) h
    rwa [reflectFin_involutive n u, reflectFin_involutive n v] at this), fun k hk1 hk2 ↦ ?_⟩
  have h1 : (min (reflectFin n u) (reflectFin n v)).val < k.val := Fin.lt_def.mp hk1
  have h2 : k.val < (max (reflectFin n u) (reflectFin n v)).val := Fin.lt_def.mp hk2
  rw [Fin.val_min] at h1
  rw [Fin.val_max] at h2
  dsimp [reflectFin] at h1 h2
  have hkr1 : min u v < reflectFin n k := by
    rw [Fin.lt_def, Fin.val_min]; dsimp [reflectFin]
    have := k.isLt; have := u.isLt; have := v.isLt; omega
  have hkr2 : reflectFin n k < max u v := by
    rw [Fin.lt_def, Fin.val_max]; dsimp [reflectFin]
    have := k.isLt; have := u.isLt; have := v.isLt; omega
  simpa only [href] using hvis (reflectFin n k) hkr1 hkr2

private lemma hddmGraph_adj_reflect' (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph n).Adj (reflectFin n u) (reflectFin n v) ↔ (hddmGraph n).Adj u v := by
  constructor
  · intro h
    have h2 := hddmGraph_adj_reflect_imp n h
    rwa [reflectFin_involutive n u, reflectFin_involutive n v] at h2
  · exact hddmGraph_adj_reflect_imp n

private lemma hddmGraph_dist_reflect (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph n).dist (reflectFin n u) (reflectFin n v) = (hddmGraph n).dist u v := by
  have hle : ∀ a b : Fin (3 ^ n),
      (hddmGraph n).dist (reflectFin n a) (reflectFin n b) ≤ (hddmGraph n).dist a b := by
    intro a b
    obtain ⟨p, hp⟩ := (hddmGraph_connected n).exists_walk_length_eq_dist a b
    let f : hddmGraph n →g hddmGraph n :=
      { toFun := reflectFin n
        map_rel' := fun h ↦ (hddmGraph_adj_reflect' n _ _).mpr h }
    rw [← hp]
    have hdist : (hddmGraph n).dist (f a) (f b) ≤ (p.map f).length :=
      SimpleGraph.dist_le (p.map f)
    simpa [f] using hdist
  refine le_antisymm (hle u v) ?_
  have h2 := hle (reflectFin n u) (reflectFin n v)
  rwa [reflectFin_involutive n u, reflectFin_involutive n v] at h2

private def blockVertex (n : ℕ) (a : Fin 3) (i : Fin (3 ^ n)) : Fin (3 ^ (n + 1)) :=
  ⟨a.val * 3 ^ n + i.val, by
    have := a.isLt; have := i.isLt
    have : a.val * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
    have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩

private lemma blockVertex_adj_same (n : ℕ) (a : Fin 3) (i j : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).Adj (blockVertex n a i) (blockVertex n a j) ↔
      (hddmGraph n).Adj i j := by
  have hmat := hddmAdjMatrix_succ_apply n a a i j
  have hmat' : hddmAdjMatrix (n + 1) (blockVertex n a i) (blockVertex n a j) =
      hddmAdjMatrix n i j := by
    refine hmat.trans ?_
    fin_cases a <;> rfl
  simp only [hddmAdjMatrix_apply] at hmat'
  by_cases h1 : (hddmGraph (n + 1)).Adj (blockVertex n a i) (blockVertex n a j) <;>
    by_cases h2 : (hddmGraph n).Adj i j <;> simp_all

private lemma hddmGraph_dist_block_le (n : ℕ) (a : Fin 3) (i j : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).dist (blockVertex n a i) (blockVertex n a j) ≤
      (hddmGraph n).dist i j := by
  obtain ⟨p, hp⟩ := (hddmGraph_connected n).exists_walk_length_eq_dist i j
  let f : hddmGraph n →g hddmGraph (n + 1) :=
    { toFun := blockVertex n a
      map_rel' := fun h ↦ (blockVertex_adj_same n a _ _).mpr h }
  rw [← hp]
  have hdist : (hddmGraph (n + 1)).dist (f i) (f j) ≤ (p.map f).length :=
    SimpleGraph.dist_le (p.map f)
  simpa [f] using hdist

private lemma hddmScaledHeight_zero_right (n : ℕ) : hddmScaledHeight n 0 = 0 := by
  rw [hddmScaledHeight_def]
  exact Finset.sum_eq_zero fun l _ ↦ by simp [ternaryDigit_def]

private lemma hddmScaledHeight_mid_zero (n : ℕ) :
    hddmScaledHeight (n + 1) (3 ^ n) = 3 ^ n := by
  have hN0 : 3 ^ n = 3 ^ n + 0 := (by ring)
  rw [hN0, hddmScaledHeight_mid (Nat.one_le_pow n 3 (by decide)),
    hddmScaledHeight_zero_right, add_zero]

private lemma hddmGraph_succ_adj_center_midZero (n : ℕ) :
    (hddmGraph (n + 1)).Adj
      ⟨hddmCenter n, (hddmCenter_lt n).trans (Nat.pow_lt_pow_right (by decide) (by omega))⟩
      ⟨3 ^ n, Nat.pow_lt_pow_right (by decide) (by omega)⟩ := by
  have hlt : (⟨hddmCenter n, (hddmCenter_lt n).trans
      (Nat.pow_lt_pow_right (by decide) (by omega))⟩ : Fin (3 ^ (n + 1))) <
      ⟨3 ^ n, Nat.pow_lt_pow_right (by decide) (by omega)⟩ :=
    Fin.lt_def.mpr (hddmCenter_lt n)
  rw [hddmGraph_adj, horizVisible_iff_of_lt _ hlt]
  intro k hk1 hk2
  rw [Fin.lt_def] at hk1 hk2
  dsimp at hk1 hk2 ⊢
  rw [hddmScaledHeight_left (by omega : k.val < 3 ^ n),
    hddmScaledHeight_left (hddmCenter_lt n), hddmScaledHeight_mid_zero]
  have hltc := hddmScaledHeight_lt_center_of_ne (by omega : k.val < 3 ^ n) (by omega)
  have hsc := hddmScaledHeight_center n
  have hclt := hddmCenter_lt n
  exact ⟨hltc, by omega⟩

private lemma hddmGraph_not_adj_lt_center_lt (n : ℕ) {u w : Fin (3 ^ n)}
    (hu : u.val < hddmCenter n) (hw : hddmCenter n < w.val) :
    ¬ (hddmGraph n).Adj u w := by
  intro hadj
  have huw : u < w := Fin.lt_def.mpr (by omega)
  rw [hddmGraph_adj, horizVisible_iff_of_lt _ huw] at hadj
  let kc : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
  have hlt := (hadj kc (Fin.lt_def.mpr hu) (Fin.lt_def.mpr hw)).1
  have := hddmScaledHeight_lt_center_of_ne u.isLt (by omega : u.val ≠ hddmCenter n)
  dsimp [kc] at hlt
  omega

private lemma hddmGraph_succ_bridge_edge (n : ℕ) {u v : Fin (3 ^ (n + 1))}
    (hu : u.val ≤ hddmCenter n) (hv : 3 ^ n ≤ v.val)
    (hadj : (hddmGraph (n + 1)).Adj u v) :
    u.val = hddmCenter n ∧ v.val = 3 ^ n := by
  have hclt := hddmCenter_lt n
  have huv : u < v := Fin.lt_def.mpr (by omega)
  rw [hddmGraph_adj, horizVisible_iff_of_lt _ huv] at hadj
  have hNlt : 3 ^ n < 3 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hu_eq : u.val = hddmCenter n := by
    by_contra hne
    let kc : Fin (3 ^ (n + 1)) := ⟨hddmCenter n, hclt.trans hNlt⟩
    have hlt1 := (hadj kc (Fin.lt_def.mpr (by dsimp [kc]; omega))
      (Fin.lt_def.mpr (by dsimp [kc]; omega))).1
    dsimp [kc] at hlt1
    rw [hddmScaledHeight_left hclt, hddmScaledHeight_left (by omega : u.val < 3 ^ n)] at hlt1
    have := hddmScaledHeight_lt_center_of_ne (by omega : u.val < 3 ^ n) hne
    omega
  have hv_le : v.val ≤ 3 ^ n := by
    by_contra hgt
    let kN : Fin (3 ^ (n + 1)) := ⟨3 ^ n, hNlt⟩
    have hlt1 := (hadj kN (Fin.lt_def.mpr (by dsimp [kN]; omega))
      (Fin.lt_def.mpr (by dsimp [kN]; omega))).1
    dsimp [kN] at hlt1
    rw [hddmScaledHeight_mid_zero, hddmScaledHeight_left (by omega : u.val < 3 ^ n)] at hlt1
    have hle := hddmScaledHeight_le_center n u.val
    omega
  exact ⟨hu_eq, by omega⟩

private lemma hddmGraph_succ_adj_left_mid (n : ℕ) {u w : Fin (3 ^ (n + 1))}
    (hu : u.val < 3 ^ n) (hw1 : 3 ^ n ≤ w.val) (hw2 : w.val < 2 * 3 ^ n)
    (hadj : (hddmGraph (n + 1)).Adj u w) : w.val = 3 ^ n := by
  have hmat := hddmAdjMatrix_succ_apply n ⟨0, by decide⟩ ⟨1, by decide⟩
    ⟨u.val, hu⟩ ⟨w.val - 3 ^ n, by omega⟩
  have hidx1 : (⟨0 * 3 ^ n + u.val, by
      have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ : Fin (3 ^ (n + 1))) = u := by
    ext; simp
  have hidx2 : (⟨1 * 3 ^ n + (w.val - 3 ^ n), by
      have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ : Fin (3 ^ (n + 1))) = w := by
    ext; dsimp; omega
  rw [hidx1, hidx2] at hmat
  simp only [hddmAdjMatrix_apply, hadj, ↓reduceIte, Matrix.transpose_apply,
    hddmBlockC_apply] at hmat
  split_ifs at hmat with hw0
  omega

private lemma potential_le_walk_length {V : Type*} {G : SimpleGraph V} (φ : V → ℕ)
    (hstep : ∀ {u w : V}, G.Adj u w → φ u ≤ φ w + 1) {u v : V} (p : G.Walk u v) :
    φ u ≤ p.length + φ v := by
  induction p with
  | nil => simp
  | @cons x y z hadj _ ih =>
    have h := hstep hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma hddmGraph_dist_block_step (n : ℕ) (a : Fin 3) {u w : Fin (3 ^ (n + 1))}
    (hu1 : a.val * 3 ^ n ≤ u.val) (hu2 : u.val < (a.val + 1) * 3 ^ n)
    (hw1 : a.val * 3 ^ n ≤ w.val) (hw2 : w.val < (a.val + 1) * 3 ^ n)
    (hadj : (hddmGraph (n + 1)).Adj u w) (t : Fin (3 ^ n)) :
    (hddmGraph n).dist ⟨u.val - a.val * 3 ^ n, by
        have : a.val * 3 ^ n + 3 ^ n = (a.val + 1) * 3 ^ n := by ring
        omega⟩ t ≤
      (hddmGraph n).dist ⟨w.val - a.val * 3 ^ n, by
        have : a.val * 3 ^ n + 3 ^ n = (a.val + 1) * 3 ^ n := by ring
        omega⟩ t + 1 := by
  have hadd : a.val * 3 ^ n + 3 ^ n = (a.val + 1) * 3 ^ n := by ring
  let u' : Fin (3 ^ n) := ⟨u.val - a.val * 3 ^ n, by omega⟩
  let w' : Fin (3 ^ n) := ⟨w.val - a.val * 3 ^ n, by omega⟩
  have hadj_n : (hddmGraph n).Adj u' w' := by
    rw [← blockVertex_adj_same n a]
    have hu_eq : blockVertex n a u' = u := by ext; dsimp [blockVertex, u']; omega
    have hw_eq : blockVertex n a w' = w := by ext; dsimp [blockVertex, w']; omega
    rwa [hu_eq, hw_eq]
  have htri := (hddmGraph_connected n).dist_triangle (u := u') (v := w') (w := t)
  have h1 : (hddmGraph n).dist u' w' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_n
  dsimp [u', w'] at htri h1
  omega

private lemma hddmGraph_dist_mid_zero_center_eq (n : ℕ) :
    (hddmGraph (n + 1)).dist
      (blockVertex n ⟨1, by decide⟩ ⟨0, Nat.one_le_pow n 3 (by decide)⟩)
      (blockVertex n ⟨1, by decide⟩ ⟨hddmCenter n, hddmCenter_lt n⟩) =
      (hddmGraph n).dist ⟨0, Nat.one_le_pow n 3 (by decide)⟩
        ⟨hddmCenter n, hddmCenter_lt n⟩ := by
  refine le_antisymm (hddmGraph_dist_block_le n ⟨1, by decide⟩ _ _) ?_
  let c0 : Fin (3 ^ n) := ⟨0, Nat.one_le_pow n 3 (by decide)⟩
  let cn : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
  let a := blockVertex n ⟨1, by decide⟩ c0
  let b := blockVertex n ⟨1, by decide⟩ cn
  have hb_val : b.val = hddmCenter (n + 1) := by
    dsimp [b, blockVertex, cn]; rw [hddmCenter_succ]; ring
  have hcn_lt : hddmCenter n < 3 ^ n := hddmCenter_lt n
  have hcs_lt : hddmCenter (n + 1) < 2 * 3 ^ n := by rw [hddmCenter_succ]; omega
  let φ : Fin (3 ^ (n + 1)) → ℕ := fun u ↦
    if u.val < 3 ^ n then (hddmGraph n).dist c0 cn
    else if h : u.val ≤ hddmCenter (n + 1) then
      (hddmGraph n).dist ⟨u.val - 3 ^ n, by rw [hddmCenter_succ] at h; omega⟩ cn
    else 0
  have hstep : ∀ {u w : Fin (3 ^ (n + 1))}, (hddmGraph (n + 1)).Adj u w → φ u ≤ φ w + 1 := by
    intro u w hadj
    dsimp only [φ]
    by_cases hu1 : u.val < 3 ^ n
    · simp only [hu1, ↓reduceIte]
      by_cases hw1 : w.val < 3 ^ n
      · simp only [hw1, ↓reduceIte]; omega
      · simp only [hw1, ↓reduceIte]
        by_cases hw2 : w.val ≤ hddmCenter (n + 1)
        · simp only [hw2, ↓reduceDIte]
          have hw3 := hddmGraph_succ_adj_left_mid n hu1 (by omega) (by omega) hadj
          have hwc : (⟨w.val - 3 ^ n, by rw [hddmCenter_succ] at hw2; omega⟩ : Fin (3 ^ n)) =
              c0 := by ext; dsimp [c0]; omega
          rw [hwc]; omega
        · simp only [hw2, ↓reduceDIte]
          exfalso
          exact hddmGraph_not_adj_lt_center_lt (n + 1) (by rw [hddmCenter_succ]; omega)
            (by omega) hadj
    · simp only [hu1, ↓reduceIte]
      by_cases hu2 : u.val ≤ hddmCenter (n + 1)
      · simp only [hu2, ↓reduceDIte]
        by_cases hw1 : w.val < 3 ^ n
        · simp only [hw1, ↓reduceIte]
          have hu3 := hddmGraph_succ_adj_left_mid n hw1 (by omega) (by omega) hadj.symm
          have huc : (⟨u.val - 3 ^ n, by rw [hddmCenter_succ] at hu2; omega⟩ : Fin (3 ^ n)) =
              c0 := by ext; dsimp [c0]; omega
          rw [huc]; omega
        · simp only [hw1, ↓reduceIte]
          by_cases hw2 : w.val ≤ hddmCenter (n + 1)
          · simp only [hw2, ↓reduceDIte]
            have ha1 : (⟨1, by decide⟩ : Fin 3).val * 3 ^ n = 3 ^ n := by simp
            have ha2 : ((⟨1, by decide⟩ : Fin 3).val + 1) * 3 ^ n = 2 * 3 ^ n := by simp
            have h := hddmGraph_dist_block_step n ⟨1, by decide⟩ (by rw [ha1]; omega)
              (by rw [ha2]; omega) (by rw [ha1]; omega) (by rw [ha2]; omega) hadj cn
            simpa only [Fin.val_one, one_mul] using h
          · simp only [hw2, ↓reduceDIte]
            have hu_eq : u.val = hddmCenter (n + 1) := by
              by_contra hne
              exact hddmGraph_not_adj_lt_center_lt (n + 1) (by omega) (by omega) hadj
            have huc : (⟨u.val - 3 ^ n, by rw [hddmCenter_succ] at hu2; omega⟩ : Fin (3 ^ n)) =
                cn := by ext; dsimp [cn]; rw [hddmCenter_succ] at hu_eq; omega
            rw [huc, SimpleGraph.dist_self]; omega
      · simp only [hu2, ↓reduceDIte]; omega
  obtain ⟨p, hp⟩ := (hddmGraph_connected (n + 1)).exists_walk_length_eq_dist a b
  have hpot := potential_le_walk_length φ hstep p
  have ha_val : φ a = (hddmGraph n).dist c0 cn := by
    dsimp only [φ]
    have ha1 : ¬ (a.val < 3 ^ n) := by dsimp [a, blockVertex, c0]; omega
    have ha2 : a.val ≤ hddmCenter (n + 1) := by
      dsimp [a, blockVertex, c0]; rw [hddmCenter_succ]; omega
    simp only [ha1, ha2, ↓reduceIte, ↓reduceDIte]
    congr 1; ext; dsimp [a, blockVertex, c0]; omega
  have hb_pot : φ b = 0 := by
    dsimp only [φ]
    have h1 : ¬ (b.val < 3 ^ n) := by rw [hb_val, hddmCenter_succ]; omega
    have h2 : b.val ≤ hddmCenter (n + 1) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
    have hbc : (⟨b.val - 3 ^ n, by rw [hddmCenter_succ] at h2; omega⟩ : Fin (3 ^ n)) = cn := by
      ext; dsimp only [cn]; rw [hb_val, hddmCenter_succ]; omega
    rw [hbc, SimpleGraph.dist_self]
  calc
    (hddmGraph n).dist ⟨0, Nat.one_le_pow n 3 (by decide)⟩ ⟨hddmCenter n, hddmCenter_lt n⟩
        = φ a := ha_val.symm
    _ ≤ p.length + φ b := hpot
    _ = (hddmGraph (n + 1)).dist a b := by rw [hp, hb_pot, add_zero]

/-! ### 2. Exact Graph Diameter and Scaling Limit -/

/-- Shortest-path distance from the leftmost site `0` to the central site `hddmCenter n` in
`hddmGraph n` equals $2^n - 1$. -/
theorem hddmGraph_dist_zero_center (n : ℕ) :
    (hddmGraph n).dist ⟨0, Nat.one_le_pow n 3 (by decide)⟩
      ⟨hddmCenter n, hddmCenter_lt n⟩ = 2 ^ n - 1 := by
  induction n with
  | zero =>
    have h0 : (⟨0, Nat.one_le_pow 0 3 (by decide)⟩ : Fin (3 ^ 0)) =
        ⟨hddmCenter 0, hddmCenter_lt 0⟩ := by ext; dsimp only; rw [hddmCenter_def]; rfl
    rw [h0, SimpleGraph.dist_self]; rfl
  | succ n ih =>
    let z0 : Fin (3 ^ n) := ⟨0, Nat.one_le_pow n 3 (by decide)⟩
    let cn : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
    let z' : Fin (3 ^ (n + 1)) := ⟨0, Nat.one_le_pow (n + 1) 3 (by decide)⟩
    let cn' : Fin (3 ^ (n + 1)) :=
      ⟨hddmCenter n, (hddmCenter_lt n).trans (Nat.pow_lt_pow_right (by decide) (by omega))⟩
    let d' : Fin (3 ^ (n + 1)) := ⟨3 ^ n, Nat.pow_lt_pow_right (by decide) (by omega)⟩
    let cs' : Fin (3 ^ (n + 1)) := ⟨hddmCenter (n + 1), hddmCenter_lt (n + 1)⟩
    have hcn_lt : hddmCenter n < 3 ^ n := hddmCenter_lt n
    have hcs_lt : hddmCenter (n + 1) < 2 * 3 ^ n := by rw [hddmCenter_succ]; omega
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hz'_eq : z' = blockVertex n ⟨0, by decide⟩ z0 := by ext; simp [z', blockVertex, z0]
    have hcn'_eq : cn' = blockVertex n ⟨0, by decide⟩ cn := by ext; simp [cn', blockVertex, cn]
    have hd'_eq : d' = blockVertex n ⟨1, by decide⟩ z0 := by ext; simp [d', blockVertex, z0]
    have hcs'_eq : cs' = blockVertex n ⟨1, by decide⟩ cn := by
      ext; dsimp [cs', blockVertex, cn]; rw [hddmCenter_succ]; ring
    have hle : (hddmGraph (n + 1)).dist z' cs' ≤ 2 ^ (n + 1) - 1 := by
      have h1 : (hddmGraph (n + 1)).dist z' cn' ≤ 2 ^ n - 1 := by
        rw [hz'_eq, hcn'_eq]
        exact (hddmGraph_dist_block_le n ⟨0, by decide⟩ z0 cn).trans_eq ih
      have h2 : (hddmGraph (n + 1)).dist cn' d' = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hddmGraph_succ_adj_center_midZero n)
      have h3 : (hddmGraph (n + 1)).dist d' cs' = 2 ^ n - 1 := by
        rw [hd'_eq, hcs'_eq, hddmGraph_dist_mid_zero_center_eq n, ih]
      have htri1 := (hddmGraph_connected (n + 1)).dist_triangle (u := z') (v := cn') (w := cs')
      have htri2 := (hddmGraph_connected (n + 1)).dist_triangle (u := cn') (v := d') (w := cs')
      omega
    let ψ : Fin (3 ^ (n + 1)) → ℕ := fun u ↦
      if h1 : u.val ≤ hddmCenter n then
        (hddmGraph n).dist ⟨u.val, by omega⟩ cn + 1 + (2 ^ n - 1)
      else if u.val < 3 ^ n then 1 + (2 ^ n - 1)
      else if h3 : u.val ≤ hddmCenter (n + 1) then
        (hddmGraph n).dist ⟨u.val - 3 ^ n, by rw [hddmCenter_succ] at h3; omega⟩ cn
      else 0
    have hstep : ∀ {u w : Fin (3 ^ (n + 1))}, (hddmGraph (n + 1)).Adj u w → ψ u ≤ ψ w + 1 := by
      intro u w hadj
      dsimp only [ψ]
      by_cases hu1 : u.val ≤ hddmCenter n
      · simp only [hu1, ↓reduceDIte]
        by_cases hw1 : w.val ≤ hddmCenter n
        · simp only [hw1, ↓reduceDIte]
          have ha0 : (⟨0, by decide⟩ : Fin 3).val * 3 ^ n = 0 := by simp
          have ha1 : ((⟨0, by decide⟩ : Fin 3).val + 1) * 3 ^ n = 3 ^ n := by simp
          have h := hddmGraph_dist_block_step n ⟨0, by decide⟩ (by rw [ha0]; omega)
            (by rw [ha1]; omega) (by rw [ha0]; omega) (by rw [ha1]; omega) hadj cn
          simp only [zero_mul, Nat.sub_zero] at h; omega
        · simp only [hw1, ↓reduceDIte]
          by_cases hw2 : w.val < 3 ^ n
          · simp only [hw2, ↓reduceIte]
            have hu_eq : u.val = hddmCenter n := by
              by_contra hne
              have hadj_n : (hddmGraph n).Adj ⟨u.val, by omega⟩ ⟨w.val, hw2⟩ := by
                rw [← blockVertex_adj_same n ⟨0, by decide⟩]
                have h1 : blockVertex n ⟨0, by decide⟩ ⟨u.val, by omega⟩ = u := by
                  ext; simp [blockVertex]
                have h2 : blockVertex n ⟨0, by decide⟩ ⟨w.val, hw2⟩ = w := by
                  ext; simp [blockVertex]
                rwa [h1, h2]
              exact hddmGraph_not_adj_lt_center_lt n (by dsimp; omega) (by dsimp; omega) hadj_n
            have huc : (⟨u.val, by omega⟩ : Fin (3 ^ n)) = cn := by ext; exact hu_eq
            rw [huc, SimpleGraph.dist_self]; omega
          · simp only [hw2, ↓reduceIte]
            by_cases hw3 : w.val ≤ hddmCenter (n + 1)
            · simp only [hw3, ↓reduceDIte]
              obtain ⟨hu_eq, hw3_eq⟩ := hddmGraph_succ_bridge_edge n hu1 (by omega) hadj
              have huc : (⟨u.val, by omega⟩ : Fin (3 ^ n)) = cn := by ext; exact hu_eq
              have hwc : (⟨w.val - 3 ^ n, by rw [hddmCenter_succ] at hw3; omega⟩ : Fin (3 ^ n)) =
                  z0 := by ext; dsimp [z0]; omega
              rw [huc, hwc, SimpleGraph.dist_self, ih]; omega
            · simp only [hw3, ↓reduceDIte]
              exfalso
              exact hddmGraph_not_adj_lt_center_lt (n + 1) (by rw [hddmCenter_succ]; omega)
                (by omega) hadj
      · simp only [hu1, ↓reduceDIte]
        by_cases hu2 : u.val < 3 ^ n
        · simp only [hu2, ↓reduceIte]
          by_cases hw1 : w.val ≤ hddmCenter n
          · simp only [hw1, ↓reduceDIte]; omega
          · simp only [hw1, ↓reduceDIte]
            by_cases hw2 : w.val < 3 ^ n
            · simp only [hw2, ↓reduceIte]; omega
            · simp only [hw2, ↓reduceIte]
              by_cases hw3 : w.val ≤ hddmCenter (n + 1)
              · simp only [hw3, ↓reduceDIte]
                have hw_eq := hddmGraph_succ_adj_left_mid n hu2 (by omega) (by omega) hadj
                have hwc : (⟨w.val - 3 ^ n, by rw [hddmCenter_succ] at hw3; omega⟩ : Fin (3 ^ n)) =
                    z0 := by ext; dsimp [z0]; omega
                rw [hwc, ih]; omega
              · simp only [hw3, ↓reduceDIte]
                exfalso
                exact hddmGraph_not_adj_lt_center_lt (n + 1) (by rw [hddmCenter_succ]; omega)
                  (by omega) hadj
        · simp only [hu2, ↓reduceIte]
          by_cases hu3 : u.val ≤ hddmCenter (n + 1)
          · simp only [hu3, ↓reduceDIte]
            by_cases hw1 : w.val ≤ hddmCenter n
            · simp only [hw1, ↓reduceDIte]
              obtain ⟨_, hu_eq⟩ := hddmGraph_succ_bridge_edge n hw1 (by omega) hadj.symm
              have huc : (⟨u.val - 3 ^ n, by rw [hddmCenter_succ] at hu3; omega⟩ : Fin (3 ^ n)) =
                  z0 := by ext; dsimp [z0]; omega
              rw [huc, ih]; omega
            · simp only [hw1, ↓reduceDIte]
              by_cases hw2 : w.val < 3 ^ n
              · simp only [hw2, ↓reduceIte]
                have hu_eq := hddmGraph_succ_adj_left_mid n hw2 (by omega) (by omega) hadj.symm
                have huc : (⟨u.val - 3 ^ n, by rw [hddmCenter_succ] at hu3; omega⟩ :
                    Fin (3 ^ n)) = z0 := by ext; dsimp [z0]; omega
                rw [huc, ih]; omega
              · simp only [hw2, ↓reduceIte]
                by_cases hw3 : w.val ≤ hddmCenter (n + 1)
                · simp only [hw3, ↓reduceDIte]
                  have ha1 : (⟨1, by decide⟩ : Fin 3).val * 3 ^ n = 3 ^ n := by simp
                  have ha2 : ((⟨1, by decide⟩ : Fin 3).val + 1) * 3 ^ n = 2 * 3 ^ n := by simp
                  have h := hddmGraph_dist_block_step n ⟨1, by decide⟩ (by rw [ha1]; omega)
                    (by rw [ha2]; omega) (by rw [ha1]; omega) (by rw [ha2]; omega) hadj cn
                  simpa only [Fin.val_one, one_mul] using h
                · simp only [hw3, ↓reduceDIte]
                  have hu_eq : u.val = hddmCenter (n + 1) := by
                    by_contra hne
                    exact hddmGraph_not_adj_lt_center_lt (n + 1) (by omega) (by omega) hadj
                  have huc : (⟨u.val - 3 ^ n, by rw [hddmCenter_succ] at hu3; omega⟩ :
                      Fin (3 ^ n)) = cn := by
                    ext; dsimp [cn]; rw [hddmCenter_succ] at hu_eq; omega
                  rw [huc, SimpleGraph.dist_self]; omega
          · simp only [hu3, ↓reduceDIte]; omega
    obtain ⟨p, hp⟩ := (hddmGraph_connected (n + 1)).exists_walk_length_eq_dist z' cs'
    have hpot := potential_le_walk_length ψ hstep p
    have hz_pot : ψ z' = 2 ^ (n + 1) - 1 := by
      dsimp only [ψ]
      have h0le : z'.val ≤ hddmCenter n := by dsimp [z']; omega
      simp only [h0le, ↓reduceDIte]
      have hz0 : (⟨z'.val, by omega⟩ : Fin (3 ^ n)) = z0 := by ext; simp [z', z0]
      rw [hz0, ih]; omega
    have hcs_pot : ψ cs' = 0 := by
      dsimp only [ψ]
      have h1 : ¬ (cs'.val ≤ hddmCenter n) := by dsimp [cs']; rw [hddmCenter_succ]; omega
      have h2 : ¬ (cs'.val < 3 ^ n) := by dsimp [cs']; rw [hddmCenter_succ]; omega
      have h3 : cs'.val ≤ hddmCenter (n + 1) := le_rfl
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      have hcc : (⟨cs'.val - 3 ^ n, by rw [hddmCenter_succ] at h3; omega⟩ : Fin (3 ^ n)) = cn :=
        by ext; dsimp only [cs', cn]; rw [hddmCenter_succ]; omega
      rw [hcc, SimpleGraph.dist_self]
    have hge : 2 ^ (n + 1) - 1 ≤ (hddmGraph (n + 1)).dist z' cs' := by
      calc
        2 ^ (n + 1) - 1 = ψ z' := hz_pot.symm
        _ ≤ p.length + ψ cs' := hpot
        _ = (hddmGraph (n + 1)).dist z' cs' := by rw [hp, hcs_pot, add_zero]
    exact le_antisymm hle hge

/-- Shortest-path distance from `hddmCenter n` to the rightmost site `3^n - 1` in `hddmGraph n`
equals $2^n - 1$. -/
theorem hddmGraph_dist_center_last (n : ℕ) :
    (hddmGraph n).dist ⟨hddmCenter n, hddmCenter_lt n⟩
      ⟨3 ^ n - 1, Nat.sub_lt (Nat.one_le_pow n 3 (by decide)) (by decide)⟩ = 2 ^ n - 1 := by
  have href := hddmGraph_dist_reflect n ⟨0, Nat.one_le_pow n 3 (by decide)⟩
    ⟨hddmCenter n, hddmCenter_lt n⟩
  rw [reflectFin_zero, reflectFin_center, SimpleGraph.dist_comm] at href
  exact href.trans (hddmGraph_dist_zero_center n)

/-- Shortest-path distance between the two outermost sites `0` and `3^n - 1` in `hddmGraph n`
equals $2(2^n - 1)$. -/
theorem hddmGraph_dist_zero_last (n : ℕ) :
    (hddmGraph n).dist ⟨0, Nat.one_le_pow n 3 (by decide)⟩
      ⟨3 ^ n - 1, Nat.sub_lt (Nat.one_le_pow n 3 (by decide)) (by decide)⟩ =
      2 * (2 ^ n - 1) := by
  let v0 : Fin (3 ^ n) := ⟨0, Nat.one_le_pow n 3 (by decide)⟩
  let vc : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
  let vL : Fin (3 ^ n) := ⟨3 ^ n - 1, Nat.sub_lt (Nat.one_le_pow n 3 (by decide)) (by decide)⟩
  have hle : (hddmGraph n).dist v0 vL ≤ 2 * (2 ^ n - 1) := by
    have htri := (hddmGraph_connected n).dist_triangle (u := v0) (v := vc) (w := vL)
    rw [hddmGraph_dist_zero_center n, hddmGraph_dist_center_last n] at htri
    omega
  cases n with
  | zero =>
    have h0 : v0 = vL := by ext; rfl
    change (hddmGraph 0).dist v0 vL = 2 * (2 ^ 0 - 1)
    rw [h0, SimpleGraph.dist_self]; rfl
  | succ m =>
    let χ : Fin (3 ^ (m + 1)) → ℕ := fun u ↦
      if u.val ≤ hddmCenter (m + 1) then
        (hddmGraph (m + 1)).dist u vc + (hddmGraph (m + 1)).dist vc vL
      else (hddmGraph (m + 1)).dist u vL
    have hstep : ∀ {u w : Fin (3 ^ (m + 1))},
        (hddmGraph (m + 1)).Adj u w → χ u ≤ χ w + 1 := by
      intro u w hadj
      dsimp only [χ]
      split_ifs with hu hw hw'
      · have htri := (hddmGraph_connected (m + 1)).dist_triangle (u := u) (v := w) (w := vc)
        have h1 : (hddmGraph (m + 1)).dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        omega
      · have huc : u = vc := by
          ext; dsimp only [vc]; by_contra hne
          exact hddmGraph_not_adj_lt_center_lt (m + 1) (by omega) (by omega) hadj
        rw [huc, SimpleGraph.dist_self, zero_add]
        have htri := (hddmGraph_connected (m + 1)).dist_triangle (u := vc) (v := w) (w := vL)
        have h1 : (hddmGraph (m + 1)).dist vc w = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (huc ▸ hadj)
        omega
      · have hwc : w = vc := by
          ext; dsimp only [vc]; by_contra hne
          exact hddmGraph_not_adj_lt_center_lt (m + 1) (by omega) (by omega) hadj.symm
        rw [hwc, SimpleGraph.dist_self, zero_add]
        have htri := (hddmGraph_connected (m + 1)).dist_triangle (u := u) (v := vc) (w := vL)
        have h1 : (hddmGraph (m + 1)).dist u vc = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (hwc ▸ hadj)
        omega
      · have htri := (hddmGraph_connected (m + 1)).dist_triangle (u := u) (v := w) (w := vL)
        have h1 : (hddmGraph (m + 1)).dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        omega
    obtain ⟨p, hp⟩ := (hddmGraph_connected (m + 1)).exists_walk_length_eq_dist v0 vL
    have hpot := potential_le_walk_length χ hstep p
    have hv0_pot : χ v0 = 2 * (2 ^ (m + 1) - 1) := by
      dsimp only [χ]
      have h0le : v0.val ≤ hddmCenter (m + 1) := by dsimp [v0]; omega
      simp only [h0le, ↓reduceIte]
      dsimp only [v0, vc, vL]
      rw [hddmGraph_dist_zero_center (m + 1), hddmGraph_dist_center_last (m + 1)]
      ring
    have hvL_pot : χ vL = 0 := by
      dsimp only [χ]
      have h2c := two_mul_hddmCenter_add_one (m + 1)
      have h3 : 3 ≤ 3 ^ (m + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ m + 1)
      have hnot : ¬ (vL.val ≤ hddmCenter (m + 1)) := by dsimp [vL]; omega
      simp only [hnot, ↓reduceIte, SimpleGraph.dist_self]
    have hge : 2 * (2 ^ (m + 1) - 1) ≤ (hddmGraph (m + 1)).dist v0 vL := by
      calc
        2 * (2 ^ (m + 1) - 1) = χ v0 := hv0_pot.symm
        _ ≤ p.length + χ vL := hpot
        _ = (hddmGraph (m + 1)).dist v0 vL := by rw [hp, hvL_pot, add_zero]
    exact le_antisymm hle hge

/-- Every vertex in `hddmGraph n` lies at shortest-path distance at most $2^n - 1$ from the
central site `hddmCenter n`. -/
theorem hddmGraph_dist_center_le (n : ℕ) (u : Fin (3 ^ n)) :
    (hddmGraph n).dist u ⟨hddmCenter n, hddmCenter_lt n⟩ ≤ 2 ^ n - 1 := by
  induction n with
  | zero =>
    have hc0 : hddmCenter 0 = 0 := by rw [hddmCenter_def]; rfl
    have hu : u = ⟨hddmCenter 0, hddmCenter_lt 0⟩ := by
      ext; dsimp only; have := u.isLt; rw [hc0]; omega
    rw [hu, SimpleGraph.dist_self]; rfl
  | succ n ih =>
    let cn : Fin (3 ^ (n + 1)) :=
      ⟨hddmCenter n, (hddmCenter_lt n).trans (Nat.pow_lt_pow_right (by decide) (by omega))⟩
    let d : Fin (3 ^ (n + 1)) := ⟨3 ^ n, Nat.pow_lt_pow_right (by decide) (by omega)⟩
    let csucc : Fin (3 ^ (n + 1)) := ⟨hddmCenter (n + 1), hddmCenter_lt (n + 1)⟩
    have hcsucc_eq : csucc = blockVertex n ⟨1, by decide⟩ ⟨hddmCenter n, hddmCenter_lt n⟩ := by
      ext; dsimp [csucc, blockVertex]; rw [hddmCenter_succ]; ring
    have hd_eq : d = blockVertex n ⟨1, by decide⟩ ⟨0, Nat.one_le_pow n 3 (by decide)⟩ := by
      ext; simp [d, blockVertex]
    have hdc : (hddmGraph (n + 1)).dist d csucc = 2 ^ n - 1 := by
      rw [hd_eq, hcsucc_eq, hddmGraph_dist_mid_zero_center_eq n, hddmGraph_dist_zero_center n]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpow3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have hleft_case : ∀ w : Fin (3 ^ (n + 1)), w.val < 3 ^ n →
        (hddmGraph (n + 1)).dist w csucc ≤ 2 ^ (n + 1) - 1 := by
      intro w hw
      have hw_eq : w = blockVertex n ⟨0, by decide⟩ ⟨w.val, hw⟩ := by ext; simp [blockVertex]
      have hcn_eq : cn = blockVertex n ⟨0, by decide⟩ ⟨hddmCenter n, hddmCenter_lt n⟩ := by
        ext; simp [cn, blockVertex]
      have h1 : (hddmGraph (n + 1)).dist w cn ≤ 2 ^ n - 1 := by
        rw [hw_eq, hcn_eq]
        exact (hddmGraph_dist_block_le n ⟨0, by decide⟩ _ _).trans (ih ⟨w.val, hw⟩)
      have h2 : (hddmGraph (n + 1)).dist cn d = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hddmGraph_succ_adj_center_midZero n)
      have htri1 := (hddmGraph_connected (n + 1)).dist_triangle (u := w) (v := cn) (w := csucc)
      have htri2 := (hddmGraph_connected (n + 1)).dist_triangle (u := cn) (v := d) (w := csucc)
      omega
    by_cases h1 : u.val < 3 ^ n
    · exact hleft_case u h1
    · by_cases h2 : u.val < 2 * 3 ^ n
      · let r : Fin (3 ^ n) := ⟨u.val - 3 ^ n, by omega⟩
        have hu_eq : u = blockVertex n ⟨1, by decide⟩ r := by ext; dsimp [blockVertex, r]; omega
        change (hddmGraph (n + 1)).dist u csucc ≤ 2 ^ (n + 1) - 1
        rw [hu_eq, hcsucc_eq]
        have hle := (hddmGraph_dist_block_le n ⟨1, by decide⟩ r
          ⟨hddmCenter n, hddmCenter_lt n⟩).trans (ih r)
        omega
      · have href := hddmGraph_dist_reflect (n + 1) u csucc
        rw [reflectFin_center] at href
        change (hddmGraph (n + 1)).dist u csucc ≤ 2 ^ (n + 1) - 1
        rw [← href]
        exact hleft_case (reflectFin (n + 1) u) (by dsimp [reflectFin]; omega)

/-- Every pair of vertices in `hddmGraph n` has shortest-path distance at most $2(2^n - 1)$. -/
theorem hddmGraph_dist_le (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph n).dist u v ≤ 2 * (2 ^ n - 1) := by
  let vc : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
  have htri := (hddmGraph_connected n).dist_triangle (u := u) (v := vc) (w := v)
  have h1 := hddmGraph_dist_center_le n u
  have h2 := hddmGraph_dist_center_le n v
  rw [SimpleGraph.dist_comm] at h2
  dsimp [vc] at htri
  omega

/-- Exact diameter $D(n) = 2(2^n - 1)$ of the generation-$n$ HDDM
horizontal visibility graph `hddmGraph n`. -/
theorem hddmGraph_diam (n : ℕ) : (hddmGraph n).diam = 2 * (2 ^ n - 1) := by
  have hediam_le : (hddmGraph n).ediam ≤ (2 * (2 ^ n - 1) : ℕ) := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← ((hddmGraph_connected n) u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (hddmGraph_dist_le n u v)
  have hne_top : (hddmGraph n).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hediam_le
  have hle : (hddmGraph n).diam ≤ 2 * (2 ^ n - 1) := by
    rw [SimpleGraph.diam]
    exact ENat.toNat_le_of_le_natCast hediam_le
  have hge : 2 * (2 ^ n - 1) ≤ (hddmGraph n).diam := by
    rw [← hddmGraph_dist_zero_last n]
    exact SimpleGraph.dist_le_diam hne_top
  omega

/-- Generation-$1$ HDDM diameter $D(1) = 2$. -/
theorem hddmGraph_diam_one : (hddmGraph 1).diam = 2 := by
  rw [hddmGraph_diam]; norm_num

/-- Generation-$2$ HDDM diameter $D(2) = 6$. -/
theorem hddmGraph_diam_two : (hddmGraph 2).diam = 6 := by
  rw [hddmGraph_diam]; norm_num

/-- Generation-$3$ HDDM diameter $D(3) = 14$. -/
theorem hddmGraph_diam_three : (hddmGraph 3).diam = 14 := by
  rw [hddmGraph_diam]; norm_num

/-- Diameter recurrence $D(n + 1) = 2 D(n) + 2$ (`main.tex:166`). -/
theorem hddmGraph_diam_succ (n : ℕ) : (hddmGraph (n + 1)).diam = 2 * (hddmGraph n).diam + 2 := by
  rw [hddmGraph_diam, hddmGraph_diam]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

/-- Asymptotic fractal scaling exponent $\lim_{n \to \infty} \ln D(n) / \ln(3^n) = \ln 2 / \ln 3$
for the diameter $D(n) = 2(2^n - 1)$ on $N(n) = 3^n$ vertices. -/
theorem tendsto_log_hddmGraph_diam_div_log_card :
    Tendsto (fun n : ℕ ↦ Real.log ((hddmGraph n).diam : ℝ) / Real.log ((3 ^ n : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2 / Real.log 3)) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt hlog3_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hfactor : Tendsto (fun n : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) ^ n)) atTop (𝓝 (Real.log 1)) := by
    refine (Real.continuousAt_log (by norm_num)).tendsto.comp ?_
    simpa using tendsto_const_nhds.sub hhalf_tend
  rw [Real.log_one] at hfactor
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) * (Real.log 2 / Real.log 3))
      atTop (𝓝 (Real.log 2 / Real.log 3)) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_nat
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    simpa using hratio.mul_const (Real.log 2 / Real.log 3)
  have hterm2 : Tendsto (fun n : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) ^ n) / ((n : ℝ) * Real.log 3))
      atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) ^ n) / ((n : ℝ) * Real.log 3)) =
        fun n : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) ^ n) * (n : ℝ)⁻¹ * (Real.log 3)⁻¹ := by
      ext n; ring
    rw [hrew]
    simpa using (hfactor.mul hinv_nat).mul_const (Real.log 3)⁻¹
  have hsum : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) * (Real.log 2 / Real.log 3) +
      Real.log (1 - (1 / 2 : ℝ) ^ n) / ((n : ℝ) * Real.log 3)) atTop
      (𝓝 (Real.log 2 / Real.log 3)) := by
    simpa using hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rw [hddmGraph_diam n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h2pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hdiam_eq : (2 : ℝ) * ((2 : ℝ) ^ n - 1) = (2 : ℝ) ^ (n + 1) * (1 - (1 / 2 : ℝ) ^ n) := by
    rw [pow_succ', one_div, inv_pow]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hfac_pos : 0 < 1 - (1 / 2 : ℝ) ^ n := by
    have hlt : (1 / 2 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  rw [hdiam_eq, Real.log_mul (by positivity) (ne_of_gt hfac_pos), Real.log_pow, Nat.cast_add,
    Nat.cast_one]
  field_simp

end Papers.arxiv_2202_05125

end
