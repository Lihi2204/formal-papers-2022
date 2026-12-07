/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Lotka-Volterra
   competition models on finite graphs", arXiv:2209.13327, https://arxiv.org/abs/2209.13327.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13327.Defs

import PaperLib.Analysis.ODE.Compartmental
import Papers.arxiv_2209_13327.MaximumPrinciple

/-!
# Monotone Iteration and Comparison Methods on Finite Graphs

This module formalizes Section 3 of Hu and Lei (`arXiv:2209.13327`):
- Comparison principles for coupled upper and lower solutions of weakly coupled parabolic systems
  on finite graphs with boundary (`comparison_coupled_boundary`) and without boundary
  (`comparison_coupled_whole`).
- Monotone upper- and lower-solution iteration schemes and existence-uniqueness of solutions in
  order intervals on `[0, T]` (`monotone_iterates_boundary`, `monotone_iterates_whole`).
  (Global `[0, ∞)` gluing and time-shifted comparison live in `GlobalParabolic`.)

## Main declarations

- `comparison_coupled_boundary`, `comparison_coupled_whole`: comparison principles on `[0, T]`.
- `monotone_iterates_boundary`, `monotone_iterates_whole`: monotone upper/lower iteration
  sequences and unique solutions on `[0, T]`.

## Source correspondence

Corresponds to Section 3 of `sy1019.tex` (`arXiv:2209.13327`):
- `Theorem \ref{21}` (lines 501–581): `comparison_coupled_boundary`.
- `Theorem \ref{sx}` (lines 584–658): `monotone_iterates_boundary`.
- `Theorem \ref{212}` (lines 662–672): `comparison_coupled_whole`.
- `Theorem \ref{sx2}` (lines 675–694): `monotone_iterates_whole`.

## Formalization notes

In `Theorem \ref{sx}` (`sy1019.tex`, lines 584–590,
`arXiv:2209.13327v4`), `monotone_iterates_boundary` includes the necessary `t = 0` boundary
compatibility hypothesis `IsBoundaryCompatible D bk g₀ φ` (omitted in the informal statement; see
`GlobalWellPosedness.counterexample_dirichlet_without_compat`).
-/

public section

namespace Papers.arxiv_2209_13327

open Filter intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Difference-Quotient Telescope and Regularity Helpers -/

section Helpers

variable {V : Type*} {m : ℕ}

private def interpVec (u v : Fin m → ℝ) (r : ℕ) : Fin m → ℝ :=
  fun l ↦ if (l : ℕ) < r then v l else u l
private lemma interpVec_zero (u v : Fin m → ℝ) : interpVec u v 0 = u := by ext; simp [interpVec]
private lemma interpVec_self (u v : Fin m → ℝ) : interpVec u v m = v := by
  ext l; simp [interpVec, l.isLt]
private lemma interpVec_diagL (u v : Fin m → ℝ) (j : Fin m) : interpVec u v j j = u j := by
  simp [interpVec]
private lemma interpVec_diagR (u v : Fin m → ℝ) (j : Fin m) : interpVec u v (j + 1) j = v j := by
  simp [interpVec]

private lemma interpVec_ne (u v : Fin m → ℝ) (j : Fin m) {l : Fin m} (hl : l ≠ j) :
    interpVec u v j l = interpVec u v (j + 1) l := by
  simp only [interpVec]; by_cases hlt : (l : ℕ) < j
  · simp [hlt, Nat.lt_succ_of_lt hlt]
  · simp [hlt, show ¬(l : ℕ) < j + 1 from
      fun h ↦ Fin.val_ne_of_ne hl (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.mp hlt))]

private lemma interpVec_eq_succ {u v : Fin m → ℝ} {j : Fin m} (h : u j = v j) :
    interpVec u v j = interpVec u v (j + 1) :=
  funext fun l ↦ if hl : l = j then by subst hl; simp [interpVec_diagL, interpVec_diagR, h]
    else interpVec_ne u v j hl

private lemma interpVec_mem {u v w z : Fin m → ℝ}
    (hu : inOrderInterval u w z) (hv : inOrderInterval v w z) (r : ℕ) :
    inOrderInterval (interpVec u v r) w z := fun l ↦ by
  simp only [interpVec]; split_ifs <;> [exact hv l; exact hu l]

private lemma telescope_fin (g : ℕ → ℝ) :
    ∀ n : ℕ, g 0 - g n = ∑ j ∈ Finset.range n, (g j - g (j + 1))
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, ← telescope_fin g n]; ring

private lemma continuousOn_field_comp {I₀ I : Set ℝ} {F : ℝ → (Fin m → ℝ) → ℝ}
    (hF : ContinuousOn (fun p : ℝ × (Fin m → ℝ) ↦ F p.1 p.2) (I₀ ×ˢ Set.univ)) (hsub : I ⊆ I₀)
    {z : Fin m → ℝ → ℝ} (hz : ∀ l, ContinuousOn (z l) I) :
    ContinuousOn (fun t ↦ F t (fun l ↦ z l t)) I :=
  hF.comp (continuousOn_id.prodMk (continuousOn_pi.mpr hz)) fun _ h ↦ ⟨hsub h, trivial⟩

private lemma continuousOn_measureLaplacian [Finite V] (weight : V → V → ℝ) (meas : V → ℝ)
    {I : Set ℝ} {u : V → ℝ → ℝ} (hu : ∀ y : V, ContinuousOn (u y) I) (x : V) :
    ContinuousOn (fun t ↦ WeightedGraph.measureLaplacian weight meas (fun y ↦ u y t) x) I := by
  have : Fintype V := Fintype.ofFinite V
  simp only [WeightedGraph.measureLaplacian_eq_inv_mul_sum]
  have hy (y : V) := hu y; have hx := hu x; fun_prop

private noncomputable def mLap {V : Type*} (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  -WeightedGraph.measureLaplacian w μ u x

private lemma continuousOn_diff_lap_add [Finite V] (w : V → V → ℝ) (μ : V → ℝ) (d : ℝ)
    {I : Set ℝ} {u : V → ℝ → ℝ} {g : ℝ → ℝ} (hu : ∀ y : V, ContinuousOn (u y) I)
    (hg : ContinuousOn g I) (x : V) :
    ContinuousOn (fun t ↦ d * mLap w μ (fun y ↦ u y t) x + g t) I := by
  have hl := continuousOn_measureLaplacian w μ hu x
  dsimp only [mLap]
  fun_prop

private lemma exists_coupled_diff_coeffs {S : Set V} {I : Set ℝ}
    {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {uBar uUnder : Fin m → V → ℝ → ℝ} {M : ℝ}
    (hqm : IsMixedQuasimonotone S I F inc (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)))
    (hlip : IsFieldLipschitzOn S I F (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M) :
    ∃ a : Fin m → Fin m → V → ℝ → ℝ, (∀ k j, ∀ x ∈ S, ∀ t ∈ I, |a k j x t| ≤ M) ∧
      (∀ k j, k ≠ j → ∀ x ∈ S, ∀ t ∈ I, a k j x t ≤ 0) ∧ (∀ k, ∀ x ∈ S, ∀ t ∈ I,
        F k x t (coupleVec inc k (fun l ↦ uBar l x t) (fun l ↦ uUnder l x t)) -
          F k x t (coupleVec inc k (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t)) =
          -∑ j : Fin m, a k j x t * (uBar j x t - uUnder j x t)) := by
  classical
  let zL (k : Fin m) (x : V) (t : ℝ) := coupleVec inc k (fun l ↦ uBar l x t) (fun l ↦ uUnder l x t)
  let zR (k : Fin m) (x : V) (t : ℝ) := coupleVec inc k (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t)
  let a : Fin m → Fin m → V → ℝ → ℝ := fun k j x t ↦ if uBar j x t = uUnder j x t then 0 else
    -(F k x t (interpVec (zL k x t) (zR k x t) j) -
      F k x t (interpVec (zL k x t) (zR k x t) (j + 1))) / (uBar j x t - uUnder j x t)
  have hz_mem (k : Fin m) (x : V) (t : ℝ) :
      inOrderInterval (zL k x t) (fun l ↦ min (uBar l x t) (uUnder l x t))
        (fun l ↦ max (uBar l x t) (uUnder l x t)) ∧
      inOrderInterval (zR k x t) (fun l ↦ min (uBar l x t) (uUnder l x t))
        (fun l ↦ max (uBar l x t) (uUnder l x t)) :=
    ⟨fun l ↦ by simp only [zL, coupleVec_apply]; split_ifs <;> exact ⟨by simp, by simp⟩,
     fun l ↦ by simp only [zR, coupleVec_apply]; split_ifs <;> exact ⟨by simp, by simp⟩⟩
  refine ⟨a, fun k j x hx t ht ↦ ?_, fun k j hkj x hx t ht ↦ ?_, fun k x hx t ht ↦ ?_⟩
  · dsimp only [a]; split_ifs with heq
    · simpa using hlip.1.le
    · set u₁ := interpVec (zL k x t) (zR k x t) j; set u₂ := interpVec (zL k x t) (zR k x t) (j + 1)
      have hl1 := hlip.2 k x hx t ht u₁ u₂ (interpVec_mem (hz_mem k x t).1 (hz_mem k x t).2 j)
        (interpVec_mem (hz_mem k x t).1 (hz_mem k x t).2 (j + 1))
      have hsum : ∑ l : Fin m, |u₁ l - u₂ l| = |uBar j x t - uUnder j x t| := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Finset.sum_eq_zero fun l hl ↦
          by simp [u₁, u₂, interpVec_ne _ _ j (Finset.mem_erase.mp hl).1], add_zero]
        simp only [u₁, u₂, interpVec_diagL, interpVec_diagR, zL, zR, coupleVec_apply]
        split_ifs <;> [rfl; exact abs_sub_comm _ _]
      rw [hsum] at hl1; rw [abs_div, abs_neg]
      exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq))).mpr hl1
  · dsimp only [a]; split_ifs with heq
    · exact le_rfl
    · set u₁ := interpVec (zL k x t) (zR k x t) j; set u₂ := interpVec (zL k x t) (zR k x t) (j + 1)
      have hm1 := interpVec_mem (hz_mem k x t).1 (hz_mem k x t).2 j
      have hm2 := interpVec_mem (hz_mem k x t).1 (hz_mem k x t).2 (j + 1)
      have hoff : ∀ l ≠ j, u₁ l = u₂ l := fun _ hl ↦ interpVec_ne _ _ j hl
      have h12 (h' : u₁ j ≤ u₂ j) := hqm.2 k x hx t ht u₁ u₂ hm1 hm2 j hoff h'
      have h21 (h' : u₂ j ≤ u₁ j) :=
        hqm.2 k x hx t ht u₂ u₁ hm2 hm1 j (fun l hl ↦ (hoff l hl).symm) h'
      by_cases hj : j ∈ inc k <;> rcases lt_or_gt_of_ne heq with h | h
      · have := (h12 (by simp [u₁, u₂, zL, zR, interpVec_diagL, interpVec_diagR, hj, h.le])).1 hj
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      · have := (h21 (by simp [u₁, u₂, zL, zR, interpVec_diagL, interpVec_diagR, hj, h.le])).1 hj
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · have := (h21 (by simp [u₁, u₂, zL, zR, interpVec_diagL, interpVec_diagR, hkj.symm, hj,
          h.le])).2 ⟨hkj.symm, hj⟩
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      · have := (h12 (by simp [u₁, u₂, zL, zR, interpVec_diagL, interpVec_diagR, hkj.symm, hj,
          h.le])).2 ⟨hkj.symm, hj⟩
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · have htel := telescope_fin (fun r ↦ F k x t (interpVec (zL k x t) (zR k x t) r)) m
    rw [interpVec_zero, interpVec_self] at htel; change F k x t (zL k x t) - F k x t (zR k x t) = _
    rw [htel, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [a]; split_ifs with heq
    · rw [interpVec_eq_succ (by simp [zL, zR, heq]), sub_self, zero_mul, neg_zero]
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr heq), neg_neg]

private lemma isTimeC1On_sub {S : Set V} {T : ℝ} {u v : V → ℝ → ℝ}
    (hu : IsTimeC1On S T u) (hv : IsTimeC1On S T v) : IsTimeC1On S T (fun x t ↦ u x t - v x t) :=
  ⟨fun x ↦ (hu.1 x).sub (hv.1 x), _, fun x hx ↦ (hu.2.choose_spec.1 x hx).sub
    (hv.2.choose_spec.1 x hx), fun x hx t ht ↦ (hu.2.choose_spec.2 x hx t ht).sub
    (hv.2.choose_spec.2 x hx t ht)⟩

private lemma isMixedQuasimonotone_mono {S : Set V} {I : Set ℝ}
    {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {u₁ u₂ v₁ v₂ : Fin m → V → ℝ → ℝ} (hqm : IsMixedQuasimonotone S I F inc u₁ v₁)
    (hu : ∀ k, ∀ x : V, ∀ t ∈ I, u₁ k x t ≤ u₂ k x t)
    (hv : ∀ k, ∀ x : V, ∀ t ∈ I, v₂ k x t ≤ v₁ k x t) : IsMixedQuasimonotone S I F inc u₂ v₂ :=
  ⟨hqm.1, fun k x hx t ht z₁ z₂ hz1 hz2 j hoff h12 ↦ hqm.2 k x hx t ht z₁ z₂
    (fun l ↦ ⟨(hu l x t ht).trans (hz1 l).1, (hz1 l).2.trans (hv l x t ht)⟩)
    (fun l ↦ ⟨(hu l x t ht).trans (hz2 l).1, (hz2 l).2.trans (hv l x t ht)⟩) j hoff h12⟩

private lemma isFieldLipschitzOn_mono {S : Set V} {I : Set ℝ} {M : ℝ}
    {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ} {u₁ u₂ v₁ v₂ : Fin m → V → ℝ → ℝ}
    (hlip : IsFieldLipschitzOn S I F u₁ v₁ M) (hu : ∀ k, ∀ x : V, ∀ t ∈ I, u₁ k x t ≤ u₂ k x t)
    (hv : ∀ k, ∀ x : V, ∀ t ∈ I, v₂ k x t ≤ v₁ k x t) : IsFieldLipschitzOn S I F u₂ v₂ M :=
  ⟨hlip.1, fun k x hx t ht z₁ z₂ hz1 hz2 ↦ hlip.2 k x hx t ht z₁ z₂
    (fun l ↦ ⟨(hu l x t ht).trans (hz1 l).1, (hz1 l).2.trans (hv l x t ht)⟩)
    (fun l ↦ ⟨(hu l x t ht).trans (hz2 l).1, (hz2 l).2.trans (hv l x t ht)⟩)⟩

private lemma coupleVec_field_add_mul_le {S : Set V} {I : Set ℝ}
    {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {uUnder uBar : Fin m → V → ℝ → ℝ} {M : ℝ} (hqm : IsMixedQuasimonotone S I F inc uUnder uBar)
    (hlip : IsFieldLipschitzOn S I F uUnder uBar M) {x : V} (hx : x ∈ S) {t : ℝ} (ht : t ∈ I)
    {v₁ v₂ w₁ w₂ : Fin m → ℝ}
    (hv : ∀ l : Fin m, uUnder l x t ≤ v₁ l ∧ v₁ l ≤ v₂ l ∧ v₂ l ≤ uBar l x t)
    (hw : ∀ l : Fin m, uUnder l x t ≤ w₂ l ∧ w₂ l ≤ w₁ l ∧ w₁ l ≤ uBar l x t) (k : Fin m) :
    F k x t (coupleVec inc k v₁ w₁) + M * v₁ k ≤ F k x t (coupleVec inc k v₂ w₂) + M * v₂ k := by
  let a := coupleVec inc k v₂ w₂; let b := coupleVec inc k v₁ w₁
  let b' : Fin m → ℝ := fun j ↦ if j = k then b k else a j
  have ha_mem : inOrderInterval a (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t) := fun l ↦ by
    simp only [a, coupleVec_apply]; split_ifs <;>
      [exact ⟨(hv l).1.trans (hv l).2.1, (hv l).2.2⟩; exact ⟨(hw l).1, (hw l).2.1.trans (hw l).2.2⟩]
  have hb_mem : inOrderInterval b (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t) := fun l ↦ by
    simp only [b, coupleVec_apply]; split_ifs <;>
      [exact ⟨(hv l).1, (hv l).2.1.trans (hv l).2.2⟩; exact ⟨(hw l).1.trans (hw l).2.1, (hw l).2.2⟩]
  have hb'_mem : inOrderInterval b' (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t) := fun l ↦
    if hlk : l = k then by subst hlk; simp [b', hb_mem l] else by simp [b', hlk, ha_mem l]
  have hmono : F k x t b ≤ F k x t b' := by
    have htel := telescope_fin (fun r ↦ F k x t (interpVec b b' r)) m
    rw [interpVec_zero, interpVec_self] at htel
    suffices h : ∑ r ∈ Finset.range m,
        (F k x t (interpVec b b' r) - F k x t (interpVec b b' (r + 1))) ≤ 0 by linarith
    refine Finset.sum_nonpos fun r hr ↦ sub_nonpos.mpr ?_
    let j : Fin m := ⟨r, Finset.mem_range.mp hr⟩
    change F k x t (interpVec b b' j) ≤ F k x t (interpVec b b' (j + 1))
    by_cases hjk : j = k
    · rw [interpVec_eq_succ (by simp [b', hjk])]
    · have hoff : ∀ l ≠ j, interpVec b b' j l = interpVec b b' (j + 1) l :=
        fun _ hl ↦ interpVec_ne b b' j hl
      by_cases hjinc : j ∈ inc k
      · exact (hqm.2 k x hx t ht _ _ (interpVec_mem hb_mem hb'_mem j) (interpVec_mem hb_mem hb'_mem
          (j + 1)) j hoff (by simp [interpVec_diagL, interpVec_diagR, b', b, a, hjk, hjinc,
          (hv j).2.1])).1 hjinc
      · exact (hqm.2 k x hx t ht _ _ (interpVec_mem hb_mem hb'_mem (j + 1)) (interpVec_mem hb_mem
          hb'_mem j) j (fun l hl ↦ (hoff l hl).symm) (by simp [interpVec_diagL, interpVec_diagR,
          b', b, a, hjk, hjinc, (hw j).2.1])).2 ⟨hjk, hjinc⟩
  have hsum : ∑ l : Fin m, |b' l - a l| = v₂ k - v₁ k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Finset.sum_eq_zero fun l hl ↦
      by simp [b', (Finset.mem_erase.mp hl).1], add_zero]
    simp only [b', ↓reduceIte, b, a, coupleVec_apply, true_or]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hv k).2.1)]
  have hdiff_le := (le_abs_self _).trans (hsum ▸ hlip.2 k x hx t ht b' a hb'_mem ha_mem)
  change F k x t b + M * v₁ k ≤ F k x t a + M * v₂ k; linarith

private lemma continuousOn_of_tendsto_iterates {T C : ℝ} (hT : 0 < T) {uSeq : ℕ → ℝ → ℝ}
    {u : ℝ → ℝ} {gSeq : ℕ → ℝ → ℝ}
    (hu_lim : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 (u t)))
    (hu_deriv : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (uSeq n) (gSeq n t) (Icc 0 T) t)
    (hgSeq_bdd : ∀ n, ∀ t ∈ Icc 0 T, |gSeq n t| ≤ C) : ContinuousOn u (Icc 0 T) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgSeq_bdd 0 0 ⟨le_rfl, hT.le⟩)
  rw [Metric.continuousOn_iff]; intro t₁ ht₁ ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun t₂ ht₂ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hu_lip := le_of_tendsto' (((hu_lim t₂ ht₂).sub (hu_lim t₁ ht₁)).abs) fun n ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hu_deriv n)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hgSeq_bdd n s hs) (convex_Icc 0 T) ht₁ ht₂
  have h2 : C * |t₂ - t₁| < (C + 1) * (ε / (C + 1)) := by nlinarith [abs_nonneg (t₂ - t₁)]
  rw [mul_div_cancel₀ ε (by linarith)] at h2; linarith

private lemma hasDerivWithinAt_of_tendsto_iterates {T C : ℝ} (hT : 0 < T) {uSeq : ℕ → ℝ → ℝ}
    {u : ℝ → ℝ} {gSeq : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_lim : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 (u t)))
    (hu_deriv : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (uSeq n) (gSeq n t) (Icc 0 T) t)
    (hgSeq_cont : ∀ n, ContinuousOn (gSeq n) (Icc 0 T))
    (hgSeq_bdd : ∀ n, ∀ t ∈ Icc 0 T, |gSeq n t| ≤ C)
    (hgSeq_lim : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ gSeq n t) atTop (𝓝 (g t)))
    (hg_cont : ContinuousOn g (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt u (g t) (Icc 0 T) t := by
  have hint_Ioo : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∫ s in a..b, g s = u b - u a := by
    intro a b ha hab hb; have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.le hb.le
    exact tendsto_nhds_unique
      ((intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := gSeq) (f := g)
        (l := atTop) (μ := volume) (fun _ ↦ C)
        (Eventually.of_forall fun n ↦ by
          rw [uIoc_of_le hab]
          exact ((hgSeq_cont n).mono (Ioc_subset_Icc_self.trans hsub)).aestronglyMeasurable
            measurableSet_Ioc)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le hab] at hs
          simpa [Real.norm_eq_abs] using hgSeq_bdd n s (hsub (Ioc_subset_Icc_self hs)))
        intervalIntegrable_const
        (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le hab] at hs; exact hgSeq_lim s (hsub (Ioc_subset_Icc_self hs)))).congr
        fun n ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
          rw [uIcc_of_le hab] at hs
          exact (hu_deriv n s (hsub hs)).hasDerivAt
            (Icc_mem_nhds (ha.trans_le hs.1) (hs.2.trans_lt hb)))
          ((hgSeq_cont n).mono (uIcc_of_le hab ▸ hsub)).intervalIntegrable)
      ((hu_lim b (hsub ⟨hab, le_rfl⟩)).sub (hu_lim a (hsub ⟨le_rfl, hab⟩)))
  let t₀ : ℝ := T / 2; let gExt : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 T hT.le s)
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.prop _
  have hgExt_eq : ∀ s ∈ Icc 0 T, gExt s = g s :=
    fun s hs ↦ by simp [gExt, Set.projIcc_of_mem hT.le hs]
  let FPrim : ℝ → ℝ := fun t ↦ u t₀ + ∫ s in t₀..t, gExt s
  have hFPrim_eq : Set.EqOn u FPrim (Icc 0 T) := Set.EqOn.of_subset_closure (fun t ht ↦ by
    have hsub := uIcc_subset_Icc ⟨(half_pos hT).le, (half_lt_self hT).le⟩ ⟨ht.1.le, ht.2.le⟩
    dsimp only [FPrim]; rw [intervalIntegral.integral_congr fun s hs ↦ hgExt_eq s (hsub hs)]
    rcases le_total t₀ t with hle | hle
    · rw [hint_Ioo t₀ t (half_pos hT) hle ht.2]; ring
    · rw [intervalIntegral.integral_symm, hint_Ioo t t₀ ht.1 hle (half_lt_self hT)]; ring)
    hu_cont (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hgExt_cont.intervalIntegrable a b) t₀)).continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])
  exact fun t ht ↦ ((hgExt_eq t ht) ▸ ((intervalIntegral.integral_hasDerivAt_right
    (hgExt_cont.intervalIntegrable t₀ t) (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
    hgExt_cont.continuousAt).const_add (u t₀)).hasDerivWithinAt).congr hFPrim_eq (hFPrim_eq ht)

private lemma laplacian_abs_le_of_bdd [Fintype V] (weight : V → V → ℝ) (meas : V → ℝ)
    (hmeas : ∀ x, 0 < meas x) {v : V → ℝ} {B : ℝ} (hv : ∀ y : V, |v y| ≤ B) (x : V) :
    |mLap weight meas v x| ≤ ∑ y : V, (2 * B) * (|weight x y| / meas x) := by
  rw [mLap, abs_neg, WeightedGraph.measureLaplacian_eq_inv_mul_sum, abs_mul,
    abs_inv, abs_of_pos (hmeas x)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (hmeas x).le)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [abs_mul]
  have h1 := hv y; have h2 := hv x; rw [abs_le] at h1 h2
  have hdiff : |v x - v y| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
  calc (meas x)⁻¹ * (|weight x y| * |v x - v y|)
    _ ≤ (meas x)⁻¹ * (|weight x y| * (2 * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
          (inv_nonneg.mpr (hmeas x).le)
    _ = (2 * B) * (|weight x y| / meas x) := by ring

private lemma exists_orderInterval_bound [Finite V] {S : Set V} {T M : ℝ}
    {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {uBar uUnder : Fin m → V → ℝ → ℝ} (z₀ : Fin m → V → (Fin m → ℝ))
    (hregU : ∀ k, IsTimeC1On S T (uUnder k)) (hregB : ∀ k, IsTimeC1On S T (uBar k))
    (hle : ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ uBar k x t)
    (hlip : IsFieldLipschitzOn S (Ioc 0 T) F uUnder uBar M)
    (hF_cont : ∀ k, ∀ x ∈ S,
      ContinuousOn (fun p : ℝ × (Fin m → ℝ) ↦ F k x p.1 p.2) (Icc 0 T ×ˢ Set.univ)) :
    ∃ B CF_max : ℝ, 0 ≤ B ∧ 0 ≤ CF_max ∧ (∀ v : Fin m → V → ℝ → ℝ,
        (∀ k, ∀ y : V, ∀ s ∈ Icc 0 T, uUnder k y s ≤ v k y s ∧ v k y s ≤ uBar k y s) →
        ∀ k, ∀ y : V, ∀ s ∈ Icc 0 T, |v k y s| ≤ B) ∧ (∀ k, ∀ x ∈ S, ∀ v w : Fin m → ℝ → ℝ,
        (∀ l, ∀ s ∈ Icc 0 T, uUnder l x s ≤ v l s ∧ v l s ≤ uBar l x s) →
        (∀ l, ∀ s ∈ Icc 0 T, uUnder l x s ≤ w l s ∧ w l s ≤ uBar l x s) →
        coupleVec inc k (fun l ↦ v l 0) (fun l ↦ w l 0) = z₀ k x →
        ∀ s ∈ Icc 0 T, |F k x s (coupleVec inc k (fun l ↦ v l s) (fun l ↦ w l s))| ≤ CF_max) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  choose Cu hCu using fun k (y : V) ↦ isCompact_Icc.exists_bound_of_continuousOn ((hregU k).1 y)
  choose Cb hCb using fun k (y : V) ↦ isCompact_Icc.exists_bound_of_continuousOn ((hregB k).1 y)
  let B : ℝ := ∑ l : Fin m, ∑ y : V, (|Cu l y| + |Cb l y|)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hB_mem : ∀ v : Fin m → V → ℝ → ℝ,
      (∀ k, ∀ y : V, ∀ s ∈ Icc 0 T, uUnder k y s ≤ v k y s ∧ v k y s ≤ uBar k y s) →
      ∀ k, ∀ y : V, ∀ s ∈ Icc 0 T, |v k y s| ≤ B := fun v hv k y s hs ↦ by
    have h1 := hCu k y s hs; have h2 := hCb k y s hs; rw [Real.norm_eq_abs, abs_le] at h1 h2
    have hsum : |Cu k y| + |Cb k y| ≤ B := (Finset.single_le_sum (f := fun z ↦ |Cu k z| + |Cb k z|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ y)).trans (Finset.single_le_sum (f := fun l ↦
        ∑ z : V, (|Cu l z| + |Cb l z|)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.mem_univ k))
    have := hv k y s hs; rw [abs_le]
    exact ⟨by linarith [le_abs_self (Cu k y), abs_nonneg (Cb k y)],
      by linarith [le_abs_self (Cb k y), abs_nonneg (Cu k y)]⟩
  have hCF_ex : ∀ k, ∀ x : V, ∃ CF : ℝ, x ∈ S → ∀ s ∈ Icc 0 T,
      ‖F k x s (fun l ↦ uUnder l x s)‖ ≤ CF := fun k x ↦ if hx : x ∈ S then
    let ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_field_comp (hF_cont k x hx) Subset.rfl fun l ↦ (hregU l).1 x)
    ⟨CF, fun _ ↦ hCF⟩ else ⟨0, fun h ↦ absurd h hx⟩
  choose CF hCF using hCF_ex
  let term (k : Fin m) (x : V) := |CF k x| + M * (m : ℝ) * (2 * B) + |F k x 0 (z₀ k x)|
  let CF_max : ℝ := ∑ k : Fin m, ∑ x : V, term k x
  have hterm0 (k : Fin m) (x : V) : 0 ≤ term k x := by have := hlip.1; positivity
  refine ⟨B, CF_max, hB0, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hterm0 _ _,
    hB_mem, fun k x hx v w hv hw hz0 s hs ↦ ?_⟩
  have hterm_le : term k x ≤ CF_max := (Finset.single_le_sum (fun y _ ↦ hterm0 k y)
    (Finset.mem_univ x)).trans (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun y _ ↦
      hterm0 l y) (Finset.mem_univ k))
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [hz0]; have := hlip.1; linarith [abs_nonneg (CF k x),
      mul_nonneg (mul_nonneg hlip.1.le (Nat.cast_nonneg m)) (mul_nonneg two_pos.le hB0)]
  · let zRef : Fin m → ℝ := fun l ↦ uUnder l x s
    have hz_mem : inOrderInterval (coupleVec inc k (fun l ↦ v l s) (fun l ↦ w l s))
        (fun l ↦ uUnder l x s) (fun l ↦ uBar l x s) := fun l ↦ by
      rw [coupleVec_apply]; split_ifs <;> [exact hv l s hs; exact hw l s hs]
    have hl := hlip.2 k x hx s ⟨hs_pos, hs.2⟩ _ _ hz_mem (fun l ↦ ⟨le_rfl, hle l x s hs⟩)
    have hsum_le : ∑ l : Fin m,
        |coupleVec inc k (fun l ↦ v l s) (fun l ↦ w l s) l - zRef l| ≤ (m : ℝ) * (2 * B) :=
      (Finset.sum_le_sum (g := fun _ : Fin m ↦ 2 * B) fun l _ ↦ by
        have h1 := hB_mem uUnder (fun j y t ht ↦ ⟨le_rfl, hle j y t ht⟩) l x s hs
        have h2 := hB_mem uBar (fun j y t ht ↦ ⟨hle j y t ht, le_rfl⟩) l x s hs
        have := hz_mem l; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith).trans (by simp)
    have hCF_s := hCF k x hx s hs; rw [Real.norm_eq_abs] at hCF_s
    have htri := abs_sub_abs_le_abs_sub
      (F k x s (coupleVec inc k (fun l ↦ v l s) (fun l ↦ w l s))) (F k x s zRef)
    nlinarith [hlip.1, le_abs_self (CF k x), abs_nonneg (F k x 0 (z₀ k x))]

private lemma linear_rhs_abs_le [Fintype V] (weight : V → V → ℝ) (meas : V → ℝ)
    (diff M B CF : ℝ) (hmeas : ∀ x, 0 < meas x) (hdiff : 0 < diff) (hM : 0 < M)
    {u : V → ℝ} (hu : ∀ y, |u y| ≤ B) {v fval : ℝ} (hv : |v| ≤ B) (hf : |fval| ≤ CF) (x : V) :
    |diff * mLap weight meas u x - M * u x + (fval + M * v)| ≤
      diff * (∑ y : V, (2 * B) * (|weight x y| / meas x)) + M * B + CF + M * B := by
  have h1 := laplacian_abs_le_of_bdd weight meas hmeas hu x; have h2 := hu x
  have := abs_add_le (diff * mLap weight meas u x - M * u x) (fval + M * v)
  have := abs_sub (diff * mLap weight meas u x) (M * u x)
  have := abs_add_le fval (M * v); rw [abs_mul, abs_of_pos hdiff, abs_mul, abs_of_pos hM] at *
  nlinarith

private lemma continuousOn_coupleVec {I : Set ℝ} {inc : Fin m → Finset (Fin m)} (k : Fin m)
    {v w : Fin m → ℝ → ℝ} (hv : ∀ l, ContinuousOn (v l) I) (hw : ∀ l, ContinuousOn (w l) I) :
    ContinuousOn (fun t ↦ coupleVec inc k (fun l ↦ v l t) (fun l ↦ w l t)) I := by
  classical
  rw [continuousOn_pi]; intro l
  rw [show (fun t ↦ coupleVec inc k (fun l ↦ v l t) (fun l ↦ w l t) l) =
      if l = k ∨ l ∈ inc k then v l else w l from funext fun t ↦ by
    simp only [coupleVec_apply]; split_ifs <;> rfl]
  split_ifs <;> [exact hv l; exact hw l]

private abbrev TimeC1Reg (V : Type*) (m : ℕ) (S : Set V) (T : ℝ) :=
  {v : Fin m → V → ℝ → ℝ // ∀ k, IsTimeC1On S T (v k)}

private noncomputable def iterPairStep {V : Type*} {m : ℕ} {S : Set V} {T : ℝ}
    (step : TimeC1Reg V m S T → TimeC1Reg V m S T → TimeC1Reg V m S T)
    (u₀ v₀ : TimeC1Reg V m S T) : ℕ → TimeC1Reg V m S T × TimeC1Reg V m S T
  | 0 => (u₀, v₀)
  | n + 1 => let p := iterPairStep step u₀ v₀ n; (step p.1 p.2, step p.2 p.1)

private lemma monotone_iterates_core [Finite V] {S : Set V}
    (weight : Fin m → V → V → ℝ) (meas : Fin m → V → ℝ) (diff : Fin m → ℝ)
    (hmeas : ∀ k x, 0 < meas k x) (hdiff : ∀ k, 0 < diff k) {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ}
    {inc : Fin m → Finset (Fin m)} {φ : Fin m → V → ℝ} {T M : ℝ} (hT : 0 < T)
    {uBar uUnder : Fin m → V → ℝ → ℝ}
    (hqm_raw : IsMixedQuasimonotone S (Ioc 0 T) F inc (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)))
    (hlip_raw : IsFieldLipschitzOn S (Ioc 0 T) F (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M)
    (hF_cont : ∀ k, ∀ x ∈ S,
      ContinuousOn (fun p : ℝ × (Fin m → ℝ) ↦ F k x p.1 p.2) (Icc 0 T ×ˢ Set.univ))
    (hregB : ∀ k, IsTimeC1On S T (uBar k)) (hregU : ∀ k, IsTimeC1On S T (uUnder k))
    (hu_le_b : ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ uBar k x t)
    (hpde : ∀ k, ∃ uB' uU' : V → ℝ → ℝ, ∀ x ∈ S, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (uBar k x) (uB' x t) (Icc 0 T) t ∧
      HasDerivWithinAt (uUnder k x) (uU' x t) (Icc 0 T) t ∧
      F k x t (coupleVec inc k (fun l ↦ uBar l x t) (fun l ↦ uUnder l x t)) ≤
        uB' x t - diff k * mLap (weight k) (meas k) (fun y ↦ uBar k y t) x ∧
      uU' x t - diff k * mLap (weight k) (meas k) (fun y ↦ uUnder k y t) x ≤
        F k x t (coupleVec inc k (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t)))
    (hinit_BU : ∀ k (x : V), uUnder k x 0 ≤ φ k x ∧ φ k x ≤ uBar k x 0)
    (LoBC HiBC : (Fin m → V → ℝ → ℝ) → Prop) (hunder_lo : LoBC uUnder) (hbar_hi : HiBC uBar)
    (step : TimeC1Reg V m S T → TimeC1Reg V m S T → TimeC1Reg V m S T)
    (hstep_deriv : ∀ v w k, ∀ x ∈ S, ∀ t ∈ Icc 0 T, HasDerivWithinAt ((step v w).1 k x)
      (diff k * mLap (weight k) (meas k) (fun y ↦ (step v w).1 k y t) x - M * (step v w).1 k x t +
        (F k x t (coupleVec inc k (fun l ↦ v.1 l x t) (fun l ↦ w.1 l x t)) + M * v.1 k x t))
      (Icc 0 T) t)
    (hstep_init : ∀ v w k (x : V), (step v w).1 k x 0 = φ k x)
    (hstep_bc : ∀ v w, LoBC (step v w).1 ∧ HiBC (step v w).1)
    (hlim_cont : ∀ {uLim : Fin m → V → ℝ → ℝ}, (∀ k, ∀ x ∈ S, ContinuousOn (uLim k x) (Icc 0 T)) →
      (∀ k, ∀ s ∈ Icc 0 T, ∃ v w : ℕ → TimeC1Reg V m S T,
        ∀ y : V, Tendsto (fun n ↦ (step (v n) (w n)).1 k y s) atTop (𝓝 (uLim k y s))) →
      ∀ k (y : V), ContinuousOn (uLim k y) (Icc 0 T))
    (hlim_bc : ∀ {uLim : Fin m → V → ℝ → ℝ}, (∀ k, ∀ s ∈ Icc 0 T,
      ∃ v w : ℕ → TimeC1Reg V m S T, ∀ y : V, Tendsto (fun n ↦ (step (v n) (w n)).1 k y s)
        atTop (𝓝 (uLim k y s))) → LoBC uLim ∧ HiBC uLim)
    (hmax_ge : ∀ (a : Fin m → Fin m → V → ℝ → ℝ) (M' : ℝ),
      (∀ k l, ∀ x ∈ S, ∀ t ∈ Ioc 0 T, |a k l x t| ≤ M') →
      (∀ k l, k ≠ l → ∀ x ∈ S, ∀ t ∈ Ioc 0 T, a k l x t ≤ 0) → ∀ {u₁ u₂ : Fin m → V → ℝ → ℝ},
      (∀ k, IsTimeC1On S T (u₁ k)) → (∀ k, IsTimeC1On S T (u₂ k)) → HiBC u₁ → LoBC u₂ →
      (∀ k, ∃ d₁ d₂ : V → ℝ → ℝ, ∀ x ∈ S, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u₁ k x) (d₁ x t)
        (Icc 0 T) t ∧ HasDerivWithinAt (u₂ k x) (d₂ x t) (Icc 0 T) t ∧ 0 ≤ (d₁ x t - d₂ x t) -
          diff k * (mLap (weight k) (meas k) (fun y ↦ u₁ k y t) x -
            mLap (weight k) (meas k) (fun y ↦ u₂ k y t) x) +
          ∑ l : Fin m, a k l x t * (u₁ l x t - u₂ l x t)) →
      (∀ k (x : V), u₂ k x 0 ≤ u₁ k x 0) → ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, u₂ k x t ≤ u₁ k x t) :
    ∃ (uUnderSeq uBarSeq : ℕ → Fin m → V → ℝ → ℝ) (u : Fin m → V → ℝ → ℝ),
      (∀ n k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ uUnderSeq n k x t ∧
        uUnderSeq n k x t ≤ uUnderSeq (n + 1) k x t ∧ uUnderSeq (n + 1) k x t ≤
        uBarSeq (n + 1) k x t ∧ uBarSeq (n + 1) k x t ≤ uBarSeq n k x t ∧
        uBarSeq n k x t ≤ uBar k x t) ∧
      (∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ uUnderSeq n k x t) atTop (𝓝 (u k x t)) ∧
        Tendsto (fun n ↦ uBarSeq n k x t) atTop (𝓝 (u k x t))) ∧
      (∀ k, IsTimeC1On S T (u k) ∧ ∀ x ∈ S, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u k x)
        (diff k * mLap (weight k) (meas k) (fun y ↦ u k y t) x + F k x t (fun l ↦ u l x t))
        (Icc 0 T) t) ∧ (∀ k (x : V), u k x 0 = φ k x) ∧
      (∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ u k x t ∧ u k x t ≤ uBar k x t) ∧
      (∀ w : Fin m → V → ℝ → ℝ, (∀ k, IsTimeC1On S T (w k)) → HiBC w → LoBC w →
        (∀ k, ∃ w' : V → ℝ → ℝ, ∀ x ∈ S, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (w k x) (w' x t)
          (Icc 0 T) t ∧ w' x t - diff k * mLap (weight k) (meas k) (fun y ↦ w k y t) x =
            F k x t (fun l ↦ w l x t)) → (∀ k (x : V), w k x 0 = φ k x) →
        (∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ w k x t ∧ w k x t ≤ uBar k x t) →
        ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, w k x t = u k x t) ∧ (LoBC u ∧ HiBC u) := by
  have : Fintype V := Fintype.ofFinite V
  let mL (k : Fin m) := mLap (weight k) (meas k)
  have hqm := isMixedQuasimonotone_mono hqm_raw
    (fun k x t ht ↦ (min_eq_right (hu_le_b k x t (Ioc_subset_Icc_self ht))).le)
    (fun k x t ht ↦ (max_eq_left (hu_le_b k x t (Ioc_subset_Icc_self ht))).ge)
  have hlip := isFieldLipschitzOn_mono hlip_raw
    (fun k x t ht ↦ (min_eq_right (hu_le_b k x t (Ioc_subset_Icc_self ht))).le)
    (fun k x t ht ↦ (max_eq_left (hu_le_b k x t (Ioc_subset_Icc_self ht))).ge)
  let iterPair := iterPairStep step ⟨uUnder, hregU⟩ ⟨uBar, hregB⟩
  let uUnderSeq : ℕ → Fin m → V → ℝ → ℝ := fun n ↦ (iterPair n).1.1
  let uBarSeq : ℕ → Fin m → V → ℝ → ℝ := fun n ↦ (iterPair n).2.1
  have hdiag_ge := fun {u₁ u₂ : Fin m → V → ℝ → ℝ} ↦ hmax_ge (u₁ := u₁) (u₂ := u₂)
    (fun k l _ _ ↦ if k = l then M else 0) M
    (fun k l _ _ _ _ ↦ by split_ifs <;> simp [abs_of_pos hlip.1, hlip.1.le])
    (fun k l hkl _ _ _ _ ↦ by simp [hkl])
  have hdiag_sum {u₁ u₂ : Fin m → V → ℝ → ℝ} (k : Fin m) (x : V) (t : ℝ) :
      ∑ l : Fin m, (if k = l then M else (0 : ℝ)) * (u₁ l x t - u₂ l x t) =
        M * (u₁ k x t - u₂ k x t) := by simp [ite_mul]
  have hstep_mono : ∀ {v₁ v₂ w₁ w₂ : TimeC1Reg V m S T},
      (∀ k, ∀ x : V, ∀ t ∈ Icc 0 T,
        uUnder k x t ≤ v₁.1 k x t ∧ v₁.1 k x t ≤ v₂.1 k x t ∧ v₂.1 k x t ≤ uBar k x t) →
      (∀ k, ∀ x : V, ∀ t ∈ Icc 0 T,
        uUnder k x t ≤ w₂.1 k x t ∧ w₂.1 k x t ≤ w₁.1 k x t ∧ w₁.1 k x t ≤ uBar k x t) →
      ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, (step v₁ w₁).1 k x t ≤ (step v₂ w₂).1 k x t :=
    fun {v₁ v₂ w₁ w₂} hv hw ↦ hdiag_ge (step v₂ w₂).2 (step v₁ w₁).2 (hstep_bc v₂ w₂).2
      (hstep_bc v₁ w₁).1 (fun k ↦ ⟨_, _, fun x hx t ht ↦
        ⟨hstep_deriv v₂ w₂ k x hx t (Ioc_subset_Icc_self ht),
         hstep_deriv v₁ w₁ k x hx t (Ioc_subset_Icc_self ht), by
          have := coupleVec_field_add_mul_le hqm hlip hx ht (fun l ↦ hv l x t
            (Ioc_subset_Icc_self ht)) (fun l ↦ hw l x t (Ioc_subset_Icc_self ht)) k
          rw [hdiag_sum]; linarith⟩⟩) (fun k x ↦ by rw [hstep_init, hstep_init])
  have hunder0 : ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T,
      uUnder k x t ≤ (step ⟨uUnder, hregU⟩ ⟨uBar, hregB⟩).1 k x t :=
    hdiag_ge (step ⟨uUnder, hregU⟩ ⟨uBar, hregB⟩).2 hregU (hstep_bc _ _).2 hunder_lo
      (fun k ↦ let ⟨_, u', hk⟩ := hpde k; ⟨_, u', fun x hx t ht ↦ by
        have ⟨_, hdU, _, _⟩ := hk x hx t ht
        exact ⟨hstep_deriv _ _ k x hx t (Ioc_subset_Icc_self ht), hdU,
          by rw [hdiag_sum]; linarith⟩⟩)
      (fun k x ↦ by rw [hstep_init]; exact (hinit_BU k x).1)
  have hbar0 : ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T,
      (step ⟨uBar, hregB⟩ ⟨uUnder, hregU⟩).1 k x t ≤ uBar k x t :=
    hdiag_ge hregB (step ⟨uBar, hregB⟩ ⟨uUnder, hregU⟩).2 hbar_hi (hstep_bc _ _).1
      (fun k ↦ let ⟨u', _, hk⟩ := hpde k; ⟨u', _, fun x hx t ht ↦ by
        have ⟨hdB, _, _, _⟩ := hk x hx t ht
        exact ⟨hdB, hstep_deriv _ _ k x hx t (Ioc_subset_Icc_self ht),
          by rw [hdiag_sum]; linarith⟩⟩)
      (fun k x ↦ by rw [hstep_init]; exact (hinit_BU k x).2)
  have hsand : ∀ n : ℕ, ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ uUnderSeq n k x t ∧
      uUnderSeq n k x t ≤ uUnderSeq (n + 1) k x t ∧ uUnderSeq (n + 1) k x t ≤
      uBarSeq (n + 1) k x t ∧ uBarSeq (n + 1) k x t ≤ uBarSeq n k x t ∧
      uBarSeq n k x t ≤ uBar k x t := fun n ↦ by
    induction n with
    | zero => exact fun k x t ht ↦ ⟨le_rfl, hunder0 k x t ht,
        hstep_mono (fun l y s hs ↦ ⟨le_rfl, hu_le_b l y s hs, le_rfl⟩)
          (fun l y s hs ↦ ⟨le_rfl, hu_le_b l y s hs, le_rfl⟩) k x t ht, hbar0 k x t ht, le_rfl⟩
    | succ n ih =>
      let hA l y s hs := let g := ih l y s hs
        And.intro g.1 (And.intro g.2.1 (g.2.2.1.trans (g.2.2.2.1.trans g.2.2.2.2)))
      let hB l y s hs := let g := ih l y s hs
        And.intro (g.1.trans g.2.1) (And.intro g.2.2.1 (g.2.2.2.1.trans g.2.2.2.2))
      let hC l y s hs := let g := ih l y s hs
        And.intro (g.1.trans (g.2.1.trans g.2.2.1)) (And.intro g.2.2.2.1 g.2.2.2.2)
      exact fun k x t ht ↦ let h := ih k x t ht
        ⟨h.1.trans h.2.1, hstep_mono hA hC k x t ht, hstep_mono hB hB k x t ht,
          hstep_mono hC hA k x t ht, h.2.2.2.1.trans h.2.2.2.2⟩
  let uTilde : Fin m → V → ℝ → ℝ := fun k x t ↦ ⨆ n : ℕ, uUnderSeq n k x t
  let uHat : Fin m → V → ℝ → ℝ := fun k x t ↦ ⨅ n : ℕ, uBarSeq n k x t
  have huTilde_lim (k : Fin m) (x : V) {t : ℝ} (ht : t ∈ Icc 0 T) :
      Tendsto (fun n ↦ uUnderSeq n k x t) atTop (𝓝 (uTilde k x t)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hsand n k x t ht).2.1)
      ⟨uBar k x t, by rintro _ ⟨n, rfl⟩; have h := hsand n k x t ht; linarith⟩
  have huHat_lim (k : Fin m) (x : V) {t : ℝ} (ht : t ∈ Icc 0 T) :
      Tendsto (fun n ↦ uBarSeq n k x t) atTop (𝓝 (uHat k x t)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ (hsand n k x t ht).2.2.2.1)
      ⟨uUnder k x t, by rintro _ ⟨n, rfl⟩; have h := hsand n k x t ht; linarith⟩
  have hlim_order (k : Fin m) (x : V) {t : ℝ} (ht : t ∈ Icc 0 T) :
      uUnder k x t ≤ uTilde k x t ∧ uTilde k x t ≤ uHat k x t ∧ uHat k x t ≤ uBar k x t :=
    ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (huTilde_lim k x ht) fun n ↦ (hsand n k x t ht).1,
     le_of_tendsto_of_tendsto' (huTilde_lim k x ht) (huHat_lim k x ht) fun n ↦ by
       have h := hsand n k x t ht; linarith,
     le_of_tendsto_of_tendsto' (huHat_lim k x ht) tendsto_const_nhds fun n ↦
       (hsand n k x t ht).2.2.2.2⟩
  obtain ⟨B, CF_max, _, _, hB_mem, hCF_mem⟩ := exists_orderInterval_bound
    (fun k x ↦ coupleVec inc k (fun l ↦ φ l x) (fun l ↦ φ l x)) hregU hregB hu_le_b hlip hF_cont
  have h_in (n : ℕ) (k : Fin m) (y : V) {s : ℝ} (hs : s ∈ Icc 0 T) :
      (uUnder k y s ≤ (iterPair n).1.1 k y s ∧ (iterPair n).1.1 k y s ≤ uBar k y s) ∧
      (uUnder k y s ≤ (iterPair n).2.1 k y s ∧ (iterPair n).2.1 k y s ≤ uBar k y s) :=
    have h := hsand n k y s hs; ⟨⟨h.1, by linarith⟩, ⟨by linarith, h.2.2.2.2⟩⟩
  let C (k : Fin m) (x : V) : ℝ :=
    diff k * (∑ y : V, (2 * B) * (|weight k x y| / meas k x)) + M * B + CF_max + M * B
  have h_pair_lim : ∀ (vSeq wSeq : ℕ → TimeC1Reg V m S T) (uLim wLim : Fin m → V → ℝ → ℝ),
      (∀ n k (y : V), ∀ s ∈ Icc 0 T,
        (uUnder k y s ≤ (vSeq n).1 k y s ∧ (vSeq n).1 k y s ≤ uBar k y s) ∧
        (uUnder k y s ≤ (wSeq n).1 k y s ∧ (wSeq n).1 k y s ≤ uBar k y s) ∧
        (uUnder k y s ≤ (step (vSeq n) (wSeq n)).1 k y s ∧
          (step (vSeq n) (wSeq n)).1 k y s ≤ uBar k y s)) →
      (∀ n l (y : V), (vSeq n).1 l y 0 = φ l y ∧ (wSeq n).1 l y 0 = φ l y) →
      (∀ k (y : V), ∀ s ∈ Icc 0 T, Tendsto (fun n ↦ (vSeq n).1 k y s) atTop (𝓝 (uLim k y s)) ∧
        Tendsto (fun n ↦ (wSeq n).1 k y s) atTop (𝓝 (wLim k y s)) ∧
        Tendsto (fun n ↦ (step (vSeq n) (wSeq n)).1 k y s) atTop (𝓝 (uLim k y s))) →
      (∀ k (y : V), ContinuousOn (uLim k y) (Icc 0 T)) ∧ ((∀ k (y : V), ContinuousOn (wLim k y)
        (Icc 0 T)) → ∀ k, IsTimeC1On S T (uLim k) ∧ ∀ x ∈ S, ∀ t ∈ Icc 0 T, HasDerivWithinAt
          (uLim k x) (diff k * mL k (fun y ↦ uLim k y t) x + F k x t (coupleVec inc k
            (fun l ↦ uLim l x t) (fun l ↦ wLim l x t))) (Icc 0 T) t) ∧
      (∀ k (x : V), uLim k x 0 = φ k x) ∧ (∀ k, ∀ s ∈ Icc 0 T, ∃ v w : ℕ → TimeC1Reg V m S T,
        ∀ y : V, Tendsto (fun n ↦ (step (v n) (w n)).1 k y s) atTop (𝓝 (uLim k y s))) := by
    intro vSeq wSeq uLim wLim hmem h0 hlim; let S_n (n : ℕ) := step (vSeq n) (wSeq n)
    have hseq : ∀ k, ∀ s ∈ Icc 0 T, ∃ v w : ℕ → TimeC1Reg V m S T, ∀ y : V,
        Tendsto (fun n ↦ (step (v n) (w n)).1 k y s) atTop (𝓝 (uLim k y s)) :=
      fun k s _ ↦ ⟨vSeq, wSeq, fun y ↦ (hlim k y _ (by assumption)).2.2⟩
    have hbdd : ∀ n k, ∀ x ∈ S, ∀ s ∈ Icc 0 T, |diff k * mL k (fun y ↦ (S_n n).1 k y s) x -
        M * (S_n n).1 k x s + (F k x s (coupleVec inc k (fun l ↦ (vSeq n).1 l x s)
          (fun l ↦ (wSeq n).1 l x s)) + M * (vSeq n).1 k x s)| ≤ C k x := fun n k x hx s hs ↦
      linear_rhs_abs_le (weight k) (meas k) (diff k) M B CF_max (hmeas k) (hdiff k) hlip.1
        (fun y ↦ hB_mem _ (fun l z t ht ↦ (hmem n l z t ht).2.2) k y s hs)
        (hB_mem _ (fun l z t ht ↦ (hmem n l z t ht).1) k x s hs)
        (hCF_mem k x hx (fun l t ↦ (vSeq n).1 l x t) (fun l t ↦ (wSeq n).1 l x t)
          (fun l t ht ↦ (hmem n l x t ht).1) (fun l t ht ↦ (hmem n l x t ht).2.1)
          (by ext l; simp [coupleVec_apply, (h0 n l x).1, (h0 n l x).2]) s hs) x
    have huC := hlim_cont (fun k x hx ↦ continuousOn_of_tendsto_iterates hT (fun t ht ↦
      (hlim k x t ht).2.2) (fun n t ht ↦ hstep_deriv (vSeq n) (wSeq n) k x hx t ht)
      (hbdd · k x hx)) hseq
    refine ⟨huC, fun hwC k ↦ ?_, fun k x ↦ tendsto_nhds_unique ((hlim k x 0 ⟨le_rfl, hT.le⟩).2.2)
      (tendsto_const_nhds.congr fun n ↦ (hstep_init (vSeq n) (wSeq n) k x).symm), hseq⟩
    let fLim (x : V) (s : ℝ) := coupleVec inc k (fun l ↦ uLim l x s) (fun l ↦ wLim l x s)
    let fSeq (n : ℕ) (x : V) (s : ℝ) :=
      coupleVec inc k (fun l ↦ (vSeq n).1 l x s) (fun l ↦ (wSeq n).1 l x s)
    have hF_limC (x : V) (hx : x ∈ S) : ContinuousOn (fun s ↦ F k x s (fLim x s)) (Icc 0 T) :=
      (hF_cont k x hx).comp (continuousOn_id.prodMk (continuousOn_coupleVec k (fun l ↦ huC l x)
        (fun l ↦ hwC l x))) fun _ h ↦ ⟨h, trivial⟩
    have hderiv : ∀ x ∈ S, ∀ t ∈ Icc 0 T, HasDerivWithinAt (uLim k x)
        (diff k * mL k (fun y ↦ uLim k y t) x + F k x t (fLim x t)) (Icc 0 T) t := fun x hx ↦
      hasDerivWithinAt_of_tendsto_iterates hT (huC k x) (fun t ht ↦ (hlim k x t ht).2.2)
        (fun n ↦ hstep_deriv (vSeq n) (wSeq n) k x hx) (fun n ↦ by
          have hml : ContinuousOn (fun t ↦ WeightedGraph.measureLaplacian (weight k) (meas k)
              (fun y ↦ (step (vSeq n) (wSeq n)).1 k y t) x) (Icc 0 T) :=
            continuousOn_measureLaplacian (weight k) (meas k) ((S_n n).2 k).1 x
          have hSn : ContinuousOn ((step (vSeq n) (wSeq n)).1 k x) (Icc 0 T) := ((S_n n).2 k).1 x
          have hv : ContinuousOn ((vSeq n).1 k x) (Icc 0 T) := ((vSeq n).2 k).1 x
          have hFc := (hF_cont k x hx).comp (continuousOn_id.prodMk (continuousOn_coupleVec
            (inc := inc) k (fun l ↦ ((vSeq n).2 l).1 x) (fun l ↦ ((wSeq n).2 l).1 x)))
            fun _ h ↦ ⟨h, trivial⟩
          have hleft : ContinuousOn (fun t ↦ diff k * mLap (weight k) (meas k)
              (fun y ↦ (step (vSeq n) (wSeq n)).1 k y t) x - M * (step (vSeq n) (wSeq n)).1 k x t)
              (Icc 0 T) := by dsimp only [mLap]; fun_prop
          have hright : ContinuousOn (fun t ↦ M * (vSeq n).1 k x t) (Icc 0 T) := by fun_prop
          exact hleft.add (hFc.add hright))
        (hbdd · k x hx) (fun s hs ↦ by
          have hl : Tendsto (fun n ↦ mL k (fun y ↦ (S_n n).1 k y s) x) atTop
              (𝓝 (mL k (fun y ↦ uLim k y s) x)) := by
            simp only [mL, mLap, WeightedGraph.measureLaplacian_eq_inv_mul_sum]
            refine Tendsto.neg (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun y _ ↦ ?_))
            exact tendsto_const_nhds.mul (((hlim k x s hs).2.2).sub ((hlim k y s hs).2.2))
          have hc : Tendsto (fun n ↦ fSeq n x s) atTop (𝓝 (fLim x s)) := by
            rw [tendsto_pi_nhds]; intro l; simp only [fSeq, fLim, coupleVec_apply]
            split_ifs <;> [exact (hlim l x s hs).1; exact (hlim l x s hs).2.1]
          have hF := ((hF_cont k x hx).continuousWithinAt ⟨hs, trivial⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((tendsto_const_nhds
              (x := s)).prodMk_nhds hc) (Eventually.of_forall fun _ ↦ ⟨hs, trivial⟩))
          rw [show diff k * mL k (fun y ↦ uLim k y s) x + F k x s (fLim x s) = (diff k * mL k
              (fun y ↦ uLim k y s) x - M * uLim k x s) + (F k x s (fLim x s) + M * uLim k x s)
            by ring]
          exact ((hl.const_mul (diff k)).sub ((hlim k x s hs).2.2.const_mul M)).add
            (hF.add ((hlim k x s hs).1.const_mul M)))
        (continuousOn_diff_lap_add (weight k) (meas k) (diff k) (huC k) (hF_limC x hx) x)
    exact ⟨⟨huC k, _, fun x hx ↦ (continuousOn_diff_lap_add (weight k) (meas k) (diff k)
      (huC k) (hF_limC x hx) x).mono Ioc_subset_Icc_self,
      fun x hx t ht ↦ hderiv x hx t (Ioc_subset_Icc_self ht)⟩, hderiv⟩
  have hHat := h_pair_lim (fun n ↦ (iterPair (n + 1)).2) (fun n ↦ (iterPair (n + 1)).1) uHat uTilde
    (fun n k y s hs ↦ ⟨(h_in (n + 1) k y hs).2, (h_in (n + 1) k y hs).1, (h_in (n + 2) k y hs).2⟩)
    (fun _ l y ↦ ⟨hstep_init _ _ l y, hstep_init _ _ l y⟩) (fun k y s hs ↦
      ⟨(huHat_lim k y hs).comp (tendsto_add_atTop_nat 1), (huTilde_lim k y hs).comp
        (tendsto_add_atTop_nat 1), (huHat_lim k y hs).comp (tendsto_add_atTop_nat 2)⟩)
  have hTilde := h_pair_lim (fun n ↦ (iterPair (n + 1)).1) (fun n ↦ (iterPair (n + 1)).2)
    uTilde uHat (fun n k y s hs ↦ ⟨(h_in (n + 1) k y hs).1, (h_in (n + 1) k y hs).2,
      (h_in (n + 2) k y hs).1⟩) (fun _ l y ↦ ⟨hstep_init _ _ l y, hstep_init _ _ l y⟩)
    (fun k y s hs ↦ ⟨(huTilde_lim k y hs).comp (tendsto_add_atTop_nat 1),
      (huHat_lim k y hs).comp (tendsto_add_atTop_nat 1),
      (huTilde_lim k y hs).comp (tendsto_add_atTop_nat 2)⟩)
  have huHat_rd := hHat.2.1 hTilde.1; have huTilde_rd := hTilde.2.1 hHat.1
  have hu_le_hat : ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uHat k x t ≤ uTilde k x t := by
    have hlo : ∀ k, ∀ x : V, ∀ t ∈ Ioc 0 T, uUnder k x t ≤ min (uTilde k x t) (uHat k x t) :=
      fun k x t ht ↦ have h := hlim_order k x (Ioc_subset_Icc_self ht); le_min h.1 (h.1.trans h.2.1)
    have hhi : ∀ k, ∀ x : V, ∀ t ∈ Ioc 0 T, max (uTilde k x t) (uHat k x t) ≤ uBar k x t :=
      fun k x t ht ↦ have h := hlim_order k x (Ioc_subset_Icc_self ht)
      max_le (h.2.1.trans h.2.2) h.2.2
    obtain ⟨a, ha_bdd, ha_off, ha_eq⟩ := exists_coupled_diff_coeffs
      (isMixedQuasimonotone_mono hqm hlo hhi) (isFieldLipschitzOn_mono hlip hlo hhi)
    refine hmax_ge a M ha_bdd ha_off (fun k ↦ (huTilde_rd k).1) (fun k ↦ (huHat_rd k).1)
      (hlim_bc hTilde.2.2.2).2 (hlim_bc hHat.2.2.2).1 (fun k ↦ ⟨_, _, fun x hx t ht ↦
        ⟨(huTilde_rd k).2 x hx t (Ioc_subset_Icc_self ht), (huHat_rd k).2 x hx t
          (Ioc_subset_Icc_self ht), by have hFd := ha_eq k x hx t ht; linarith⟩⟩)
      (fun k x ↦ by rw [hTilde.2.2.1, hHat.2.2.1])
  have hu_eq : ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uHat k x t = uTilde k x t :=
    fun k x t ht ↦ le_antisymm (hu_le_hat k x t ht) (hlim_order k x ht).2.1
  refine ⟨uUnderSeq, uBarSeq, uHat, hsand, fun k x t ht ↦ by
      rw [hu_eq k x t ht]; exact ⟨huTilde_lim k x ht, hu_eq k x t ht ▸ huHat_lim k x ht⟩,
    fun k ↦ ⟨(huHat_rd k).1, fun x hx t ht ↦ by
      have hcoup : coupleVec inc k (fun l ↦ uHat l x t) (fun l ↦ uTilde l x t) =
          fun l ↦ uHat l x t := by
        ext l; rw [coupleVec_apply]; split_ifs <;> [rfl; exact (hu_eq l x t ht).symm]
      rw [← hcoup]; exact (huHat_rd k).2 x hx t ht⟩, hHat.2.2.1, fun k x t ht ↦
      ⟨(hlim_order k x ht).1.trans (hlim_order k x ht).2.1, (hlim_order k x ht).2.2⟩,
    fun w hw_reg hw_hi hw_lo hw_pde hw_init hw_ord ↦ ?_, hlim_bc hHat.2.2.2⟩
  have hw_sand : ∀ n : ℕ, ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T,
      uUnderSeq n k x t ≤ w k x t ∧ w k x t ≤ uBarSeq n k x t := fun n ↦ by
    induction n with
    | zero => exact hw_ord
    | succ n ih =>
      have hv : ∀ l (y : V), ∀ s ∈ Icc 0 T, uUnder l y s ≤ (iterPair n).1.1 l y s ∧
          (iterPair n).1.1 l y s ≤ w l y s ∧ w l y s ≤ uBar l y s :=
        fun l y s hs ↦ ⟨(hsand n l y s hs).1, (ih l y s hs).1, (hw_ord l y s hs).2⟩
      have hw' : ∀ l (y : V), ∀ s ∈ Icc 0 T, uUnder l y s ≤ w l y s ∧
          w l y s ≤ (iterPair n).2.1 l y s ∧ (iterPair n).2.1 l y s ≤ uBar l y s :=
        fun l y s hs ↦ ⟨(hw_ord l y s hs).1, (ih l y s hs).2, (hsand n l y s hs).2.2.2.2⟩
      exact fun k x t ht ↦ ⟨hdiag_ge hw_reg (step (iterPair n).1 (iterPair n).2).2 hw_hi
        (hstep_bc _ _).1 (fun l ↦ let ⟨w', hwl⟩ := hw_pde l; ⟨w', _, fun y hy s hs ↦
          let ⟨hdw, _⟩ := hwl y hy s hs
          have := coupleVec_field_add_mul_le hqm hlip hy hs (fun j ↦ hv j y s
            (Ioc_subset_Icc_self hs)) (fun j ↦ hw' j y s (Ioc_subset_Icc_self hs)) l
          ⟨hdw, hstep_deriv _ _ l y hy s (Ioc_subset_Icc_self hs),
            by rw [hdiag_sum, coupleVec_self] at *; linarith⟩⟩)
        (fun l y ↦ by rw [hstep_init, hw_init]) k x t ht,
        hdiag_ge (step (iterPair n).2 (iterPair n).1).2 hw_reg (hstep_bc _ _).2 hw_lo
        (fun l ↦ let ⟨w', hwl⟩ := hw_pde l; ⟨_, w', fun y hy s hs ↦ let ⟨hdw, _⟩ := hwl y hy s hs
          have := coupleVec_field_add_mul_le hqm hlip hy hs (fun j ↦ hw' j y s
            (Ioc_subset_Icc_self hs)) (fun j ↦ hv j y s (Ioc_subset_Icc_self hs)) l
          ⟨hstep_deriv _ _ l y hy s (Ioc_subset_Icc_self hs), hdw,
            by rw [hdiag_sum, coupleVec_self] at *; linarith⟩⟩)
        (fun l y ↦ by rw [hstep_init, hw_init]) k x t ht⟩
  exact fun k x t ht ↦ le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (huHat_lim k x ht) fun n ↦ (hw_sand n k x t ht).2) ((hu_eq k x t ht).symm ▸
    le_of_tendsto' (huTilde_lim k x ht) fun n ↦ (hw_sand n k x t ht).1)

private lemma weak_max_boundary_diff [Fintype V] (D : BoundaryGraphData V m)
    (bk : Fin m → BoundaryKind) {T : ℝ} (hT : 0 < T) (a : Fin m → Fin m → V → ℝ → ℝ) (M' : ℝ)
    (ha_bdd : ∀ k l, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, |a k l x t| ≤ M')
    (ha_off : ∀ k l, k ≠ l → ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, a k l x t ≤ 0)
    {u₁ u₂ : Fin m → V → ℝ → ℝ} (hr1 : ∀ k, IsTimeC1On (D.interior : Set V) T (u₁ k))
    (hr2 : ∀ k, IsTimeC1On (D.interior : Set V) T (u₂ k))
    (hd : ∀ k, ∃ d₁ d₂ : V → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u₁ k x) (d₁ x t) (Icc 0 T) t ∧ HasDerivWithinAt (u₂ k x) (d₂ x t)
        (Icc 0 T) t ∧ 0 ≤ (d₁ x t - d₂ x t) - D.diff k * (mLap (D.weight k) (D.meas k)
          (fun y ↦ u₁ k y t) x - mLap (D.weight k) (D.meas k) (fun y ↦ u₂ k y t) x) +
          ∑ l : Fin m, a k l x t * (u₁ l x t - u₂ l x t))
    (hbc : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
      boundaryOp D bk k (fun y ↦ u₂ k y t) x ≤ boundaryOp D bk k (fun y ↦ u₁ k y t) x)
    (h0 : ∀ k, ∀ x : V, u₂ k x 0 ≤ u₁ k x 0) :
    ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, u₂ k x t ≤ u₁ k x t := fun k x t ht ↦ sub_nonneg.mp
  (weak_max_principle_boundary_ge D bk hT ⟨M', ha_bdd⟩ ha_off
    (fun k ↦ isTimeC1On_sub (hr1 k) (hr2 k))
    (fun k ↦ let ⟨d₁, d₂, hk⟩ := hd k; ⟨fun x t ↦ d₁ x t - d₂ x t, fun x hx t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := hk x hx t ht; refine ⟨h1.sub h2, ?_⟩
      have hl := WeightedGraph.measureLaplacian_sub_of_finite (D.weight k) (D.meas k)
        (fun y ↦ u₁ k y t) (fun y ↦ u₂ k y t) x
      rw [parabolicBoundaryVal_apply, interiorLaplacian_def, show (fun y ↦ u₁ k y t - u₂ k y t) =
        (fun y ↦ u₁ k y t) - (fun y ↦ u₂ k y t) from rfl, hl]
      dsimp only; dsimp only [mLap] at h3; linarith⟩)
    (fun k x ↦ sub_nonneg.mpr (h0 k x)) (fun k x hx t ht ↦ by
      change 0 ≤ boundaryOp D bk k ((fun y ↦ u₁ k y t) - (fun y ↦ u₂ k y t)) x
      rw [boundaryOp_sub]; linarith [hbc k x hx t ht]) k x t ht)

private lemma weak_max_whole_diff [Fintype V] (D : WholeGraphData V m) {T : ℝ} (hT : 0 < T)
    (a : Fin m → Fin m → V → ℝ → ℝ) (M' : ℝ)
    (ha_bdd : ∀ k l, ∀ x ∈ (Set.univ : Set V), ∀ t ∈ Ioc 0 T, |a k l x t| ≤ M')
    (ha_off : ∀ k l, k ≠ l → ∀ x ∈ (Set.univ : Set V), ∀ t ∈ Ioc 0 T, a k l x t ≤ 0)
    {u₁ u₂ : Fin m → V → ℝ → ℝ} (hr1 : ∀ k, IsTimeC1On Set.univ T (u₁ k))
    (hr2 : ∀ k, IsTimeC1On Set.univ T (u₂ k))
    (hd : ∀ k, ∃ d₁ d₂ : V → ℝ → ℝ, ∀ x ∈ (Set.univ : Set V), ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u₁ k x) (d₁ x t) (Icc 0 T) t ∧ HasDerivWithinAt (u₂ k x) (d₂ x t)
        (Icc 0 T) t ∧ 0 ≤ (d₁ x t - d₂ x t) - D.diff k * (mLap (D.weight k) (D.meas k)
          (fun y ↦ u₁ k y t) x - mLap (D.weight k) (D.meas k) (fun y ↦ u₂ k y t) x) +
          ∑ l : Fin m, a k l x t * (u₁ l x t - u₂ l x t))
    (h0 : ∀ k, ∀ x : V, u₂ k x 0 ≤ u₁ k x 0) :
    ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, u₂ k x t ≤ u₁ k x t := fun k x t ht ↦ sub_nonneg.mp
  (weak_max_principle_whole_ge D hT ⟨M', fun k l x t ht ↦ ha_bdd k l x (mem_univ x) t ht⟩
    (fun k l hkl x t ht ↦ ha_off k l hkl x (mem_univ x) t ht)
    (fun k ↦ isTimeC1On_sub (hr1 k) (hr2 k))
    (fun k ↦ let ⟨d₁, d₂, hk⟩ := hd k; ⟨fun x t ↦ d₁ x t - d₂ x t, fun x t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := hk x (mem_univ x) t ht; refine ⟨h1.sub h2, ?_⟩
      have hl := WeightedGraph.measureLaplacian_sub_of_finite (D.weight k) (D.meas k)
        (fun y ↦ u₁ k y t) (fun y ↦ u₂ k y t) x
      rw [parabolicWholeVal_apply, wholeLaplacian_def, show (fun y ↦ u₁ k y t - u₂ k y t) =
        (fun y ↦ u₁ k y t) - (fun y ↦ u₂ k y t) from rfl, hl]
      dsimp only; dsimp only [mLap] at h3; linarith⟩)
    (fun k x ↦ sub_nonneg.mpr (h0 k x)) k x t ht)

end Helpers

/-! ### Comparison Principles on `[0, T]` and `[t₀, ∞)` -/

section Comparison

/-- Comparison principle for coupled upper and lower solutions on a finite graph with boundary:
if `(uBar, uUnder)` is a coupled upper-lower solution pair on `[0, T]` (`0 < T`) and `F` is
Lipschitz on the order interval between `minVec uBar uUnder` and `maxVec uBar uUnder`, then
`uUnder k x t ≤ uBar k x t` for all `k`, `x : W`, and `t ∈ Icc 0 T`. -/
theorem comparison_coupled_boundary {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {g : Fin m → W → ℝ → ℝ} {φ : Fin m → W → ℝ} {T M : ℝ} (hT : 0 < T)
    {uBar uUnder : Fin m → W → ℝ → ℝ}
    (hc : IsCoupledUpperLowerBoundary D bk F inc g φ T uBar uUnder)
    (hlip : IsFieldLipschitzOn (D.interior : Set W) (Ioc 0 T) F
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M) :
    ∀ k, ∀ x : W, ∀ t ∈ Icc 0 T, uUnder k x t ≤ uBar k x t := by
  obtain ⟨hqm, hregB, hregU, hpde, hbc, hinit⟩ := hc
  obtain ⟨a, ha_bdd, ha_off, ha_eq⟩ := exists_coupled_diff_coeffs hqm hlip
  exact weak_max_boundary_diff D bk hT a M ha_bdd ha_off hregB hregU
    (fun k ↦ let ⟨dB, dU, hk⟩ := hpde k; ⟨dB, dU, fun x hx t ht ↦ by
      obtain ⟨hdB, hdU, hFB, hFU⟩ := hk x hx t ht; have := ha_eq k x hx t ht
      simp only [parabolicBoundaryVal_apply, interiorLaplacian_def] at hFB hFU
      dsimp only [mLap]
      exact ⟨hdB, hdU, by linarith⟩⟩)
    (fun k x hx t ht ↦ (hbc k x hx t ht).1.trans (hbc k x hx t ht).2)
    (fun k x ↦ (hinit k x).1.trans (hinit k x).2)

/-- Comparison principle for coupled upper and lower solutions on a whole finite graph without
boundary: if `(uBar, uUnder)` is a coupled upper-lower solution pair on `[0, T]` (`0 < T`) and `F`
is Lipschitz on the order interval between `minVec uBar uUnder` and `maxVec uBar uUnder`, then
`uUnder k x t ≤ uBar k x t` for all `k`, `x : V`, and `t ∈ Icc 0 T`. -/
theorem comparison_coupled_whole {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ}
    {inc : Fin m → Finset (Fin m)} {φ : Fin m → V → ℝ} {T M : ℝ} (hT : 0 < T)
    {uBar uUnder : Fin m → V → ℝ → ℝ}
    (hc : IsCoupledUpperLowerWhole D F inc φ T uBar uUnder)
    (hlip : IsFieldLipschitzOn Set.univ (Ioc 0 T) F
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M) :
    ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ uBar k x t := by
  obtain ⟨hqm, hregB, hregU, hpde, hinit⟩ := hc
  obtain ⟨a, ha_bdd, ha_off, ha_eq⟩ := exists_coupled_diff_coeffs hqm hlip
  exact weak_max_whole_diff D hT a M ha_bdd ha_off hregB hregU
    (fun k ↦ let ⟨dB, dU, hk⟩ := hpde k; ⟨dB, dU, fun x _ t ht ↦ by
      obtain ⟨hdB, hdU, hFB, hFU⟩ := hk x t ht; have := ha_eq k x (mem_univ x) t ht
      simp only [parabolicWholeVal_apply, wholeLaplacian_def] at hFB hFU
      dsimp only [mLap]
      exact ⟨hdB, hdU, by linarith⟩⟩)
    (fun k x ↦ (hinit k x).1.trans (hinit k x).2)

end Comparison

/-! ### Linear Inhomogeneous Parabolic Solvers -/

section LinearParabolic

private lemma boundary_neumann_sum_pos {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) {x : W} (hx : x ∉ D.interior) :
    0 < ∑ y ∈ D.interior, D.weight k y x / D.meas k x :=
  have ⟨y₀, hy₀, hp⟩ := D.boundary_adj k x hx
  Finset.sum_pos' (fun y _ ↦ div_nonneg ((D.isWeight k).nonneg y x) (D.meas_pos k x).le)
    ⟨y₀, hy₀, div_pos ((D.isWeight k).symm x y₀ ▸ hp) (D.meas_pos k x)⟩

private noncomputable def neumannFullBdryLin {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) :
    (↥(D.interiorᶜ) → ℝ) →ₗ[ℝ] (↥(D.interiorᶜ) → ℝ) where
  toFun w z := (∑ y : W, D.weight k y z.1 / D.meas k z.1) * w z -
    ∑ z' : ↥(D.interiorᶜ), w z' * (D.weight k z'.1 z.1 / D.meas k z.1)
  map_add' _ _ := by ext z; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  map_smul' c w := by
    ext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma neumannFullBdryLin_injective {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) : Function.Injective (neumannFullBdryLin D k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; rw [LinearMap.mem_ker] at hw
  obtain ⟨z_any, hz_any⟩ := D.boundary_nonempty
  obtain ⟨z₀, _, hz₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset ↥(D.interiorᶜ))
    (fun z ↦ |w z|) ⟨⟨z_any, Finset.mem_compl.mpr hz_any⟩, Finset.mem_univ _⟩
  by_cases h0 : |w z₀| = 0
  · ext z; exact abs_eq_zero.mp (le_antisymm ((hz₀_max z (Finset.mem_univ z)).trans h0.le)
      (abs_nonneg _))
  · have hpos : 0 < |w z₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have hrow : (∑ y : W, D.weight k y z₀.1 / D.meas k z₀.1) * w z₀ =
        ∑ z' : ↥(D.interiorᶜ), w z' * (D.weight k z'.1 z₀.1 / D.meas k z₀.1) := by
      have hz := congrFun hw z₀; simp only [neumannFullBdryLin, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.zero_apply] at hz; linarith
    have hsplit : ∑ y : W, D.weight k y z₀.1 / D.meas k z₀.1 =
        (∑ y ∈ D.interior, D.weight k y z₀.1 / D.meas k z₀.1) +
          ∑ z' : ↥(D.interiorᶜ), D.weight k z'.1 z₀.1 / D.meas k z₀.1 := by
      rw [← Finset.sum_add_sum_compl D.interior, ← Finset.sum_coe_sort D.interiorᶜ]
    have hint_pos := boundary_neumann_sum_pos D k (Finset.mem_compl.mp z₀.2)
    have hsum_pos : 0 < ∑ y : W, D.weight k y z₀.1 / D.meas k z₀.1 := hsplit ▸
      add_pos_of_pos_of_nonneg hint_pos (Finset.sum_nonneg fun z' _ ↦
        div_nonneg ((D.isWeight k).nonneg z'.1 z₀.1) (D.meas_pos k z₀.1).le)
    have hle : (∑ y : W, D.weight k y z₀.1 / D.meas k z₀.1) * |w z₀| ≤
        (∑ z' : ↥(D.interiorᶜ), D.weight k z'.1 z₀.1 / D.meas k z₀.1) * |w z₀| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, hrow, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z' _ ↦ ?_)
      have hw0 := div_nonneg ((D.isWeight k).nonneg z'.1 z₀.1) (D.meas_pos k z₀.1).le
      rw [abs_mul, abs_of_nonneg hw0, mul_comm]
      exact mul_le_mul_of_nonneg_left (hz₀_max z' (Finset.mem_univ _)) hw0
    rw [hsplit] at hle; linarith [mul_pos hint_pos hpos]

private noncomputable def neumannFullBdryEquiv {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) :
    (↥(D.interiorᶜ) → ℝ) ≃ₗ[ℝ] (↥(D.interiorᶜ) → ℝ) :=
  LinearEquiv.ofInjectiveEndo (neumannFullBdryLin D k) (neumannFullBdryLin_injective D k)

private lemma neumannFull_eq_neumannFullBdryLin {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) {bk : Fin m → BoundaryKind} {k : Fin m}
    (hbk : bk k = .neumannFull) (u : W → ℝ) (z : ↥(D.interiorᶜ)) :
    boundaryOp D bk k u z.1 = neumannFullBdryLin D k (fun w ↦ u w.1) z -
      ∑ y : ↥D.interior, u y.1 * (D.weight k y.1 z.1 / D.meas k z.1) := by
  rw [boundaryOp_neumannFull D hbk]; simp only [neumannFullBdryLin, LinearMap.coe_mk,
    AddHom.coe_mk, sub_mul, Finset.sum_sub_distrib, mul_comm (u z.1), ← Finset.sum_mul]
  rw [← Finset.sum_add_sum_compl D.interior (fun y ↦ u y * (D.weight k y z.1 / D.meas k z.1)),
    ← Finset.sum_coe_sort D.interior, ← Finset.sum_coe_sort D.interiorᶜ]; ring

private noncomputable def bdryExtend {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    (uInt : ↥D.interior → ℝ) (gSlice : W → ℝ) (x : W) : ℝ :=
  if hx : x ∈ D.interior then uInt ⟨x, hx⟩
  else match bk k with
    | .dirichlet => gSlice x
    | .neumannInt => (gSlice x + ∑ y : ↥D.interior, uInt y * (D.weight k y.1 x / D.meas k x)) /
        (∑ y ∈ D.interior, D.weight k y x / D.meas k x)
    | .neumannFull => (neumannFullBdryEquiv D k).symm (fun z ↦ gSlice z.1 +
        ∑ y : ↥D.interior, uInt y * (D.weight k y.1 z.1 / D.meas k z.1))
        ⟨x, Finset.mem_compl.mpr hx⟩

private lemma bdryExtend_interior {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m) (uInt : ↥D.interior → ℝ)
    (gSlice : W → ℝ) {x : W} (hx : x ∈ D.interior) :
    bdryExtend D bk k uInt gSlice x = uInt ⟨x, hx⟩ := by simp [bdryExtend, hx]

private lemma bdryExtend_boundaryOp {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m) (uInt : ↥D.interior → ℝ)
    (gSlice : W → ℝ) {x : W} (hx : x ∉ D.interior) :
    boundaryOp D bk k (bdryExtend D bk k uInt gSlice) x = gSlice x := by
  have hint (y : ↥D.interior) : bdryExtend D bk k uInt gSlice y.1 = uInt y :=
    bdryExtend_interior D bk k uInt gSlice y.2
  cases hbk : bk k
  · rw [boundaryOp_neumannInt D hbk]; simp only [sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_coe_sort D.interior]
    simp_rw [hint]; simp only [bdryExtend, hx, ↓reduceDIte, hbk]
    rw [Finset.sum_coe_sort D.interior (fun y ↦ D.weight k y x / D.meas k x),
      div_mul_cancel₀ _ (boundary_neumann_sum_pos D k hx).ne']; ring
  · let rhs : ↥(D.interiorᶜ) → ℝ := fun w ↦
      gSlice w.1 + ∑ y : ↥D.interior, uInt y * (D.weight k y.1 w.1 / D.meas k w.1)
    have heq : (fun w : ↥(D.interiorᶜ) ↦ bdryExtend D bk k uInt gSlice w.1) =
        (neumannFullBdryEquiv D k).symm rhs := by
      ext w; simp [bdryExtend, Finset.mem_compl.mp w.2, hbk, rhs]
    have hrow : neumannFullBdryLin D k ((neumannFullBdryEquiv D k).symm rhs)
        ⟨x, Finset.mem_compl.mpr hx⟩ = rhs ⟨x, Finset.mem_compl.mpr hx⟩ :=
      congrFun ((neumannFullBdryEquiv D k).apply_symm_apply rhs) ⟨x, Finset.mem_compl.mpr hx⟩
    rw [neumannFull_eq_neumannFullBdryLin D hbk _ ⟨x, Finset.mem_compl.mpr hx⟩, heq, hrow]
    simp only [hint, rhs]; ring
  · rw [boundaryOp_dirichlet D hbk]; simp [bdryExtend, hx, hbk]

private lemma eq_bdryExtend_of_boundaryOp {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    {u gSlice : W → ℝ} (hbc : ∀ x ∉ D.interior, boundaryOp D bk k u x = gSlice x) :
    u = bdryExtend D bk k (fun y : ↥D.interior ↦ u y.1) gSlice := by
  ext x; by_cases hx : x ∈ D.interior
  · rw [bdryExtend_interior D bk k _ _ hx]
  · cases hbk : bk k
    · have hb := hbc x hx; rw [boundaryOp_neumannInt D hbk] at hb
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_coe_sort D.interior] at hb
      simp only [bdryExtend, hx, ↓reduceDIte, hbk]
      rw [eq_div_iff (boundary_neumann_sum_pos D k hx).ne', ← Finset.sum_coe_sort D.interior]
      linarith
    · let rhs : ↥(D.interiorᶜ) → ℝ := fun z ↦
        gSlice z.1 + ∑ y : ↥D.interior, u y.1 * (D.weight k y.1 z.1 / D.meas k z.1)
      have hLu : neumannFullBdryLin D k (fun z : ↥(D.interiorᶜ) ↦ u z.1) = rhs := by
        ext z; have hb := hbc z.1 (Finset.mem_compl.mp z.2)
        rw [neumannFull_eq_neumannFullBdryLin D hbk u z] at hb; simp only [rhs]; linarith
      simpa [bdryExtend, hx, hbk, rhs] using
        congrFun (((neumannFullBdryEquiv D k).eq_symm_apply).mpr hLu) ⟨x, Finset.mem_compl.mpr hx⟩
    · have hb := hbc x hx; rw [boundaryOp_dirichlet D hbk] at hb; simp [bdryExtend, hx, hbk, hb]

private noncomputable def bdryExtendLin {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m) :
    ((↥D.interior → ℝ) × (W → ℝ)) →ₗ[ℝ] (W → ℝ) where
  toFun p := bdryExtend D bk k p.1 p.2
  map_add' p₁ p₂ := by
    have h := (eq_bdryExtend_of_boundaryOp D bk k (u := bdryExtend D bk k p₁.1 p₁.2 +
      bdryExtend D bk k p₂.1 p₂.2) (gSlice := p₁.2 + p₂.2) fun x hx ↦ by
        rw [boundaryOp_add, bdryExtend_boundaryOp D bk k _ _ hx,
          bdryExtend_boundaryOp D bk k _ _ hx]; rfl).symm
    refine Eq.trans ?_ h; congr 1; ext y; simp [bdryExtend_interior D bk k _ _ y.2]
  map_smul' c p := by
    have h := (eq_bdryExtend_of_boundaryOp D bk k (u := c • bdryExtend D bk k p.1 p.2)
      (gSlice := c • p.2) fun x hx ↦ by
        rw [boundaryOp_smul, bdryExtend_boundaryOp D bk k _ _ hx]; rfl).symm
    refine Eq.trans ?_ h; congr 1; ext y; simp [bdryExtend_interior D bk k _ _ y.2]

private lemma continuous_bdryExtend {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m) :
    Continuous (fun p : (↥D.interior → ℝ) × (W → ℝ) ↦ bdryExtend D bk k p.1 p.2) :=
  (bdryExtendLin D bk k).continuous_of_finiteDimensional

private lemma tendsto_boundaryOp {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    {uSeq : ℕ → W → ℝ} {uLim : W → ℝ}
    (hlim : ∀ y : W, Tendsto (fun n ↦ uSeq n y) atTop (𝓝 (uLim y))) (x : W) :
    Tendsto (fun n ↦ boundaryOp D bk k (uSeq n) x) atTop (𝓝 (boundaryOp D bk k uLim x)) := by
  cases hbk : bk k
  · simp only [boundaryOp_neumannInt D hbk]
    exact tendsto_finsetSum D.interior fun y _ ↦ ((hlim x).sub (hlim y)).mul_const _
  · simp only [boundaryOp_neumannFull D hbk]
    exact tendsto_finsetSum Finset.univ fun y _ ↦ ((hlim x).sub (hlim y)).mul_const _
  · simp only [boundaryOp_dirichlet D hbk]; exact hlim x

private lemma exists_affine_ode_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : ℝ} (hT : 0 < T) (A : E →ₗ[ℝ] E) {b : ℝ → E}
    (hb : ContinuousOn b (Icc 0 T)) (u₀ : E) :
    ∃ U : ℝ → E, ContinuousOn U (Icc 0 T) ∧ U 0 = u₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt U (A (U t) + b t) (Icc 0 T) t := by
  obtain ⟨U, hc, h0, hd, -⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz
    (v := fun t z ↦ A z + b t) hT.le (fun _ ↦ continuousOn_const.add hb)
    (fun _ _ ↦ LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
      simp only [dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
      exact (A.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))) u₀
  exact ⟨U, hc, h0, hd⟩

private lemma exists_linear_boundary_sol {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    {T M : ℝ} (hT : 0 < T) {q g_k : W → ℝ → ℝ} {φ_k : W → ℝ}
    (hq_cont : ∀ x ∈ D.interior, ContinuousOn (q x) (Icc 0 T))
    (hg_cont : ∀ x : W, ContinuousOn (g_k x) (Icc 0 T))
    (hcompat : ∀ x ∉ D.interior, boundaryOp D bk k φ_k x = g_k x 0) :
    ∃ u : W → ℝ → ℝ, IsTimeC1On (D.interior : Set W) T u ∧
      (∀ x ∈ D.interior, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u x)
        (D.diff k * interiorLaplacian D k (fun y ↦ u y t) x - M * u x t + q x t) (Icc 0 T) t) ∧
      (∀ x ∉ D.interior, ∀ t ∈ Icc 0 T, boundaryOp D bk k (fun y ↦ u y t) x = g_k x t) ∧
      (∀ x : W, u x 0 = φ_k x) := by
  classical
  let A_lin : (↥D.interior → ℝ) →ₗ[ℝ] (↥D.interior → ℝ) :=
    { toFun := fun v x ↦ D.diff k * interiorLaplacian D k (bdryExtend D bk k v 0) x.1 - M * v x
      map_add' := fun v₁ v₂ ↦ by
        ext x; have hb := (bdryExtendLin D bk k).map_add (v₁, 0) (v₂, 0)
        simp only [bdryExtendLin, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
          add_zero] at hb
        have hl := WeightedGraph.measureLaplacian_add_of_finite (D.weight k) (D.meas k)
          (bdryExtend D bk k v₁ 0) (bdryExtend D bk k v₂ 0) x.1
        simp only [Pi.add_apply, interiorLaplacian_def] at *; rw [hb, hl]; ring
      map_smul' := fun c v ↦ by
        ext x; have hb := (bdryExtendLin D bk k).map_smul c (v, 0)
        simp only [bdryExtendLin, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
          smul_zero] at hb
        have hl := WeightedGraph.measureLaplacian_smul (D.weight k) (D.meas k)
          c (bdryExtend D bk k v 0) x.1
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, interiorLaplacian_def] at *
        rw [hb, hl]; ring }
  let b_vec : ℝ → (↥D.interior → ℝ) := fun t x ↦
    D.diff k * interiorLaplacian D k (bdryExtend D bk k 0 (fun y ↦ g_k y t)) x.1 + q x.1 t
  have hb_cont : ContinuousOn b_vec (Icc 0 T) := continuousOn_pi.mpr fun x ↦ by
    have hml := continuousOn_measureLaplacian (D.weight k) (D.meas k) (u := fun y t ↦
      bdryExtend D bk k (0 : ↥D.interior → ℝ) (fun z ↦ g_k z t) y) (fun y ↦
        (continuous_apply y).comp_continuousOn ((continuous_bdryExtend D bk k).comp_continuousOn
          ((continuousOn_const (c := (0 : ↥D.interior → ℝ))).prodMk
            (continuousOn_pi.mpr hg_cont)))) x.1
    have hqx := hq_cont x.1 x.2
    dsimp only [b_vec, interiorLaplacian_def]
    fun_prop
  obtain ⟨U, hUc, hU0, hUd⟩ :=
    exists_affine_ode_on_Icc hT A_lin hb_cont (fun x : ↥D.interior ↦ φ_k x.1)
  let u : W → ℝ → ℝ := fun x t ↦ bdryExtend D bk k (U t) (fun y ↦ g_k y t) x
  have huc : ∀ x : W, ContinuousOn (u x) (Icc 0 T) := fun x ↦ ((continuous_apply x).comp
    (continuous_bdryExtend D bk k)).comp_continuousOn (hUc.prodMk (continuousOn_pi.mpr hg_cont))
  have hui (x : ↥D.interior) (t : ℝ) : u x.1 t = U t x :=
    bdryExtend_interior D bk k (U t) (fun y ↦ g_k y t) x.2
  have hud : ∀ x ∈ D.interior, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u x)
      (D.diff k * interiorLaplacian D k (fun y ↦ u y t) x - M * u x t + q x t) (Icc 0 T) t :=
    fun x hx t ht ↦ by
      have hs : (fun y ↦ u y t) =
          bdryExtend D bk k (U t) 0 + bdryExtend D bk k 0 (fun y ↦ g_k y t) := by
        ext y; simpa [u, bdryExtendLin] using
          congrFun ((bdryExtendLin D bk k).map_add (U t, 0) (0, fun z ↦ g_k z t)) y
      have hl := WeightedGraph.measureLaplacian_add_of_finite (D.weight k) (D.meas k)
        (bdryExtend D bk k (U t) 0) (bdryExtend D bk k 0 (fun y ↦ g_k y t)) x
      convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥D.interior ↦ ℝ)
        ⟨x, hx⟩).hasFDerivAt.comp_hasDerivWithinAt t (hUd t ht) using 1
      · funext s; exact hui ⟨x, hx⟩ s
      · simp only [ContinuousLinearMap.proj_apply, Pi.add_apply, A_lin, LinearMap.coe_mk,
          AddHom.coe_mk, b_vec, hui ⟨x, hx⟩ t, interiorLaplacian_def]
        rw [hs, hl]; ring
  exact ⟨u, ⟨huc, _, fun x hx ↦ by
    have hml := (continuousOn_measureLaplacian (D.weight k) (D.meas k) huc x).mono
      Ioc_subset_Icc_self
    have hux := (huc x).mono Ioc_subset_Icc_self
    have hqx := (hq_cont x hx).mono Ioc_subset_Icc_self
    simp only [interiorLaplacian_def]
    fun_prop, fun x hx t ht ↦ hud x hx t (Ioc_subset_Icc_self ht)⟩, hud, fun x hx t _ ↦
    bdryExtend_boundaryOp D bk k (U t) (fun y ↦ g_k y t) hx, fun x ↦ by
    dsimp only [u]; rw [hU0]
    exact (congrFun (eq_bdryExtend_of_boundaryOp D bk k hcompat) x).symm⟩

private lemma exists_linear_whole_sol {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (k : Fin m) {T M : ℝ} (hT : 0 < T) {q : V → ℝ → ℝ} {φ_k : V → ℝ}
    (hq_cont : ∀ x : V, ContinuousOn (q x) (Icc 0 T)) :
    ∃ u : V → ℝ → ℝ, IsTimeC1On Set.univ T u ∧
      (∀ x : V, ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (u x) (D.diff k * wholeLaplacian D k (fun y ↦ u y t) x - M * u x t + q x t)
          (Icc 0 T) t) ∧ (∀ x : V, u x 0 = φ_k x) := by
  let A_lin : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun v x ↦ D.diff k * wholeLaplacian D k v x - M * v x
      map_add' := fun v₁ v₂ ↦ by
        ext x; have hl := WeightedGraph.measureLaplacian_add_of_finite (D.weight k)
          (D.meas k) v₁ v₂ x; simp only [wholeLaplacian_def, hl, Pi.add_apply]; ring
      map_smul' := fun c v ↦ by
        ext x; have hl := WeightedGraph.measureLaplacian_smul (D.weight k) (D.meas k)
          c v x; simp only [wholeLaplacian_def, hl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  obtain ⟨U, hUc, hU0, hUd⟩ := exists_affine_ode_on_Icc hT A_lin (continuousOn_pi.mpr hq_cont) φ_k
  let u : V → ℝ → ℝ := fun x t ↦ U t x
  have huc (x : V) : ContinuousOn (u x) (Icc 0 T) := (continuous_apply x).comp_continuousOn hUc
  have hud : ∀ x : V, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (D.diff k * wholeLaplacian D k (fun y ↦ u y t) x - M * u x t + q x t)
        (Icc 0 T) t := fun x t ht ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) x).hasFDerivAt.comp_hasDerivWithinAt t
      (hUd t ht)
  exact ⟨u, ⟨huc, _, fun x _ ↦ by
    have hml := (continuousOn_measureLaplacian (D.weight k) (D.meas k) huc x).mono
      Ioc_subset_Icc_self
    have hux := (huc x).mono Ioc_subset_Icc_self
    have hqx := (hq_cont x).mono Ioc_subset_Icc_self
    simp only [wholeLaplacian_def]
    fun_prop, fun x _ t ht ↦ hud x t (Ioc_subset_Icc_self ht)⟩, hud, fun x ↦ congrFun hU0 x⟩

end LinearParabolic

/-! ### Monotone Upper-Lower Iteration Schemes (`Theorem \ref{sx}`, `Theorem \ref{sx2}`) -/

section MonotoneIteration

/-- **Theorem 3.2**: monotone upper- and lower-solution iteration scheme on
`Ω_T = \bar{Ω} × [0, T]`. Starting from a coupled upper-lower solution pair `(uBar, uUnder)` of
`\eqref{1}`, the decoupled linear iterates satisfy
`uUnder ≤ uUnderSeq n ≤ uUnderSeq (n + 1) ≤ uBarSeq (n + 1) ≤ uBarSeq n ≤ uBar` on `\bar{Ω}_T`
and converge monotonically to the unique solution `u` of `\eqref{1}` in `⟨uUnder, uBar⟩`. -/
theorem monotone_iterates_boundary {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {g : Fin m → W → ℝ → ℝ} {φ : Fin m → W → ℝ} {T M : ℝ} (hT : 0 < T)
    {uBar uUnder : Fin m → W → ℝ → ℝ}
    (hc : IsCoupledUpperLowerBoundary D bk F inc g φ T uBar uUnder)
    (hlip : IsFieldLipschitzOn (D.interior : Set W) (Ioc 0 T) F
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M)
    (hF_cont : ∀ k, ∀ x ∈ D.interior,
      ContinuousOn (fun p : ℝ × (Fin m → ℝ) ↦ F k x p.1 p.2) (Icc 0 T ×ˢ Set.univ))
    (hg_cont : ∀ k, ∀ x : W, ContinuousOn (g k x) (Icc 0 T))
    (hcompat : IsBoundaryCompatible D bk (fun k x ↦ g k x 0) φ) :
    ∃ (uUnderSeq uBarSeq : ℕ → Fin m → W → ℝ → ℝ) (u : Fin m → W → ℝ → ℝ),
      (∀ n k, ∀ x : W, ∀ t ∈ Icc 0 T,
        uUnder k x t ≤ uUnderSeq n k x t ∧ uUnderSeq n k x t ≤ uUnderSeq (n + 1) k x t ∧
        uUnderSeq (n + 1) k x t ≤ uBarSeq (n + 1) k x t ∧
        uBarSeq (n + 1) k x t ≤ uBarSeq n k x t ∧ uBarSeq n k x t ≤ uBar k x t) ∧
      (∀ k, ∀ x : W, ∀ t ∈ Icc 0 T,
        Tendsto (fun n ↦ uUnderSeq n k x t) atTop (𝓝 (u k x t)) ∧
        Tendsto (fun n ↦ uBarSeq n k x t) atTop (𝓝 (u k x t))) ∧
      IsParabolicBoundarySol D bk F g φ T u ∧
      (∀ k, ∀ x : W, ∀ t ∈ Icc 0 T, uUnder k x t ≤ u k x t ∧ u k x t ≤ uBar k x t) ∧
      (∀ w : Fin m → W → ℝ → ℝ, IsParabolicBoundarySol D bk F g φ T w →
        (∀ k, ∀ x : W, ∀ t ∈ Icc 0 T, uUnder k x t ≤ w k x t ∧ w k x t ≤ uBar k x t) →
        ∀ k, ∀ x : W, ∀ t ∈ Icc 0 T, w k x t = u k x t) := by
  classical
  have hu_le_b := comparison_coupled_boundary D bk hT hc hlip
  obtain ⟨hqm_raw, hregB, hregU, hpde, hbc, hinit⟩ := hc
  have hex_step (v w : TimeC1Reg W m D.interior T) (k : Fin m) :=
    exists_linear_boundary_sol D bk k hT (M := M) (q := fun x t ↦
      F k x t (coupleVec inc k (fun l ↦ v.1 l x t) (fun l ↦ w.1 l x t)) + M * v.1 k x t)
      (g_k := g k) (φ_k := φ k) (fun x hx ↦ ((hF_cont k x hx).comp (continuousOn_id.prodMk
        (continuousOn_coupleVec k (fun l ↦ (v.2 l).1 x) (fun l ↦ (w.2 l).1 x)))
        fun _ h ↦ ⟨h, trivial⟩).add (continuousOn_const.mul ((v.2 k).1 x)))
      (hg_cont k) (hcompat k)
  let step : TimeC1Reg W m D.interior T → TimeC1Reg W m D.interior T →
      TimeC1Reg W m D.interior T := fun v w ↦
    ⟨fun k ↦ Classical.choose (hex_step v w k), fun k ↦ (Classical.choose_spec (hex_step v w k)).1⟩
  have hstep_bc (v w : TimeC1Reg W m D.interior T) (k : Fin m) :=
    (Classical.choose_spec (hex_step v w k)).2.2.1
  let LoBC (u : Fin m → W → ℝ → ℝ) :=
    ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T, boundaryOp D bk k (fun y ↦ u k y t) x ≤ g k x t
  let HiBC (u : Fin m → W → ℝ → ℝ) :=
    ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T, g k x t ≤ boundaryOp D bk k (fun y ↦ u k y t) x
  obtain ⟨uUnderSeq, uBarSeq, u, hsand, hlim, hsol_rd, hsol_init, hsol_ord, huniq, hu_bc⟩ :=
    monotone_iterates_core D.weight D.meas D.diff D.meas_pos D.diff_pos hT hqm_raw hlip hF_cont
      hregB hregU hu_le_b (fun k ↦ let ⟨dB, dU, hk⟩ := hpde k
        ⟨dB, dU, fun x hx t ht ↦ by
          have h := hk x hx t ht
          simp only [parabolicBoundaryVal_apply, interiorLaplacian_def] at h
          exact h⟩)
      hinit LoBC HiBC (fun k x hx t ht ↦ (hbc k x hx t ht).1)
      (fun k x hx t ht ↦ (hbc k x hx t ht).2) step
      (fun v w k ↦ (Classical.choose_spec (hex_step v w k)).2.1)
      (fun v w k ↦ (Classical.choose_spec (hex_step v w k)).2.2.2)
      (fun v w ↦ ⟨fun k x hx t ht ↦ (hstep_bc v w k x hx t ht).le,
        fun k x hx t ht ↦ (hstep_bc v w k x hx t ht).ge⟩)
      (fun {uLim} hintC hlim_s k y ↦
        (((continuous_apply y).comp (continuous_bdryExtend D bk k)).comp_continuousOn
          ((continuousOn_pi.mpr fun z : ↥D.interior ↦ hintC k z.1 z.2).prodMk
            (continuousOn_pi.mpr (hg_cont k)))).congr fun t ht ↦ let ⟨v, w, hvw⟩ := hlim_s k t ht
          tendsto_nhds_unique (hvw y) (((((continuous_apply y).comp
            (continuous_bdryExtend D bk k)).tendsto _).comp ((tendsto_pi_nhds.mpr
            fun z : ↥D.interior ↦ hvw z.1).prodMk_nhds tendsto_const_nhds)).congr fun n ↦
              (congrFun (eq_bdryExtend_of_boundaryOp D bk k (hstep_bc _ _ k · · t ht)) y).symm))
      (fun {uLim} hlim_s ↦ by
        have hbc_eq : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
            boundaryOp D bk k (fun y ↦ uLim k y t) x = g k x t := fun k x hx t ht ↦
          let ⟨v, w, hvw⟩ := hlim_s k t ht
          tendsto_nhds_unique (tendsto_boundaryOp D bk k hvw x)
            (tendsto_const_nhds.congr fun n ↦ (hstep_bc (v n) (w n) k x hx t ht).symm)
        exact ⟨fun k x hx t ht ↦ (hbc_eq k x hx t ht).le,
          fun k x hx t ht ↦ (hbc_eq k x hx t ht).ge⟩)
      (fun a M' ha_bdd ha_off {u₁ u₂} hr1 hr2 hhi hlo hd h0 ↦ weak_max_boundary_diff D bk hT a M'
        ha_bdd ha_off hr1 hr2 hd (fun k x hx t ht ↦ (hlo k x hx t ht).trans (hhi k x hx t ht)) h0)
  exact ⟨uUnderSeq, uBarSeq, u, hsand, hlim, ⟨fun k ↦ (hsol_rd k).1, fun k ↦
    ⟨_, fun x hx ↦ continuousOn_diff_lap_add (D.weight k) (D.meas k) (D.diff k)
      (fun y ↦ ((hsol_rd k).1.1 y).mono Ioc_subset_Icc_self) (continuousOn_field_comp
        (hF_cont k x hx) Ioc_subset_Icc_self fun l ↦ ((hsol_rd l).1.1 x).mono
          Ioc_subset_Icc_self) x,
     fun x hx t ht ↦ ⟨(hsol_rd k).2 x hx t (Ioc_subset_Icc_self ht), by
       simp only [parabolicBoundaryVal_apply, interiorLaplacian_def, mLap]; ring⟩,
     fun x hx t ht ↦ le_antisymm (hu_bc.1 k x hx t ht) (hu_bc.2 k x hx t ht), hsol_init k⟩⟩,
    hsol_ord, fun w hw hwo ↦ huniq w hw.1 (fun l x hx t ht ↦ (hw.2 l).choose_spec.2.2.1 x hx t
      ht |>.ge) (fun l x hx t ht ↦ (hw.2 l).choose_spec.2.2.1 x hx t ht |>.le)
      (fun l ↦ let ⟨_, _, hwd, _, _⟩ := hw.2 l; ⟨_, fun x hx t ht ↦
        ⟨(hwd x hx t ht).1, by
          have h := (hwd x hx t ht).2
          simp only [parabolicBoundaryVal_apply, interiorLaplacian_def] at h
          exact h⟩⟩)
      (fun l x ↦ (hw.2 l).choose_spec.2.2.2 x) hwo⟩

/-- **Theorem 3.4**: monotone upper- and lower-solution iteration scheme on
`V_T = V × [0, T]` for whole finite graphs without boundary. Starting from `(uBar, uUnder)` of
`\eqref{14}`, the decoupled linear iterates converge monotonically to the unique solution `u` of
`\eqref{14}` in `⟨uUnder, uBar⟩`. -/
theorem monotone_iterates_whole {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {φ : Fin m → V → ℝ} {T M : ℝ} (hT : 0 < T) {uBar uUnder : Fin m → V → ℝ → ℝ}
    (hc : IsCoupledUpperLowerWhole D F inc φ T uBar uUnder)
    (hlip : IsFieldLipschitzOn Set.univ (Ioc 0 T) F
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M)
    (hF_cont : ∀ k, ∀ x : V,
      ContinuousOn (fun p : ℝ × (Fin m → ℝ) ↦ F k x p.1 p.2) (Icc 0 T ×ˢ Set.univ)) :
    ∃ (uUnderSeq uBarSeq : ℕ → Fin m → V → ℝ → ℝ) (u : Fin m → V → ℝ → ℝ),
      (∀ n k, ∀ x : V, ∀ t ∈ Icc 0 T,
        uUnder k x t ≤ uUnderSeq n k x t ∧ uUnderSeq n k x t ≤ uUnderSeq (n + 1) k x t ∧
        uUnderSeq (n + 1) k x t ≤ uBarSeq (n + 1) k x t ∧
        uBarSeq (n + 1) k x t ≤ uBarSeq n k x t ∧ uBarSeq n k x t ≤ uBar k x t) ∧
      (∀ k, ∀ x : V, ∀ t ∈ Icc 0 T,
        Tendsto (fun n ↦ uUnderSeq n k x t) atTop (𝓝 (u k x t)) ∧
        Tendsto (fun n ↦ uBarSeq n k x t) atTop (𝓝 (u k x t))) ∧
      IsParabolicWholeSol D F φ T u ∧
      (∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ u k x t ∧ u k x t ≤ uBar k x t) ∧
      (∀ w : Fin m → V → ℝ → ℝ, IsParabolicWholeSol D F φ T w →
        (∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, uUnder k x t ≤ w k x t ∧ w k x t ≤ uBar k x t) →
        ∀ k, ∀ x : V, ∀ t ∈ Icc 0 T, w k x t = u k x t) := by
  classical
  have hu_le_b := comparison_coupled_whole D hT hc hlip
  obtain ⟨hqm_raw, hregB, hregU, hpde, hinit⟩ := hc
  have hex_step (v w : TimeC1Reg V m Set.univ T) (k : Fin m) :=
    exists_linear_whole_sol D k hT (M := M) (q := fun x t ↦
      F k x t (coupleVec inc k (fun l ↦ v.1 l x t) (fun l ↦ w.1 l x t)) + M * v.1 k x t)
      (φ_k := φ k) (fun x ↦ ((hF_cont k x).comp (continuousOn_id.prodMk (continuousOn_coupleVec
        k (fun l ↦ (v.2 l).1 x) (fun l ↦ (w.2 l).1 x))) fun _ h ↦ ⟨h, trivial⟩).add
        (continuousOn_const.mul ((v.2 k).1 x)))
  let step : TimeC1Reg V m Set.univ T → TimeC1Reg V m Set.univ T → TimeC1Reg V m Set.univ T :=
    fun v w ↦ ⟨fun k ↦ Classical.choose (hex_step v w k),
      fun k ↦ (Classical.choose_spec (hex_step v w k)).1⟩
  obtain ⟨uUnderSeq, uBarSeq, u, hsand, hlim, hsol_rd, hsol_init, hsol_ord, huniq, -⟩ :=
    monotone_iterates_core D.weight D.meas D.diff D.meas_pos D.diff_pos hT hqm_raw hlip
      (fun k x _ ↦ hF_cont k x) hregB hregU hu_le_b (fun k ↦ let ⟨dB, dU, hk⟩ := hpde k
        ⟨dB, dU, fun x _ t ht ↦ by
          have h := hk x t ht
          simp only [parabolicWholeVal_apply, wholeLaplacian_def] at h
          exact h⟩)
      hinit (fun _ ↦ True) (fun _ ↦ True) trivial trivial step
      (fun v w k x _ ↦ (Classical.choose_spec (hex_step v w k)).2.1 x)
      (fun v w k ↦ (Classical.choose_spec (hex_step v w k)).2.2) (fun _ _ ↦ ⟨trivial, trivial⟩)
      (fun hintC _ k y ↦ hintC k y (mem_univ y)) (fun _ ↦ ⟨trivial, trivial⟩)
      (fun a M' ha_bdd ha_off {u₁ u₂} hr1 hr2 _ _ hd h0 ↦
        weak_max_whole_diff D hT a M' ha_bdd ha_off hr1 hr2 hd h0)
  exact ⟨uUnderSeq, uBarSeq, u, hsand, hlim, ⟨fun k ↦ (hsol_rd k).1, fun k ↦
    ⟨_, fun x ↦ continuousOn_diff_lap_add (D.weight k) (D.meas k) (D.diff k)
      (fun y ↦ ((hsol_rd k).1.1 y).mono Ioc_subset_Icc_self) (continuousOn_field_comp
        (hF_cont k x) Ioc_subset_Icc_self fun l ↦ ((hsol_rd l).1.1 x).mono
          Ioc_subset_Icc_self) x,
     fun x t ht ↦ ⟨(hsol_rd k).2 x (mem_univ x) t (Ioc_subset_Icc_self ht), by
       simp only [parabolicWholeVal_apply, wholeLaplacian_def, mLap]; ring⟩, hsol_init k⟩⟩,
    hsol_ord, fun w hw hwo ↦ huniq w hw.1 trivial trivial
      (fun l ↦ let ⟨_, _, hwd, _⟩ := hw.2 l; ⟨_, fun x _ t ht ↦
        ⟨(hwd x t ht).1, by
          have h := (hwd x t ht).2
          simp only [parabolicWholeVal_apply, wholeLaplacian_def] at h
          exact h⟩⟩)
      (fun l x ↦ (hw.2 l).choose_spec.2.2 x) hwo⟩

end MonotoneIteration

end Papers.arxiv_2209_13327
