module

/- Source paper attribution (adapted work):
Mark Holmes and Thomas S. Salisbury, "Percolation of terraces, and enhancements for the orthant
model", Transactions of the American Mathematical Society, Series B (2025), arXiv:2208.13115,
https://arxiv.org/abs/2208.13115, https://doi.org/10.1090/btran/220.
Copyright © 2022–2025 Mark Holmes and Thomas S. Salisbury.
Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranty (see Section 5
of CC BY 4.0). This Lean 4 file is an AI-generated formalization adapted from the source preprint.
No endorsement by the authors is implied. -/


public import Papers.arxiv_2208_13115.ZeroOneLaw

import PaperLib.Probability.Percolation.GraphPercolation
import Mathlib.Tactic.FinCases

/-!
# Slab Critical-Point Inequalities and Phase Transition Theorem

Formalizes the two-layer slab critical-value inequalities (`slabinequality`), strict
nontriviality $0 < p_c(d) < 1$, and the complete phase transition theorem (`thm:phasetransition`)
from Holmes and Salisbury, *Percolation of terraces, and enhancements for the orthant
model* (`arXiv:2208.13115`).

## Main declarations

- `Papers.«arxiv-2208.13115».halfOrthantPc_le_slabPc`,
  `Papers.«arxiv-2208.13115».slabPc_le_halfOrthantPc_succ`,
  `Papers.«arxiv-2208.13115».halfOrthantPc_le_succ`, `Papers.«arxiv-2208.13115».halfOrthantPc_mono`:
  critical parameter inequalities (`slabinequality`) and dimension monotonicity.
- `Papers.«arxiv-2208.13115».one_twelfth_le_halfOrthantPc_two`,
  `Papers.«arxiv-2208.13115».halfOrthantPc_pos`, `Papers.«arxiv-2208.13115».halfOrthantPc_lt_one`:
  nontriviality $0 < p_c(d) < 1$.
- `Papers.«arxiv-2208.13115».halfOrthant_phaseTransition`: Theorem `thm:phasetransition`.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`):
  - `\label{slabinequality}`: `halfOrthantPc_le_slabPc`, `slabPc_le_halfOrthantPc_succ`,
    `halfOrthantPc_le_succ`, `halfOrthantPc_mono`.
  - `\label{thm:phasetransition}`: `halfOrthantPc_pos`, `halfOrthantPc_lt_one`,
    `halfOrthant_phaseTransition`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open Combinatorics.Grid MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal

/-! ### Slab Critical-Point Inequalities (`slabinequality`) -/

section SlabInequalities

private def embedLayerOne (d : ℕ) (x : Fin d → ℤ) : Fin (d + 1) → ℤ := Fin.snoc x 1

private lemma embedLayerOne_injective (d : ℕ) : Function.Injective (embedLayerOne d) := by
  intro x y h; ext i
  have := congrFun h i.castSucc; simpa [embedLayerOne, Fin.snoc_castSucc] using this

private lemma embedLayerOne_add_sub_single (d : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    embedLayerOne d (x + Pi.single i 1) = embedLayerOne d x + Pi.single i.castSucc 1 ∧
    embedLayerOne d (x - Pi.single i 1) = embedLayerOne d x - Pi.single i.castSucc 1 := by
  constructor
  · ext j; refine Fin.lastCases (by simp [embedLayerOne, Fin.castSucc_ne_last]) (fun k ↦ ?_) j
    simp only [embedLayerOne, Pi.add_apply, Fin.snoc_castSucc]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Fin.castSucc_inj.ne.mpr hki]
  · ext j; refine Fin.lastCases (by simp [embedLayerOne, Fin.castSucc_ne_last]) (fun k ↦ ?_) j
    simp only [embedLayerOne, Pi.sub_apply, Fin.snoc_castSucc]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Fin.castSucc_inj.ne.mpr hki]

private lemma embedLayerOne_mem_slabLayerCluster {d : ℕ} (ω : SiteConfig (d + 1))
    {x y : Fin d → ℤ} (hy : y ∈ halfOrthantCluster (fun z ↦ ω (embedLayerOne d z)) x) :
    embedLayerOne d y ∈ slabLayerCluster d 1 ω (embedLayerOne d x) := by
  induction hy with
  | refl => exact self_mem_halfOrthantClusterIn _ ω _
  | @tail u v _ hstep ih =>
    refine ih.tail ⟨by simp [embedLayerOne, mem_slabLayer],
      by simp [embedLayerOne, mem_slabLayer], ?_⟩
    have hstep' : halfOrthantStep (fun z ↦ ω (embedLayerOne d z)) u v := hstep
    rw [halfOrthantStep_def, envStep_def] at hstep'
    cases hω : ω (embedLayerOne d u)
    · rw [hω] at hstep'
      simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs, mem_posDirs, mem_negDirs] at hstep'
      rcases hstep' with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hv : v = u + Pi.single i 1 := by rw [← sub_add_cancel v u, hi, add_comm]
        rw [hv, (embedLayerOne_add_sub_single d u i).1]
        exact halfOrthantStep_add_single ω _ i.castSucc
      · have hv : v = u - Pi.single i 1 := by rw [← sub_add_cancel v u, hi, neg_add_eq_sub]
        rw [hv, (embedLayerOne_add_sub_single d u i).2]
        exact halfOrthantStep_sub_single hω i.castSucc
    · rw [hω] at hstep'; simp only [↓reduceIte, mem_posDirs] at hstep'
      rcases hstep' with ⟨i, hi⟩
      have hv : v = u + Pi.single i 1 := by rw [← sub_add_cancel v u, hi, add_comm]
      rw [hv, (embedLayerOne_add_sub_single d u i).1]
      exact halfOrthantStep_add_single ω _ i.castSucc

/-- The $d$-dimensional full-cluster probability is at most the two-layer slab full-cluster
probability at every $p \in [0, 1]$. -/
theorem halfOrthantProb_real_fullEvent_le_slabFullEvent (d : ℕ) (p : unitInterval) :
    (halfOrthantProb d p).real (halfOrthantFullEvent d 0) ≤
      (halfOrthantProb (d + 1) p).real (slabFullEvent d (slabOrigin d)) := by
  rw [halfOrthantProb_def, halfOrthantProb_def]
  refine precomp_bernoulliHomMeasure_real_le (embedLayerOne_injective d) p
    (measurableSet_halfOrthantFullEvent d 0) fun ω hω ↦ ?_
  rw [mem_slabFullEvent]
  refine Set.Subset.antisymm (envClusterIn_subset_region (slabOrigin_mem_slabSet d)) fun y hy ↦ ?_
  let y₀ : Fin d → ℤ := fun i ↦ y i.castSucc
  have hzero : embedLayerOne d 0 = slabOrigin d := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [embedLayerOne, slabOrigin_def]
    · simp [embedLayerOne, slabOrigin_def, Fin.castSucc_ne_last]
  have hy₁_slab : embedLayerOne d y₀ ∈ slabCluster d ω (slabOrigin d) :=
    envClusterIn_mono Set.Subset.rfl Set.Subset.rfl Set.subset_union_left ω _
      (hzero ▸ embedLayerOne_mem_slabLayerCluster ω (by rw [hω]; trivial))
  have hle : embedLayerOne d y₀ ≤ y := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [embedLayerOne, Fin.snoc_last]; rcases mem_slabSet.mp hy with h1 | h2 <;> omega
    · simp [embedLayerOne, y₀]
  exact slabCluster_solidAbove ω (slabOrigin_mem_slabSet d) hy₁_slab hy hle

/-- For $d \ge 1$ and $p < 1$, the two-layer slab full-cluster probability is at most the
$(d + 1)$-dimensional full-cluster probability. -/
theorem halfOrthantProb_real_slabFullEvent_le_fullEvent {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp1 : (p : ℝ) < 1) :
    (halfOrthantProb (d + 1) p).real (slabFullEvent d (slabOrigin d)) ≤
      (halfOrthantProb (d + 1) p).real (halfOrthantFullEvent (d + 1) 0) := by
  rw [measureReal_def, measureReal_def, ← halfOrthantProb_fullEvent_eq_origin p (slabOrigin d)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have h01 := ae_halfOrthantCluster_eq_univ_iff_not_isBddBelowZ (d := d + 1) (by omega)
    hp1 hp1 (slabOrigin d)
  rw [disturbedProb_diag] at h01
  filter_upwards [h01] with ω hiff hslab
  rw [mem_halfOrthantFullEvent, hiff]; intro hbdd
  let i₀ : Fin (d + 1) := ⟨0, by omega⟩
  have hi₀_ne : i₀ ≠ Fin.last d := fun h ↦ by
    have := congrArg Fin.val h; simp [i₀] at this; omega
  obtain ⟨b, hb⟩ := hbdd i₀ (slabOrigin d)
  have hmem_slab : slabOrigin d + (b - 1) • stdBasis i₀ ∈ slabSet d := by
    simpa [mem_slabSet, Pi.add_apply, Pi.smul_apply, stdBasis_apply, hi₀_ne.symm] using
      slabOrigin_mem_slabSet d
  have hmem_in : slabOrigin d + (b - 1) • stdBasis i₀ ∈ slabCluster d ω (slabOrigin d) := by
    rw [hslab]; exact hmem_slab
  have := hb (envClusterIn_subset_envCluster _ _ (slabSet d) ω _ hmem_in); omega

private lemma bddAbove_critSet (P : unitInterval → ℝ) :
    BddAbove {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, 0 < P ⟨p, hp⟩} :=
  ⟨1, fun _ ⟨hp, _⟩ ↦ hp.2⟩

private lemma zero_mem_halfOrthantCritSet (d : ℕ) :
    (0 : ℝ) ∈ {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
      0 < (halfOrthantProb d ⟨p, hp⟩).real (halfOrthantFullEvent d 0)} := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  have hmem : (fun _ : Fin d → ℤ ↦ false) ∈ halfOrthantFullEvent d 0 := by
    rw [mem_halfOrthantFullEvent, Set.eq_univ_iff_forall]; intro y
    suffices ∀ n : ℕ, ∀ z : Fin d → ℤ, intL1Norm z = n →
        z ∈ halfOrthantCluster (fun _ ↦ false) 0 from this (intL1Norm y) y rfl
    intro n; induction n with
    | zero =>
      intro z hz; rw [intL1Norm_eq_zero_iff] at hz; subst hz; exact self_mem_halfOrthantCluster _ 0
    | succ n ih =>
      intro z hz
      have hne : (0 : Fin d → ℤ) ≠ z := fun h ↦ by rw [← h, intL1Norm_zero] at hz; omega
      obtain ⟨j, hj⟩ : ∃ j : Fin d, (0 : Fin d → ℤ) j ≠ z j := by by_contra! h; exact hne (funext h)
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hdist : intL1Norm (z - stdBasis j) = n := by
          have h1 := intL1Dist_sub_stdBasis_step (y := 0) hlt
          simp [intL1Dist_zero_left] at h1; omega
        have hstep : halfOrthantStep (fun _ ↦ false) (z - stdBasis j) z := by
          have hs := halfOrthantStep_add_single (fun _ : Fin d → ℤ ↦ false) (z - stdBasis j) j
          rwa [← stdBasis_def, sub_add_cancel] at hs
        exact Relation.ReflTransGen.tail (ih _ hdist) hstep
      · have hdist : intL1Norm (z + stdBasis j) = n := by
          have h1 := intL1Dist_add_stdBasis_step (y := 0) hgt
          simp [intL1Dist_zero_left] at h1; omega
        have hstep : halfOrthantStep (fun _ ↦ false) (z + stdBasis j) z := by
          have hs := halfOrthantStep_sub_single (ω := fun _ : Fin d → ℤ ↦ false)
            (y := z + stdBasis j) rfl j
          rwa [← stdBasis_def, add_sub_cancel_right] at hs
        exact Relation.ReflTransGen.tail (ih _ hdist) hstep
  have hfull : halfOrthantProb d 0 (halfOrthantFullEvent d 0) = 1 := by
    rw [halfOrthantProb_def, bernoulliHomMeasure_zero,
      Measure.dirac_apply' _ (measurableSet_halfOrthantFullEvent d 0)]
    simp [Set.indicator_of_mem hmem]
  change 0 < (halfOrthantProb d 0).real (halfOrthantFullEvent d 0)
  rw [measureReal_def, hfull]; simp

private lemma slabProb_one_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    (halfOrthantProb (d + 1) 1).real (slabFullEvent d (slabOrigin d)) = 0 := by
  rw [measureReal_def, halfOrthantProb_def, bernoulliHomMeasure_one,
    Measure.dirac_apply' _ (measurableSet_slabFullEvent d (slabOrigin d))]
  have hnot : (fun _ : Fin (d + 1) → ℤ ↦ true) ∉ slabFullEvent d (slabOrigin d) := by
    intro hfull
    have hle_all : ∀ y ∈ slabCluster d (fun _ ↦ true) (slabOrigin d), slabOrigin d ≤ y := by
      intro y hy; induction hy with
      | refl => exact le_rfl
      | @tail u v _ hstep ih =>
        have hstep' := hstep.2.2; rw [envStep_def] at hstep'
        simp only [↓reduceIte, mem_posDirs] at hstep'; rcases hstep' with ⟨j, hj⟩
        have hv : v = u + stdBasis j := by
          ext r; have := congrFun hj r
          simp only [Pi.sub_apply, Pi.add_apply, stdBasis_def] at *; omega
        exact ih.trans (hv ▸ le_add_stdBasis u j)
    let i₀ : Fin (d + 1) := ⟨0, by omega⟩
    have hi₀_ne : i₀ ≠ Fin.last d := fun h ↦ by
      have := congrArg Fin.val h; simp [i₀] at this; omega
    have hmem : slabOrigin d - stdBasis i₀ ∈ slabSet d := by
      simpa [mem_slabSet, Pi.sub_apply, stdBasis_apply, hi₀_ne.symm] using slabOrigin_mem_slabSet d
    have hle := hle_all (slabOrigin d - stdBasis i₀) (by rw [hfull]; exact hmem) i₀
    simp at hle
  simp [Set.indicator_of_notMem hnot]

/-- **First inequality of `slabinequality`**: $p_c(d) \le p_c^{\{1, 2\}}(d)$ for every $d$. -/
theorem halfOrthantPc_le_slabPc (d : ℕ) : halfOrthantPc d ≤ slabPc d := by
  rw [halfOrthantPc_def, slabPc_def]
  refine csSup_le_csSup
    (bddAbove_critSet fun p ↦ (halfOrthantProb (d + 1) p).real (slabFullEvent d (slabOrigin d)))
    ⟨0, zero_mem_halfOrthantCritSet d⟩ ?_
  rintro p ⟨hp, hpos⟩
  exact ⟨hp, lt_of_lt_of_le hpos (halfOrthantProb_real_fullEvent_le_slabFullEvent d ⟨p, hp⟩)⟩

/-- **Second inequality of `slabinequality`**: $p_c^{\{1, 2\}}(d) \le p_c(d + 1)$ for $d \ge 1$. -/
theorem slabPc_le_halfOrthantPc_succ {d : ℕ} (hd : 1 ≤ d) :
    slabPc d ≤ halfOrthantPc (d + 1) := by
  rw [slabPc_def, halfOrthantPc_def]
  have hne : {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
      0 < (halfOrthantProb (d + 1) ⟨p, hp⟩).real (slabFullEvent d (slabOrigin d))}.Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    obtain ⟨hp0, hpos0⟩ := zero_mem_halfOrthantCritSet d
    exact lt_of_lt_of_le hpos0 (halfOrthantProb_real_fullEvent_le_slabFullEvent d ⟨0, hp0⟩)
  refine csSup_le_csSup
    (bddAbove_critSet fun p ↦ (halfOrthantProb (d + 1) p).real (halfOrthantFullEvent (d + 1) 0))
    hne ?_
  rintro p ⟨hp, hpos⟩
  have hp1 : p < 1 := by
    rcases lt_or_eq_of_le hp.2 with hlt | rfl
    · exact hlt
    · exfalso; have h0 := slabProb_one_eq_zero hd
      change 0 < (halfOrthantProb (d + 1) 1).real (slabFullEvent d (slabOrigin d)) at hpos
      linarith
  exact ⟨hp, lt_of_lt_of_le hpos (halfOrthantProb_real_slabFullEvent_le_fullEvent hd hp1)⟩

/-- Dimension monotonicity: $p_c(d) \le p_c(d + 1)$ for $d \ge 1$. -/
theorem halfOrthantPc_le_succ {d : ℕ} (hd : 1 ≤ d) : halfOrthantPc d ≤ halfOrthantPc (d + 1) :=
  (halfOrthantPc_le_slabPc d).trans (slabPc_le_halfOrthantPc_succ hd)

/-- Dimension monotonicity: $p_c(d_1) \le p_c(d_2)$ for $1 \le d_1 \le d_2$. -/
theorem halfOrthantPc_mono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    halfOrthantPc d₁ ≤ halfOrthantPc d₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (halfOrthantPc_le_succ (le_trans hd₁ hm))

end SlabInequalities

/-! ### Nontriviality of the Critical Point: $0 < p_c(d) < 1$ -/

section CriticalPointNontriviality

/-! #### Lower bound $p_c(d) > 0$ via 2D terrace Peierls walk -/

private def seDirVec : Fin 3 → Fin 2 → ℤ
  | ⟨0, _⟩ => -stdBasis 1
  | ⟨1, _⟩ => stdBasis 0 - stdBasis 1
  | ⟨2, _⟩ => stdBasis 0

private lemma seDirVec_diff_pos (a : Fin 3) : 1 ≤ seDirVec a 0 - seDirVec a 1 := by
  fin_cases a <;> decide

private def seWalk (start : Fin 2 → ℤ) {t : ℕ} (dirs : Fin t → Fin 3) :
    ∀ j : ℕ, j ≤ t → Fin 2 → ℤ
  | 0, _ => start
  | j + 1, hj => seWalk start dirs j (Nat.le_of_succ_le hj) + seDirVec (dirs ⟨j, hj⟩)

private lemma seWalk_injective (start : Fin 2 → ℤ) {t : ℕ} (dirs : Fin t → Fin 3) :
    Function.Injective (fun j : Fin (t + 1) ↦ seWalk start dirs j.1 (Nat.lt_succ_iff.mp j.2)) := by
  have hmono : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ ≤ t) (h₂ : j₂ ≤ t), j₁ < j₂ →
      seWalk start dirs j₁ h₁ 0 - seWalk start dirs j₁ h₁ 1 <
        seWalk start dirs j₂ h₂ 0 - seWalk start dirs j₂ h₂ 1 := by
    intro j₁ j₂ h₁ h₂ hlt; induction j₂ with
    | zero => omega
    | succ j₂ ih =>
      have hd := seDirVec_diff_pos (dirs ⟨j₂, h₂⟩)
      have hstep : seWalk start dirs j₂ (Nat.le_of_succ_le h₂) 0 -
          seWalk start dirs j₂ (Nat.le_of_succ_le h₂) 1 <
          seWalk start dirs (j₂ + 1) h₂ 0 - seWalk start dirs (j₂ + 1) h₂ 1 := by
        simp only [seWalk, Pi.add_apply]; omega
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
      · exact (ih (Nat.le_of_succ_le h₂) hlt').trans hstep
      · exact hstep
  intro j₁ j₂ hEq; dsimp only at hEq; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := hmono (Nat.lt_succ_iff.mp j₁.2) (Nat.lt_succ_iff.mp j₂.2) hlt
    rw [hEq] at this; exact lt_irrefl _ this
  · have := hmono (Nat.lt_succ_iff.mp j₂.2) (Nat.lt_succ_iff.mp j₁.2) hgt
    rw [hEq] at this; exact lt_irrefl _ this

private noncomputable def terraceSeStep (Λ : Set (Fin 2 → ℤ)) (w : Fin 2 → ℤ) : Fin 3 := by
  classical
  exact if w - stdBasis 1 ∈ upperClosureZ Λ then ⟨0, by decide⟩
    else if w + stdBasis 0 - stdBasis 1 ∈ upperClosureZ Λ then ⟨1, by decide⟩
    else ⟨2, by decide⟩

private lemma terraceSeStep_mem {Λ : Set (Fin 2 → ℤ)} (hΛ : IsTerrace Λ) {w : Fin 2 → ℤ}
    (hw : w ∈ Λ) : w + seDirVec (terraceSeStep Λ w) ∈ Λ := by
  classical unfold terraceSeStep; split_ifs with h0 h1
  · rw [show w + seDirVec ⟨0, by decide⟩ = w - stdBasis 1 by simp [seDirVec, sub_eq_add_neg]]
    exact hΛ.Icc_subset_of_mem_upperClosureZ_of_mem h0 hw ⟨le_rfl, sub_stdBasis_le w 1⟩
  · rw [show w + seDirVec ⟨1, by decide⟩ = w + stdBasis 0 - stdBasis 1 by
      simp [seDirVec, sub_eq_add_neg, add_assoc]]
    refine hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr ⟨h1, 0, ?_⟩
    rwa [show w + stdBasis 0 - stdBasis 1 - stdBasis 0 = w - stdBasis 1 by abel]
  · exact hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr
      ⟨isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) w (subset_upperClosureZ Λ hw) _
        (le_add_stdBasis w 0), 1, h1⟩

private noncomputable def terraceSeSeq (Λ : Set (Fin 2 → ℤ)) (z₀ : Fin 2 → ℤ) : ℕ → Fin 2 → ℤ
  | 0 => z₀
  | n + 1 => terraceSeSeq Λ z₀ n + seDirVec (terraceSeStep Λ (terraceSeSeq Λ z₀ n))

private lemma terraceSeSeq_mem {Λ : Set (Fin 2 → ℤ)} (hΛ : IsTerrace Λ) {z₀ : Fin 2 → ℤ}
    (hz₀ : z₀ ∈ Λ) (n : ℕ) : terraceSeSeq Λ z₀ n ∈ Λ := by
  induction n with | zero => exact hz₀ | succ n ih => exact terraceSeStep_mem hΛ ih

private lemma exists_seWalk_in_omega1_of_isGoodSet {ω : SiteConfig 2}
    (hgood : IsGoodSet (halfOrthantCluster ω 0)) :
    ∃ (t : ℕ) (k : Fin (t + 1)) (dirs : Fin t → Fin 3),
      ∀ j : Fin (t + 1),
        ω (seWalk (-(k.1 : ℤ) • stdBasis 0) dirs j.1 (Nat.lt_succ_iff.mp j.2)) = true := by
  classical
  let C := halfOrthantCluster ω 0; let Λ := terraceOf C
  have hΛ : IsTerrace Λ := ⟨C, hgood, rfl⟩
  have hΛ_sub : Λ ⊆ omega1 ω := fun z hz ↦ by
    obtain ⟨hzC, j, hsub⟩ := (mem_terraceOf_iff_of_isGoodSet hgood).mp hz
    rw [mem_omega1]; by_contra hnot
    have hf : ω z = false := by cases h : ω z <;> simp_all
    exact hsub (Relation.ReflTransGen.tail hzC (halfOrthantStep_sub_single hf j))
  have hle0 : leastCoordIn C 0 0 ≤ 0 :=
    leastCoordIn_le (hgood.isBddBelowZ 0 0) (by simpa using self_mem_halfOrthantCluster ω 0)
  let kNat : ℕ := (-leastCoordIn C 0 0).toNat
  let z₀ : Fin 2 → ℤ := (-(kNat : ℤ)) • stdBasis 0
  have hz₀_mem : z₀ ∈ Λ := by
    have hEq : terraceMap C 0 0 = z₀ := by
      rw [terraceMap_def, zero_add, show leastCoordIn C 0 0 = -(kNat : ℤ) by omega]
    exact hEq ▸ ⟨0, 0, rfl⟩
  have hex : ∃ t : ℕ, 0 ≤ terraceSeSeq Λ z₀ t 0 := by
    by_contra! hall
    have hmono : Monotone (fun n ↦ terraceSeSeq Λ z₀ n 0) := monotone_nat_of_le_succ fun n ↦ by
      change terraceSeSeq Λ z₀ n 0 ≤
        (terraceSeSeq Λ z₀ n + seDirVec (terraceSeStep Λ (terraceSeSeq Λ z₀ n))) 0
      generalize terraceSeStep Λ (terraceSeSeq Λ z₀ n) = a; fin_cases a <;> simp [seDirVec]
    let hmin_ex : ∃ m n : ℕ, (-terraceSeSeq Λ z₀ n 0).toNat = m :=
      ⟨(-terraceSeSeq Λ z₀ 0 0).toNat, 0, rfl⟩
    obtain ⟨N, hN_eq⟩ := Nat.find_spec hmin_ex
    have hN : ∀ n ≥ N, terraceSeSeq Λ z₀ n 0 = terraceSeSeq Λ z₀ N 0 := fun n hn ↦ by
      have h1 : terraceSeSeq Λ z₀ N 0 ≤ terraceSeSeq Λ z₀ n 0 := hmono hn
      have h2 : Nat.find hmin_ex ≤ (-terraceSeSeq Λ z₀ n 0).toNat := Nat.find_min' hmin_ex ⟨n, rfl⟩
      have h3 := hall N; have h4 := hall n; omega
    have hstep_neg : ∀ r : ℕ, terraceSeSeq Λ z₀ (N + r) =
        terraceSeSeq Λ z₀ N - (r : ℤ) • stdBasis 1 := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ihr =>
        have hEq0 : terraceSeSeq Λ z₀ (N + r + 1) 0 = terraceSeSeq Λ z₀ (N + r) 0 := by
          rw [hN (N + r + 1) (by omega), hN (N + r) (by omega)]
        have hdir0 : terraceSeStep Λ (terraceSeSeq Λ z₀ (N + r)) = ⟨0, by decide⟩ := by
          have ha : seDirVec (terraceSeStep Λ (terraceSeSeq Λ z₀ (N + r))) 0 = 0 := by
            simp only [terraceSeSeq, Pi.add_apply] at hEq0; omega
          generalize terraceSeStep Λ (terraceSeSeq Λ z₀ (N + r)) = a at ha ⊢
          fin_cases a <;> simp [seDirVec] at ha ⊢
        rw [Nat.add_succ, terraceSeSeq, hdir0, ihr]
        ext j; fin_cases j <;> [simp [seDirVec]; (simp [seDirVec]; ring)]
    obtain ⟨b, hb⟩ := hΛ.isBddBelowZ 1 (terraceSeSeq Λ z₀ N)
    let r : ℕ := (max 0 (-b + 1)).toNat
    have hmem : terraceSeSeq Λ z₀ N + (-(r : ℤ)) • stdBasis 1 ∈ Λ := by
      have := terraceSeSeq_mem hΛ hz₀_mem (N + r)
      rw [hstep_neg r] at this; simpa [neg_smul, sub_eq_add_neg] using this
    have := hb hmem; omega
  let t : ℕ := Nat.find hex
  have hcoord_le : ∀ n : ℕ, terraceSeSeq Λ z₀ n 0 ≤ -(kNat : ℤ) + n := fun n ↦ by
    induction n with
    | zero => simp [terraceSeSeq, z₀]
    | succ n ih =>
      have hstep : seDirVec (terraceSeStep Λ (terraceSeSeq Λ z₀ n)) 0 ≤ 1 := by
        generalize terraceSeStep Λ _ = a; fin_cases a <;> decide
      simp only [terraceSeSeq, Pi.add_apply]; push_cast; omega
  have ht_nonneg : 0 ≤ terraceSeSeq Λ z₀ t 0 := Nat.find_spec hex
  have ht_le := hcoord_le t
  let dirs : Fin t → Fin 3 := fun j ↦ terraceSeStep Λ (terraceSeSeq Λ z₀ j.1)
  have hwalk_eq : ∀ (j : ℕ) (hj : j ≤ t), seWalk z₀ dirs j hj = terraceSeSeq Λ z₀ j := fun j ↦ by
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; simp only [seWalk, terraceSeSeq, dirs, ih (Nat.le_of_succ_le hj)]
  refine ⟨t, ⟨kNat, Nat.lt_succ_of_le (by omega)⟩, dirs, fun j ↦ ?_⟩
  change ω (seWalk z₀ dirs j.1 (Nat.lt_succ_iff.mp j.2)) = true
  rw [hwalk_eq j.1 (Nat.lt_succ_iff.mp j.2)]
  exact hΛ_sub (terraceSeSeq_mem hΛ hz₀_mem j.1)

/-- In dimension $2$, at $p = 1/12$ the full-cluster event has strictly positive probability, so
$1/12 \le p_c(2)$. -/
theorem one_twelfth_le_halfOrthantPc_two : (1 / 12 : ℝ) ≤ halfOrthantPc 2 := by
  let p0 : unitInterval := ⟨1 / 12, by norm_num, by norm_num⟩
  have hp0_pos : 0 < (p0 : ℝ) := by norm_num [p0]
  have hp0_lt : (p0 : ℝ) < 1 := by norm_num [p0]
  let E : Set (SiteConfig 2) :=
    ⋃ (t : ℕ) (k : Fin (t + 1)) (dirs : Fin t → Fin 3),
      {ω : SiteConfig 2 | ∀ j : Fin (t + 1),
        ω (seWalk (-(k.1 : ℤ) • stdBasis 0) dirs j.1 (Nat.lt_succ_iff.mp j.2)) = true}
  have hae_sub : ∀ᵐ ω ∂halfOrthantProb 2 p0, ω ∈ (halfOrthantFullEvent 2 0)ᶜ → ω ∈ E := by
    have h01 := ae_halfOrthantCluster_eq_univ_iff_not_isBddBelowZ (d := 2) (by omega)
      hp0_lt hp0_lt 0
    rw [disturbedProb_diag] at h01
    filter_upwards [h01, ae_exists_add_axis_mem_halfOrthantCluster hp0_pos hp0_lt] with
      ω hiff hnw hnotfull
    have hbdd : IsBddBelowZ (halfOrthantCluster ω 0) := by
      by_contra hunbdd; exact hnotfull (hiff.mpr hunbdd)
    have hsat : IsSaturated (halfOrthantCluster ω 0) := fun y i ↦ by
      obtain ⟨k, hk, _⟩ := hnw 0 y i; exact ⟨k, hk⟩
    have hsolid : IsSolidAbove (halfOrthantCluster ω 0) :=
      isSolidAbove_iff.mpr fun _ hz _ hle ↦ halfOrthantCluster_solidAbove ω hz hle
    obtain ⟨t, k, dirs, hwalk⟩ := exists_seWalk_in_omega1_of_isGoodSet ⟨hsat, hsolid, hbdd⟩
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨dirs, hwalk⟩⟩⟩
  have hp0_eq : (toNNReal p0 : ℝ≥0∞) = (12 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_nnreal_eq, coe_toNNReal]; simp only [p0, one_div]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12)]; norm_num
  have hE_le : halfOrthantProb 2 p0 E ≤ 1 / 6 := by
    have h6p : (6 : ℝ≥0∞) * (toNNReal p0 : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
      rw [hp0_eq, show (12 : ℝ≥0∞) = 6 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have hsucc_le : ∀ t : ℕ, t + 1 ≤ 2 ^ t := fun t ↦ by
      induction t with | zero => simp | succ t ih => rw [pow_succ]; omega
    calc
      halfOrthantProb 2 p0 E
        ≤ ∑' t : ℕ, ∑ k : Fin (t + 1), ∑ dirs : Fin t → Fin 3,
            halfOrthantProb 2 p0 {ω : SiteConfig 2 | ∀ j : Fin (t + 1),
              ω (seWalk (-(k.1 : ℤ) • stdBasis 0) dirs j.1 (Nat.lt_succ_iff.mp j.2)) = true} :=
          (measure_iUnion_le _).trans (tsum_le_tsum fun t ↦
            (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ ↦
              measure_iUnion_fintype_le _ _))
      _ = ∑' t : ℕ, ((t + 1 : ℕ) : ℝ≥0∞) * (3 : ℝ≥0∞) ^ t * (toNNReal p0 : ℝ≥0∞) ^ (t + 1) := by
          refine tsum_congr fun t ↦ ?_
          have hterm : ∀ (k : Fin (t + 1)) (dirs : Fin t → Fin 3),
              halfOrthantProb 2 p0 {ω : SiteConfig 2 | ∀ j : Fin (t + 1),
                ω (seWalk (-(k.1 : ℤ) • stdBasis 0) dirs j.1 (Nat.lt_succ_iff.mp j.2)) = true} =
              (toNNReal p0 : ℝ≥0∞) ^ (t + 1) := fun k dirs ↦
            bernoulliHomMeasure_all_true_fin p0 _ (seWalk_injective _ dirs)
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
      _ ≤ ∑' t : ℕ, (toNNReal p0 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t := by
          refine tsum_le_tsum fun t ↦ ?_
          have hcast : ((t + 1 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ t := by exact_mod_cast hsucc_le t
          calc
            ((t + 1 : ℕ) : ℝ≥0∞) * (3 : ℝ≥0∞) ^ t * (toNNReal p0 : ℝ≥0∞) ^ (t + 1)
              ≤ (2 : ℝ≥0∞) ^ t * (3 : ℝ≥0∞) ^ t * (toNNReal p0 : ℝ≥0∞) ^ (t + 1) := by gcongr
            _ = (toNNReal p0 : ℝ≥0∞) * ((6 : ℝ≥0∞) * (toNNReal p0 : ℝ≥0∞)) ^ t := by
                rw [pow_succ', mul_pow, show (6 : ℝ≥0∞) = 2 * 3 by norm_num, mul_pow]; ring
            _ = (toNNReal p0 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t := by rw [h6p]
      _ = 1 / 6 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, hp0_eq, one_div,
            show (12 : ℝ≥0∞) = 6 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hfull_pos : 0 < (halfOrthantProb 2 p0).real (halfOrthantFullEvent 2 0) := by
    have hcr : (halfOrthantProb 2 p0).real (halfOrthantFullEvent 2 0)ᶜ ≤ 1 / 6 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono (by norm_num) ((measure_mono_ae hae_sub).trans hE_le)).trans_eq
        (by norm_num)
    rw [probReal_compl_eq_one_sub (measurableSet_halfOrthantFullEvent 2 0)] at hcr; linarith
  rw [halfOrthantPc_def]
  exact le_csSup
    (bddAbove_critSet fun p ↦ (halfOrthantProb 2 p).real (halfOrthantFullEvent 2 0))
    ⟨p0.2, hfull_pos⟩

/-- **Positivity of the critical point**: $0 < p_c(d)$ for every dimension $d \ge 2$. -/
theorem halfOrthantPc_pos {d : ℕ} (hd : 2 ≤ d) : 0 < halfOrthantPc d :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 12)
    (one_twelfth_le_halfOrthantPc_two.trans (halfOrthantPc_mono (by omega) hd))

/-! #### Upper bound $p_c(d) < 1$ via dual backward-blocking Peierls walk -/

private def dualStep {d : ℕ} (ω : SiteConfig d) (x y : Fin d → ℤ) : Prop :=
  (∃ i : Fin d, y = x - stdBasis i) ∨ (∃ i : Fin d, y = x + stdBasis i ∧ ω y = false)

private def dualCluster {d : ℕ} (ω : SiteConfig d) (b₀ : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {y | Relation.ReflTransGen (dualStep ω) b₀ y}

private lemma halfOrthantCluster_subset_compl_dualCluster {d : ℕ} {ω : SiteConfig d}
    {b₀ : Fin d → ℤ} (h0 : (0 : Fin d → ℤ) ∉ dualCluster ω b₀) :
    halfOrthantCluster ω 0 ⊆ (dualCluster ω b₀)ᶜ := by
  intro y hy; induction hy with
  | refl => exact h0
  | @tail u v _ hstep ih =>
    intro hvB; have hstep' : halfOrthantStep ω u v := hstep
    rw [halfOrthantStep_def, envStep_def] at hstep'
    cases hωu : ω u
    · rw [hωu] at hstep'
      simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs, mem_posDirs, mem_negDirs] at hstep'
      rcases hstep' with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hu : u = v - stdBasis i := by
          have hv : v = u + stdBasis i := by
            ext r; have := congrFun hi r; simp [stdBasis_def] at *; omega
          rw [hv, add_sub_cancel_right]
        exact ih (Relation.ReflTransGen.tail hvB (Or.inl ⟨i, hu⟩))
      · have hu : u = v + stdBasis i := by
          have hv : v = u - stdBasis i := by
            ext r; have := congrFun hi r; simp [stdBasis_def] at *; omega
          rw [hv, sub_add_cancel]
        exact ih (Relation.ReflTransGen.tail hvB (Or.inr ⟨i, hu, hωu⟩))
    · rw [hωu] at hstep'; simp only [↓reduceIte, mem_posDirs] at hstep'
      rcases hstep' with ⟨i, hi⟩
      have hu : u = v - stdBasis i := by
        have hv : v = u + stdBasis i := by
          ext r; have := congrFun hi r; simp [stdBasis_def] at *; omega
        rw [hv, add_sub_cancel_right]
      exact ih (Relation.ReflTransGen.tail hvB (Or.inl ⟨i, hu⟩))

private def coordSum {d : ℕ} (x : Fin d → ℤ) : ℤ := ∑ i : Fin d, x i

private lemma coordSum_add_sub_stdBasis {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    coordSum (x + stdBasis i) = coordSum x + 1 ∧ coordSum (x - stdBasis i) = coordSum x - 1 := by
  constructor <;> [simp only [coordSum, Pi.add_apply, Finset.sum_add_distrib, stdBasis_apply];
    simp only [coordSum, Pi.sub_apply, Finset.sum_sub_distrib, stdBasis_apply]] <;>
    rw [Finset.sum_ite_eq' Finset.univ i (fun _ ↦ (1 : ℤ))] <;> simp

private def upVertices {d : ℕ} : ∀ {u v : Fin d → ℤ}, (intLatticeGraph d).Walk u v →
    List (Fin d → ℤ)
  | _, _, .nil => []
  | u, _, .cons (v := w) _ q =>
      if coordSum w = coordSum u + 1 then w :: upVertices q else upVertices q

private lemma upVertices_subset_support_tail {d : ℕ} {u v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) : ∀ x ∈ upVertices p, x ∈ p.support.tail := by
  induction p with
  | nil => simp [upVertices]
  | @cons a b c hadj q ih =>
    intro x hx; simp only [Walk.support_cons, List.tail_cons]; unfold upVertices at hx
    split_ifs at hx with h
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Walk.start_mem_support q
      · exact List.mem_of_mem_tail (ih x hx')
    · exact List.mem_of_mem_tail (ih x hx)

private lemma upVertices_nodup_of_isPath {d : ℕ} {u v : Fin d → ℤ}
    {p : (intLatticeGraph d).Walk u v} (hp : p.IsPath) : (upVertices p).Nodup := by
  induction p with
  | nil => simp [upVertices]
  | @cons a b c hadj q ih =>
    have hq_path : q.IsPath := hp.of_cons
    unfold upVertices; split_ifs with h
    · refine List.nodup_cons.mpr ⟨fun hb ↦ ?_, ih hq_path⟩
      have hq_supp := hq_path.support_nodup
      cases q with
      | nil => simp [upVertices] at hb
      | cons _ q' =>
        rw [Walk.support_cons] at hq_supp
        exact (List.nodup_cons.mp hq_supp).1 (upVertices_subset_support_tail _ _ hb)
    · exact ih hq_path

private lemma two_mul_upVertices_length {d : ℕ} {u v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) :
    2 * ((upVertices p).length : ℤ) = (p.length : ℤ) + (coordSum v - coordSum u) := by
  induction p with
  | nil => simp [upVertices]
  | @cons a b c hadj q ih =>
    obtain ⟨i, hplus | hminus⟩ := intLatticeGraph_adj_iff_exists_stdBasis.mp hadj
    · have hsum : coordSum b = coordSum a + 1 := by
        rw [hplus, (coordSum_add_sub_stdBasis a i).1]
      simp only [upVertices, hsum, ↓reduceIte, List.length_cons, Walk.length_cons]
      push_cast; linarith
    · have hsum : coordSum b = coordSum a - 1 := by
        rw [hminus, (coordSum_add_sub_stdBasis a i).2]
      have hne : coordSum b ≠ coordSum a + 1 := by omega
      simp only [upVertices, hne, ↓reduceIte, Walk.length_cons]; push_cast; linarith

private def walkDualValid {d : ℕ} (ω : SiteConfig d) :
    ∀ {u v : Fin d → ℤ}, (intLatticeGraph d).Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := w) _ q => dualStep ω u w ∧ walkDualValid ω q

private lemma walkDualValid_of_mem_dualCluster {d : ℕ} {ω : SiteConfig d} {u v : Fin d → ℤ}
    (h : v ∈ dualCluster ω u) : ∃ p : (intLatticeGraph d).Walk u v, walkDualValid ω p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil, trivial⟩
  | @head a b hstep _ ih =>
    obtain ⟨q, hq⟩ := ih
    have hadj : (intLatticeGraph d).Adj a b := by
      rw [intLatticeGraph_adj_iff_exists_stdBasis]
      rcases hstep with ⟨i, rfl⟩ | ⟨i, rfl, _⟩ <;> [exact ⟨i, Or.inr rfl⟩; exact ⟨i, Or.inl rfl⟩]
    exact ⟨.cons hadj q, hstep, hq⟩

private lemma walkDualValid_dropUntil {d : ℕ} {ω : SiteConfig d} {u v w : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) (hp : walkDualValid ω p) (hw : w ∈ p.support) :
    walkDualValid ω (p.dropUntil w hw) := by
  induction p with
  | @nil a => have heq : w = a := by simpa using hw
              subst heq; rw [Walk.dropUntil_first]; exact trivial
  | @cons a b c hadj q ih =>
    unfold Walk.dropUntil; split_ifs with haw
    · subst haw; exact hp
    · exact ih hp.2 (by simpa [Ne.symm haw] using hw)

private lemma walkDualValid_bypass {d : ℕ} {ω : SiteConfig d} {u v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) (hp : walkDualValid ω p) :
    walkDualValid ω p.bypass := by
  induction p with
  | nil => exact trivial
  | @cons a b c hadj q ih =>
    simp only [Walk.bypass]; split_ifs with ha
    · exact walkDualValid_dropUntil q.bypass (ih hp.2) ha
    · exact ⟨hp.1, ih hp.2⟩

private lemma omega_false_on_upVertices {d : ℕ} {ω : SiteConfig d} {u v : Fin d → ℤ}
    {p : (intLatticeGraph d).Walk u v} (hp : walkDualValid ω p) :
    ∀ x ∈ upVertices p, ω x = false := by
  induction p with
  | nil => simp [upVertices]
  | @cons a b c hadj q ih =>
    intro x hx; unfold upVertices at hx; split_ifs at hx with hsum
    · rcases List.mem_cons.mp hx with rfl | hx'
      · rcases hp.1 with ⟨i, rfl⟩ | ⟨i, rfl, hfalse⟩
        · have := (coordSum_add_sub_stdBasis a i).2; omega
        · exact hfalse
      · exact ih hp.2 x hx'
    · exact ih hp.2 x hx

/-- **Strict upper bound on the critical point**: for every $d \ge 1$,
$p_c(d) \le 1 - 1 / (8 d^2) < 1$. -/
theorem halfOrthantPc_lt_one {d : ℕ} (hd : 1 ≤ d) : halfOrthantPc d < 1 := by
  let qVal : ℝ := 1 / (8 * (d : ℝ) ^ 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hq_pos : 0 < qVal := by positivity
  have hq_le : qVal ≤ 1 / 8 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  let p0 : unitInterval := ⟨1 - qVal, by linarith, by linarith⟩
  have hp0_lt_one : (p0 : ℝ) < 1 := by simp [p0]; linarith
  let b₀ : Fin d → ℤ := -stdBasis ⟨0, by omega⟩
  have hb₀_sum : coordSum b₀ = -1 := by simp [b₀, coordSum]
  let E : Set (SiteConfig d) :=
    ⋃ (k : ℕ) (w : Σ v : Fin d → ℤ, (intLatticeGraph d).Walk b₀ v)
      (_ : w ∈ (intLatticeGraph d).finsetRootedWalkLength (2 * k + 1) b₀)
      (_ : (upVertices w.2).Nodup ∧ (upVertices w.2).length = k + 1),
      {ω : SiteConfig d | ∀ x ∈ upVertices w.2, ω x = false}
  have hsub_E : {ω : SiteConfig d | (0 : Fin d → ℤ) ∈ dualCluster ω b₀} ⊆ E := by
    intro ω h0; obtain ⟨p, hp_val⟩ := walkDualValid_of_mem_dualCluster h0; let q := p.bypass
    have hq_len := two_mul_upVertices_length q
    have hsum0 : coordSum (0 : Fin d → ℤ) = 0 := by simp [coordSum]
    rw [hsum0, hb₀_sum] at hq_len
    let k : ℕ := (upVertices q).length - 1
    have hu_eq : (upVertices q).length = k + 1 := by omega
    have hlen_eq : q.length = 2 * k + 1 := by omega
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨0, q⟩,
      Set.mem_iUnion.mpr ⟨mem_finsetRootedWalkLength.mpr hlen_eq,
        Set.mem_iUnion.mpr ⟨⟨upVertices_nodup_of_isPath p.bypass_isPath, hu_eq⟩,
          omega_false_on_upVertices (walkDualValid_bypass p hp_val)⟩⟩⟩⟩
  have hsymm_eq : (toNNReal (unitInterval.symm p0) : ℝ≥0∞) = ENNReal.ofReal qVal := by
    rw [ENNReal.coe_nnreal_eq, coe_toNNReal, unitInterval.coe_symm_eq]; simp [p0]
  have hterm_le : ∀ k : ℕ,
      halfOrthantProb d p0
        (⋃ (w : Σ v : Fin d → ℤ, (intLatticeGraph d).Walk b₀ v)
          (_ : w ∈ (intLatticeGraph d).finsetRootedWalkLength (2 * k + 1) b₀)
          (_ : (upVertices w.2).Nodup ∧ (upVertices w.2).length = k + 1),
          {ω : SiteConfig d | ∀ x ∈ upVertices w.2, ω x = false}) ≤
      ((2 * d : ℕ) : ℝ≥0∞) ^ (2 * k + 1) * (ENNReal.ofReal qVal) ^ (k + 1) := fun k ↦ by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      ∑ w ∈ (intLatticeGraph d).finsetRootedWalkLength (2 * k + 1) b₀,
          halfOrthantProb d p0
            (⋃ (_ : (upVertices w.2).Nodup ∧ (upVertices w.2).length = k + 1),
              {ω : SiteConfig d | ∀ x ∈ upVertices w.2, ω x = false})
        ≤ ∑ _w ∈ (intLatticeGraph d).finsetRootedWalkLength (2 * k + 1) b₀,
            (ENNReal.ofReal qVal) ^ (k + 1) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          by_cases hw : (upVertices w.2).Nodup ∧ (upVertices w.2).length = k + 1
          · rw [show (⋃ (_ : (upVertices w.2).Nodup ∧ (upVertices w.2).length = k + 1),
                {ω : SiteConfig d | ∀ x ∈ upVertices w.2, ω x = false}) =
                {ω : SiteConfig d | ∀ x ∈ upVertices w.2, ω x = false} by ext; simp [hw]]
            let f : Fin (k + 1) → Fin d → ℤ := fun j ↦ (upVertices w.2).get (j.cast hw.2.symm)
            have hf_inj : Function.Injective f := fun j₁ j₂ hEq ↦ Fin.ext
              (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hw.1) hEq))
            have hset : {ω : SiteConfig d | ∀ x ∈ upVertices w.2, ω x = false} =
                {ω : SiteConfig d | ∀ j : Fin (k + 1), ω (f j) = false} := by
              ext ω; simp only [Set.mem_ofPred_eq]
              refine ⟨fun h j ↦ h _ (List.get_mem _ _), fun h x hx ↦ ?_⟩
              obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hx; exact h (idx.cast hw.2)
            rw [hset, bernoulliHomMeasure_all_false_fin p0 f hf_inj, hsymm_eq]
          · simp [hw]
      _ = (((intLatticeGraph d).finsetRootedWalkLength (2 * k + 1) b₀).card : ℝ≥0∞) *
            (ENNReal.ofReal qVal) ^ (k + 1) := by simp
      _ ≤ ((2 * d : ℕ) : ℝ≥0∞) ^ (2 * k + 1) * (ENNReal.ofReal qVal) ^ (k + 1) := by
          gcongr; exact_mod_cast card_finsetRootedWalkLength_intLatticeGraph_le d (2 * k + 1) b₀
  have hE_le : halfOrthantProb d p0 E ≤ 1 / 2 := by
    have h2d_eq : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (d : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    have hmul_half : (((2 * d : ℕ) : ℝ≥0∞) ^ 2) * ENNReal.ofReal qVal = (2⁻¹ : ℝ≥0∞) := by
      have hr : (2 * (d : ℝ)) ^ 2 * qVal = (2 : ℝ)⁻¹ := by
        simp only [qVal]; field_simp [hd_pos.ne']; ring
      rw [h2d_eq, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), hr,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2d_inv : (((2 * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal qVal) ≤ (4 : ℝ≥0∞)⁻¹ := by
      rw [h2d_eq, ← ENNReal.ofReal_mul (by positivity),
        show (2 * (d : ℝ)) * qVal = 1 / (4 * (d : ℝ)) by
          simp only [qVal]; field_simp [hd_pos.ne']; ring,
        show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num]
      exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by norm_num) (by linarith))
    calc
      halfOrthantProb d p0 E
        ≤ ∑' k : ℕ, ((2 * d : ℕ) : ℝ≥0∞) ^ (2 * k + 1) * (ENNReal.ofReal qVal) ^ (k + 1) :=
          (measure_iUnion_le _).trans (tsum_le_tsum hterm_le)
      _ = (((2 * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal qVal) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ ?_
          rw [pow_succ, pow_mul, pow_succ, ← hmul_half, mul_pow]; ring
      _ = (((2 * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal qVal) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ ≤ (4 : ℝ≥0∞)⁻¹ * 2 := by gcongr
      _ = 1 / 2 := by
          rw [one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hfull_sub : halfOrthantFullEvent d 0 ⊆
      {ω : SiteConfig d | (0 : Fin d → ℤ) ∈ dualCluster ω b₀} := fun ω hfull ↦ by
    by_contra hnot
    have hsub := halfOrthantCluster_subset_compl_dualCluster hnot
    rw [hfull] at hsub; exact hsub (Set.mem_univ b₀) Relation.ReflTransGen.refl
  have hfull_le : halfOrthantProb d p0 (halfOrthantFullEvent d 0) ≤ 1 / 2 :=
    (measure_mono (hfull_sub.trans hsub_E)).trans hE_le
  have hfull_zero : halfOrthantProb d p0 (halfOrthantFullEvent d 0) = 0 := by
    rcases halfOrthantProb_fullEvent_eq_zero_or_one hd p0 0 with h0 | h1
    · exact h0
    · exfalso; rw [h1] at hfull_le; exact not_lt_of_ge hfull_le (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
  have hpc_le : halfOrthantPc d ≤ (p0 : ℝ) := by
    rw [halfOrthantPc_def]; refine csSup_le ⟨0, zero_mem_halfOrthantCritSet d⟩ ?_
    rintro p ⟨hp, hpos⟩; by_contra! hgt
    have hle := halfOrthantProb_real_fullEvent_anti (0 : Fin d → ℤ)
      (show p0 ≤ ⟨p, hp⟩ from le_of_lt hgt)
    have h0r : (halfOrthantProb d p0).real (halfOrthantFullEvent d 0) = 0 := by
      rw [measureReal_def, hfull_zero, ENNReal.toReal_zero]
    linarith
  exact lt_of_le_of_lt hpc_le hp0_lt_one

end CriticalPointNontriviality

/-! ### Phase Transition Theorem (`thm:phasetransition`) -/

section PhaseTransition

/-- For any $p \in [0, 1]$ strictly below $p_c(d)$ ($d \ge 1$), $\mathcal{C}_o(\omega) =
\mathbb{Z}^d$ almost surely. -/
theorem ae_halfOrthantCluster_eq_univ_of_lt_pc {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp : (p : ℝ) < halfOrthantPc d) :
    ∀ᵐ ω ∂halfOrthantProb d p, halfOrthantCluster ω 0 = Set.univ := by
  rw [halfOrthantPc_def] at hp
  obtain ⟨r, ⟨hr, hr_pos⟩, hpr⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_halfOrthantCritSet d⟩ hp
  have hpos : 0 < (halfOrthantProb d p).real (halfOrthantFullEvent d 0) :=
    lt_of_lt_of_le hr_pos
      (halfOrthantProb_real_fullEvent_anti 0 (show p ≤ ⟨r, hr⟩ from le_of_lt hpr))
  have h1 : halfOrthantProb d p (halfOrthantFullEvent d 0) = 1 := by
    rcases halfOrthantProb_fullEvent_eq_zero_or_one hd p 0 with h0 | h1
    · exfalso; rw [measureReal_def, h0] at hpos; simp at hpos
    · exact h1
  rw [ae_iff]
  have hcompl : {ω : SiteConfig d | ¬ halfOrthantCluster ω 0 = Set.univ} =
      (halfOrthantFullEvent d 0)ᶜ := rfl
  rw [hcompl, prob_compl_eq_zero_iff (measurableSet_halfOrthantFullEvent d 0)]
  exact h1

/-- For any $p \in (p_c(d), 1]$, $\mathbb{P}_p(\mathcal{C}_o = \mathbb{Z}^d) = 0$. -/
theorem halfOrthantProb_fullEvent_eq_zero_of_pc_lt {d : ℕ} {p : unitInterval}
    (hp : halfOrthantPc d < (p : ℝ)) :
    halfOrthantProb d p (halfOrthantFullEvent d 0) = 0 := by
  have hreal0 : (halfOrthantProb d p).real (halfOrthantFullEvent d 0) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    by_contra! hpos
    have hle : (p : ℝ) ≤ halfOrthantPc d :=
      le_csSup (bddAbove_critSet fun q ↦ (halfOrthantProb d q).real (halfOrthantFullEvent d 0))
        ⟨p.2, hpos⟩
    linarith
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
  exact hreal0.resolve_right (measure_ne_top _ _)

/-- Helper: whenever $C$ is good, every line-infimum coordinate $L_x^{(i)}$ is finite and
$C = (\bigcup_x \{x + L_x^{(i)} e_i\})_{\{+i\}}$. -/
theorem infLineCoord_finite_and_cluster_eq_of_isGoodSet {d : ℕ} {C : Set (Fin d → ℤ)}
    (hC : IsGoodSet C) (i : Fin d) :
    (∀ x : Fin d → ℤ, infLineCoord C x i ≠ ⊤ ∧ infLineCoord C x i ≠ ⊥) ∧
    C = ⋃ x : Fin d → ℤ, {y | ∃ k : ℕ, y = x + (leastCoordIn C x i + (k : ℤ)) • stdBasis i} := by
  refine ⟨fun x ↦ ⟨(infLineCoord_ne_top_iff C x i).mpr (hC.isSaturated x i),
      (infLineCoord_ne_bot_iff C x i).mpr (hC.isBddBelowZ i x)⟩, ?_⟩
  ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ⟨y, (-leastCoordIn C y i).toNat, ?_⟩, fun ⟨x, k, hk⟩ ↦ ?_⟩
  · have hle : leastCoordIn C y i ≤ 0 :=
      leastCoordIn_le (hC.isBddBelowZ i y) (by simpa using hy)
    rw [show leastCoordIn C y i + ((-leastCoordIn C y i).toNat : ℤ) = 0 by omega,
      zero_zsmul, add_zero]
  · subst hk
    exact isSolidAbove_iff.mp hC.isSolidAbove _
      (leastCoordIn_mem (hC.isSaturated x i) (hC.isBddBelowZ i x)) _
      (add_smul_stdBasis_le_of_le x i (by omega))

/-- Almost surely under $\mathbb{P}_p$ with $p \in (0, 1)$, if
$\mathbb{P}_p(\mathcal{C}_o = \mathbb{Z}^d) = 0$, then $\mathcal{C}_o$ is a good set. -/
theorem ae_isGoodSet_halfOrthantCluster_of_prob_eq_zero {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hzero : halfOrthantProb d p (halfOrthantFullEvent d 0) = 0) :
    ∀ᵐ ω ∂halfOrthantProb d p, IsGoodSet (halfOrthantCluster ω 0) := by
  have hnotfull : ∀ᵐ ω ∂halfOrthantProb d p, halfOrthantCluster ω 0 ≠ Set.univ := by
    rw [ae_iff]; simpa [halfOrthantFullEvent_def] using hzero
  have h01 := ae_halfOrthantCluster_eq_univ_iff_not_isBddBelowZ hd hp1 hp1 0
  rw [disturbedProb_diag] at h01
  filter_upwards [hnotfull, h01, ae_exists_add_axis_mem_halfOrthantCluster hp0 hp1] with
    ω hne hiff hnw
  refine ⟨fun y i ↦ ?_,
    isSolidAbove_iff.mpr fun _ hz _ hle ↦ halfOrthantCluster_solidAbove ω hz hle, ?_⟩
  · obtain ⟨k, hk, _⟩ := hnw 0 y i; exact ⟨k, hk⟩
  · by_contra hunbdd; exact hne (hiff.mpr hunbdd)

/-- **Theorem 0 (`thm:phasetransition`, Holmes–Salisbury 2021)**: for the half-orthant model in
every dimension $d \ge 2$, the critical value $p_c(d)$ lies in $(0, 1)$ and satisfies:
- (I) for $p < p_c(d)$, $\mathcal{C}_o(\omega) = \mathbb{Z}^d$ almost surely;
- (II) for $p \in (p_c(d), 1)$, almost surely for every $i \in \mathrm{Fin}\,d$,
  (a) $L_x^{(i)}(\mathcal{C}_o(\omega))$ is finite for every $x \in \mathbb{Z}^d$, and
  (b) $\mathcal{C}_o(\omega) = (\bigcup_{x \in \mathbb{Z}^d} \{x + L_x^{(i)} e_i\})_{\{+i\}}$;
- (III) at $p = p_c(d)$, either $\mathcal{C}_o(\omega) = \mathbb{Z}^d$ almost surely, or
  (II)(a) and (II)(b) hold almost surely for every $i \in \mathrm{Fin}\,d$. -/
theorem halfOrthant_phaseTransition {d : ℕ} (hd : 2 ≤ d) :
    0 < halfOrthantPc d ∧ halfOrthantPc d < 1 ∧
    (∀ p : unitInterval, (p : ℝ) < halfOrthantPc d →
      ∀ᵐ ω ∂halfOrthantProb d p, halfOrthantCluster ω 0 = Set.univ) ∧
    (∀ p : unitInterval, halfOrthantPc d < (p : ℝ) → (p : ℝ) < 1 →
      ∀ᵐ ω ∂halfOrthantProb d p, ∀ i : Fin d,
        (∀ x : Fin d → ℤ, infLineCoord (halfOrthantCluster ω 0) x i ≠ ⊤ ∧
          infLineCoord (halfOrthantCluster ω 0) x i ≠ ⊥) ∧
        halfOrthantCluster ω 0 =
          ⋃ x : Fin d → ℤ,
            {y | ∃ k : ℕ, y = x + (leastCoordIn (halfOrthantCluster ω 0) x i + (k : ℤ)) •
              stdBasis i}) ∧
    (∀ pc : unitInterval, (pc : ℝ) = halfOrthantPc d →
      (∀ᵐ ω ∂halfOrthantProb d pc, halfOrthantCluster ω 0 = Set.univ) ∨
      (∀ᵐ ω ∂halfOrthantProb d pc, ∀ i : Fin d,
        (∀ x : Fin d → ℤ, infLineCoord (halfOrthantCluster ω 0) x i ≠ ⊤ ∧
          infLineCoord (halfOrthantCluster ω 0) x i ≠ ⊥) ∧
        halfOrthantCluster ω 0 =
          ⋃ x : Fin d → ℤ,
            {y | ∃ k : ℕ, y = x + (leastCoordIn (halfOrthantCluster ω 0) x i + (k : ℤ)) •
              stdBasis i})) := by
  have hd1 : 1 ≤ d := by omega
  have hpos : 0 < halfOrthantPc d := halfOrthantPc_pos hd
  have hlt1 : halfOrthantPc d < 1 := halfOrthantPc_lt_one hd1
  refine ⟨hpos, hlt1, fun p hp ↦ ae_halfOrthantCluster_eq_univ_of_lt_pc hd1 hp, ?_, ?_⟩
  · intro p hpc hp1
    have hgood := ae_isGoodSet_halfOrthantCluster_of_prob_eq_zero hd1
      (lt_trans hpos hpc) hp1 (halfOrthantProb_fullEvent_eq_zero_of_pc_lt hpc)
    filter_upwards [hgood] with ω hω i
    exact infLineCoord_finite_and_cluster_eq_of_isGoodSet hω i
  · intro pc hpc_eq
    rcases halfOrthantProb_fullEvent_eq_zero_or_one hd1 pc 0 with h0 | h1
    · right
      have hgood := ae_isGoodSet_halfOrthantCluster_of_prob_eq_zero hd1
        (hpc_eq ▸ hpos) (hpc_eq ▸ hlt1) h0
      filter_upwards [hgood] with ω hω i
      exact infLineCoord_finite_and_cluster_eq_of_isGoodSet hω i
    · left
      rw [ae_iff]
      have hcompl : {ω : SiteConfig d | ¬ halfOrthantCluster ω 0 = Set.univ} =
          (halfOrthantFullEvent d 0)ᶜ := rfl
      rw [hcompl, prob_compl_eq_zero_iff (measurableSet_halfOrthantFullEvent d 0)]
      exact h1

end PhaseTransition

end Papers.arxiv_2208_13115
