module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "On
   property-$\bm{(R_1)}$ and relative Chebyshev centers in Banach spaces-II", arXiv:2207.09623,
   https://arxiv.org/abs/2207.09623, DOI: https://doi.org/10.2989/16073606.2023.2229557.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09623.Defs
public import PaperLib.Analysis.Normed.BestApproximation

import Papers.arxiv_2207_09623.LpInftyExamples

/-!
# Counterexample for Theorem 1.4 and Non-Vacuity Witnesses

This module proves, solely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `theorem_1_4_counterexample`: refutation of the unhypothesized `(b) → (a)` implication of
  Theorem 1.4 (`\label{t01}`, `main.tex:154-161`) in `arXiv:2207.09623v1`. Using James's
  non-proximinal hyperplane `C₀(ℕ, ℝ)` kernel `NormedSpace.dyadicFunctional` from
  `PaperLib.Analysis.Normed.BestApproximation`, we build the Banach space
  `DyadicLiftSpace = (C₀(ℕ, ℝ) × ℝ)` with norm `‖(v, t)‖ = |t| + infDist v (|t| • C)`, where
  `C = ker(dyadicFunctional) ∩ B_{C₀(ℕ, ℝ)}`, together with `V = C₀(ℕ, ℝ) × {0}` and the
  singleton family `ℱ = {{(0, 1)}} ⊆ ℬ(X)`. Then `(X, V, ℱ)` exhibits property-$(R_1)$ and
  `(X, B_V, ℱ)` exhibits `rcp`, yet `(X, V, ℱ)` fails strong property-$(R_1)$.
* `hasStrongPropertyR1_tfae_nonvacuity`: joint inhabitation witness showing that all hypotheses of
  the repaired Theorem 1.4 (`hasStrongPropertyR1_tfae` in `Defs.lean`) hold simultaneously on the
  nontrivial proper subspace `diagSubspace2` of `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)` with `finiteSets`.

## Formalization notes

* Theorem 1.4 (`\label{t01}`, `main.tex:154-161`, `arXiv:2207.09623v1`) — refuted without
  invariance hypotheses on `ℱ` by `theorem_1_4_counterexample`; repaired under translation and
  positive-scaling invariance in `Defs.lean` (`hasStrongPropertyR1_tfae`); see
  `README.md` (`## Formalization Notes`).
-/

public section

open Metric Set Bornology Filter Topology NormedSpace ENNReal
open scoped ZeroAtInfty

namespace Papers.arxiv_2207_09623

section DyadicGeometry

/-- The closed convex symmetric unit ball `ker(dyadicFunctional) ∩ closedBall 0 1` in
`C₀(ℕ, ℝ)`. -/
noncomputable def dyadicNullBall : Set C₀(ℕ, ℝ) :=
  (LinearMap.ker NormedSpace.dyadicFunctional.toLinearMap : Set C₀(ℕ, ℝ)) ∩ closedBall 0 1

/-- Explicit equational unfolding of `dyadicNullBall`. -/
lemma dyadicNullBall_def :
    dyadicNullBall =
      (LinearMap.ker NormedSpace.dyadicFunctional.toLinearMap : Set C₀(ℕ, ℝ)) ∩ closedBall 0 1 := by
  rfl

/-- Membership characterization for `dyadicNullBall`. -/
@[simp]
lemma mem_dyadicNullBall_iff {c : C₀(ℕ, ℝ)} :
    c ∈ dyadicNullBall ↔ NormedSpace.dyadicFunctional c = 0 ∧ ‖c‖ ≤ 1 := by
  simp only [dyadicNullBall, mem_inter_iff, SetLike.mem_coe, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, mem_closedBall_zero_iff]

/-- The scaled closed convex ball `r • dyadicNullBall` in `C₀(ℕ, ℝ)`. -/
noncomputable def dyadicScaledBall (r : ℝ) : Set C₀(ℕ, ℝ) :=
  (fun c ↦ r • c) '' dyadicNullBall

/-- Explicit equational unfolding of `dyadicScaledBall`. -/
lemma dyadicScaledBall_def (r : ℝ) :
    dyadicScaledBall r = (fun c ↦ r • c) '' dyadicNullBall := by
  rfl

private lemma zero_mem_dyadicNullBall : (0 : C₀(ℕ, ℝ)) ∈ dyadicNullBall :=
  mem_dyadicNullBall_iff.mpr ⟨map_zero _, by simp⟩

private lemma dyadicNullBall_convex : Convex ℝ dyadicNullBall :=
  (LinearMap.ker NormedSpace.dyadicFunctional.toLinearMap).convex.inter (convex_closedBall 0 1)

private lemma neg_mem_dyadicNullBall {c : C₀(ℕ, ℝ)} (hc : c ∈ dyadicNullBall) :
    -c ∈ dyadicNullBall := by
  rw [mem_dyadicNullBall_iff] at hc ⊢
  exact ⟨by rw [map_neg, hc.1, neg_zero], by rw [norm_neg]; exact hc.2⟩

private lemma isClosed_dyadicNullBall : IsClosed dyadicNullBall :=
  NormedSpace.isClosed_ker_dyadicFunctional.inter isClosed_closedBall

private lemma zero_mem_dyadicScaledBall (r : ℝ) : (0 : C₀(ℕ, ℝ)) ∈ dyadicScaledBall r :=
  ⟨0, zero_mem_dyadicNullBall, smul_zero r⟩

private lemma dyadicScaledBall_zero : dyadicScaledBall 0 = {(0 : C₀(ℕ, ℝ))} := by
  ext x
  simp only [dyadicScaledBall, mem_image, zero_smul, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, zero_mem_dyadicNullBall, h.symm⟩⟩

private lemma dyadicScaledBall_one : dyadicScaledBall 1 = dyadicNullBall := by
  ext x
  simp only [dyadicScaledBall, mem_image, one_smul, exists_eq_right]

private lemma norm_le_of_mem_dyadicScaledBall {r : ℝ} (hr : 0 ≤ r) {w : C₀(ℕ, ℝ)}
    (hw : w ∈ dyadicScaledBall r) : ‖w‖ ≤ r := by
  obtain ⟨c, hc, rfl⟩ := hw
  rw [norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_of_le_one_right hr (mem_dyadicNullBall_iff.mp hc).2

/-- The lifted norm `|t| + d(v, |t| • C)` on `C₀(ℕ, ℝ) × ℝ`. -/
noncomputable def dyadicNorm (v : C₀(ℕ, ℝ)) (t : ℝ) : ℝ :=
  |t| + infDist v (dyadicScaledBall |t|)

/-- Explicit equational unfolding of `dyadicNorm`. -/
lemma dyadicNorm_def (v : C₀(ℕ, ℝ)) (t : ℝ) :
    dyadicNorm v t = |t| + infDist v (dyadicScaledBall |t|) := by
  rfl

private lemma abs_le_dyadicNorm (v : C₀(ℕ, ℝ)) (t : ℝ) : |t| ≤ dyadicNorm v t :=
  le_add_of_nonneg_right infDist_nonneg

private lemma norm_le_dyadicNorm (v : C₀(ℕ, ℝ)) (t : ℝ) : ‖v‖ ≤ dyadicNorm v t := by
  have hle : ‖v‖ - |t| ≤ infDist v (dyadicScaledBall |t|) := by
    refine (le_infDist ⟨0, zero_mem_dyadicScaledBall |t|⟩).mpr fun w hw ↦ ?_
    rw [dist_eq_norm]
    have htri : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - w) w
    have hwle := norm_le_of_mem_dyadicScaledBall (abs_nonneg t) hw
    linarith
  dsimp only [dyadicNorm]; linarith

private lemma dyadicNorm_le (v : C₀(ℕ, ℝ)) (t : ℝ) : dyadicNorm v t ≤ |t| + ‖v‖ := by
  have hle : infDist v (dyadicScaledBall |t|) ≤ ‖v‖ :=
    (infDist_le_dist_of_mem (zero_mem_dyadicScaledBall |t|)).trans_eq (dist_zero_right v)
  dsimp only [dyadicNorm]; linarith

private lemma dyadicNorm_zero_right (v : C₀(ℕ, ℝ)) : dyadicNorm v 0 = ‖v‖ := by
  simp only [dyadicNorm, abs_zero, zero_add, dyadicScaledBall_zero, infDist_singleton,
    dist_zero_right]

private lemma dyadicNorm_add_le (v₁ v₂ : C₀(ℕ, ℝ)) (t₁ t₂ : ℝ) :
    dyadicNorm (v₁ + v₂) (t₁ + t₂) ≤ dyadicNorm v₁ t₁ + dyadicNorm v₂ t₂ := by
  let r₁ := |t₁|
  let r₂ := |t₂|
  let r := |t₁ + t₂|
  have hr_le : r ≤ r₁ + r₂ := abs_add_le t₁ t₂
  have hdiff : dyadicNorm (v₁ + v₂) (t₁ + t₂) - (dyadicNorm v₁ t₁ + dyadicNorm v₂ t₂) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨w₁, hw₁, hw₁_lt⟩ := (infDist_lt_iff ⟨0, zero_mem_dyadicScaledBall r₁⟩).mp
      (lt_add_of_pos_right (infDist v₁ (dyadicScaledBall r₁)) (half_pos hε))
    obtain ⟨w₂, hw₂, hw₂_lt⟩ := (infDist_lt_iff ⟨0, zero_mem_dyadicScaledBall r₂⟩).mp
      (lt_add_of_pos_right (infDist v₂ (dyadicScaledBall r₂)) (half_pos hε))
    rw [dist_eq_norm] at hw₁_lt hw₂_lt
    obtain ⟨c₁, hc₁, rfl⟩ := hw₁
    obtain ⟨c₂, hc₂, rfl⟩ := hw₂
    by_cases hsum : r₁ + r₂ = 0
    · have hr₁0 : r₁ = 0 := by
        have := abs_nonneg t₁; have := abs_nonneg t₂; dsimp only [r₁, r₂] at hsum ⊢; linarith
      have hr₂0 : r₂ = 0 := by
        have := abs_nonneg t₁; have := abs_nonneg t₂; dsimp only [r₁, r₂] at hsum ⊢; linarith
      have hr0 : r = 0 := le_antisymm (hr_le.trans (by linarith)) (abs_nonneg _)
      have htri : ‖v₁ + v₂‖ ≤ ‖v₁ - r₁ • c₁‖ + ‖v₂ - r₂ • c₂‖ := by
        simpa only [hr₁0, hr₂0, zero_smul, sub_zero] using norm_add_le v₁ v₂
      have h0 : infDist (v₁ + v₂) (dyadicScaledBall r) ≤ ‖v₁ + v₂‖ :=
        (infDist_le_dist_of_mem (zero_mem_dyadicScaledBall r)).trans_eq (dist_zero_right _)
      have h3 := hw₁_lt.le
      have h4 := hw₂_lt.le
      dsimp only [dyadicNorm, r, r₁, r₂] at h0 htri hr0 h3 h4 ⊢
      rw [hr0] at h0 ⊢
      linarith
    · have hsum_pos : 0 < r₁ + r₂ :=
        lt_of_le_of_ne (add_nonneg (abs_nonneg t₁) (abs_nonneg t₂)) (Ne.symm hsum)
      let c : C₀(ℕ, ℝ) := (r₁ / (r₁ + r₂)) • c₁ + (r₂ / (r₁ + r₂)) • c₂
      have hc : c ∈ dyadicNullBall :=
        dyadicNullBall_convex hc₁ hc₂ (div_nonneg (abs_nonneg t₁) hsum_pos.le)
          (div_nonneg (abs_nonneg t₂) hsum_pos.le) (by field_simp [hsum_pos.ne'])
      have hc_sum : (r₁ + r₂) • c = r₁ • c₁ + r₂ • c₂ := by
        dsimp only [c]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
          mul_div_cancel₀ _ hsum_pos.ne']
      let w : C₀(ℕ, ℝ) := r • c
      have hw : w ∈ dyadicScaledBall r := ⟨c, hc, rfl⟩
      have hw_diff : (r₁ • c₁ + r₂ • c₂) - w = (r₁ + r₂ - r) • c := by
        rw [← hc_sum]; dsimp only [w]; module
      have hw_norm : ‖(r₁ • c₁ + r₂ • c₂) - w‖ ≤ r₁ + r₂ - r := by
        rw [hw_diff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr_le)]
        exact mul_le_of_le_one_right (sub_nonneg.mpr hr_le) (mem_dyadicNullBall_iff.mp hc).2
      have hv_diff :
          (v₁ + v₂) - w = (v₁ - r₁ • c₁) + (v₂ - r₂ • c₂) + ((r₁ • c₁ + r₂ • c₂) - w) := by
        module
      have hdist_le : infDist (v₁ + v₂) (dyadicScaledBall r) ≤ ‖(v₁ + v₂) - w‖ :=
        (infDist_le_dist_of_mem hw).trans_eq (dist_eq_norm _ _)
      have htri1 :
          ‖(v₁ + v₂) - w‖ ≤ ‖v₁ - r₁ • c₁‖ + ‖v₂ - r₂ • c₂‖ + ‖(r₁ • c₁ + r₂ • c₂) - w‖ := by
        rw [hv_diff]
        exact (norm_add_le ((v₁ - r₁ • c₁) + (v₂ - r₂ • c₂)) ((r₁ • c₁ + r₂ • c₂) - w)).trans
          (add_le_add (norm_add_le (v₁ - r₁ • c₁) (v₂ - r₂ • c₂)) le_rfl)
      have h3 := hw₁_lt.le
      have h4 := hw₂_lt.le
      dsimp only [dyadicNorm, r, r₁, r₂] at hdist_le hw_norm h3 h4 ⊢
      linarith
  linarith

private lemma smul_mem_dyadicScaledBall_iff {a r : ℝ} {w : C₀(ℕ, ℝ)} :
    w ∈ dyadicScaledBall (|a| * r) ↔ ∃ u ∈ dyadicScaledBall r, a • u = w := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    let s : ℝ := if 0 ≤ a then 1 else -1
    have hs_eq : a * s = |a| := by
      dsimp only [s]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    have hsc : s • c ∈ dyadicNullBall := by
      dsimp only [s]; split_ifs
      · simpa only [one_smul] using hc
      · simpa only [neg_smul, one_smul] using neg_mem_dyadicNullBall hc
    refine ⟨r • (s • c), ⟨s • c, hsc, rfl⟩, ?_⟩
    dsimp only
    rw [smul_smul, smul_smul, ← hs_eq]
    congr 1; ring
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    let s : ℝ := if 0 ≤ a then 1 else -1
    have hs_eq : a = |a| * s := by
      dsimp only [s]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h), neg_neg]
    have hsc : s • c ∈ dyadicNullBall := by
      dsimp only [s]; split_ifs
      · simpa only [one_smul] using hc
      · simpa only [neg_smul, one_smul] using neg_mem_dyadicNullBall hc
    refine ⟨s • c, hsc, ?_⟩
    dsimp only
    rw [smul_smul, smul_smul, mul_assoc, mul_comm r s, ← mul_assoc, ← hs_eq]

private lemma dyadicNorm_smul (a : ℝ) (v : C₀(ℕ, ℝ)) (t : ℝ) :
    dyadicNorm (a • v) (a * t) = |a| * dyadicNorm v t := by
  by_cases ha : a = 0
  · subst ha; simp [dyadicNorm_zero_right]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hinf : infDist (a • v) (dyadicScaledBall (|a| * |t|)) =
        |a| * infDist v (dyadicScaledBall |t|) := by
      refine le_antisymm ?_ ?_
      · have hdiv : infDist (a • v) (dyadicScaledBall (|a| * |t|)) / |a| ≤
            infDist v (dyadicScaledBall |t|) := by
          refine (le_infDist ⟨0, zero_mem_dyadicScaledBall |t|⟩).mpr fun u hu ↦ ?_
          rw [div_le_iff₀ ha_pos, mul_comm _ (|a|), dist_eq_norm]
          have hmem : a • u ∈ dyadicScaledBall (|a| * |t|) :=
            smul_mem_dyadicScaledBall_iff.mpr ⟨u, hu, rfl⟩
          have h1 := (infDist_le_dist_of_mem (x := a • v) hmem).trans_eq (dist_eq_norm _ _)
          rwa [← smul_sub, norm_smul, Real.norm_eq_abs] at h1
        calc infDist (a • v) (dyadicScaledBall (|a| * |t|))
          _ = (infDist (a • v) (dyadicScaledBall (|a| * |t|)) / |a|) * |a| :=
              (div_mul_cancel₀ _ ha_pos.ne').symm
          _ ≤ infDist v (dyadicScaledBall |t|) * |a| :=
              mul_le_mul_of_nonneg_right hdiv ha_pos.le
          _ = |a| * infDist v (dyadicScaledBall |t|) := mul_comm _ _
      · refine (le_infDist ⟨0, zero_mem_dyadicScaledBall _⟩).mpr fun w hw ↦ ?_
        obtain ⟨u, hu, rfl⟩ := smul_mem_dyadicScaledBall_iff.mp hw
        have h1 := (infDist_le_dist_of_mem (x := v) hu).trans_eq (dist_eq_norm _ _)
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left h1 ha_pos.le
    dsimp only [dyadicNorm]
    rw [abs_mul, hinf, mul_add]

end DyadicGeometry

section DyadicLiftSpaceDefs

/-- The Banach space `C₀(ℕ, ℝ) × ℝ` equipped with `dyadicNorm`: `‖(v, t)‖ = |t| + d(v, |t| • C)`. -/
@[ext]
structure DyadicLiftSpace where
  /-- The `C₀(ℕ, ℝ)` coordinate. -/
  seq : C₀(ℕ, ℝ)
  /-- The real scalar coordinate. -/
  tail : ℝ

/-- Zero element `(0, 0)` of `DyadicLiftSpace`. -/
scoped instance : Zero DyadicLiftSpace := ⟨⟨0, 0⟩⟩
/-- Coordinatewise addition on `DyadicLiftSpace`. -/
scoped instance : Add DyadicLiftSpace := ⟨fun x y ↦ ⟨x.seq + y.seq, x.tail + y.tail⟩⟩
/-- Coordinatewise negation on `DyadicLiftSpace`. -/
scoped instance : Neg DyadicLiftSpace := ⟨fun x ↦ ⟨-x.seq, -x.tail⟩⟩
/-- Coordinatewise subtraction on `DyadicLiftSpace`. -/
scoped instance : Sub DyadicLiftSpace := ⟨fun x y ↦ ⟨x.seq - y.seq, x.tail - y.tail⟩⟩
/-- Natural-number scalar multiplication on `DyadicLiftSpace`. -/
scoped instance : SMul ℕ DyadicLiftSpace := ⟨fun n x ↦ ⟨n • x.seq, n • x.tail⟩⟩
/-- Integer scalar multiplication on `DyadicLiftSpace`. -/
scoped instance : SMul ℤ DyadicLiftSpace := ⟨fun n x ↦ ⟨n • x.seq, n • x.tail⟩⟩
/-- Real scalar multiplication on `DyadicLiftSpace`. -/
scoped instance : SMul ℝ DyadicLiftSpace := ⟨fun c x ↦ ⟨c • x.seq, c * x.tail⟩⟩

@[simp] lemma DyadicLiftSpace.seq_zero : (0 : DyadicLiftSpace).seq = 0 := rfl
@[simp] lemma DyadicLiftSpace.tail_zero : (0 : DyadicLiftSpace).tail = 0 := rfl
@[simp] lemma DyadicLiftSpace.seq_add (x y : DyadicLiftSpace) :
    (x + y).seq = x.seq + y.seq := rfl
@[simp] lemma DyadicLiftSpace.tail_add (x y : DyadicLiftSpace) :
    (x + y).tail = x.tail + y.tail := rfl
@[simp] lemma DyadicLiftSpace.seq_neg (x : DyadicLiftSpace) : (-x).seq = -x.seq := rfl
@[simp] lemma DyadicLiftSpace.tail_neg (x : DyadicLiftSpace) : (-x).tail = -x.tail := rfl
@[simp] lemma DyadicLiftSpace.seq_sub (x y : DyadicLiftSpace) :
    (x - y).seq = x.seq - y.seq := rfl
@[simp] lemma DyadicLiftSpace.tail_sub (x y : DyadicLiftSpace) :
    (x - y).tail = x.tail - y.tail := rfl
@[simp] lemma DyadicLiftSpace.seq_smul (c : ℝ) (x : DyadicLiftSpace) :
    (c • x).seq = c • x.seq := rfl
@[simp] lemma DyadicLiftSpace.tail_smul (c : ℝ) (x : DyadicLiftSpace) :
    (c • x).tail = c * x.tail := rfl

/-- Additive commutative group structure on `DyadicLiftSpace`. -/
scoped instance : AddCommGroup DyadicLiftSpace where
  add_assoc a b c := by apply DyadicLiftSpace.ext <;> simp [add_assoc]
  zero_add a := by apply DyadicLiftSpace.ext <;> simp
  add_zero a := by apply DyadicLiftSpace.ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := DyadicLiftSpace.ext (zero_smul ℕ a.seq) (zero_smul ℕ a.tail)
  nsmul_succ n a := DyadicLiftSpace.ext (succ_nsmul a.seq n) (succ_nsmul a.tail n)
  zsmul := (· • ·)
  zsmul_zero' a := DyadicLiftSpace.ext (zero_smul ℤ a.seq) (zero_smul ℤ a.tail)
  zsmul_succ' n a :=
    DyadicLiftSpace.ext (SubNegMonoid.zsmul_succ' n a.seq) (SubNegMonoid.zsmul_succ' n a.tail)
  zsmul_neg' n a :=
    DyadicLiftSpace.ext (SubNegMonoid.zsmul_neg' n a.seq) (SubNegMonoid.zsmul_neg' n a.tail)
  neg_add_cancel a := by apply DyadicLiftSpace.ext <;> simp
  add_comm a b := by apply DyadicLiftSpace.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply DyadicLiftSpace.ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `DyadicLiftSpace`. -/
scoped instance : Module ℝ DyadicLiftSpace where
  one_smul a := by apply DyadicLiftSpace.ext <;> simp
  mul_smul c d a := by apply DyadicLiftSpace.ext <;> simp [mul_smul, mul_assoc]
  smul_zero c := by apply DyadicLiftSpace.ext <;> simp
  smul_add c a b := by apply DyadicLiftSpace.ext <;> simp [smul_add, mul_add]
  add_smul c d a := by apply DyadicLiftSpace.ext <;> simp [add_smul, add_mul]
  zero_smul a := by apply DyadicLiftSpace.ext <;> simp

/-- Normed additive group structure on `DyadicLiftSpace` induced by `dyadicNorm`. -/
noncomputable scoped instance : NormedAddCommGroup DyadicLiftSpace :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ dyadicNorm x.seq x.tail
      map_zero' := by simp [dyadicNorm_zero_right]
      add_le' := fun x y ↦ by exact dyadicNorm_add_le x.seq y.seq x.tail y.tail
      neg' := fun x ↦ by
        have h := dyadicNorm_smul (-1 : ℝ) x.seq x.tail
        simp only [neg_one_smul, neg_one_mul, abs_neg, abs_one, one_mul] at h
        exact h
      eq_zero_of_map_eq_zero' := fun x h ↦ by
        exact DyadicLiftSpace.ext
          (norm_le_zero_iff.mp (h ▸ norm_le_dyadicNorm x.seq x.tail))
          (abs_nonpos_iff.mp (h ▸ abs_le_dyadicNorm x.seq x.tail)) }

lemma DyadicLiftSpace.norm_def (x : DyadicLiftSpace) :
    ‖x‖ = |x.tail| + infDist x.seq (dyadicScaledBall |x.tail|) := by
  rfl

private lemma dyadicLiftSpace_norm_eq (x : DyadicLiftSpace) :
    ‖x‖ = dyadicNorm x.seq x.tail := by
  rw [DyadicLiftSpace.norm_def, dyadicNorm_def]

/-- Real normed space structure on `DyadicLiftSpace`. -/
noncomputable scoped instance : NormedSpace ℝ DyadicLiftSpace where
  norm_smul_le c x := by
    rw [dyadicLiftSpace_norm_eq, dyadicLiftSpace_norm_eq, DyadicLiftSpace.seq_smul,
      DyadicLiftSpace.tail_smul, dyadicNorm_smul, Real.norm_eq_abs]

/-- Completeness of `DyadicLiftSpace` under `dyadicNorm`. -/
scoped instance : CompleteSpace DyadicLiftSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hseq : CauchySeq (fun n ↦ (u n).seq) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hdn : dyadicNorm (u m - u n).seq (u m - u n).tail < ε := by
      have h1 := hN m hm n hn
      rwa [dist_eq_norm, dyadicLiftSpace_norm_eq] at h1
    exact (norm_le_dyadicNorm (u m - u n).seq (u m - u n).tail).trans_lt hdn
  have htail : CauchySeq (fun n ↦ (u n).tail) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hdn : dyadicNorm (u m - u n).seq (u m - u n).tail < ε := by
      have h1 := hN m hm n hn
      rwa [dist_eq_norm, dyadicLiftSpace_norm_eq] at h1
    exact (abs_le_dyadicNorm (u m - u n).seq (u m - u n).tail).trans_lt hdn
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hseq
  obtain ⟨t₀, ht₀⟩ := cauchySeq_tendsto_of_complete htail
  refine ⟨⟨v₀, t₀⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hv₀ ht₀ ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hv₀ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := ht₀ (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [dist_eq_norm] at h1
  rw [Real.dist_eq] at h2
  calc dist (u n) ⟨v₀, t₀⟩
    _ = ‖u n - ⟨v₀, t₀⟩‖ := dist_eq_norm _ _
    _ = dyadicNorm ((u n).seq - v₀) ((u n).tail - t₀) := dyadicLiftSpace_norm_eq _
    _ ≤ |(u n).tail - t₀| + ‖(u n).seq - v₀‖ := dyadicNorm_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

end DyadicLiftSpaceDefs

section Theorem14Counterexample

/-- The horizontal closed hyperplane `C₀(ℕ, ℝ) × {0}` inside `DyadicLiftSpace`. -/
def dyadicLiftSubspace : Submodule ℝ DyadicLiftSpace :=
  LinearMap.ker
    ({ toFun := fun x : DyadicLiftSpace ↦ x.tail
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : DyadicLiftSpace →ₗ[ℝ] ℝ)

/-- Membership in `dyadicLiftSubspace` is vanishing of the second coordinate. -/
@[simp]
lemma mem_dyadicLiftSubspace_iff {x : DyadicLiftSpace} :
    x ∈ dyadicLiftSubspace ↔ x.tail = 0 :=
  Iff.rfl

/-- `dyadicLiftSubspace` is norm-closed in `DyadicLiftSpace`. -/
lemma isClosed_dyadicLiftSubspace : IsClosed (dyadicLiftSubspace : Set DyadicLiftSpace) := by
  have hcont : Continuous (fun x : DyadicLiftSpace ↦ x.tail) :=
    continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε,
      fun y hxy ↦ by
        rw [Real.dist_eq]
        exact (abs_le_dyadicNorm (y - x).seq (y - x).tail).trans_lt (by
          rw [← dyadicLiftSpace_norm_eq, ← dist_eq_norm]; exact hxy)⟩
  have heq : (dyadicLiftSubspace : Set DyadicLiftSpace) =
      (fun x : DyadicLiftSpace ↦ x.tail) ⁻¹' {0} := rfl
  rw [heq]
  exact isClosed_singleton.preimage hcont

/-- The singleton family `{{(0, 1)}} ⊆ ℬ(DyadicLiftSpace)` refuting Theorem 1.4 `(b) → (a)`. -/
def dyadicLiftFamily : Set (Set DyadicLiftSpace) :=
  {{⟨0, 1⟩}}

private lemma dyadicLift_norm_subspace (x y : DyadicLiftSpace)
    (hx : x ∈ dyadicLiftSubspace) (hy : y ∈ dyadicLiftSubspace) :
    ‖x - y‖ = ‖x.seq - y.seq‖ := by
  rw [dyadicLiftSpace_norm_eq, DyadicLiftSpace.seq_sub, DyadicLiftSpace.tail_sub,
    mem_dyadicLiftSubspace_iff.mp hx, mem_dyadicLiftSubspace_iff.mp hy, sub_self,
    dyadicNorm_zero_right]

private lemma chebyshevRadius_dyadicLift (v : DyadicLiftSpace) (hv : v ∈ dyadicLiftSubspace) :
    chebyshevRadius v {⟨0, 1⟩} = 1 + infDist v.seq dyadicNullBall := by
  have hseq : (⟨0, 1⟩ : DyadicLiftSpace).seq = 0 := rfl
  have htail : (⟨0, 1⟩ : DyadicLiftSpace).tail = 1 := rfl
  rw [chebyshevRadius_singleton, dyadicLiftSpace_norm_eq, DyadicLiftSpace.seq_sub,
    DyadicLiftSpace.tail_sub, hseq, htail, sub_zero, mem_dyadicLiftSubspace_iff.mp hv,
    zero_sub, dyadicNorm_def, abs_neg, abs_one, dyadicScaledBall_one]

private lemma relChebyshevRadius_dyadicLift :
    relChebyshevRadius (dyadicLiftSubspace : Set DyadicLiftSpace) {⟨0, 1⟩} = 1 := by
  refine le_antisymm ?_ ?_
  · have h0 : chebyshevRadius (0 : DyadicLiftSpace) {⟨0, 1⟩} = 1 := by
      rw [chebyshevRadius_dyadicLift 0 dyadicLiftSubspace.zero_mem, DyadicLiftSpace.seq_zero,
        infDist_zero_of_mem zero_mem_dyadicNullBall, add_zero]
    exact (relChebyshevRadius_le_chebyshevRadius (singleton_nonempty _)
      isBounded_singleton dyadicLiftSubspace.zero_mem).trans_eq h0
  · refine (le_relChebyshevRadius_iff ⟨0, dyadicLiftSubspace.zero_mem⟩
        (singleton_nonempty _) isBounded_singleton).mpr fun v hv ↦ ?_
    rw [chebyshevRadius_dyadicLift v hv]
    exact le_add_of_nonneg_right infDist_nonneg

private lemma mem_relChebyshevCenter_dyadicLift_iff {v : DyadicLiftSpace} :
    v ∈ relChebyshevCenter (dyadicLiftSubspace : Set DyadicLiftSpace) {⟨0, 1⟩} ↔
      v.tail = 0 ∧ v.seq ∈ dyadicNullBall := by
  simp only [relChebyshevCenter_def, mem_ofPred_eq, SetLike.mem_coe, mem_dyadicLiftSubspace_iff,
    relChebyshevRadius_dyadicLift]
  constructor
  · rintro ⟨hv, hrad⟩
    rw [chebyshevRadius_dyadicLift v (mem_dyadicLiftSubspace_iff.mpr hv)] at hrad
    have hinf0 : infDist v.seq dyadicNullBall = 0 := by linarith
    refine ⟨hv, ?_⟩
    exact (isClosed_dyadicNullBall.mem_iff_infDist_zero ⟨0, zero_mem_dyadicNullBall⟩).mpr hinf0
  · rintro ⟨hv, hseq⟩
    refine ⟨hv, ?_⟩
    rw [chebyshevRadius_dyadicLift v (mem_dyadicLiftSubspace_iff.mpr hv),
      infDist_zero_of_mem hseq, add_zero]

private lemma hasPropertyR1_dyadicLift :
    HasPropertyR1 DyadicLiftSpace (dyadicLiftSubspace : Set DyadicLiftSpace) dyadicLiftFamily := by
  have hV : (dyadicLiftSubspace : Set DyadicLiftSpace) ∈ closedConvexSets DyadicLiftSpace :=
    ⟨⟨0, dyadicLiftSubspace.zero_mem⟩, isClosed_dyadicLiftSubspace, dyadicLiftSubspace.convex⟩
  have hℱ : dyadicLiftFamily ⊆ closedBoundedSets DyadicLiftSpace := by
    intro F hF
    rw [dyadicLiftFamily, mem_singleton_iff] at hF
    subst hF
    exact ⟨singleton_nonempty _, isClosed_singleton, isBounded_singleton⟩
  refine (hasPropertyR1_iff_infDist hV hℱ).mpr fun v hv F hF ↦ ?_
  rw [dyadicLiftFamily, mem_singleton_iff] at hF
  subst hF
  rw [chebyshevRadius_dyadicLift v hv, relChebyshevRadius_dyadicLift]
  congr 1
  refine le_antisymm ?_ ?_
  · refine (le_infDist ⟨0, mem_relChebyshevCenter_dyadicLift_iff.mpr
        ⟨rfl, zero_mem_dyadicNullBall⟩⟩).mpr fun w hw ↦ ?_
    obtain ⟨hwtail, hwseq⟩ := mem_relChebyshevCenter_dyadicLift_iff.mp hw
    rw [dist_eq_norm, dyadicLift_norm_subspace v w hv (mem_dyadicLiftSubspace_iff.mpr hwtail)]
    exact (infDist_le_dist_of_mem hwseq).trans_eq (dist_eq_norm _ _)
  · refine (le_infDist ⟨0, zero_mem_dyadicNullBall⟩).mpr fun c hc ↦ ?_
    have hc' : (⟨c, 0⟩ : DyadicLiftSpace) ∈
        relChebyshevCenter (dyadicLiftSubspace : Set DyadicLiftSpace) {⟨0, 1⟩} :=
      mem_relChebyshevCenter_dyadicLift_iff.mpr ⟨rfl, hc⟩
    exact (infDist_le_dist_of_mem hc').trans_eq
      ((dist_eq_norm v ⟨c, 0⟩).trans
        ((dyadicLift_norm_subspace v ⟨c, 0⟩ hv (mem_dyadicLiftSubspace_iff.mpr rfl)).trans
          (dist_eq_norm v.seq c).symm))

private lemma hasRestrictedCenterProperty_closedBall_dyadicLift :
    HasRestrictedCenterProperty DyadicLiftSpace
      ((dyadicLiftSubspace : Set DyadicLiftSpace) ∩ closedBall 0 1) dyadicLiftFamily := by
  intro F hF
  rw [dyadicLiftFamily, mem_singleton_iff] at hF
  subst hF
  let BV : Set DyadicLiftSpace := (dyadicLiftSubspace : Set DyadicLiftSpace) ∩ closedBall 0 1
  have hBV : BV.Nonempty := ⟨0, dyadicLiftSubspace.zero_mem, mem_closedBall_self zero_le_one⟩
  have h0_mem : (0 : DyadicLiftSpace) ∈ BV :=
    ⟨dyadicLiftSubspace.zero_mem, mem_closedBall_self zero_le_one⟩
  have h0_rad : chebyshevRadius (0 : DyadicLiftSpace) {⟨0, 1⟩} = 1 := by
    rw [chebyshevRadius_dyadicLift 0 dyadicLiftSubspace.zero_mem, DyadicLiftSpace.seq_zero,
      infDist_zero_of_mem zero_mem_dyadicNullBall, add_zero]
  have hrad_ge : 1 ≤ relChebyshevRadius BV {⟨0, 1⟩} :=
    (le_relChebyshevRadius_iff hBV (singleton_nonempty _) isBounded_singleton).mpr fun v hv ↦ by
      rw [chebyshevRadius_dyadicLift v hv.1]
      exact le_add_of_nonneg_right infDist_nonneg
  have hrad_eq : relChebyshevRadius BV {⟨0, 1⟩} = 1 :=
    le_antisymm ((relChebyshevRadius_le_chebyshevRadius (singleton_nonempty _)
      isBounded_singleton h0_mem).trans_eq h0_rad) hrad_ge
  exact ⟨0, h0_mem, h0_rad.trans hrad_eq.symm⟩

private lemma not_hasStrongPropertyR1_dyadicLift :
    ¬ HasStrongPropertyR1 DyadicLiftSpace
      (dyadicLiftSubspace : Set DyadicLiftSpace) dyadicLiftFamily := by
  intro hSR1
  have hV : (dyadicLiftSubspace : Set DyadicLiftSpace) ∈ closedConvexSets DyadicLiftSpace :=
    ⟨⟨0, dyadicLiftSubspace.zero_mem⟩, isClosed_dyadicLiftSubspace, dyadicLiftSubspace.convex⟩
  have hℱ : dyadicLiftFamily ⊆ closedBoundedSets DyadicLiftSpace := by
    intro F hF
    rw [dyadicLiftFamily, mem_singleton_iff] at hF
    subst hF
    exact ⟨singleton_nonempty _, isClosed_singleton, isBounded_singleton⟩
  let u₀ : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single 0 (1 / 2 : ℝ)
  let v₀ : DyadicLiftSpace := ⟨u₀, 0⟩
  have hv₀ : v₀ ∈ (dyadicLiftSubspace : Set DyadicLiftSpace) := mem_dyadicLiftSubspace_iff.mpr rfl
  have hF0 : ({⟨0, 1⟩} : Set DyadicLiftSpace) ∈ dyadicLiftFamily := mem_singleton _
  obtain ⟨z, hzC, hrad_eq⟩ :=
    (hasStrongPropertyR1_iff_exists_center hV hℱ).mp hSR1 v₀ hv₀ _ hF0
  obtain ⟨hztail, hzseq⟩ := mem_relChebyshevCenter_dyadicLift_iff.mp hzC
  rw [chebyshevRadius_dyadicLift v₀ hv₀, relChebyshevRadius_dyadicLift,
    dyadicLift_norm_subspace v₀ z hv₀ (mem_dyadicLiftSubspace_iff.mpr hztail)] at hrad_eq
  have hdist_eq : infDist u₀ dyadicNullBall = ‖u₀ - z.seq‖ := by linarith
  have hinf_le : infDist u₀ dyadicNullBall ≤ 1 / 4 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN_ge, hN_pow⟩ : ∃ N : ℕ, 1 ≤ N ∧ (2 : ℝ)⁻¹ ^ (N + 1) < ε / (1 / 4 + ε) := by
      have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
          (tendsto_add_atTop_nat 1)
      have htarget : (0 : ℝ) < ε / (1 / 4 + ε) := by positivity
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds htarget))
      exact ⟨max (1 : ℕ) N₀, le_max_left _ _, hN₀ _ (le_max_right _ _)⟩
    let eN : C₀(ℕ, ℝ) := ∑ k ∈ Finset.range (N + 1), ZeroAtInftyContinuousMap.single k (1 : ℝ)
    have heN_eval : NormedSpace.dyadicFunctional eN = 1 - (2 : ℝ)⁻¹ ^ (N + 1) := by
      simp only [eN, map_sum, NormedSpace.dyadicFunctional_single, mul_one, pow_succ',
        ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      ring
    have hpow_le : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (1 / 4 : ℝ) := by
      have hpow' : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [show (2 : ℝ)⁻¹ ^ 2 = 1 / 4 by norm_num]
    have hden_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ (N + 1) := by linarith
    have hden_ge : 3 / 4 ≤ 1 - (2 : ℝ)⁻¹ ^ (N + 1) := by linarith
    let c : ℝ := (1 / 4 : ℝ) / (1 - (2 : ℝ)⁻¹ ^ (N + 1))
    have hc_pos : 0 < c := div_pos (by norm_num) hden_pos
    have hc_le : c ≤ 1 / 3 := by
      dsimp only [c]; rw [div_le_iff₀ hden_pos]; linarith
    let wN : C₀(ℕ, ℝ) := u₀ - c • eN
    have hwN_ker : NormedSpace.dyadicFunctional wN = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, heN_eval]
      have hu₀_eval : NormedSpace.dyadicFunctional u₀ = 1 / 4 := by
        rw [NormedSpace.dyadicFunctional_single]; norm_num
      dsimp only [c]
      rw [hu₀_eval, div_mul_cancel₀ _ hden_pos.ne', sub_self]
    have heN_apply : ∀ k : ℕ, eN k = if k ∈ Finset.range (N + 1) then 1 else 0 := fun k ↦ by
      simp only [eN, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
        ZeroAtInftyContinuousMap.single_apply]
      have hsum : (∑ x ∈ Finset.range (N + 1), if k = x then (1 : ℝ) else 0) =
          ∑ x ∈ Finset.range (N + 1), if x = k then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by simp only [eq_comm]
      rw [hsum, Finset.sum_ite_eq']
    have hwN_norm : ‖wN‖ ≤ 1 := by
      rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
      intro k
      dsimp only [wN, u₀]
      rw [sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs,
        ZeroAtInftyContinuousMap.single_apply, heN_apply k]
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte, Finset.mem_range, Nat.zero_lt_succ]
        rw [abs_le]; constructor <;> linarith
      · simp only [hk0, ↓reduceIte, zero_sub, abs_neg]
        split_ifs
        · rw [mul_one, abs_of_pos hc_pos]; linarith
        · simp
    have hwN_mem : wN ∈ dyadicNullBall := mem_dyadicNullBall_iff.mpr ⟨hwN_ker, hwN_norm⟩
    have hdiff_norm : ‖u₀ - wN‖ = c := by
      have heN_norm : ‖eN‖ = 1 := by
        have hsup : ∀ i ∉ Finset.range (N + 1), eN i = 0 := fun i hi ↦ by
          rw [heN_apply]; simp [hi]
        rw [ZeroAtInftyContinuousMap.norm_eq_sup_of_forall_eq_zero hsup]
        have hle : (Finset.range (N + 1)).sup (fun i ↦ ‖eN i‖₊) = 1 := by
          refine le_antisymm (Finset.sup_le fun i hi ↦ by rw [heN_apply]; simp [hi]) ?_
          have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
          exact (by rw [heN_apply]; simp [h0mem] : (1 : NNReal) = ‖eN 0‖₊).trans_le
            (Finset.le_sup (f := fun i ↦ ‖eN i‖₊) h0mem)
        simp [hle]
      rw [show u₀ - wN = c • eN by dsimp only [wN]; abel, norm_smul, heN_norm, mul_one,
        Real.norm_of_nonneg hc_pos.le]
    calc infDist u₀ dyadicNullBall
      _ ≤ dist u₀ wN := infDist_le_dist_of_mem hwN_mem
      _ = c := (dist_eq_norm u₀ wN).trans hdiff_norm
      _ ≤ 1 / 4 + ε := by
          dsimp only [c]
          rw [div_le_iff₀ hden_pos]
          have h1 : (2 : ℝ)⁻¹ ^ (N + 1) * (1 / 4 + ε) < ε := (lt_div_iff₀ (by positivity)).mp hN_pow
          linarith
  have hnorm_gt : (1 / 4 : ℝ) < ‖u₀ - z.seq‖ := by
    by_contra hle
    push Not at hle
    let w : C₀(ℕ, ℝ) := (4 : ℝ) • (u₀ - z.seq)
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [norm_smul, show ‖(4 : ℝ)‖ = 4 by norm_num]
      linarith
    have hlt := NormedSpace.abs_dyadicFunctional_lt_one hw_norm
    have hval : NormedSpace.dyadicFunctional w = 1 := by
      rw [map_smul, map_sub, smul_eq_mul, (mem_dyadicNullBall_iff.mp hzseq).1, sub_zero]
      have hu₀_eval : NormedSpace.dyadicFunctional u₀ = 1 / 4 := by
        rw [NormedSpace.dyadicFunctional_single]; norm_num
      rw [hu₀_eval]; norm_num
    rw [hval, abs_one] at hlt
    exact lt_irrefl 1 hlt
  linarith

/-- **Refutation of unhypothesized Theorem 1.4 `(b) → (a)`** (`\label{t01}`,
`main.tex:154-161`, `arXiv:2207.09623v1`): there exist a real Banach space `X` (`DyadicLiftSpace`),
a closed linear subspace `V ≤ X` (`dyadicLiftSubspace`), and a nonempty closed bounded family
`ℱ ⊆ ℬ(X)` (`dyadicLiftFamily`) such that `(X, V, ℱ)` exhibits property-$(R_1)$ and `(X, B_V, ℱ)`
exhibits `rcp`, yet `(X, V, ℱ)` does NOT exhibit strong property-$(R_1)$. -/
theorem theorem_1_4_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (V : Submodule ℝ X) (ℱ : Set (Set X)),
      IsClosed (V : Set X) ∧
      ℱ ⊆ closedBoundedSets X ∧
      HasPropertyR1 X (V : Set X) ℱ ∧
      HasRestrictedCenterProperty X ((V : Set X) ∩ closedBall (0 : X) 1) ℱ ∧
      ¬ HasStrongPropertyR1 X (V : Set X) ℱ :=
  ⟨DyadicLiftSpace, inferInstance, inferInstance, inferInstance,
    dyadicLiftSubspace, dyadicLiftFamily, isClosed_dyadicLiftSubspace,
    fun F hF ↦ by
      rw [dyadicLiftFamily, mem_singleton_iff] at hF
      subst hF
      exact ⟨singleton_nonempty _, isClosed_singleton, isBounded_singleton⟩,
    hasPropertyR1_dyadicLift, hasRestrictedCenterProperty_closedBall_dyadicLift,
    not_hasStrongPropertyR1_dyadicLift⟩

end Theorem14Counterexample

section NonVacuityWitness

/-- Joint non-vacuity witness for the repaired Theorem 1.4 (`hasStrongPropertyR1_tfae` in
`Defs.lean`): on the nontrivial Banach space `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)`, the proper closed
nontrivial diagonal subspace `diagSubspace2` and the family `finiteSets` jointly satisfy all
hypotheses of `hasStrongPropertyR1_tfae` (closedness, `closedBoundedSets`, `V`-translation
invariance, and positive-scaling invariance) together with all three equivalent conclusions. -/
theorem hasStrongPropertyR1_tfae_nonvacuity :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (V : Submodule ℝ X) (ℱ : Set (Set X)),
      Nontrivial X ∧ ⊥ < V ∧ V < ⊤ ∧
      IsClosed (V : Set X) ∧
      ℱ ⊆ closedBoundedSets X ∧
      (∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ) ∧
      (∀ F ∈ ℱ, ∀ c : ℝ, 0 < c → (fun x ↦ c • x) '' F ∈ ℱ) ∧
      HasStrongPropertyR1 X (V : Set X) ℱ ∧
      (HasPropertyR1 X (V : Set X) ℱ ∧
        HasRestrictedCenterProperty X ((V : Set X) ∩ closedBall (0 : X) 1) ℱ) ∧
      (∀ v ∈ V, ∀ F ∈ ℱ,
        ∃ z ∈ relChebyshevCenter (V : Set X) F,
          chebyshevRadius v F = relChebyshevRadius (V : Set X) F + ‖v - z‖) := by
  let X : Type := PiLp ∞ (fun _ : Fin 2 ↦ ℝ)
  let V : Submodule ℝ X := diagSubspace2
  let ℱ : Set (Set X) := finiteSets X
  have hVclosed : IsClosed (V : Set X) := Submodule.isClosed_of_finiteDimensional V
  have hℱ : ℱ ⊆ closedBoundedSets X := fun _ hF ↦ ⟨hF.1, hF.2.isClosed, hF.2.isBounded⟩
  have hℱ_trans : ∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ := fun _ hF _ _ ↦
    ⟨hF.1.image _, hF.2.image _⟩
  have hℱ_smul : ∀ F ∈ ℱ, ∀ c : ℝ, 0 < c → (fun x ↦ c • x) '' F ∈ ℱ := fun _ hF _ _ ↦
    ⟨hF.1.image _, hF.2.image _⟩
  have hSR1 : HasStrongPropertyR1 X (V : Set X) ℱ := hasStrongPropertyR1_diagSubspace2
  have htfae := hasStrongPropertyR1_tfae hVclosed hℱ hℱ_trans hℱ_smul
  have hbot : (⊥ : Submodule ℝ X) < V := ⟨bot_le, fun hle ↦ by
    have hmem : WithLp.toLp ∞ (![1, 1] : Fin 2 → ℝ) ∈ V := by
      rw [mem_diagSubspace2_iff]; simp
    have hbot' := hle hmem
    rw [Submodule.mem_bot] at hbot'
    exact one_ne_zero (congrArg (fun x : X ↦ x.ofLp 0) hbot')⟩
  have htop : V < ⊤ := ⟨le_top, fun hle ↦ by
    have hmem : WithLp.toLp ∞ (![1, 0] : Fin 2 → ℝ) ∈ V := hle trivial
    rw [mem_diagSubspace2_iff] at hmem
    simp at hmem⟩
  exact ⟨X, inferInstance, inferInstance, inferInstance, V, ℱ,
    inferInstance, hbot, htop, hVclosed, hℱ, hℱ_trans, hℱ_smul,
    hSR1, htfae.out 1 2 |>.mp hSR1, htfae.out 1 3 |>.mp hSR1⟩

end NonVacuityWitness

end Papers.arxiv_2207_09623
