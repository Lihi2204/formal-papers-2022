module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LongRangeDependence.MonotoneChaining
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Dimension-Free Rademacher Bounds for Normalized Monotone and Bounded-Variation Classes

Defines the normalized function classes `unitMonoClass` and `unitBVClass` and proves dimension-free
$L^2$ Rademacher supremum inequalities for both classes via Abel summation, Jordan decomposition on
sorted sample coordinates, and `ProbabilityTheory.avg_rademacher_sup_monotone_sq_le` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.unitMonoClass`, `Papers.arxiv_2205_00336.unitBVClass`,
  `Papers.arxiv_2205_00336.unitMonoClass_subset_unitBVClass`,
  `Papers.arxiv_2205_00336.const_mem_unitMonoClass`,
  `Papers.arxiv_2205_00336.smul_mem_unitBVClass`: normalized monotone and bounded-TV classes.
- `Papers.arxiv_2205_00336.avg_rademacher_sup_unitMonoClass_sq_le`:
  dimension-free $L^2$ Rademacher bound over `unitMonoClass`.
- `Papers.arxiv_2205_00336.avg_rademacher_sup_unitBVClass_sq_le`:
  dimension-free $L^2$ Rademacher bound over `unitBVClass`.

## Source correspondence

Supports the empirical-process symmetrization steps in
`supplement.tex` (`\ref{thrm-pwl-rate}`, `\ref{thrm-pwc-rate}`,
and `\ref{corollary-pwc-rate}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

/-- Normalized monotone function class $\{u : \mathbb{R} \to [0, 1] \mid u \text{ monotone}\}$. -/
def unitMonoClass : Set (ℝ → ℝ) :=
  {u | (∀ t, u t ∈ Set.Icc 0 1) ∧ Monotone u}

@[simp, grind =]
theorem mem_unitMonoClass_iff {u : ℝ → ℝ} :
    u ∈ unitMonoClass ↔ (∀ t, u t ∈ Set.Icc 0 1) ∧ Monotone u := Iff.rfl

/-- Normalized bounded-variation function class
$\{v : \mathbb{R} \to [-1, 1] \mid TV(v) \le 1\}$. -/
def unitBVClass : Set (ℝ → ℝ) :=
  {v | (∀ t, |v t| ≤ 1) ∧ eVariationOn v Set.univ ≤ 1}

@[simp, grind =]
theorem mem_unitBVClass_iff {v : ℝ → ℝ} :
    v ∈ unitBVClass ↔ (∀ t, |v t| ≤ 1) ∧ eVariationOn v Set.univ ≤ 1 := Iff.rfl

theorem unitMonoClass_subset_unitBVClass : unitMonoClass ⊆ unitBVClass := by
  intro u hu
  refine ⟨fun t ↦ abs_le.mpr ⟨by linarith [(hu.1 t).1], (hu.1 t).2⟩, ?_⟩
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p hp ↦ ?_
  rw [Set.univ_inter]
  calc eVariationOn u (Set.Icc p.1 p.2)
      = ENNReal.ofReal (u p.2 - u p.1) := by
        simpa [dist_eq_norm, Real.norm_of_nonneg (sub_nonneg.mpr (hu.2 hp.2.2))] using
          ((hu.2.monotoneOn Set.univ).mono (Set.subset_univ _)).eVariationOn_eq
            (Set.left_mem_Icc.mpr hp.2.2) (Set.right_mem_Icc.mpr hp.2.2)
    _ ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [(hu.1 p.1).1, (hu.1 p.2).2])

theorem const_mem_unitMonoClass {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    (fun _ : ℝ ↦ c) ∈ unitMonoClass :=
  ⟨fun _ ↦ hc, monotone_const⟩

theorem smul_mem_unitBVClass {c : ℝ} (hc : |c| ≤ 1) {v : ℝ → ℝ} (hv : v ∈ unitBVClass) :
    (fun t ↦ c * v t) ∈ unitBVClass := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hc (hv.1 t) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have hlip : LipschitzWith ⟨|c|, abs_nonneg c⟩ (fun y : ℝ ↦ c * y) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; rfl
    refine (hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)).trans ?_
    exact (mul_le_mul' (ENNReal.coe_le_one_iff.mpr (Subtype.mk_le_mk.mpr hc)) hv.2).trans_eq
      (one_mul 1)

private lemma fin_sum_sub_telescope_desc {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ s : Fin n, (g s.castSucc - g s.succ) = g 0 - g (Fin.last n) := by
  induction n with
  | zero => rw [show Fin.last 0 = (0 : Fin 1) from rfl, sub_self]; exact Fintype.sum_empty _
  | succ k ih =>
    have hcongr : ∑ x : Fin k, (g x.castSucc.castSucc - g x.castSucc.succ) =
        ∑ x : Fin k, (g x.castSucc.castSucc - g x.succ.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [Fin.sum_univ_castSucc, hcongr, ih (fun i ↦ g i.castSucc),
      Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma fin_sum_Ico_sub_telescope_desc {n : ℕ} (g : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ∑ s : Fin n, (if s.1 < k.1 then g s.castSucc - g s.succ else 0) = g 0 - g k := by
  induction n with
  | zero => fin_cases k; simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hk : k = Fin.last (q + 1)
    · subst hk
      have h1 : (∑ x : Fin q, if x.castSucc.1 < (Fin.last (q + 1)).1 then
          g x.castSucc.castSucc - g x.castSucc.succ else 0) =
          ∑ x : Fin q, (g x.castSucc.castSucc - g x.succ.castSucc) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [ite_eq_left (by simp only [Fin.val_castSucc, Fin.val_last]; omega), Fin.castSucc_succ]
      rw [h1, fin_sum_sub_telescope_desc (fun i : Fin (q + 1) ↦ g i.castSucc),
        ite_eq_left (by simp), Fin.castSucc_zero, Fin.succ_last]
      ring
    · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      have h1 : (∑ x : Fin q, if x.castSucc.1 < k'.castSucc.1 then
          g x.castSucc.castSucc - g x.castSucc.succ else 0) =
          ∑ x : Fin q, (if x.1 < k'.1 then g x.castSucc.castSucc - g x.succ.castSucc else 0) :=
        Finset.sum_congr rfl fun x _ ↦ by simp only [Fin.val_castSucc, Fin.castSucc_succ]
      rw [h1, ih (fun i : Fin (q + 1) ↦ g i.castSucc) k',
        ite_eq_right (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
        Fin.castSucc_zero, add_zero]

private lemma abs_sum_mul_antitone_le {m : ℕ} (w e : Fin (m + 1) → ℝ) {g : Fin (m + 1) → ℝ}
    (hg_anti : Antitone g) (hg01 : ∀ r, g r ∈ Set.Icc 0 1) :
    |∑ r : Fin (m + 1), e r * w r * g r| ≤
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), e r * (if r.1 < k.1 then w r else 0)| := by
  let g' : Fin (m + 2) → ℝ := fun k ↦ if hk : k.1 < m + 1 then g ⟨k.1, hk⟩ else 0
  let c : Fin (m + 1) → ℝ := fun s ↦ g' s.castSucc - g' s.succ
  have hc_nn : ∀ s : Fin (m + 1), 0 ≤ c s := fun s ↦ by
    dsimp only [c, g']; rw [dite_eq_left (by simp [s.isLt])]
    split_ifs with h
    · exact sub_nonneg.mpr (hg_anti (Fin.mk_le_mk.mpr (Nat.le_succ s.1)))
    · simpa [sub_zero] using (hg01 ⟨s.1, s.isLt⟩).1
  have hc_sum : ∑ s : Fin (m + 1), c s ≤ 1 := by
    rw [fin_sum_sub_telescope_desc g', show g' 0 = g 0 by simp [g'],
      show g' (Fin.last (m + 1)) = 0 by simp [g'], sub_zero]
    exact (hg01 0).2
  have hg_repr : ∀ r : Fin (m + 1),
      g r = ∑ s : Fin (m + 1), (if r.1 < s.succ.1 then c s else 0) := fun r ↦ by
    have hsplit : ∑ s : Fin (m + 1), c s =
        (∑ s : Fin (m + 1), if s.1 < r.castSucc.1 then c s else 0) +
          ∑ s : Fin (m + 1), if r.1 < s.succ.1 then c s else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsr : s.1 < r.1
      · have hsr' : s.1 < r.castSucc.1 := hsr
        rw [ite_eq_left hsr', ite_eq_right (by simp [Fin.val_succ]; omega), add_zero]
      · have hsr' : ¬ s.1 < r.castSucc.1 := hsr
        rw [ite_eq_right hsr', ite_eq_left (by simp [Fin.val_succ]; omega), zero_add]
    have htel_all := fin_sum_sub_telescope_desc g'
    have htel_pre := fin_sum_Ico_sub_telescope_desc g' r.castSucc
    have hgl : g' (Fin.last (m + 1)) = 0 := by simp [g']
    have hgr : g' r.castSucc = g r := by dsimp only [g']; rw [dite_eq_left (by simp [r.isLt])]; rfl
    dsimp only [c] at htel_all htel_pre hsplit ⊢; linarith
  have hsum_eq : ∑ r : Fin (m + 1), e r * w r * g r =
      ∑ s : Fin (m + 1), c s * ∑ r : Fin (m + 1), e r * (if r.1 < s.succ.1 then w r else 0) := by
    calc ∑ r : Fin (m + 1), e r * w r * g r
        = ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
            c s * (e r * (if r.1 < s.succ.1 then w r else 0)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hg_repr r, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
      _ = ∑ s : Fin (m + 1), c s *
            ∑ r : Fin (m + 1), e r * (if r.1 < s.succ.1 then w r else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  let M := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
    |∑ r : Fin (m + 1), e r * (if r.1 < k.1 then w r else 0)|
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (Finset.le_sup' (f := fun k : Fin (m + 2) ↦
    |∑ r : Fin (m + 1), e r * (if r.1 < k.1 then w r else 0)|) (Finset.mem_univ 0))
  rw [hsum_eq]
  calc |∑ s : Fin (m + 1), c s * ∑ r : Fin (m + 1), e r * (if r.1 < s.succ.1 then w r else 0)|
      ≤ ∑ s : Fin (m + 1), |c s * ∑ r : Fin (m + 1), e r * (if r.1 < s.succ.1 then w r else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin (m + 1), c s * |∑ r : Fin (m + 1), e r * (if r.1 < s.succ.1 then w r else 0)| :=
        Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hc_nn s)]
    _ ≤ ∑ s : Fin (m + 1), c s * M := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun k : Fin (m + 2) ↦
          |∑ r : Fin (m + 1), e r * (if r.1 < k.1 then w r else 0)|) (Finset.mem_univ s.succ))
        (hc_nn s)
    _ = (∑ s : Fin (m + 1), c s) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hc_sum hM_nn
    _ = M := one_mul M

private lemma avg_rademacher_prefix_sq_le {m : ℕ} {w : Fin (m + 1) → ℝ} (hw : ∀ r, 0 ≤ w r) :
    (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool,
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
          |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
            (if r.1 < k.1 then w r else 0)|) ^ 2 ≤
      305 * ∑ r : Fin (m + 1), (w r) ^ 2 := by
  let v : Fin (m + 2) → Fin (m + 1) → ℝ := fun k r ↦ if r.1 < k.1 then w r else 0
  have hv_eq : ∀ ε : Fin (m + 1) → Bool, ∀ k : Fin (m + 2),
      ∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) * (if r.1 < k.1 then w r else 0) =
      ∑ r : Fin (m + 1), if ε r then v k r else -v k r := fun ε k ↦
    Finset.sum_congr rfl fun r _ ↦ by cases ε r <;> dsimp only [v] <;> split_ifs <;> ring
  have hbd := avg_rademacher_sup_monotone_sq_le v (fun r ↦ by simp [v]) fun s r ↦ by
    dsimp only [v]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_succ_of_lt h1) h2
    · exact hw r
    · exact le_rfl
  have hlast : ∀ r : Fin (m + 1), v (Fin.last (m + 1)) r = w r := fun r ↦ by simp [v, r.isLt]
  simp_rw [hv_eq]
  simpa [hlast] using hbd

private lemma avg_rademacher_antitone_bound_sq_le {m : ℕ} (a : Fin (m + 1) → ℝ) :
    let F : (Fin (m + 1) → Bool) → ℝ := fun ε ↦
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
          (if r.1 < k.1 then max (a r) 0 else 0)|) +
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
          (if r.1 < k.1 then max (-a r) 0 else 0)|)
    (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, (F ε) ^ 2 ≤
      610 * ∑ r : Fin (m + 1), (a r) ^ 2 := by
  intro F
  let wPos : Fin (m + 1) → ℝ := fun r ↦ max (a r) 0
  let wNeg : Fin (m + 1) → ℝ := fun r ↦ max (-a r) 0
  have hpos := avg_rademacher_prefix_sq_le (w := wPos) fun r ↦ le_max_right _ _
  have hneg := avg_rademacher_prefix_sq_le (w := wNeg) fun r ↦ le_max_right _ _
  have hpt_sq : ∀ ε : Fin (m + 1) → Bool, (F ε) ^ 2 ≤
      2 * (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
          (if r.1 < k.1 then wPos r else 0)|) ^ 2 +
      2 * (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
          (if r.1 < k.1 then wNeg r else 0)|) ^ 2 := fun ε ↦ by
    dsimp only [F, wPos, wNeg]
    nlinarith [sq_nonneg
      ((Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
          (if r.1 < k.1 then max (a r) 0 else 0)|) -
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
          (if r.1 < k.1 then max (-a r) 0 else 0)|))]
  have hsplit_a : ∀ r : Fin (m + 1), wPos r ^ 2 + wNeg r ^ 2 = (a r) ^ 2 := fun r ↦ by
    dsimp only [wPos, wNeg]
    rcases le_total (a r) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  calc (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, (F ε) ^ 2
      ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, _ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hpt_sq ε) (by positivity)
    _ = 2 * ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, _) +
          2 * ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, _) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 2 * (305 * ∑ r : Fin (m + 1), wPos r ^ 2) +
          2 * (305 * ∑ r : Fin (m + 1), wNeg r ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hpos zero_le_two)
          (mul_le_mul_of_nonneg_left hneg zero_le_two)
    _ = 610 * ∑ r : Fin (m + 1), (a r) ^ 2 := by
        rw [show 2 * (305 * ∑ r, wPos r ^ 2) + 2 * (305 * ∑ r, wNeg r ^ 2) =
          610 * ∑ r : Fin (m + 1), (wPos r ^ 2 + wNeg r ^ 2) by
          rw [Finset.sum_add_distrib]; ring]
        simp_rw [hsplit_a]

private lemma abs_sum_split_antitone_le {m : ℕ} (a e : Fin (m + 1) → ℝ)
    {g : Fin (m + 1) → ℝ} (hg_anti : Antitone g) (hg01 : ∀ r, g r ∈ Set.Icc 0 1) :
    |∑ r : Fin (m + 1), e r * a r * g r| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), e r * (if r.1 < k.1 then max (a r) 0 else 0)|) +
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin (m + 1), e r * (if r.1 < k.1 then max (-a r) 0 else 0)|) := by
  have ha_eq : ∑ r : Fin (m + 1), e r * a r * g r =
      (∑ r : Fin (m + 1), e r * max (a r) 0 * g r) -
        ∑ r : Fin (m + 1), e r * max (-a r) 0 * g r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases le_total (a r) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  rw [ha_eq]
  exact (abs_sub _ _).trans (add_le_add
    (abs_sum_mul_antitone_le _ e hg_anti hg01) (abs_sum_mul_antitone_le _ e hg_anti hg01))

private lemma perm_rademacher_sum_eq {n : ℕ} (perm : Equiv.Perm (Fin n))
    (F : (Fin n → Bool) → ℝ) :
    ∑ ε : Fin n → Bool, F (fun i ↦ ε (perm i)) = ∑ ε : Fin n → Bool, F ε :=
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε i ↦ ε (perm i)
      invFun := fun ε i ↦ ε (perm.symm i)
      left_inv := fun ε ↦ by ext i; simp
      right_inv := fun ε ↦ by ext i; simp }
  e.sum_comp F

/-- Dimension-free $L^2$ Rademacher bound over `unitMonoClass`:
$2^{-n} \sum_{\varepsilon \in \{\pm 1\}^n} (\sup_{u \in \mathcal{U}_{\mathrm{mono}}}
|\sum_{i=1}^n \varepsilon_i a_i u(x_i)|)^2 \le 1220 \sum_{i=1}^n a_i^2$. -/
theorem avg_rademacher_sup_unitMonoClass_sq_le {n : ℕ} (x a : Fin n → ℝ) :
    (2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool,
        (sSup ((fun u : ℝ → ℝ ↦
          |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i * u (x i)|) '' unitMonoClass)) ^ 2 ≤
      1220 * ∑ i : Fin n, (a i) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have himg : ((fun _ : ℝ → ℝ ↦ (0 : ℝ)) '' unitMonoClass) = {0} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm,
        fun h ↦ ⟨fun _ ↦ 0, const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
    simp [himg]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let perm : Equiv.Perm (Fin (m + 1)) := Tuple.sortDesc x
  let a' : Fin (m + 1) → ℝ := a ∘ perm
  let F : (Fin (m + 1) → Bool) → ℝ := fun ε ↦
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
      |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
        (if r.1 < k.1 then max (a' r) 0 else 0)|) +
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
      |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
        (if r.1 < k.1 then max (-a' r) 0 else 0)|)
  have hsup_le : ∀ ε : Fin (m + 1) → Bool,
      sSup ((fun u : ℝ → ℝ ↦
        |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * a i * u (x i)|) '' unitMonoClass) ≤
        F (fun r ↦ ε (perm r)) := fun ε ↦ by
    refine csSup_le ⟨_, ⟨fun _ ↦ 0, const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; dsimp only
    rw [← Equiv.sum_comp (perm : Fin (m + 1) ≃ Fin (m + 1))
      fun i ↦ (if ε i then (1 : ℝ) else -1) * a i * u (x i)]
    exact abs_sum_split_antitone_le a' (fun r ↦ if ε (perm r) then (1 : ℝ) else -1)
      (hu.2.comp_antitone (Tuple.antitone_sortDesc x)) (fun r ↦ hu.1 (x (perm r)))
  have hsq_le : ∀ ε : Fin (m + 1) → Bool,
      (sSup ((fun u : ℝ → ℝ ↦
        |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * a i * u (x i)|) '' unitMonoClass)) ^ 2 ≤
        (F (fun r ↦ ε (perm r))) ^ 2 := fun ε ↦
    pow_le_pow_left₀ (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))
      (hsup_le ε) 2
  calc (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool,
          (sSup ((fun u : ℝ → ℝ ↦
            |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * a i * u (x i)|) ''
              unitMonoClass)) ^ 2
      ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, (F (fun r ↦ ε (perm r))) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hsq_le ε) (by positivity)
    _ = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, (F ε) ^ 2 := by
        rw [perm_rademacher_sum_eq perm (fun ε ↦ (F ε) ^ 2)]
    _ ≤ 610 * ∑ r : Fin (m + 1), (a' r) ^ 2 := avg_rademacher_antitone_bound_sq_le a'
    _ = 610 * ∑ i : Fin (m + 1), (a i) ^ 2 := by
        dsimp only [a', Function.comp_apply]
        rw [Equiv.sum_comp (perm : Fin (m + 1) ≃ Fin (m + 1)) (fun i ↦ (a i) ^ 2)]
    _ ≤ 1220 * ∑ i : Fin (m + 1), (a i) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sum_abs_diff_le_one_of_mem_unitBVClass {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : Monotone y) {v : ℝ → ℝ} (hv : v ∈ unitBVClass) :
    ∑ k : Fin m, |v (y k.succ) - v (y k.castSucc)| ≤ 1 := by
  let u : ℕ → ℝ := fun k ↦ y ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩
  have hu : Monotone u := fun _ _ hij ↦ hy (Fin.mk_le_mk.mpr (min_le_min_right m hij))
  have hsum_edist : ∑ k ∈ Finset.range m, edist (v (u (k + 1))) (v (u k)) ≤ 1 :=
    (eVariationOn.sum_le (f := v) (s := Set.univ) (n := m) hu (fun _ ↦ trivial)).trans hv.2
  have hsum_real : ∑ k ∈ Finset.range m, |v (u (k + 1)) - v (u k)| ≤ 1 := by
    have hfin : ∑ k ∈ Finset.range m, ENNReal.ofReal |v (u (k + 1)) - v (u k)| ≤
        ENNReal.ofReal 1 := by
      simpa only [edist_dist, Real.dist_eq, ENNReal.ofReal_one] using hsum_edist
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hfin
  have hfin_eq : ∑ k : Fin m, |v (y k.succ) - v (y k.castSucc)| =
      ∑ k ∈ Finset.range m, |v (u (k + 1)) - v (u k)| := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : min k.1 m = k.1 := min_eq_left k.isLt.le
    have hk2 : min (k.1 + 1) m = k.1 + 1 := min_eq_left (Nat.succ_le_of_lt k.isLt)
    simp only [u, hk1, hk2]; rfl
  exact hfin_eq.trans_le hsum_real

private lemma partialPosSum_mono_01 {m : ℕ} {d : Fin m → ℝ} (hd : ∑ j : Fin m, |d j| ≤ 1) :
    let p : Fin (m + 1) → ℝ := fun k ↦ ∑ j : Fin m, if j.1 < k.1 then max (d j) 0 else 0
    Monotone p ∧ ∀ k, p k ∈ Set.Icc 0 1 := by
  intro p
  refine ⟨fun k₁ k₂ hle ↦ Finset.sum_le_sum fun j _ ↦ ?_, fun k ↦ ⟨Finset.sum_nonneg fun _ _ ↦
    by split_ifs <;> positivity, (Finset.sum_le_sum fun j _ ↦ ?_).trans hd⟩⟩
  · split_ifs with h1 h2
    · rfl
    · exact absurd (h1.trans_le hle) h2
    · exact le_max_right _ _
    · rfl
  · split_ifs
    · exact max_le (le_abs_self (d j)) (abs_nonneg (d j))
    · exact abs_nonneg (d j)

/-- Dimension-free $L^2$ Rademacher bound over `unitBVClass`:
$2^{-n} \sum_{\varepsilon \in \{\pm 1\}^n} (\sup_{v \in \mathcal{V}_1}
|\sum_{i=1}^n \varepsilon_i a_i v(x_i)|)^2 \le 4882 \sum_{i=1}^n a_i^2$. -/
theorem avg_rademacher_sup_unitBVClass_sq_le {n : ℕ} (x a : Fin n → ℝ) :
    (2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool,
        (sSup ((fun v : ℝ → ℝ ↦
          |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i * v (x i)|) '' unitBVClass)) ^ 2 ≤
      4882 * ∑ i : Fin n, (a i) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have himg : ((fun _ : ℝ → ℝ ↦ (0 : ℝ)) '' unitBVClass) = {0} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm,
        fun h ↦ ⟨fun _ ↦ 0, unitMonoClass_subset_unitBVClass
          (const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩), h.symm⟩⟩
    simp [himg]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let perm : Equiv.Perm (Fin (m + 1)) := Tuple.sort x
  let y : Fin (m + 1) → ℝ := x ∘ perm
  have hy : Monotone y := Tuple.monotone_sort x
  let a' : Fin (m + 1) → ℝ := a ∘ perm
  let aRev : Fin (m + 1) → ℝ := a' ∘ Fin.rev
  let A : (Fin (m + 1) → Bool) → ℝ := fun ε ↦
    |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) * a' r|
  let B : (Fin (m + 1) → Bool) → ℝ := fun ε ↦
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
      |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
        (if r.1 < k.1 then max (aRev r) 0 else 0)|) +
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
      |∑ r : Fin (m + 1), (if ε r then (1 : ℝ) else -1) *
        (if r.1 < k.1 then max (-aRev r) 0 else 0)|)
  have hsup_le : ∀ ε : Fin (m + 1) → Bool,
      sSup ((fun v : ℝ → ℝ ↦
        |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * a i * v (x i)|) '' unitBVClass) ≤
        A (fun r ↦ ε (perm r)) + 2 * B (fun r ↦ ε (perm r.rev)) := fun ε ↦ by
    refine csSup_le ⟨_, ⟨fun _ ↦ 0, unitMonoClass_subset_unitBVClass
      (const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩), rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩; dsimp only
    let d : Fin m → ℝ := fun j ↦ v (y j.succ) - v (y j.castSucc)
    have hvar := sum_abs_diff_le_one_of_mem_unitBVClass hy hv
    have hp := partialPosSum_mono_01 hvar
    have hvar_neg : ∑ j : Fin m, |-d j| ≤ 1 := by simpa only [abs_neg] using hvar
    have hq := partialPosSum_mono_01 (d := -d) hvar_neg
    let p : Fin (m + 1) → ℝ := fun k ↦ ∑ j : Fin m, if j.1 < k.1 then max (d j) 0 else 0
    let q : Fin (m + 1) → ℝ := fun k ↦ ∑ j : Fin m, if j.1 < k.1 then max (-d j) 0 else 0
    have hv_decomp : ∀ k : Fin (m + 1), v (y k) = v (y 0) + p k - q k := fun k ↦ by
      have htel : p k - q k = ∑ j : Fin m, if j.1 < k.1 then d j else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rcases le_total (d j) 0 with h | h
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · simp
      have htel2 := fin_sum_Ico_sub_telescope_desc (fun j : Fin (m + 1) ↦ -v (y j)) k
      have htel3 : ∑ j : Fin m, (if j.1 < k.1 then d j else 0) = v (y k) - v (y 0) := by
        simpa [d, sub_eq_add_neg, add_comm] using htel2
      linarith
    have hsum_perm : ∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * a i * v (x i) =
        v (y 0) * (∑ r : Fin (m + 1), (if ε (perm r) then (1 : ℝ) else -1) * a' r) +
        (∑ r : Fin (m + 1), (if ε (perm r.rev) then (1 : ℝ) else -1) * aRev r * p r.rev) -
        (∑ r : Fin (m + 1), (if ε (perm r.rev) then (1 : ℝ) else -1) * aRev r * q r.rev) := by
      rw [← Equiv.sum_comp (perm : Fin (m + 1) ≃ Fin (m + 1))
        fun i ↦ (if ε i then (1 : ℝ) else -1) * a i * v (x i)]
      have h1 : ∀ r : Fin (m + 1), (if ε (perm r) then (1 : ℝ) else -1) * a' r * v (y r) =
          v (y 0) * ((if ε (perm r) then (1 : ℝ) else -1) * a' r) +
          (if ε (perm r) then (1 : ℝ) else -1) * a' r * p r -
          (if ε (perm r) then (1 : ℝ) else -1) * a' r * q r := fun r ↦ by
        rw [hv_decomp r]; ring
      rw [show ∑ r : Fin (m + 1),
            (if ε (perm r) then (1 : ℝ) else -1) * a (perm r) * v (x (perm r)) =
          ∑ r : Fin (m + 1), (if ε (perm r) then (1 : ℝ) else -1) * a' r * v (y r) from rfl,
        Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      congr 1
      · congr 1
        exact (Equiv.sum_comp (Fin.revPerm : Fin (m + 1) ≃ Fin (m + 1)) fun r ↦
          (if ε (perm r) then (1 : ℝ) else -1) * a' r * p r).symm
      · exact (Equiv.sum_comp (Fin.revPerm : Fin (m + 1) ≃ Fin (m + 1)) fun r ↦
          (if ε (perm r) then (1 : ℝ) else -1) * a' r * q r).symm
    have hp_bd := abs_sum_split_antitone_le aRev (fun r ↦ if ε (perm r.rev) then (1 : ℝ) else -1)
      (hp.1.comp_antitone fun _ _ h ↦ Fin.rev_le_rev.mpr h) (fun r ↦ hp.2 r.rev)
    have hq_bd := abs_sum_split_antitone_le aRev (fun r ↦ if ε (perm r.rev) then (1 : ℝ) else -1)
      (hq.1.comp_antitone fun _ _ h ↦ Fin.rev_le_rev.mpr h) (fun r ↦ hq.2 r.rev)
    rw [hsum_perm]
    calc |v (y 0) * (∑ r : Fin (m + 1), (if ε (perm r) then (1 : ℝ) else -1) * a' r) +
            (∑ r : Fin (m + 1), (if ε (perm r.rev) then (1 : ℝ) else -1) * aRev r * p r.rev) -
            (∑ r : Fin (m + 1), (if ε (perm r.rev) then (1 : ℝ) else -1) * aRev r * q r.rev)|
        ≤ |v (y 0) * ∑ r : Fin (m + 1), (if ε (perm r) then (1 : ℝ) else -1) * a' r| +
            |∑ r : Fin (m + 1), (if ε (perm r.rev) then (1 : ℝ) else -1) * aRev r * p r.rev| +
            |∑ r : Fin (m + 1), (if ε (perm r.rev) then (1 : ℝ) else -1) * aRev r * q r.rev| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 1 * A (fun r ↦ ε (perm r)) + B (fun r ↦ ε (perm r.rev)) + B (fun r ↦ ε (perm r.rev)) :=
          add_le_add (add_le_add (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hv.1 (y 0)) (abs_nonneg _)) hp_bd)
            hq_bd
      _ = A (fun r ↦ ε (perm r)) + 2 * B (fun r ↦ ε (perm r.rev)) := by ring
  have hsq_le : ∀ ε : Fin (m + 1) → Bool,
      (sSup ((fun v : ℝ → ℝ ↦
        |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * a i * v (x i)|) '' unitBVClass)) ^ 2 ≤
        2 * (A (fun r ↦ ε (perm r))) ^ 2 + 8 * (B (fun r ↦ ε (perm r.rev))) ^ 2 := fun ε ↦ by
    have h1 := pow_le_pow_left₀
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) (hsup_le ε) 2
    nlinarith [sq_nonneg (A (fun r ↦ ε (perm r)) - 2 * B (fun r ↦ ε (perm r.rev)))]
  have hA_sq : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, (A ε) ^ 2 =
      ∑ i : Fin (m + 1), (a i) ^ 2 := by
    have hsq_eq : ∑ ε : Fin (m + 1) → Bool, (A ε) ^ 2 =
        ∑ ε : Fin (m + 1) → Bool, (∑ r : Fin (m + 1), if ε r then a' r else -a' r) ^ 2 :=
      Finset.sum_congr rfl fun ε _ ↦ by
        dsimp only [A]; rw [sq_abs]; congr 1
        exact Finset.sum_congr rfl fun r _ ↦ by cases ε r <;> simp
    rw [hsq_eq, sum_rademacher_sq (m + 1) a', zpow_neg, zpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0), one_mul]
    dsimp only [a', Function.comp_apply]
    exact Equiv.sum_comp (perm : Fin (m + 1) ≃ Fin (m + 1)) (fun i ↦ (a i) ^ 2)
  have hB_sq : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, (B ε) ^ 2 ≤
      610 * ∑ i : Fin (m + 1), (a i) ^ 2 := by
    refine (avg_rademacher_antitone_bound_sq_le aRev).trans_eq ?_
    congr 1; dsimp only [aRev, a', Function.comp_apply]
    exact Equiv.sum_comp (Fin.revPerm.trans perm) (fun i ↦ (a i) ^ 2)
  calc (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool,
          (sSup ((fun v : ℝ → ℝ ↦
            |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * a i * v (x i)|) ''
              unitBVClass)) ^ 2
      ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool,
          (2 * (A (fun r ↦ ε (perm r))) ^ 2 + 8 * (B (fun r ↦ ε (perm r.rev))) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hsq_le ε) (by positivity)
    _ = 2 * ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, (A ε) ^ 2) +
          8 * ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * ∑ ε : Fin (m + 1) → Bool, (B ε) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          perm_rademacher_sum_eq perm (fun ε ↦ (A ε) ^ 2),
          show (∑ ε : Fin (m + 1) → Bool, (B fun r ↦ ε (perm r.rev)) ^ 2) =
            ∑ ε : Fin (m + 1) → Bool, (B fun r ↦ ε ((Fin.revPerm.trans perm) r)) ^ 2 from rfl,
          perm_rademacher_sum_eq (Fin.revPerm.trans perm) (fun ε ↦ (B ε) ^ 2)]
        ring
    _ ≤ 2 * (∑ i : Fin (m + 1), (a i) ^ 2) + 8 * (610 * ∑ i : Fin (m + 1), (a i) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hA_sq.le zero_le_two)
          (mul_le_mul_of_nonneg_left hB_sq (by norm_num))
    _ = 4882 * ∑ i : Fin (m + 1), (a i) ^ 2 := by ring

/-- Halved squares of functions in `unitBVClass` remain in `unitBVClass`, because
$y \mapsto \frac{1}{2}\mathrm{clamp}_{[-1,1]}(y)^2$ is $1$-Lipschitz and bounded by $1/2$. -/
theorem half_sq_mem_unitBVClass {v : ℝ → ℝ} (hv : v ∈ unitBVClass) :
    (fun t ↦ (1 / 2 : ℝ) * (v t) ^ 2) ∈ unitBVClass := by
  let clamp : ℝ → ℝ := fun y ↦ max (-1) (min 1 y)
  let phi : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (clamp y) ^ 2
  have hclamp_bd : ∀ y : ℝ, |clamp y| ≤ 1 := fun y ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_lip : ∀ y₁ y₂ : ℝ, |clamp y₁ - clamp y₂| ≤ |y₁ - y₂| := by
    have hstep : ∀ a b : ℝ, clamp a - clamp b ≤ |a - b| := fun a b ↦ by
      dsimp only [clamp]
      rcases le_total a b with hab | hab
      · have hmon : max (-1 : ℝ) (min 1 a) ≤ max (-1) (min 1 b) :=
          max_le_max_left _ (min_le_min_left _ hab)
        linarith [abs_nonneg (a - b)]
      · have h1 : min (1 : ℝ) a ≤ min 1 b + (a - b) := by
          rcases le_total 1 b with hb1 | hb1
          · simp [min_eq_left hb1, min_eq_left (hb1.trans hab)]; linarith
          · simp only [min_eq_right hb1]
            linarith [min_le_right (1 : ℝ) a]
        have h2 : max (-1 : ℝ) (min 1 a) ≤ max (-1) (min 1 b) + (a - b) := by
          rcases le_total (-1 : ℝ) (min 1 a) with hm | hm
          · rw [max_eq_right hm]
            linarith [le_max_right (-1 : ℝ) (min 1 b)]
          · rw [max_eq_left hm]
            linarith [le_max_left (-1 : ℝ) (min 1 b)]
        linarith [le_abs_self (a - b)]
    exact fun y₁ y₂ ↦ abs_le.mpr ⟨by linarith [hstep y₂ y₁, abs_sub_comm y₁ y₂], hstep y₁ y₂⟩
  have hlip : LipschitzWith 1 phi := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hdiff : phi y₁ - phi y₂ = (1 / 2 : ℝ) * (clamp y₁ + clamp y₂) * (clamp y₁ - clamp y₂) := by
      dsimp only [phi]; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |clamp y₁ + clamp y₂| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [hclamp_bd y₁, hclamp_bd y₂])
    calc (1 / 2 : ℝ) * |clamp y₁ + clamp y₂| * |clamp y₁ - clamp y₂|
        ≤ (1 / 2 : ℝ) * 2 * |y₁ - y₂| :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) (hclamp_lip y₁ y₂)
            (abs_nonneg _) (by norm_num)
      _ = |y₁ - y₂| := by ring
  have heq : (fun t ↦ (1 / 2 : ℝ) * (v t) ^ 2) = fun t ↦ phi (v t) := by
    ext t
    have ht := abs_le.mp (hv.1 t)
    have hc : clamp (v t) = v t := by
      dsimp only [clamp]
      rw [min_eq_right ht.2, max_eq_right ht.1]
    dsimp only [phi]; rw [hc]
  rw [heq]
  refine ⟨fun t ↦ ?_, ?_⟩
  · dsimp only [phi]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
    have hc1 := abs_le.mp (hclamp_bd (v t))
    nlinarith [sq_nonneg (clamp (v t))]
  · exact (hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)).trans
      (by simpa using hv.2)

end Papers.arxiv_2205_00336
