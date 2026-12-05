module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.AuxiliaryH
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.Asymptotics

import Papers.arxiv_2207_00926.CovarianceSigns
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup

/-!
# Source Erratum Counterexample for Corollary 1 (`arXiv:2207.00926v1`)

This module proves `erratum_corollary_asym_var`, a counterexample showing that the formula `V1(t)`
printed in Corollary 1 (`FDP-JASA.tex:225, 229`), which substitutes $p_1 \bar{\xi}(1 - \bar{\xi})$
for $\sum_{j \in \mathcal{H}_1} \xi_j (1 - \xi_j)$, fails to give
$\mathrm{Var}(\mathrm{FDP}(t)) / (V_1(t) + V_2(t)) \to 1$ in general when the alternative signals
have unequal rejection probabilities, even under independent tests satisfying every hypothesis of
Theorem 1 and Corollary 1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Source Erratum Counterexample for Literal Corollary 1 (`V1`) -/

section Corollary1Erratum

private def erratumMu (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun k =>
    if k.val % 3 = 0 then (0 : ℝ) else if k.val % 3 = 1 then 1 else 5

private lemma erratum_p0_eq (p : ℕ) : p0 (erratumMu p) = (p + 2) / 3 := by
  rw [p0_def]
  let f : Fin ((p + 2) / 3) → Fin p := fun j => ⟨3 * j.val, by have := j.isLt; omega⟩
  have hf_inj : Function.Injective f := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have him : (Finset.univ : Finset (Fin ((p + 2) / 3))).image f = H0 (erratumMu p) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_H0_iff]
    constructor
    · rintro ⟨j, rfl⟩
      change (if (3 * j.val) % 3 = 0 then (0 : ℝ) else
        if (3 * j.val) % 3 = 1 then 1 else 5) = 0
      have hm : (3 * j.val) % 3 = 0 := by omega
      simp [hm]
    · intro hk
      change (if k.val % 3 = 0 then (0 : ℝ) else
        if k.val % 3 = 1 then 1 else 5) = 0 at hk
      have hkmod : k.val % 3 = 0 := by
        split_ifs at hk with h0 h1 <;> [exact h0; norm_num at hk; norm_num at hk]
      refine ⟨⟨k.val / 3, by have := k.isLt; omega⟩, Fin.ext (by dsimp [f]; omega)⟩
  rw [← him, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma erratum_p1_eq (p : ℕ) : p1 (erratumMu p) = p - (p + 2) / 3 := by
  have hsum := p0_add_p1 (erratumMu p)
  rw [erratum_p0_eq p] at hsum
  omega

private lemma erratum_hp0_ev : ∀ᶠ (p : ℕ) in atTop, 0 < p0 (erratumMu p) := by
  filter_upwards [eventually_ge_atTop 1] with p hp
  rw [erratum_p0_eq p]
  omega

private lemma erratum_hp1_ev : ∀ᶠ (p : ℕ) in atTop, 0 < p1 (erratumMu p) := by
  filter_upwards [eventually_ge_atTop 6] with p hp
  rw [erratum_p1_eq p]
  omega

private lemma erratum_h_ratio :
    Filter.limsup (fun p =>
      ((((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) /
        ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)) : ℝ) : EReal)) atTop < 1 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hev : ∀ᶠ (p : ℕ) in atTop,
      ((((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) /
        ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)) : ℝ) : EReal) ≤
        ((3 / 4 : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 6] with p hp
    have hp0_le : 4 * p0 (erratumMu p) ≤ 3 * p1 (erratumMu p) := by
      rw [erratum_p0_eq p, erratum_p1_eq p]; omega
    have hp1_pos' : 0 < p1 (erratumMu p) := by rw [erratum_p1_eq p]; omega
    have hp1_pos_r : (0 : ℝ) < p1 (erratumMu p) := Nat.cast_pos.mpr hp1_pos'
    have hxi : (1 / 2 : ℝ) ≤ xiBar (1 / 2) (erratumMu p) := xiBar_ge_t ht hp1_pos'
    have hp0_le_r : 4 * (p0 (erratumMu p) : ℝ) ≤ 3 * (p1 (erratumMu p) : ℝ) := by
      exact_mod_cast hp0_le
    have hden_pos : 0 < (p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p) :=
      (mul_pos hp1_pos_r ht.1).trans_le (mul_le_mul_of_nonneg_left hxi hp1_pos_r.le)
    have hreal : ((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) /
        ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)) ≤ 3 / 4 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) ≤
          (3 / 4 : ℝ) * ((p1 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) := by nlinarith
      have h2 : (3 / 4 : ℝ) * ((p1 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) ≤
          (3 / 4 : ℝ) * ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxi hp1_pos_r.le) (by norm_num)
      exact h1.trans h2
    exact_mod_cast hreal
  have hls : Filter.limsup (fun p =>
      ((((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) /
        ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)) : ℝ) : EReal)) atTop ≤
      ((3 / 4 : ℝ) : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) hev
  exact hls.trans_lt (by exact_mod_cast (by norm_num : (3 / 4 : ℝ) < 1))

private lemma erratum_hcond0 :
    ∃ δ : ℝ, 0 < δ ∧
      (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |(1 : Matrix (Fin p) (Fin p) ℝ) i j|) =O[atTop]
        fun p : ℕ => (p : ℝ) ^ (2 - δ) := by
  refine ⟨1, one_pos, IsBigO.of_bound 1 ?_⟩
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hsum : ∑ i : Fin p, ∑ j : Fin p, |(1 : Matrix (Fin p) (Fin p) ℝ) i j| = (p : ℝ) := by
    have hpt : ∀ i : Fin p,
        ∑ j : Fin p, |(1 : Matrix (Fin p) (Fin p) ℝ) i j| = 1 := fun i => by
      have h2 : ∑ j : Fin p, |(1 : Matrix (Fin p) (Fin p) ℝ) i j| =
          ∑ j : Fin p, if j = i then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ => by
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h]
      simp [h2]
    rw [Finset.sum_congr rfl fun i _ => hpt i]
    simp
  rw [hsum, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]

private lemma erratum_hcond1 :
    ∀ᶠ (p : ℕ) in atTop,
      (Cmax (1 / 2) / (phiPdf (zQuantile (1 / 2)) * |zQuantile (1 / 2)|)) *
          (∑ i ∈ H1 (erratumMu p), ∑ j ∈ H0 (erratumMu p),
            if erratumMu p i ∈ Set.Icc (-muRoot (1 / 2)) (muRoot (1 / 2)) then
              (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 2 else 0) ≤
        ∑ i ∈ H0 (erratumMu p), ∑ j ∈ H0 (erratumMu p),
          if i ≠ j then (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 2 else 0 := by
  refine Eventually.of_forall fun p => ?_
  have hlhs : ∑ i ∈ H1 (erratumMu p), ∑ j ∈ H0 (erratumMu p),
      (if erratumMu p i ∈ Set.Icc (-muRoot (1 / 2)) (muRoot (1 / 2)) then
        (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
      have hne : i ≠ j :=
        fun h => (Finset.disjoint_right.mp (disjoint_H0_H1 (erratumMu p)) hi) (h ▸ hj)
      simp [hne]
  rw [hlhs, mul_zero]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma erratum_hcond2 :
    ∃ C > 0, ∀ᶠ (p : ℕ) in atTop,
      C * (∑ i ∈ H1 (erratumMu p), ∑ j ∈ H1 (erratumMu p),
          if i ≠ j then (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (erratumMu p), ∑ j ∈ H0 (erratumMu p),
          if i ≠ j then (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 2 else 0) + (p : ℝ) := by
  refine ⟨1, one_pos, Eventually.of_forall fun p => ?_⟩
  have hlhs : (∑ i ∈ H1 (erratumMu p), ∑ j ∈ H1 (erratumMu p),
      if i ≠ j then (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases h : i = j <;> simp [h]
  rw [hlhs, mul_zero]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    by split_ifs <;> positivity) (Nat.cast_nonneg _)

private lemma erratum_hcond3 :
    (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p,
        if i ≠ j then (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 4 else 0)
      =o[atTop] fun p : ℕ =>
        (∑ i ∈ H0 (erratumMu p), ∑ j ∈ H0 (erratumMu p),
          if i ≠ j then (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 2 else 0) +
          (p0 (erratumMu p) : ℝ) := by
  have hzero : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p,
      if i ≠ j then (1 : Matrix (Fin p) (Fin p) ℝ) i j ^ 4 else 0) = 0 := by
    ext p
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases h : i = j <;> simp [h]
  rw [hzero]
  exact isLittleO_zero _ _

private lemma erratum_V2_zero (t : ℝ) (p : ℕ) :
    V2 t (erratumMu p) (1 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  have hSigma : (1 : Matrix (Fin p) (Fin p) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hdiag : ∀ k, (1 : Matrix (Fin p) (Fin p) ℝ) k k = 1 := fun k => by simp
  have hcov_zero : ∀ i j : Fin p, i ≠ j →
      covTest t (erratumMu p) (1 : Matrix (Fin p) (Fin p) ℝ) i j = 0 := fun i j hij => by
    rw [covTest_eq_bivariateRejectCov t (erratumMu p) hSigma hdiag i j]
    have h0 : (1 : Matrix (Fin p) (Fin p) ℝ) i j = 0 := by simp [hij]
    rw [h0, bivariateRejectCov_zero]
  rw [V2_def]
  have s00 : ∑ i ∈ H0 (erratumMu p), ∑ j ∈ H0 (erratumMu p),
      (if i < j then covTest t (erratumMu p) (1 : Matrix (Fin p) (Fin p) ℝ) i j else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      split_ifs with h
      · exact hcov_zero i j h.ne
      · rfl
  have s01 : ∑ i ∈ H0 (erratumMu p), ∑ j ∈ H1 (erratumMu p),
      covTest t (erratumMu p) (1 : Matrix (Fin p) (Fin p) ℝ) i j = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      hcov_zero i j (fun h => Finset.disjoint_left.mp (disjoint_H0_H1 (erratumMu p)) hi (h ▸ hj))
  have s11 : ∑ i ∈ H1 (erratumMu p), ∑ j ∈ H1 (erratumMu p),
      (if i < j then covTest t (erratumMu p) (1 : Matrix (Fin p) (Fin p) ℝ) i j else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      split_ifs with h
      · exact hcov_zero i j h.ne
      · rfl
  rw [s00, s01, s11]
  ring

private lemma erratum_sum_sq_xi_low {p : ℕ} (hp : 6 ≤ p) :
    (p : ℝ) / 4 * ((xiFun (1 / 2) 5 - xiFun (1 / 2) 1) ^ 2 / 2) ≤
      ∑ j ∈ H1 (erratumMu p),
        (xiFun (1 / 2) (erratumMu p j) - xiBar (1 / 2) (erratumMu p)) ^ 2 := by
  set x1 : ℝ := xiFun (1 / 2) 1
  set x5 : ℝ := xiFun (1 / 2) 5
  set m : ℕ := p / 3
  let a : Fin m → Fin p := fun j => ⟨3 * j.val + 1, by have := j.isLt; omega⟩
  let b : Fin m → Fin p := fun j => ⟨3 * j.val + 2, by have := j.isLt; omega⟩
  have ha_inj : Function.Injective a := fun u v h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [a] at this; omega)
  have hb_inj : Function.Injective b := fun u v h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [b] at this; omega)
  have ha_mem : ∀ j : Fin m, a j ∈ H1 (erratumMu p) := fun j => by
    rw [mem_H1_iff]
    change (if (3 * j.val + 1) % 3 = 0 then (0 : ℝ) else
      if (3 * j.val + 1) % 3 = 1 then 1 else 5) ≠ 0
    have hm : (3 * j.val + 1) % 3 = 1 := by omega
    simp [hm]
  have hb_mem : ∀ j : Fin m, b j ∈ H1 (erratumMu p) := fun j => by
    rw [mem_H1_iff]
    change (if (3 * j.val + 2) % 3 = 0 then (0 : ℝ) else
      if (3 * j.val + 2) % 3 = 1 then 1 else 5) ≠ 0
    have hm : (3 * j.val + 2) % 3 = 2 := by omega
    simp [hm]
  have ha_val : ∀ j : Fin m, erratumMu p (a j) = 1 := fun j => by
    change (if (3 * j.val + 1) % 3 = 0 then (0 : ℝ) else
      if (3 * j.val + 1) % 3 = 1 then 1 else 5) = 1
    have hm : (3 * j.val + 1) % 3 = 1 := by omega
    simp [hm]
  have hb_val : ∀ j : Fin m, erratumMu p (b j) = 5 := fun j => by
    change (if (3 * j.val + 2) % 3 = 0 then (0 : ℝ) else
      if (3 * j.val + 2) % 3 = 1 then 1 else 5) = 5
    have hm : (3 * j.val + 2) % 3 = 2 := by omega
    simp [hm]
  set Sa : Finset (Fin p) := Finset.univ.image a
  set Sb : Finset (Fin p) := Finset.univ.image b
  have hdisj : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨u, _, rfl⟩ := hx1
    obtain ⟨v, _, hv⟩ := hx2
    have hv_val := congrArg Fin.val hv
    dsimp [a, b] at hv_val
    omega
  have hsub : Sa ∪ Sb ⊆ H1 (erratumMu p) := by
    refine Finset.union_subset ?_ ?_
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨u, _, rfl⟩ := hx
      exact ha_mem u
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨u, _, rfl⟩ := hx
      exact hb_mem u
  have hle_sub :
      ∑ j ∈ Sa ∪ Sb, (xiFun (1 / 2) (erratumMu p j) - xiBar (1 / 2) (erratumMu p)) ^ 2 ≤
        ∑ j ∈ H1 (erratumMu p),
          (xiFun (1 / 2) (erratumMu p j) - xiBar (1 / 2) (erratumMu p)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rw [Finset.sum_union hdisj, Finset.sum_image (fun u _ v _ h => ha_inj h),
    Finset.sum_image (fun u _ v _ h => hb_inj h)] at hle_sub
  have hpair : (m : ℝ) * ((x5 - x1) ^ 2 / 2) ≤
      (∑ j : Fin m, (xiFun (1 / 2) (erratumMu p (a j)) - xiBar (1 / 2) (erratumMu p)) ^ 2) +
        (∑ j : Fin m, (xiFun (1 / 2) (erratumMu p (b j)) - xiBar (1 / 2) (erratumMu p)) ^ 2) := by
    have hpt1 : ∀ j : Fin m,
        (xiFun (1 / 2) (erratumMu p (a j)) - xiBar (1 / 2) (erratumMu p)) ^ 2 =
          (x1 - xiBar (1 / 2) (erratumMu p)) ^ 2 := fun j => by rw [ha_val j]
    have hpt2 : ∀ j : Fin m,
        (xiFun (1 / 2) (erratumMu p (b j)) - xiBar (1 / 2) (erratumMu p)) ^ 2 =
          (x5 - xiBar (1 / 2) (erratumMu p)) ^ 2 := fun j => by rw [hb_val j]
    rw [Finset.sum_congr rfl fun j _ => hpt1 j, Finset.sum_congr rfl fun j _ => hpt2 j,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    have h2sq : (x5 - x1) ^ 2 / 2 ≤
        (x1 - xiBar (1 / 2) (erratumMu p)) ^ 2 + (x5 - xiBar (1 / 2) (erratumMu p)) ^ 2 := by
      nlinarith [sq_nonneg (x1 + x5 - 2 * xiBar (1 / 2) (erratumMu p))]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hm_ge : (p : ℝ) / 4 ≤ (m : ℝ) := by
    have h4m : (p : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : p ≤ 4 * (p / 3))
    linarith
  have hlast : (p : ℝ) / 4 * ((x5 - x1) ^ 2 / 2) ≤ (m : ℝ) * ((x5 - x1) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right hm_ge (by positivity)
  exact hlast.trans (hpair.trans hle_sub)

private lemma erratum_V1_ratio_bd {p : ℕ} (hp : 6 ≤ p) :
    0 < V1Exact (1 / 2) (erratumMu p) ∧
      0 < V1 (1 / 2) (erratumMu p) ∧
      V1Exact (1 / 2) (erratumMu p) ≤
        (1 - ((xiFun (1 / 2) 5 - xiFun (1 / 2) 1) ^ 2 / 288) / 8) *
          V1 (1 / 2) (erratumMu p) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set x1 : ℝ := xiFun (1 / 2) 1
  set x5 : ℝ := xiFun (1 / 2) 5
  have hx_lt : x1 < x5 := strictMonoOn_xiFun_Ici ht (Set.mem_Ici.mpr (by norm_num))
    (Set.mem_Ici.mpr (by norm_num)) (by norm_num : (1 : ℝ) < 5)
  set c_gap : ℝ := (x5 - x1) ^ 2 / 288
  have hc_gap_pos : 0 < c_gap := by
    have : 0 < x5 - x1 := sub_pos.mpr hx_lt
    positivity
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp0_ge : (p : ℝ) / 3 ≤ (p0 (erratumMu p) : ℝ) := by
    have h3 : (p : ℝ) ≤ 3 * (p0 (erratumMu p) : ℝ) := by
      rw [erratum_p0_eq p]; exact_mod_cast (by omega : p ≤ 3 * ((p + 2) / 3))
    linarith
  have hp1_pos' : 0 < p1 (erratumMu p) := by rw [erratum_p1_eq p]; omega
  have hxi_ge : (1 / 2 : ℝ) ≤ xiBar (1 / 2) (erratumMu p) := xiBar_ge_t ht hp1_pos'
  have hxi_lt : xiBar (1 / 2) (erratumMu p) < 1 := xiBar_lt_one ht hp1_pos'
  have hxi_nn : 0 ≤ xiBar (1 / 2) (erratumMu p) := (xiBar_pos ht hp1_pos').le
  set D : ℝ := (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) +
    (p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)
  have hsum_p : (p0 (erratumMu p) : ℝ) + (p1 (erratumMu p) : ℝ) = (p : ℝ) := by
    exact_mod_cast p0_add_p1 (erratumMu p)
  have hD_ge : (p : ℝ) / 2 ≤ D := by
    dsimp only [D]
    calc (p : ℝ) / 2 = ((p0 (erratumMu p) : ℝ) + (p1 (erratumMu p) : ℝ)) * (1 / 2 : ℝ) := by
          rw [hsum_p]; ring
      _ = (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) + (p1 (erratumMu p) : ℝ) * (1 / 2 : ℝ) := by ring
      _ ≤ (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) +
            (p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p) := by gcongr
  have hD_le : D ≤ (p : ℝ) := by
    dsimp only [D]
    calc (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) +
          (p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)
        ≤ (p0 (erratumMu p) : ℝ) * 1 + (p1 (erratumMu p) : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hxi_lt.le (Nat.cast_nonneg _))
      _ = (p : ℝ) := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hV1Ex_pos : 0 < V1Exact (1 / 2) (erratumMu p) := by
    rw [V1Exact_def]
    have hp0_pos : (0 : ℝ) < p0 (erratumMu p) := lt_of_lt_of_le (by positivity) hp0_ge
    have hxi_pos : 0 < xiBar (1 / 2) (erratumMu p) := xiBar_pos ht hp1_pos'
    have hp1r : (0 : ℝ) < p1 (erratumMu p) := Nat.cast_pos.mpr hp1_pos'
    have hterm1_pos : 0 < ((p1 (erratumMu p) : ℝ) ^ 2 * xiBar (1 / 2) (erratumMu p) ^ 2 / D ^ 4) *
        ((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2)) := by positivity
    have hterm2_nn : 0 ≤ ((p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4) *
        ∑ j ∈ H1 (erratumMu p),
          xiFun (1 / 2) (erratumMu p j) * (1 - xiFun (1 / 2) (erratumMu p j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (xiFun_pos (1 / 2) (erratumMu p j)).le
          (sub_nonneg.mpr (xiFun_lt_one ht (erratumMu p j)).le))
    change 0 < ((p1 (erratumMu p) : ℝ) ^ 2 * xiBar (1 / 2) (erratumMu p) ^ 2 / D ^ 4) *
        ((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2)) +
      ((p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4) *
        ∑ j ∈ H1 (erratumMu p),
          xiFun (1 / 2) (erratumMu p j) * (1 - xiFun (1 / 2) (erratumMu p j))
    linarith
  have hV1_up : V1 (1 / 2) (erratumMu p) ≤ 8 / (p : ℝ) := by
    rw [V1_def]
    change ((p1 (erratumMu p) : ℝ) ^ 2 * xiBar (1 / 2) (erratumMu p) ^ 2 / D ^ 4) *
        ((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2)) +
        ((p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4) *
          ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p) *
            (1 - xiBar (1 / 2) (erratumMu p))) ≤ 8 / (p : ℝ)
    have hP1_le_D : ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)) ^ 2 ≤ D ^ 2 := by
      have h1 : (p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p) ≤ D := by
        dsimp only [D]; linarith [mul_nonneg (Nat.cast_nonneg (p0 (erratumMu p))) ht.1.le]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hxi_nn) h1 2
    have hP0_le_D : ((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) ^ 2 ≤ D ^ 2 := by
      have h1 : (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) ≤ D := by
        dsimp only [D]; linarith [mul_nonneg (Nat.cast_nonneg (p1 (erratumMu p))) hxi_nn]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht.1.le) h1 2
    have hD2_ge : (p : ℝ) ^ 2 / 4 ≤ D ^ 2 := by nlinarith
    have hinv2 : (D ^ 2)⁻¹ ≤ 4 / (p : ℝ) ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hD_pos) (sq_pos_of_pos hp_pos)]
      linarith
    have h1a : (p1 (erratumMu p) : ℝ) ^ 2 * xiBar (1 / 2) (erratumMu p) ^ 2 / D ^ 4 ≤
        (D ^ 2)⁻¹ := by
      rw [show (p1 (erratumMu p) : ℝ) ^ 2 * xiBar (1 / 2) (erratumMu p) ^ 2 =
          ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)) ^ 2 by ring,
        div_le_iff₀ (pow_pos hD_pos 4)]
      calc ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p)) ^ 2 ≤ D ^ 2 := hP1_le_D
        _ = (D ^ 2)⁻¹ * D ^ 4 := by field_simp [hD_pos.ne']
    have h1b : (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2) ≤ (p : ℝ) := by
      have hp0_p : (p0 (erratumMu p) : ℝ) ≤ (p : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (p1 (erratumMu p))]
      nlinarith [Nat.cast_nonneg (α := ℝ) (p0 (erratumMu p))]
    have h2a : (p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4 ≤ (D ^ 2)⁻¹ := by
      rw [show (p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 =
          ((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) ^ 2 by ring, div_le_iff₀ (pow_pos hD_pos 4)]
      calc ((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ)) ^ 2 ≤ D ^ 2 := hP0_le_D
        _ = (D ^ 2)⁻¹ * D ^ 4 := by field_simp [hD_pos.ne']
    have h2b : (p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p) *
        (1 - xiBar (1 / 2) (erratumMu p)) ≤ (p : ℝ) := by
      have h01 : xiBar (1 / 2) (erratumMu p) * (1 - xiBar (1 / 2) (erratumMu p)) ≤ 1 := by
        nlinarith
      have hp1_p : (p1 (erratumMu p) : ℝ) ≤ (p : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (p0 (erratumMu p))]
      nlinarith [Nat.cast_nonneg (α := ℝ) (p1 (erratumMu p))]
    have ht1_nn : 0 ≤ (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2) := by
      have : (0 : ℝ) ≤ p0 (erratumMu p) := Nat.cast_nonneg _
      positivity
    have ht2_nn : 0 ≤ (p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p) *
        (1 - xiBar (1 / 2) (erratumMu p)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hxi_nn) (sub_nonneg.mpr hxi_lt.le)
    have hterm1 : (p1 (erratumMu p) : ℝ) ^ 2 * xiBar (1 / 2) (erratumMu p) ^ 2 / D ^ 4 *
        ((p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2)) ≤ 4 / (p : ℝ) := by
      calc _ ≤ (4 / (p : ℝ) ^ 2) * (p : ℝ) :=
            mul_le_mul (h1a.trans hinv2) h1b ht1_nn (by positivity)
        _ = 4 / (p : ℝ) := by field_simp [hp_pos.ne']
    have hterm2 : (p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4 *
        ((p1 (erratumMu p) : ℝ) * xiBar (1 / 2) (erratumMu p) *
          (1 - xiBar (1 / 2) (erratumMu p))) ≤ 4 / (p : ℝ) := by
      calc _ ≤ (4 / (p : ℝ) ^ 2) * (p : ℝ) :=
            mul_le_mul (h2a.trans hinv2) h2b ht2_nn (by positivity)
        _ = 4 / (p : ℝ) := by field_simp [hp_pos.ne']
    calc _ ≤ 4 / (p : ℝ) + 4 / (p : ℝ) := add_le_add hterm1 hterm2
      _ = 8 / (p : ℝ) := by ring
  have hdiff_eq : V1 (1 / 2) (erratumMu p) - V1Exact (1 / 2) (erratumMu p) =
      ((p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4) *
        ∑ j ∈ H1 (erratumMu p),
          (xiFun (1 / 2) (erratumMu p j) - xiBar (1 / 2) (erratumMu p)) ^ 2 := by
    have hSigma : (1 : Matrix (Fin p) (Fin p) ℝ).PosSemidef := Matrix.PosSemidef.one
    have hdiag : ∀ k, (1 : Matrix (Fin p) (Fin p) ℝ) k k = 1 := fun k => by simp
    let Pp := multivariateGaussian (erratumMu p) (1 : Matrix (Fin p) (Fin p) ℝ)
    have h1 : Var[fun z => mTerm (1 / 2) (erratumMu p) z; Pp] =
        V1Exact (1 / 2) (erratumMu p) := by
      change Var[fun z => mTerm (1 / 2) (erratumMu p) (id z); Pp] = _
      rw [variance_mTerm_eq_V1Exact_add_V2 (by omega) ht HasLaw.id hSigma hdiag,
        erratum_V2_zero (1 / 2) p, add_zero]
    have h2 : Var[fun z => mTerm (1 / 2) (erratumMu p) z; Pp] = V1 (1 / 2) (erratumMu p) -
        ((p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4) *
          ∑ j ∈ H1 (erratumMu p),
            (xiFun (1 / 2) (erratumMu p j) - xiBar (1 / 2) (erratumMu p)) ^ 2 := by
      change Var[fun z => mTerm (1 / 2) (erratumMu p) (id z); Pp] = _
      rw [variance_mTerm_eq_V1_add_V2_sub (by omega) ht HasLaw.id hSigma hdiag,
        erratum_V2_zero (1 / 2) p, add_zero]
    linarith
  have hsum_low := erratum_sum_sq_xi_low hp
  have hgap : c_gap / (p : ℝ) ≤ V1 (1 / 2) (erratumMu p) - V1Exact (1 / 2) (erratumMu p) := by
    rw [hdiff_eq]
    have hnum_ge : (p : ℝ) ^ 2 / 36 ≤ (p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 := by
      have h1 : (p : ℝ) / 6 ≤ (p0 (erratumMu p) : ℝ) * (1 / 2 : ℝ) := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      linarith
    have hD4_le : D ^ 4 ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ hD_pos.le hD_le 4
    have hinv4 : ((p : ℝ) ^ 4)⁻¹ ≤ (D ^ 4)⁻¹ :=
      inv_anti₀ (pow_pos hD_pos 4) hD4_le
    have hcoef : (1 / (36 * (p : ℝ) ^ 2)) ≤
        (p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4 := by
      rw [div_eq_mul_inv]
      calc 1 / (36 * (p : ℝ) ^ 2) = ((p : ℝ) ^ 2 / 36) * ((p : ℝ) ^ 4)⁻¹ := by
            field_simp [hp_pos.ne']
        _ ≤ ((p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) * (D ^ 4)⁻¹ :=
            mul_le_mul hnum_ge hinv4 (by positivity) (by positivity)
    calc c_gap / (p : ℝ)
        = (1 / (36 * (p : ℝ) ^ 2)) * ((p : ℝ) / 4 * ((x5 - x1) ^ 2 / 2)) := by
          dsimp only [c_gap]; field_simp [hp_pos.ne']; ring
      _ ≤ ((p0 (erratumMu p) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / D ^ 4) *
            ∑ j ∈ H1 (erratumMu p),
              (xiFun (1 / 2) (erratumMu p j) - xiBar (1 / 2) (erratumMu p)) ^ 2 :=
          mul_le_mul hcoef hsum_low (by positivity) (by positivity)
  have hV1_pos : 0 < V1 (1 / 2) (erratumMu p) := by
    have hcg : 0 < c_gap / (p : ℝ) := div_pos hc_gap_pos hp_pos
    linarith
  have hgap2 : (c_gap / 8) * V1 (1 / 2) (erratumMu p) ≤ c_gap / (p : ℝ) := by
    calc (c_gap / 8) * V1 (1 / 2) (erratumMu p) ≤ (c_gap / 8) * (8 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hV1_up (by positivity)
      _ = c_gap / (p : ℝ) := by ring
  refine ⟨hV1Ex_pos, hV1_pos, by linarith⟩

/-- **Source erratum witness for Corollary 1 (`FDP-JASA.tex:225, 229`)**: with independent tests
(`Sigma = 1`), `t = 1 / 2`, and periodic signals `μ_k = 0, 1, 5` for `k % 3 = 0, 1, 2`
(so `p0 = (p + 2) / 3`, `p1 ≈ 2p / 3`, and `ξ_1 ≠ ξ_5`), all hypotheses of Theorem 1 and
Corollary 1 hold (`0 < p0`, `0 < p1`, `limsup ≤ 3 / 4 < 1`, `(Cond-0)`–`(Cond-3)`), yet
`Var[fdpVal] / (V1 + V2)` remains bounded strictly below `1`, refuting
`Tendsto (Var[fdpVal] / (V1 + V2)) atTop (𝓝 1)`. -/
theorem erratum_corollary_asym_var :
    let t : ℝ := 1 / 2
    let μ : ∀ p : ℕ, EuclideanSpace ℝ (Fin p) := fun _ =>
      WithLp.toLp 2 fun k => if k.val % 3 = 0 then (0 : ℝ) else if k.val % 3 = 1 then 1 else 5
    let Sigma : ∀ p : ℕ, Matrix (Fin p) (Fin p) ℝ := fun _ => 1
    let P : ∀ p : ℕ, Measure (EuclideanSpace ℝ (Fin p)) := fun p =>
      multivariateGaussian (μ p) (Sigma p)
    t ∈ Set.Ioo 0 1 ∧
    (∀ p, (Sigma p).PosSemidef) ∧
    (∀ p k, Sigma p k k = 1) ∧
    (∀ᶠ (p : ℕ) in atTop, 0 < p0 (μ p)) ∧
    (∀ᶠ (p : ℕ) in atTop, 0 < p1 (μ p)) ∧
    (Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1) ∧
    (∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ)) ∧
    (∀ᶠ (p : ℕ) in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ∧
    (∃ C > 0, ∀ᶠ (p : ℕ) in atTop,
      C * (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) + (p : ℝ)) ∧
    ((fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0) =o[atTop]
      fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ)) ∧
    ¬ Tendsto (fun p : ℕ =>
        Var[fun z => fdpVal t (μ p) z; P p] / (V1 t (μ p) + V2 t (μ p) (Sigma p)))
      atTop (𝓝 1) := by
  intro t μ Sigma P
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hSigma : ∀ p, (Sigma p).PosSemidef := fun _ => Matrix.PosSemidef.one
  have hdiag : ∀ p k, Sigma p k k = 1 := fun _ k => by simp [Sigma]
  refine ⟨ht, hSigma, hdiag, erratum_hp0_ev, erratum_hp1_ev, erratum_h_ratio,
    erratum_hcond0, erratum_hcond1, erratum_hcond2, erratum_hcond3, ?_⟩
  intro htend_v1
  have htend_ex := corollary_asym_var_exact (Z := fun _ => id) ht
    (fun _ => HasLaw.id) hSigma hdiag erratum_hp0_ev erratum_hp1_ev erratum_h_ratio
    erratum_hcond0 erratum_hcond1 erratum_hcond2 erratum_hcond3
  set x1 : ℝ := xiFun (1 / 2) 1
  set x5 : ℝ := xiFun (1 / 2) 5
  have hx_lt : x1 < x5 := strictMonoOn_xiFun_Ici ht (Set.mem_Ici.mpr (by norm_num))
    (Set.mem_Ici.mpr (by norm_num)) (by norm_num : (1 : ℝ) < 5)
  set c_gap : ℝ := (x5 - x1) ^ 2 / 288
  have hc_gap_pos : 0 < c_gap := by
    have : 0 < x5 - x1 := sub_pos.mpr hx_lt
    positivity
  have heps1 : 0 < c_gap / 16 := by positivity
  have heps2 : 0 < c_gap / 32 := by positivity
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htend_ex (c_gap / 16) heps1
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htend_v1 (c_gap / 32) heps2
  set p := max 6 (max N1 N2)
  have hp6 : 6 ≤ p := le_max_left _ _
  have h1 := hN1 p (le_trans (le_max_left _ _) (le_max_right 6 _))
  have h2 := hN2 p (le_trans (le_max_right _ _) (le_max_right 6 _))
  obtain ⟨hV1Ex_pos, hV1_pos, hV1Ex_le⟩ := erratum_V1_ratio_bd hp6
  have hV2_ep : V2 t (erratumMu p) (Sigma p) = 0 := erratum_V2_zero t p
  have hV2_p : V2 t (μ p) (Sigma p) = 0 := erratum_V2_zero t p
  have hV1Ex_eq : V1Exact t (erratumMu p) = V1Exact (1 / 2) (erratumMu p) := rfl
  have hV1_eq : V1 t (μ p) = V1 (1 / 2) (erratumMu p) := rfl
  have hvar_eq : Var[fun ω => fdpVal t (erratumMu p) (id ω);
      multivariateGaussian (erratumMu p) (Sigma p)] = Var[fun z => fdpVal t (μ p) z; P p] := rfl
  rw [hV2_ep, add_zero, hV1Ex_eq, hvar_eq] at h1
  rw [hV2_p, add_zero, hV1_eq] at h2
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hex_up : Var[fun z => fdpVal t (μ p) z; P p] / V1Exact (1 / 2) (erratumMu p) ≤
      1 + c_gap / 16 := by
    linarith [h1.2]
  have hv1_low : 1 - c_gap / 32 < Var[fun z => fdpVal t (μ p) z; P p] /
      V1 (1 / 2) (erratumMu p) := by
    linarith [h2.1]
  have hv1_up : Var[fun z => fdpVal t (μ p) z; P p] /
      V1 (1 / 2) (erratumMu p) ≤ (1 + c_gap / 16) * (1 - c_gap / 8) := by
    have hF_le : Var[fun z => fdpVal t (μ p) z; P p] ≤
        (1 + c_gap / 16) * V1Exact (1 / 2) (erratumMu p) := (div_le_iff₀ hV1Ex_pos).mp hex_up
    have hF_le2 : Var[fun z => fdpVal t (μ p) z; P p] ≤
        (1 + c_gap / 16) * ((1 - c_gap / 8) * V1 (1 / 2) (erratumMu p)) :=
      hF_le.trans (mul_le_mul_of_nonneg_left hV1Ex_le (by positivity))
    exact (div_le_iff₀ hV1_pos).mpr (hF_le2.trans_eq (mul_assoc _ _ _).symm)
  nlinarith [hc_gap_pos]

end Corollary1Erratum

end Papers.arxiv_2207_00926

end
