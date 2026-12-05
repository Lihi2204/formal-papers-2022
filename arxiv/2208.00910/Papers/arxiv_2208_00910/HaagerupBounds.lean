module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.Lp.TreeSphereHaagerup
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.RadialWalk

import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree

/-!
# Even-Sphere Haagerup Inequality on Semi-Homogeneous Trees

Formalization of the even-sphere Haagerup inequality (`card_levelFinset_even_le`,
`card_levelFinset_odd_le`, `card_descendantFinset_even_mul_le`, `norm_sphereSumCLM_even_two_le`,
`norm_sphereSumCLM_even_haagerup_le`) and restricted `2m`-sphere-sum operators
(`sphereSumPlusCLM`, `sphereSumMinusCLM`, `norm_sphereSumPlusCLM_le`,
`norm_sphereSumMinusCLM_le`) from Casadio Tarabusi and Picardello (`arXiv:2208.00910v1`) under
standard Lean axioms.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
Section 7.5 (`prop:spectra` Haagerup inequality on even spheres of semi-homogeneous trees).
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Semi-Homogeneous Even-Sphere Haagerup Inequality -/

section EvenSphereHaagerup

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

private def evenSphereBound (qPlus qMinus m : ℕ) : ℕ :=
  if 1 ≤ qPlus ∧ 1 ≤ qMinus then (max qPlus qMinus + 1) * max qPlus qMinus * (qPlus * qMinus) ^ m
  else (max qPlus qMinus + 1) ^ (2 * m + 1)

/-- Uniform upper bound on the cardinality of a `2m`-sphere around any vertex `x` in a
semi-homogeneous tree with `1 ≤ qPlus, 1 ≤ qMinus`. -/
theorem card_levelFinset_even_le (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (x : V) (m : ℕ) :
    (h.isTree.levelFinset x (2 * m)).card ≤
      (max qPlus qMinus + 1) * max qPlus qMinus * (qPlus * qMinus) ^ m := by
  have hmax1 : 1 ≤ max qPlus qMinus := le_trans hqPlus (le_max_left _ _)
  cases m with
  | zero =>
    rw [Nat.mul_zero, h.isTree.levelFinset_zero, Finset.card_singleton, pow_zero, mul_one]
    exact Nat.mul_pos (by omega) hmax1
  | succ k =>
    rw [h.card_levelFinset_center_two_mul_succ x k]
    have hd : h.degAt x ≤ max qPlus qMinus := by
      rw [h.degAt_def]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
    have ho : h.oppDegAt x ≤ max qPlus qMinus := by
      rw [h.oppDegAt_def]; split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]
    calc (h.degAt x + 1) * (qPlus * qMinus) ^ k * h.oppDegAt x
        ≤ (max qPlus qMinus + 1) * (qPlus * qMinus) ^ k * max qPlus qMinus := by gcongr
      _ = (max qPlus qMinus + 1) * max qPlus qMinus * (qPlus * qMinus) ^ k := by ring
      _ ≤ (max qPlus qMinus + 1) * max qPlus qMinus * (qPlus * qMinus) ^ (k + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hqPlus hqMinus) (Nat.le_succ k))

private lemma card_levelFinset_even_bound (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (x : V) (m : ℕ) :
    (h.isTree.levelFinset x (2 * m)).card ≤ evenSphereBound qPlus qMinus m := by
  by_cases hpos : 1 ≤ qPlus ∧ 1 ≤ qMinus
  · rw [evenSphereBound, ite_eq_left_iff.mpr fun h' ↦ absurd hpos h']
    exact card_levelFinset_even_le h hpos.1 hpos.2 x m
  · rw [evenSphereBound, ite_eq_right_iff.mpr fun h' ↦ absurd h' hpos]
    have hdeg_le : ∀ v : V, G.degree v ≤ max qPlus qMinus + 1 := fun v ↦ by
      rw [h.degree_eq_degAt_add_one v, h.degAt_def]
      split_ifs <;> [exact Nat.add_le_add_right (le_max_left _ _) 1;
        exact Nat.add_le_add_right (le_max_right _ _) 1]
    have hcard_le : ∀ k : ℕ, (h.isTree.levelFinset x k).card ≤ (max qPlus qMinus + 1) ^ k := by
      intro k; induction k with
      | zero => rw [h.isTree.levelFinset_zero, Finset.card_singleton, pow_zero]
      | succ k ih =>
        rw [h.isTree.card_levelFinset_succ]
        calc ∑ w ∈ h.isTree.levelFinset x k, (h.isTree.childrenFinset x w).card
            ≤ ∑ _w ∈ h.isTree.levelFinset x k, (max qPlus qMinus + 1) :=
              Finset.sum_le_sum fun w _ ↦
                h.isTree.card_childrenFinset_le_of_degree_le x w (hdeg_le w)
          _ ≤ (max qPlus qMinus + 1) ^ (k + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; exact Nat.mul_le_mul_right _ ih
    exact (hcard_le (2 * m)).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

/-- Uniform upper bound on the cardinality of a `(2k + 1)`-sphere around any vertex `x` in a
semi-homogeneous tree with `1 ≤ qPlus`. -/
theorem card_levelFinset_odd_le (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (x : V) (k : ℕ) :
    (h.isTree.levelFinset x (2 * k + 1)).card ≤
      (max qPlus qMinus + 1) * max qPlus qMinus * (qPlus * qMinus) ^ k := by
  rw [h.card_levelFinset_center_two_mul_add_one x k]
  have hd : h.degAt x ≤ max qPlus qMinus := by
    rw [h.degAt_def]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  calc (h.degAt x + 1) * (qPlus * qMinus) ^ k
      ≤ (max qPlus qMinus + 1) * (qPlus * qMinus) ^ k := by gcongr
    _ ≤ (max qPlus qMinus + 1) * max qPlus qMinus * (qPlus * qMinus) ^ k :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (le_trans hqPlus (le_max_left _ _)))

/-- Confluent descendant product bound for `i + j = 2 * m` (`1 ≤ qPlus, 1 ≤ qMinus`). -/
theorem card_descendantFinset_even_mul_le (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (c : V) {i j m : ℕ} (hij : i + j = 2 * m) :
    (h.isTree.descendantFinset o c i).card * (h.isTree.descendantFinset o c j).card ≤
      ((max qPlus qMinus + 1) * max qPlus qMinus) ^ 2 * (qPlus * qMinus) ^ m := by
  have hdesc_le : ∀ k : ℕ, (h.isTree.descendantFinset o c k).card ≤
      (h.isTree.levelFinset c k).card := fun k ↦ Finset.card_le_card fun x hx ↦
    h.isTree.mem_levelFinset_iff.mpr (h.isTree.mem_descendantFinset_iff.mp hx).2
  set C₀ := (max qPlus qMinus + 1) * max qPlus qMinus
  have hpm1 : 1 ≤ qPlus * qMinus := Nat.mul_pos hqPlus hqMinus
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [show j = 2 * (m - a) by omega]
    have ha := (hdesc_le _).trans (card_levelFinset_even_le h hqPlus hqMinus c a)
    have hb := (hdesc_le _).trans (card_levelFinset_even_le h hqPlus hqMinus c (m - a))
    calc (h.isTree.descendantFinset o c (2 * a)).card *
          (h.isTree.descendantFinset o c (2 * (m - a))).card
        ≤ (C₀ * (qPlus * qMinus) ^ a) * (C₀ * (qPlus * qMinus) ^ (m - a)) := Nat.mul_le_mul ha hb
      _ = C₀ ^ 2 * (qPlus * qMinus) ^ m := by
          rw [show (C₀ * (qPlus * qMinus) ^ a) * (C₀ * (qPlus * qMinus) ^ (m - a)) =
            C₀ ^ 2 * ((qPlus * qMinus) ^ a * (qPlus * qMinus) ^ (m - a)) by ring,
            ← pow_add, show a + (m - a) = m by omega]
  · rw [show j = 2 * (m - 1 - a) + 1 by omega]
    have ha := (hdesc_le _).trans (card_levelFinset_odd_le h hqPlus c a)
    have hb := (hdesc_le _).trans (card_levelFinset_odd_le h hqPlus c (m - 1 - a))
    calc (h.isTree.descendantFinset o c (2 * a + 1)).card *
          (h.isTree.descendantFinset o c (2 * (m - 1 - a) + 1)).card
        ≤ (C₀ * (qPlus * qMinus) ^ a) * (C₀ * (qPlus * qMinus) ^ (m - 1 - a)) :=
          Nat.mul_le_mul ha hb
      _ = C₀ ^ 2 * (qPlus * qMinus) ^ (a + (m - 1 - a)) := by rw [pow_add, sq]; ring
      _ ≤ C₀ ^ 2 * (qPlus * qMinus) ^ m :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpm1 (by omega))

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (φ : β → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    (∑ x ∈ s.biUnion t, φ x) ≤ ∑ i ∈ s, ∑ x ∈ t i, φ x := by
  classical
  have h1 : (∑ i ∈ s, ∑ x ∈ t i, φ x) =
      ∑ i ∈ s, ∑ x ∈ s.biUnion t, if x ∈ t i then φ x else 0 :=
    Finset.sum_congr rfl fun i hi ↦ (Finset.sum_congr rfl fun x hx ↦ by simp [hx]).trans
      (Finset.sum_subset (Finset.subset_biUnion_of_mem t hi) fun x _ hx ↦ by simp [hx])
  rw [h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rcases Finset.mem_biUnion.mp hx with ⟨i₀, hi₀, hxi₀⟩
  calc φ x = ∑ i ∈ ({i₀} : Finset α), if x ∈ t i then φ x else 0 := by simp [hxi₀]
    _ ≤ ∑ i ∈ s, if x ∈ t i then φ x else 0 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr hi₀) fun _ _ _ ↦ by split_ifs <;> [exact hφ x; rfl]

private lemma norm_sphereSumCLM_two_le_of_descendant_bound {hG : G.IsTree} (o : V) (n : ℕ)
    {M : ℕ} (hM : ∀ x, (hG.levelFinset x n).card ≤ M) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hdesc : ∀ c i, i ≤ n →
      ((hG.descendantFinset o c i).card : ℝ) *
        ((hG.descendantFinset o c (n - i)).card : ℝ) ≤ C₂ ^ 2) :
    ‖hG.sphereSumCLM n 2 hM‖ ≤ (n + 1 : ℝ) * C₂ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  let T := hG.sphereSumCLM n 2 hM
  change ‖T f‖ ≤ (n + 1 : ℝ) * C₂ * ‖f‖
  suffices hinner : ∀ g : lp (fun _ : V ↦ ℂ) 2,
      ‖inner ℂ g (T f)‖ ≤ (n + 1 : ℝ) * C₂ * ‖g‖ * ‖f‖ by
    rcases eq_or_ne ‖T f‖ 0 with h0 | hpos
    · rw [h0]; positivity
    · have h1 := hinner (T f); rw [show ‖inner ℂ (T f) (T f)‖ = ‖T f‖ ^ 2 by
        simp [inner_self_eq_norm_sq_to_K]] at h1
      refine le_of_mul_le_mul_left ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpos))
      calc ‖T f‖ * ‖T f‖ = ‖T f‖ ^ 2 := (sq _).symm
        _ ≤ (n + 1 : ℝ) * C₂ * ‖T f‖ * ‖f‖ := h1
        _ = ‖T f‖ * ((n + 1 : ℝ) * C₂ * ‖f‖) := by ring
  intro g
  have hsum_pair : Summable fun x : V ↦ ‖T f x * starRingEnd ℂ (g x)‖ := by
    simpa only [norm_mul, starRingEnd_apply, norm_star] using
      SimpleGraph.summable_norm_mul_of_holderConjugate (lp.memℓp (T f)) (lp.memℓp g)
  have hshell_sq : ∀ (k : ℕ) (u : lp (fun _ : V ↦ ℂ) 2),
      Summable (fun c : V ↦ ∑ x ∈ hG.descendantFinset o c k, ‖u x‖ ^ 2) ∧
        (∑' c : V, ∑ x ∈ hG.descendantFinset o c k, ‖u x‖ ^ 2) ≤ ‖u‖ ^ 2 := fun k u ↦ by
    have hu2 : Summable fun x : V ↦ ‖u x‖ ^ 2 := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp u)
    have hfin_le : ∀ F : Finset V,
        (∑ c ∈ F, ∑ x ∈ hG.descendantFinset o c k, ‖u x‖ ^ 2) ≤ ‖u‖ ^ 2 := fun F ↦ by
      rw [← Finset.sum_biUnion fun _ _ _ _ hne ↦ hG.disjoint_descendantFinset o hne k]
      exact (hu2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq (by simpa using
        (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (f := u)).symm)
    exact ⟨summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hfin_le,
      Real.tsum_le_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hfin_le⟩
  have hsplit_i : ∀ i ∈ Finset.range (n + 1),
      Summable (fun c : V ↦ (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
        (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖)) ∧
      (∑' c : V, (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
        (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖)) ≤ C₂ * ‖g‖ * ‖f‖ := fun i hi ↦ by
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let j := n - i
    have hzero : ∀ (k : ℕ) (u : lp (fun _ : V ↦ ℂ) 2), ‖u‖ = 0 →
        ∀ c : V, ∑ x ∈ hG.descendantFinset o c k, ‖u x‖ = 0 := fun k u hu c ↦
      Finset.sum_eq_zero fun x _ ↦ le_antisymm
        (hu ▸ lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u x) (norm_nonneg _)
    rcases eq_or_ne ‖g‖ 0 with hg0 | hgpos
    · simp only [hzero i g hg0, zero_mul, summable_zero, tsum_zero]; exact ⟨trivial, by positivity⟩
    rcases eq_or_ne ‖f‖ 0 with hf0 | hfpos
    · simp only [j, hzero j f hf0, mul_zero, summable_zero, tsum_zero]
      exact ⟨trivial, by positivity⟩
    have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hgpos)
    have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hfpos)
    have hg_sh := hshell_sq i g; have hf_sh := hshell_sq j f
    have hdom2 : Summable fun c : V ↦
        C₂ * ((‖f‖ / (2 * ‖g‖)) * (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
          (‖g‖ / (2 * ‖f‖)) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) :=
      ((hg_sh.1.mul_left _).add (hf_sh.1.mul_left _)).mul_left C₂
    have hterm : ∀ c : V,
        (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖) ≤
          C₂ * ((‖f‖ / (2 * ‖g‖)) * (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
            (‖g‖ / (2 * ‖f‖)) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) := fun c ↦ by
      let A := ∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2
      let B := ∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2
      have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hcs1 : ∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ≤
          Real.sqrt ((hG.descendantFinset o c i).card : ℝ) * Real.sqrt A := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt (hG.descendantFinset o c i) (fun _ ↦ (1 : ℝ))
          (fun x ↦ ‖g x‖)
      have hcs2 : ∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ≤
          Real.sqrt ((hG.descendantFinset o c j).card : ℝ) * Real.sqrt B := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt (hG.descendantFinset o c j) (fun _ ↦ (1 : ℝ))
          (fun y ↦ ‖f y‖)
      have ham : Real.sqrt A * Real.sqrt B ≤ (‖f‖ / (2 * ‖g‖)) * A + (‖g‖ / (2 * ‖f‖)) * B := by
        rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * ‖g‖ * ‖f‖)]
        have hsq1 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
        have hsq2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
        have h2 : 2 * ‖g‖ * ‖f‖ * (Real.sqrt A * Real.sqrt B) ≤ ‖f‖ ^ 2 * A + ‖g‖ ^ 2 * B := by
          nlinarith [sq_nonneg (‖f‖ * Real.sqrt A - ‖g‖ * Real.sqrt B)]
        convert h2 using 1; field_simp
      calc (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖)
          ≤ (Real.sqrt ((hG.descendantFinset o c i).card : ℝ) * Real.sqrt A) *
              (Real.sqrt ((hG.descendantFinset o c j).card : ℝ) * Real.sqrt B) :=
            mul_le_mul hcs1 hcs2 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = Real.sqrt (((hG.descendantFinset o c i).card : ℝ) *
              ((hG.descendantFinset o c j).card : ℝ)) * (Real.sqrt A * Real.sqrt B) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
        _ ≤ C₂ * ((‖f‖ / (2 * ‖g‖)) * A + (‖g‖ / (2 * ‖f‖)) * B) := mul_le_mul
            ((Real.sqrt_le_sqrt (hdesc c i hi_le)).trans_eq (Real.sqrt_sq hC₂)) ham
            (by positivity) hC₂
    have hsumm_c := hdom2.of_nonneg_of_le (fun _ ↦ by positivity) hterm
    refine ⟨hsumm_c, (hsumm_c.tsum_le_tsum hterm hdom2).trans ?_⟩
    rw [tsum_mul_left, (hg_sh.1.mul_left _).tsum_add (hf_sh.1.mul_left _),
      tsum_mul_left, tsum_mul_left]
    calc C₂ * ((‖f‖ / (2 * ‖g‖)) * (∑' c : V, ∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
          (‖g‖ / (2 * ‖f‖)) * (∑' c : V, ∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2))
        ≤ C₂ * ((‖f‖ / (2 * ‖g‖)) * ‖g‖ ^ 2 + (‖g‖ / (2 * ‖f‖)) * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg_sh.2 (by positivity))
            (mul_le_mul_of_nonneg_left hf_sh.2 (by positivity))) hC₂
      _ = C₂ * ‖g‖ * ‖f‖ := by field_simp; ring
  have hfin_pair : ∀ F : Finset V, (∑ x ∈ F, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖) ≤
      ∑ i ∈ Finset.range (n + 1), ∑' c : V, (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
        (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖) := fun F ↦ by
    let P : Finset (V × V) := F.biUnion fun x ↦ (hG.levelFinset x n).image fun y ↦ (x, y)
    have hP_sum : (∑ x ∈ F, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖) =
        ∑ p ∈ P, ‖g p.1‖ * ‖f p.2‖ := by
      rw [Finset.sum_biUnion]
      · exact Finset.sum_congr rfl fun x _ ↦
          (Finset.sum_image (f := fun p : V × V ↦ ‖g p.1‖ * ‖f p.2‖)
            fun _ _ _ _ h12 ↦ (Prod.mk.inj h12).2).symm
      · intro x₁ _ x₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨y₂, _, h12⟩; exact hne (Prod.mk.inj h12).1.symm
    let C : Finset V := P.image fun p ↦ hG.confluent o p.1 p.2
    let t₂ : V → ℕ → Finset (V × V) := fun c i ↦
      (hG.descendantFinset o c i) ×ˢ (hG.descendantFinset o c (n - i))
    let t₁ : ℕ → Finset (V × V) := fun i ↦ C.biUnion fun c ↦ t₂ c i
    have hP_sub : P ⊆ (Finset.range (n + 1)).biUnion t₁ := by
      intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨x, _, hyp⟩
      rcases Finset.mem_image.mp hyp with ⟨y, hyL, rfl⟩; rw [hG.mem_levelFinset_iff] at hyL
      have hdist_eq := hG.dist_eq_dist_confluent_add o x y; rw [hyL, G.dist_comm] at hdist_eq
      set c := hG.confluent o x y; set i := G.dist c x
      have hi_le : i ≤ n := by dsimp [i, c] at hdist_eq ⊢; omega
      have hcy : G.dist c y = n - i := by dsimp [i, c] at hdist_eq ⊢; omega
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_image_of_mem _ hp, Finset.mem_product.mpr
          ⟨hG.mem_descendantFinset_iff.mpr ⟨hG.confluent_isAncestor_left o x y, rfl⟩,
           hG.mem_descendantFinset_iff.mpr ⟨hG.confluent_isAncestor_right o x y, hcy⟩⟩⟩⟩
    calc (∑ x ∈ F, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖)
        = ∑ p ∈ P, ‖g p.1‖ * ‖f p.2‖ := hP_sum
      _ ≤ ∑ p ∈ (Finset.range (n + 1)).biUnion t₁, ‖g p.1‖ * ‖f p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity
      _ ≤ ∑ i ∈ Finset.range (n + 1), ∑ c ∈ C, ∑ p ∈ t₂ c i, ‖g p.1‖ * ‖f p.2‖ :=
          (sum_biUnion_le_of_nonneg _ t₁ _ fun _ ↦ by positivity).trans
            (Finset.sum_le_sum fun i _ ↦ sum_biUnion_le_of_nonneg C (t₂ · i) _ fun _ ↦ by
              positivity)
      _ = ∑ i ∈ Finset.range (n + 1), ∑ c ∈ C, (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
            (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp [t₂]; rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ∑' c : V, (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
            (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖) :=
          Finset.sum_le_sum fun i hi ↦ (hsplit_i i hi).1.sum_le_tsum C fun _ _ ↦ by positivity
  have hRHS_le : (∑ i ∈ Finset.range (n + 1), ∑' c : V,
      (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
        (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖)) ≤ (n + 1 : ℝ) * C₂ * ‖g‖ * ‖f‖ :=
    (Finset.sum_le_sum fun i hi ↦ (hsplit_i i hi).2).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hLHS_summ : Summable fun x : V ↦ ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖ :=
    summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      fun F ↦ (hfin_pair F).trans hRHS_le
  rw [← SimpleGraph.treePairing_eq_inner, SimpleGraph.treePairing_def]
  calc ‖∑' x : V, T f x * starRingEnd ℂ (g x)‖
      ≤ ∑' x : V, ‖T f x * starRingEnd ℂ (g x)‖ := norm_tsum_le_tsum_norm hsum_pair
    _ ≤ ∑' x : V, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖ := hsum_pair.tsum_le_tsum (fun x ↦ by
        rw [norm_mul, starRingEnd_apply, norm_star, SimpleGraph.IsTree.sphereSumCLM_apply]
        calc ‖∑ y ∈ hG.levelFinset x n, f y‖ * ‖g x‖
            ≤ (∑ y ∈ hG.levelFinset x n, ‖f y‖) * ‖g x‖ :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
          _ = ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _) hLHS_summ
    _ ≤ (n + 1 : ℝ) * C₂ * ‖g‖ * ‖f‖ := Real.tsum_le_of_sum_le
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun F ↦ (hfin_pair F).trans hRHS_le

/-- Semi-homogeneous `ℓ²` Haagerup bound on `2m`-spheres:
`‖S_{2m}‖_{ℓ² → ℓ²} ≤ (2m + 1) * C₀ * 𝔮^m` where `C₀ = (max q_+ q_- + 1) * max q_+ q_-`. -/
theorem norm_sphereSumCLM_even_two_le (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (m : ℕ) {M : ℕ}
    (hM : ∀ x, (h.isTree.levelFinset x (2 * m)).card ≤ M) :
    ‖h.isTree.sphereSumCLM (2 * m) 2 hM‖ ≤
      (2 * m + 1 : ℝ) * (((max qPlus qMinus + 1) * max qPlus qMinus : ℕ) : ℝ) *
        (qmean qPlus qMinus) ^ m := by
  let C₀ : ℕ := (max qPlus qMinus + 1) * max qPlus qMinus
  let C₂ : ℝ := (C₀ : ℝ) * (qmean qPlus qMinus) ^ m
  have hdesc : ∀ c i, i ≤ 2 * m → ((h.isTree.descendantFinset o c i).card : ℝ) *
      ((h.isTree.descendantFinset o c (2 * m - i)).card : ℝ) ≤ C₂ ^ 2 := fun c i hi ↦ by
    have hnat := Nat.cast_le (α := ℝ).mpr
      (card_descendantFinset_even_mul_le h hqPlus hqMinus c (Nat.add_sub_of_le hi))
    push_cast at hnat; refine hnat.trans_eq ?_
    have hqm : ((qPlus : ℝ) * qMinus) ^ m = ((qmean qPlus qMinus) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2, pow_mul, qmean_sq]
    dsimp [C₂, C₀]; rw [hqm]; push_cast; ring
  simpa [C₂, C₀, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
    norm_sphereSumCLM_two_le_of_descendant_bound (hG := h.isTree) o (2 * m) hM
      (mul_nonneg (Nat.cast_nonneg C₀) (pow_nonneg (qmean_nonneg qPlus qMinus) m)) hdesc

/-- Full `1 ≤ p ≤ ∞` semi-homogeneous Haagerup bound on `2m`-spheres:
`‖S_{2m}‖_{ℓ^p → ℓ^p} ≤ C₀ * (2m + 1) ^ (1 - τ(p)) * 𝔮 ^ ((1 + τ(p)) * m)`. -/
theorem norm_sphereSumCLM_even_haagerup_le (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hM : ∀ x, (h.isTree.levelFinset x (2 * m)).card ≤
      (max qPlus qMinus + 1) * max qPlus qMinus * (qPlus * qMinus) ^ m) :
    ‖h.isTree.sphereSumCLM (2 * m) p hM‖ ≤
      (((max qPlus qMinus + 1) * max qPlus qMinus : ℕ) : ℝ) *
        (2 * m + 1 : ℝ) ^ (1 - tauExp p) *
        (qmean qPlus qMinus) ^ ((1 + tauExp p) * (m : ℝ)) := by
  let C₀ : ℕ := (max qPlus qMinus + 1) * max qPlus qMinus
  have hC₀_pos : (0 : ℝ) < C₀ := by
    dsimp [C₀]; exact_mod_cast Nat.mul_pos (by omega) (le_trans hqPlus (le_max_left _ _))
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos hqPlus hqMinus
  have hinterp := h.isTree.norm_sphereSumCLM_le_rpow_of_norm_two (2 * m) p hM (by positivity)
    (norm_sphereSumCLM_even_two_le h hqPlus hqMinus m hM)
  rw [← tauExp_def p] at hinterp; refine hinterp.trans_eq ?_
  have hMcast : (((C₀ * (qPlus * qMinus) ^ m : ℕ) : ℝ)) =
      (C₀ : ℝ) * (qmean qPlus qMinus) ^ ((2 : ℝ) * (m : ℝ)) := by
    push_cast
    rw [← qmean_sq qPlus qMinus, ← pow_mul, ← Real.rpow_natCast _ (2 * m)]
    push_cast; rfl
  change ((((C₀ * (qPlus * qMinus) ^ m : ℕ) : ℝ))) ^ tauExp p *
      ((2 * m + 1 : ℝ) * (C₀ : ℝ) * (qmean qPlus qMinus) ^ m) ^ (1 - tauExp p) = _
  rw [hMcast, ← Real.rpow_natCast (qmean qPlus qMinus) m,
    Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hqm_pos.le _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hqm_pos.le _),
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * m + 1) hC₀_pos.le,
    ← Real.rpow_mul hqm_pos.le, ← Real.rpow_mul hqm_pos.le]
  calc (C₀ : ℝ) ^ tauExp p * (qmean qPlus qMinus) ^ (2 * (m : ℝ) * tauExp p) *
        ((2 * m + 1 : ℝ) ^ (1 - tauExp p) * (C₀ : ℝ) ^ (1 - tauExp p) *
          (qmean qPlus qMinus) ^ ((m : ℝ) * (1 - tauExp p)))
      = ((C₀ : ℝ) ^ tauExp p * (C₀ : ℝ) ^ (1 - tauExp p)) * (2 * m + 1 : ℝ) ^ (1 - tauExp p) *
          ((qmean qPlus qMinus) ^ (2 * (m : ℝ) * tauExp p) *
            (qmean qPlus qMinus) ^ ((m : ℝ) * (1 - tauExp p))) := by ring
    _ = (C₀ : ℝ) * (2 * m + 1 : ℝ) ^ (1 - tauExp p) *
          (qmean qPlus qMinus) ^ ((1 + tauExp p) * (m : ℝ)) := by
        rw [← Real.rpow_add hC₀_pos, add_sub_cancel, Real.rpow_one, ← Real.rpow_add hqm_pos]
        congr 2; ring

section RestrictedSphereSums

local notation "S₊[" G ", " o "]" => evenParitySet G o
local notation "S₋[" G ", " o "]" => (evenParitySet G o)ᶜ
local notation "ℓp₊[" G ", " o ", " p "]" => lp (fun _ : ↑(evenParitySet G o) ↦ ℂ) p
local notation "ℓp₋[" G ", " o ", " p "]" => lp (fun _ : ↑(evenParitySet G o)ᶜ ↦ ℂ) p

private lemma norm_restrict_comp_extend_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set V)
    [DecidablePred (· ∈ S)] (T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p) :
    ‖lp.restrictCLM p S ∘L T ∘L lp.extendCLM p S‖ ≤ ‖T‖ := by
  have hr : ‖lp.restrictCLM p S‖ ≤ 1 := by
    change ‖LinearMap.mkContinuous _ 1 _‖ ≤ 1; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have he : ‖lp.extendCLM p S‖ ≤ 1 := by
    change ‖LinearMap.mkContinuous _ 1 _‖ ≤ 1; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hr (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _) zero_le_one).trans <| by
      simpa using mul_le_mul_of_nonneg_left he (norm_nonneg T)

/-- Restricted `2m`-sphere-sum operator `S_{2m}^+` on `ℓ^p(V_+)`. -/
noncomputable def sphereSumPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
  lp.restrictCLM p S₊[G, o] ∘L
    h.isTree.sphereSumCLM (2 * m) p (fun x ↦ card_levelFinset_even_bound h x m) ∘L
    lp.extendCLM p S₊[G, o]

/-- Definitional unfolding of `sphereSumPlusCLM`. -/
theorem sphereSumPlusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∀ f : ℓp₊[G, o, p], ∀ u : ↑S₊[G, o],
      sphereSumPlusCLM h m p f u =
        ∑ y ∈ h.isTree.levelFinset u.1 (2 * m), lp.extendCLM p S₊[G, o] f y := fun f u ↦ by
  simp [sphereSumPlusCLM]

/-- Pointwise evaluation of `sphereSumPlusCLM`. -/
@[simp] theorem sphereSumPlusCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℓp₊[G, o, p]) (u : ↑S₊[G, o]) :
    sphereSumPlusCLM h m p f u =
      ∑ y ∈ h.isTree.levelFinset u.1 (2 * m), lp.extendCLM p S₊[G, o] f y :=
  sphereSumPlusCLM_def h m p f u

/-- `sphereSumPlusCLM` at `m = 0` is the identity operator. -/
@[simp] theorem sphereSumPlusCLM_zero (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    sphereSumPlusCLM h 0 p = ContinuousLinearMap.id ℂ ℓp₊[G, o, p] := by
  ext f u; simp [u.2]

/-- Restricted `2m`-sphere-sum operator `S_{2m}^-` on `ℓ^p(V_-)`. -/
noncomputable def sphereSumMinusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ℓp₋[G, o, p] →L[ℂ] ℓp₋[G, o, p] :=
  lp.restrictCLM p S₋[G, o] ∘L
    h.isTree.sphereSumCLM (2 * m) p (fun x ↦ card_levelFinset_even_bound h x m) ∘L
    lp.extendCLM p S₋[G, o]

/-- Definitional unfolding of `sphereSumMinusCLM`. -/
theorem sphereSumMinusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∀ f : ℓp₋[G, o, p], ∀ u : ↑S₋[G, o],
      sphereSumMinusCLM h m p f u =
        ∑ y ∈ h.isTree.levelFinset u.1 (2 * m), lp.extendCLM p S₋[G, o] f y := fun f u ↦ by
  simp [sphereSumMinusCLM]

/-- Pointwise evaluation of `sphereSumMinusCLM`. -/
@[simp] theorem sphereSumMinusCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℓp₋[G, o, p]) (u : ↑S₋[G, o]) :
    sphereSumMinusCLM h m p f u =
      ∑ y ∈ h.isTree.levelFinset u.1 (2 * m), lp.extendCLM p S₋[G, o] f y :=
  sphereSumMinusCLM_def h m p f u

/-- `sphereSumMinusCLM` at `m = 0` is the identity operator. -/
@[simp] theorem sphereSumMinusCLM_zero (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    sphereSumMinusCLM h 0 p = ContinuousLinearMap.id ℂ ℓp₋[G, o, p] := by
  ext f u; simp [lp.extendCLM_apply_mem p S₋[G, o] f u.2]

private lemma sphereSumCLM_even_congr (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    h.isTree.sphereSumCLM (2 * m) p (fun x ↦ card_levelFinset_even_bound h x m) =
      h.isTree.sphereSumCLM (2 * m) p (fun x ↦ card_levelFinset_even_le h hqPlus hqMinus x m) := by
  ext f x; simp

/-- Full `1 ≤ p ≤ ∞` Haagerup bound for `sphereSumPlusCLM`. -/
theorem norm_sphereSumPlusCLM_le (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖sphereSumPlusCLM h m p‖ ≤
      (((max qPlus qMinus + 1) * max qPlus qMinus : ℕ) : ℝ) *
        (2 * m + 1 : ℝ) ^ (1 - tauExp p) *
        (qmean qPlus qMinus) ^ ((1 + tauExp p) * (m : ℝ)) := by
  have h1 := norm_restrict_comp_extend_le p S₊[G, o]
    (h.isTree.sphereSumCLM (2 * m) p (fun x ↦ card_levelFinset_even_bound h x m))
  rw [sphereSumCLM_even_congr h hqPlus hqMinus m p] at h1
  exact h1.trans (norm_sphereSumCLM_even_haagerup_le h hqPlus hqMinus m p _)

/-- Full `1 ≤ p ≤ ∞` Haagerup bound for `sphereSumMinusCLM`. -/
theorem norm_sphereSumMinusCLM_le (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖sphereSumMinusCLM h m p‖ ≤
      (((max qPlus qMinus + 1) * max qPlus qMinus : ℕ) : ℝ) *
        (2 * m + 1 : ℝ) ^ (1 - tauExp p) *
        (qmean qPlus qMinus) ^ ((1 + tauExp p) * (m : ℝ)) := by
  have h1 := norm_restrict_comp_extend_le p S₋[G, o]
    (h.isTree.sphereSumCLM (2 * m) p (fun x ↦ card_levelFinset_even_bound h x m))
  rw [sphereSumCLM_even_congr h hqPlus hqMinus m p] at h1
  exact h1.trans (norm_sphereSumCLM_even_haagerup_le h hqPlus hqMinus m p _)

end RestrictedSphereSums

end EvenSphereHaagerup

end Papers.arxiv_2208_00910
