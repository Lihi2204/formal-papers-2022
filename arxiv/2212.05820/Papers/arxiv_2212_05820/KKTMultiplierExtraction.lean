module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2212_05820.ActiveSupportReduction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# KKT Multiplier Extraction via Nonlinear Programming (Lemma 3)

This module proves the positive-variance KKT multiplier extraction step of Lemma 3
(`minimum_condition`, lines 349–392) of Tomohiro Nishiyama, *"Lower Bounds for the Total Variation
Distance Given Means and Variances of Distributions"* (`arXiv:2212.05820v2`):

- `extract_kkt_of_activeSupport_isLocalMinOn`: formulates the restricted smooth
  `Optimization.NonlinearProgram` on `EuclideanSpace ℝ (Fin (3 * m))`, proves LICQ via Lemma 4
  (`lem_constraints`), and applies
  `Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ` to obtain
  `KKTSupportConds x' p' q' lam nu s`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory Optimization
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Smoothness and Fréchet Derivative Helpers on `EuclideanSpace` -/

private lemma contDiffAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (z : E) (hf : ∀ i ∈ s, ContDiffAt ℝ 1 (f i) z) :
    ContDiffAt ℝ 1 (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (df : ι → StrongDual ℝ E) (z : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (df i) z) :
    HasFDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, df i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) z
  | insert a s ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    have hdf : ∑ i ∈ insert a s, df i = df a + ∑ i ∈ s, df i := Finset.sum_insert ha
    rw [heq, hdf]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def yCoord (m : ℕ) (z : EuclideanSpace ℝ (Fin (3 * m))) (j : Fin m) : ℝ :=
  z ⟨j.1, by omega⟩

private def uCoord (m : ℕ) (z : EuclideanSpace ℝ (Fin (3 * m))) (j : Fin m) : ℝ :=
  z ⟨m + j.1, by omega⟩

private def vCoord (m : ℕ) (z : EuclideanSpace ℝ (Fin (3 * m))) (j : Fin m) : ℝ :=
  z ⟨2 * m + j.1, by omega⟩

private def packCoords (m : ℕ) (y u v : Fin m → ℝ) : EuclideanSpace ℝ (Fin (3 * m)) :=
  WithLp.toLp 2 fun k ↦
    if h1 : k.1 < m then y ⟨k.1, h1⟩
    else if h2 : k.1 < 2 * m then u ⟨k.1 - m, by omega⟩
    else v ⟨k.1 - 2 * m, by omega⟩

private lemma yCoord_packCoords (m : ℕ) (y u v : Fin m → ℝ) (j : Fin m) :
    yCoord m (packCoords m y u v) j = y j := by
  simp [yCoord, packCoords, j.2]

private lemma uCoord_packCoords (m : ℕ) (y u v : Fin m → ℝ) (j : Fin m) :
    uCoord m (packCoords m y u v) j = u j := by
  have h1 : ¬ m + j.1 < m := by omega
  have h2 : m + j.1 < 2 * m := by omega
  simp [uCoord, packCoords, h1, h2]

private lemma vCoord_packCoords (m : ℕ) (y u v : Fin m → ℝ) (j : Fin m) :
    vCoord m (packCoords m y u v) j = v j := by
  have h1 : ¬ 2 * m + j.1 < m := by omega
  have h2 : ¬ 2 * m + j.1 < 2 * m := by omega
  simp [vCoord, packCoords, h1, h2]

private lemma contDiffAt_coord {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin d) ↦ w k) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt

private lemma hasFDerivAt_coord {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w k) (EuclideanSpace.proj (𝕜 := ℝ) k) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

private lemma hasFDerivAt_weight_mul_y {d : ℕ} (kw ky : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w kw * w ky)
      (z kw • EuclideanSpace.proj (𝕜 := ℝ) ky + z ky • EuclideanSpace.proj (𝕜 := ℝ) kw) z :=
  (hasFDerivAt_coord kw z).mul (hasFDerivAt_coord ky z)

private lemma hasFDerivAt_weight_mul_y_sq {d : ℕ} (kw ky : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w kw * w ky ^ 2)
      (z kw • ((2 * z ky ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) ky) +
        (z ky ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) kw) z := by
  convert (hasFDerivAt_coord kw z).mul ((hasFDerivAt_coord ky z).pow 2) using 2
  simp [nsmul_eq_mul]

private lemma proj_single_one {d : ℕ} (k l : Fin d) :
    (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single l (1 : ℝ)) =
      if l = k then 1 else 0 := by
  by_cases h : l = k <;> simp [h]


/-! ### KKT Multiplier Extraction via `Optimization.NonlinearProgram` -/

private lemma restricted_system_alpha_zero {m : ℕ} {x' p' q' : Fin m → ℝ}
    (hx'_inj : Function.Injective x')
    (hp_nn : ∀ i, 0 ≤ p' i) (hp_sum : ∑ i, p' i = 1)
    (hq_nn : ∀ i, 0 ≤ q' i) (hq_sum : ∑ i, q' i = 1)
    (hact : ∀ i, 0 < p' i + q' i)
    (hpq_ne : p' ≠ q')
    (hσP : 0 < ∑ i, p' i * x' i ^ 2 - (∑ i, p' i * x' i) ^ 2)
    (hσQ : 0 < ∑ i, q' i * x' i ^ 2 - (∑ i, q' i * x' i) ^ 2)
    (α : Fin 6 → ℝ)
    (hy_eq : ∀ i, p' i * (α 1 + 2 * α 2 * x' i) + q' i * (α 4 + 2 * α 5 * x' i) = 0)
    (hpq_p : ∀ i, p' i ≠ q' i → 0 < p' i → 0 < q' i → α 0 + α 1 * x' i + α 2 * x' i ^ 2 = 0)
    (hpq_q : ∀ i, p' i ≠ q' i → 0 < p' i → 0 < q' i → α 3 + α 4 * x' i + α 5 * x' i ^ 2 = 0)
    (hq0_p : ∀ i, 0 < p' i → q' i = 0 → α 0 + α 1 * x' i + α 2 * x' i ^ 2 = 0)
    (hp0_q : ∀ i, p' i = 0 → 0 < q' i → α 3 + α 4 * x' i + α 5 * x' i ^ 2 = 0)
    (hpeq_sum : ∀ i, p' i = q' i → 0 < p' i →
      (α 0 + α 1 * x' i + α 2 * x' i ^ 2) + (α 3 + α 4 * x' i + α 5 * x' i ^ 2) = 0) :
    ∀ k : Fin 6, α k = 0 := by
  classical
  let lam : Fin 3 → ℝ := ![α 0, α 1, α 2]
  let nu : Fin 3 → ℝ := ![α 3, α 4, α 5]
  have hphi (t : ℝ) : qPoly lam t = α 0 + α 1 * t + α 2 * t ^ 2 := by
    simp only [qPoly_apply]; dsimp [lam]
  have hphi' (t : ℝ) : qPolyDeriv lam t = α 1 + 2 * α 2 * t := by
    simp only [qPolyDeriv_apply]; dsimp [lam]
  have hpsi (t : ℝ) : qPoly nu t = α 3 + α 4 * t + α 5 * t ^ 2 := by
    simp only [qPoly_apply]; dsimp [nu]
  have hpsi' (t : ℝ) : qPolyDeriv nu t = α 4 + 2 * α 5 * t := by
    simp only [qPolyDeriv_apply]; dsimp [nu]
  have hvert : ∀ c : Fin 3 → ℝ, ∀ a b : ℝ, a ≠ b →
      qPoly c a = 0 → qPolyDeriv c a = 0 → qPoly c b = 0 → c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    intro c a b hab hva hda hvb
    have hform : ∀ u, qPoly c u = c 2 * (u - a) ^ 2 := by
      intro u; simp only [qPoly_apply, qPolyDeriv_apply] at hva hda ⊢
      linear_combination hva + (u - a) * hda
    have hc2 : c 2 = 0 := by
      have hm := hform b; rw [hvb] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hab.symm))
    simp only [qPoly_apply, qPolyDeriv_apply] at hva hda
    have hc1 : c 1 = 0 := by rw [hc2] at hda; linarith
    have hc0 : c 0 = 0 := by rw [hc2, hc1] at hva; linarith
    exact ⟨hc0, hc1, hc2⟩
  have hthree : ∀ c : Fin 3 → ℝ, ∀ a1 a2 a3 : ℝ, a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      qPoly c a1 = 0 → qPoly c a2 = 0 → qPoly c a3 = 0 → c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    intro c a1 a2 a3 h12 h13 h23 h1 h2 h3
    have hlin : c 1 + c 2 * (a1 + a2) = 0 := by
      simp only [qPoly_apply] at h1 h2
      have hm : (a2 - a1) * (c 1 + c 2 * (a1 + a2)) = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr h12.symm)
    have hform : ∀ u, qPoly c u = c 2 * (u - a1) * (u - a2) := by
      intro u; simp only [qPoly_apply] at h1 ⊢; linear_combination h1 + (u - a1) * hlin
    have hc2 : c 2 = 0 := by
      have hm := hform a3; rw [h3] at hm
      rcases mul_eq_zero.mp hm.symm with hm1 | h0
      · exact (mul_eq_zero.mp hm1).resolve_right (sub_ne_zero.mpr h13.symm)
      · exact False.elim ((sub_ne_zero.mpr h23.symm) h0)
    have hc1 : c 1 = 0 := by rw [hc2] at hlin; linarith
    simp only [qPoly_apply] at h1
    have hc0 : c 0 = 0 := by rw [hc2, hc1] at h1; linarith
    exact ⟨hc0, hc1, hc2⟩
  have htwo_deriv : ∀ c : Fin 3 → ℝ, ∀ a1 a2 : ℝ, a1 ≠ a2 →
      qPoly c a1 = 0 → qPoly c a2 = 0 → qPolyDeriv c a1 = 0 → c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    intro c a1 a2 h12 h1 h2 hd1
    simp only [qPoly_apply, qPolyDeriv_apply] at h1 h2 hd1
    have hlin : c 1 + c 2 * (a1 + a2) = 0 := by
      have hm : (a2 - a1) * (c 1 + c 2 * (a1 + a2)) = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr h12.symm)
    have hc2 : c 2 = 0 := by
      have hm : c 2 * (a2 - a1) = 0 := by linear_combination hlin - hd1
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr h12.symm)
    have hc1 : c 1 = 0 := by rw [hc2] at hd1; linarith
    have hc0 : c 0 = 0 := by rw [hc2, hc1] at h1; linarith
    exact ⟨hc0, hc1, hc2⟩
  have hgoal : (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) ∧ (α 3 = 0 ∧ α 4 = 0 ∧ α 5 = 0) →
      ∀ k : Fin 6, α k = 0 := by
    rintro ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩⟩ k
    fin_cases k <;> assumption
  apply hgoal
  let Npq : Finset (Fin m) := Finset.univ.filter fun i ↦ p' i ≠ q' i ∧ 0 < p' i ∧ 0 < q' i
  let Npeq : Finset (Fin m) := Finset.univ.filter fun i ↦ p' i = q' i ∧ 0 < p' i
  let Nq0 : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < p' i ∧ q' i = 0
  let Np0 : Finset (Fin m) := Finset.univ.filter fun i ↦ p' i = 0 ∧ 0 < q' i
  have hother_p : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      0 < ∑ i, w i * x' i ^ 2 - (∑ i, w i * x' i) ^ 2 →
      ∀ i1, ∃ i2 ≠ i1, 0 < w i2 := by
    intro w hw_nn hw_sum hσ i1
    by_contra hno; push Not at hno
    have hw_z : ∀ j ≠ i1, w j = 0 := fun j hj ↦ le_antisymm (hno j hj) (hw_nn j)
    have hw1 : w i1 = 1 := by
      rw [← hw_sum, Finset.sum_eq_single i1]
      · intro j _ hj; exact hw_z j hj
      · simp
    have hs1 : ∑ i, w i * x' i = x' i1 := by
      rw [Finset.sum_eq_single i1]
      · simp [hw1]
      · intro j _ hj; simp [hw_z j hj]
      · simp
    have hs2 : ∑ i, w i * x' i ^ 2 = x' i1 ^ 2 := by
      rw [Finset.sum_eq_single i1]
      · simp [hw1]
      · intro j _ hj; simp [hw_z j hj]
      · simp
    rw [hs1, hs2, sub_self] at hσ
    exact lt_irrefl 0 hσ
  by_cases h3 : 3 ≤ Npq.card
  · obtain ⟨s3, hs3_sub, hs3_card⟩ := Finset.exists_subset_card_eq h3
    rw [Finset.card_eq_three] at hs3_card
    rcases hs3_card with ⟨i1, i2, i3, h12, h13, h23, rfl⟩
    have hi1 := (Finset.mem_filter.mp (hs3_sub (Finset.mem_insert_self i1 _))).2
    have hi2 := (Finset.mem_filter.mp
      (hs3_sub (Finset.mem_insert_of_mem (Finset.mem_insert_self i2 _)))).2
    have hi3 := (Finset.mem_filter.mp
      (hs3_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self i3))))).2
    refine ⟨hthree lam (x' i1) (x' i2) (x' i3) (hx'_inj.ne h12) (hx'_inj.ne h13) (hx'_inj.ne h23)
        (by rw [hphi]; exact hpq_p i1 hi1.1 hi1.2.1 hi1.2.2)
        (by rw [hphi]; exact hpq_p i2 hi2.1 hi2.2.1 hi2.2.2)
        (by rw [hphi]; exact hpq_p i3 hi3.1 hi3.2.1 hi3.2.2),
      hthree nu (x' i1) (x' i2) (x' i3) (hx'_inj.ne h12) (hx'_inj.ne h13) (hx'_inj.ne h23)
        (by rw [hpsi]; exact hpq_q i1 hi1.1 hi1.2.1 hi1.2.2)
        (by rw [hpsi]; exact hpq_q i2 hi2.1 hi2.2.1 hi2.2.2)
        (by rw [hpsi]; exact hpq_q i3 hi3.1 hi3.2.1 hi3.2.2)⟩
  · push Not at h3
    have hle2 : Npq.card ≤ 2 := Nat.lt_succ_iff.mp h3
    interval_cases hcard : Npq.card
    · have hNpq_emp : Npq = ∅ := Finset.card_eq_zero.mp hcard
      have hnot_pq : ∀ i, ¬ (p' i ≠ q' i ∧ 0 < p' i ∧ 0 < q' i) := fun i hi ↦ by
        have : i ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hNpq_emp] at this; simp at this
      have hNq0_ne : Nq0.Nonempty := by
        by_contra hno
        have hle : ∀ i, p' i ≤ q' i := fun i ↦ by
          by_contra hgt; have hgt' := not_le.mp hgt
          rcases eq_or_lt_of_le (hq_nn i) with hqz | hq_pos
          · exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              lt_of_le_of_lt (hq_nn i) hgt', hqz.symm⟩⟩
          · exact hnot_pq i ⟨hgt'.ne', lt_of_le_of_lt (hq_nn i) hgt', hq_pos⟩
        exact hpq_ne (funext fun i ↦ by
          by_contra hne
          have hlt := lt_of_le_of_ne (hle i) hne
          have hsum_lt : ∑ j, p' j < ∑ j, q' j :=
            Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
          linarith)
      have hNp0_ne : Np0.Nonempty := by
        by_contra hno
        have hle : ∀ i, q' i ≤ p' i := fun i ↦ by
          by_contra hgt; have hgt' := not_le.mp hgt
          rcases eq_or_lt_of_le (hp_nn i) with hpz | hp_pos
          · exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpz.symm,
              lt_of_le_of_lt (hp_nn i) hgt'⟩⟩
          · exact hnot_pq i ⟨hgt'.ne, hp_pos, lt_of_le_of_lt (hp_nn i) hgt'⟩
        exact hpq_ne (funext fun i ↦ by
          by_contra hne
          have hlt := lt_of_le_of_ne (hle i) (Ne.symm hne)
          have hsum_lt : ∑ j, q' j < ∑ j, p' j :=
            Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
          linarith)
      rcases hNq0_ne with ⟨j, hj⟩
      rcases hNp0_ne with ⟨k, hk⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨hpj, hqj⟩
      rcases (Finset.mem_filter.mp hk).2 with ⟨hpk, hqk⟩
      have hjk : j ≠ k := fun heq ↦ by rw [heq] at hpj; linarith
      have hd_lam : qPolyDeriv lam (x' j) = 0 := by
        have h := hy_eq j; rw [hqj, zero_mul, add_zero] at h
        rw [hphi']; exact (mul_eq_zero.mp h).resolve_left hpj.ne'
      have hd_nu : qPolyDeriv nu (x' k) = 0 := by
        have h := hy_eq k; rw [hpk, zero_mul, zero_add] at h
        rw [hpsi']; exact (mul_eq_zero.mp h).resolve_left hqk.ne'
      have hv_lam : qPoly lam (x' j) = 0 := by rw [hphi]; exact hq0_p j hpj hqj
      have hv_nu : qPoly nu (x' k) = 0 := by rw [hpsi]; exact hp0_q k hpk hqk
      obtain ⟨j2, hj2j, hpj2⟩ := hother_p p' hp_nn hp_sum hσP j
      obtain ⟨k2, hk2k, hqk2⟩ := hother_p q' hq_nn hq_sum hσQ k
      by_cases hq_j2 : q' j2 = 0
      · have hlam0 := hvert lam (x' j) (x' j2) (hx'_inj.ne hj2j.symm) hv_lam hd_lam
          (by rw [hphi]; exact hq0_p j2 hpj2 hq_j2)
        by_cases hp_k2 : p' k2 = 0
        · exact ⟨hlam0, hvert nu (x' k) (x' k2) (hx'_inj.ne hk2k.symm) hv_nu hd_nu
            (by rw [hpsi]; exact hp0_q k2 hp_k2 hqk2)⟩
        · have hpk2_pos : 0 < p' k2 := lt_of_le_of_ne (hp_nn k2) (Ne.symm hp_k2)
          have hpq_k2 : p' k2 = q' k2 := by
            by_contra hne; exact hnot_pq k2 ⟨hne, hpk2_pos, hqk2⟩
          have hlam_k2 : qPoly lam (x' k2) = 0 := by
            rw [hphi]; dsimp [lam] at hlam0; rw [hlam0.1, hlam0.2.1, hlam0.2.2]; ring
          have hnu_k2 : qPoly nu (x' k2) = 0 := by
            have hs := hpeq_sum k2 hpq_k2 hpk2_pos
            rw [← hphi, ← hpsi, hlam_k2, zero_add] at hs; exact hs
          exact ⟨hlam0, hvert nu (x' k) (x' k2) (hx'_inj.ne hk2k.symm) hv_nu hd_nu hnu_k2⟩
      · have hqj2_pos : 0 < q' j2 := lt_of_le_of_ne (hq_nn j2) (Ne.symm hq_j2)
        have hpq_j2 : p' j2 = q' j2 := by
          by_contra hne; exact hnot_pq j2 ⟨hne, hpj2, hqj2_pos⟩
        by_cases hp_k2 : p' k2 = 0
        · have hnu0 := hvert nu (x' k) (x' k2) (hx'_inj.ne hk2k.symm) hv_nu hd_nu
            (by rw [hpsi]; exact hp0_q k2 hp_k2 hqk2)
          have hnu_j2 : qPoly nu (x' j2) = 0 := by
            rw [hpsi]; dsimp [nu] at hnu0; rw [hnu0.1, hnu0.2.1, hnu0.2.2]; ring
          have hlam_j2 : qPoly lam (x' j2) = 0 := by
            have hs := hpeq_sum j2 hpq_j2 hpj2
            rw [← hphi, ← hpsi, hnu_j2, add_zero] at hs; exact hs
          exact ⟨hvert lam (x' j) (x' j2) (hx'_inj.ne hj2j.symm) hv_lam hd_lam hlam_j2, hnu0⟩
        · have hform_l : ∀ u, qPoly lam u = α 2 * (u - x' j) ^ 2 := by
            intro u
            simp only [qPoly_apply, qPolyDeriv_apply] at hv_lam hd_lam ⊢
            dsimp [lam] at hv_lam hd_lam ⊢
            linear_combination hv_lam + (u - x' j) * hd_lam
          have hform_n : ∀ u, qPoly nu u = α 5 * (u - x' k) ^ 2 := by
            intro u
            simp only [qPoly_apply, qPolyDeriv_apply] at hv_nu hd_nu ⊢
            dsimp [nu] at hv_nu hd_nu ⊢
            linear_combination hv_nu + (u - x' k) * hd_nu
          have hderiv_l : ∀ u, qPolyDeriv lam u = 2 * α 2 * (u - x' j) := by
            intro u
            simp only [qPolyDeriv_apply] at hd_lam ⊢
            dsimp [lam] at hd_lam ⊢; linear_combination hd_lam
          have hderiv_n : ∀ u, qPolyDeriv nu u = 2 * α 5 * (u - x' k) := by
            intro u
            simp only [qPolyDeriv_apply] at hd_nu ⊢
            dsimp [nu] at hd_nu ⊢; linear_combination hd_nu
          have heq_val : α 2 * (x' j2 - x' j) ^ 2 + α 5 * (x' j2 - x' k) ^ 2 = 0 := by
            have hs := hpeq_sum j2 hpq_j2 hpj2
            rw [← hphi, ← hpsi, hform_l, hform_n] at hs; exact hs
          have heq_der : 2 * α 2 * (x' j2 - x' j) + 2 * α 5 * (x' j2 - x' k) = 0 := by
            have hy := hy_eq j2
            rw [← hpq_j2, ← hphi', ← hpsi', hderiv_l, hderiv_n] at hy
            have hm : p' j2 * (2 * α 2 * (x' j2 - x' j) + 2 * α 5 * (x' j2 - x' k)) = 0 := by
              linear_combination hy
            exact (mul_eq_zero.mp hm).resolve_left hpj2.ne'
          have hj2k : j2 ≠ k := fun heq ↦ by rw [heq] at hpj2; linarith
          have ha2 : α 2 = 0 := by
            have hm : α 2 * (x' j2 - x' j) * (x' k - x' j) = 0 := by
              linear_combination heq_val - 1 / 2 * (x' j2 - x' k) * heq_der
            rcases mul_eq_zero.mp hm with hm1 | h0
            · exact (mul_eq_zero.mp hm1).resolve_right (sub_ne_zero.mpr (hx'_inj.ne hj2j))
            · exact False.elim ((sub_ne_zero.mpr (hx'_inj.ne hjk.symm)) h0)
          have ha5 : α 5 = 0 := by
            have hm : α 5 * (x' j2 - x' k) ^ 2 = 0 := by rw [ha2] at heq_val; linarith
            exact (mul_eq_zero.mp hm).resolve_right
              (pow_ne_zero 2 (sub_ne_zero.mpr (hx'_inj.ne hj2k)))
          have hlam0 : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := by
            have h1 : α 1 + 2 * α 2 * x' j = 0 := by simpa [qPolyDeriv_apply, lam] using hd_lam
            have h0 : α 0 + α 1 * x' j + α 2 * x' j ^ 2 = 0 := by
              simpa [qPoly_apply, lam] using hv_lam
            have ha1 : α 1 = 0 := by rw [ha2] at h1; linarith
            have ha0 : α 0 = 0 := by rw [ha2, ha1] at h0; linarith
            exact ⟨ha0, ha1, ha2⟩
          have hnu0 : α 3 = 0 ∧ α 4 = 0 ∧ α 5 = 0 := by
            have h1 : α 4 + 2 * α 5 * x' k = 0 := by simpa [qPolyDeriv_apply, nu] using hd_nu
            have h0 : α 3 + α 4 * x' k + α 5 * x' k ^ 2 = 0 := by
              simpa [qPoly_apply, nu] using hv_nu
            have ha4 : α 4 = 0 := by rw [ha5] at h1; linarith
            have ha3 : α 3 = 0 := by rw [ha5, ha4] at h0; linarith
            exact ⟨ha3, ha4, ha5⟩
          exact ⟨hlam0, hnu0⟩
    · rw [Finset.card_eq_one] at hcard
      rcases hcard with ⟨i1, hNpq_eq⟩
      have hi1_mem : i1 ∈ Npq := by simp [hNpq_eq]
      rcases (Finset.mem_filter.mp hi1_mem).2 with ⟨hpq1, hp1, hq1⟩
      have hnot_pq : ∀ i ≠ i1, ¬ (p' i ≠ q' i ∧ 0 < p' i ∧ 0 < q' i) := fun i hi h ↦ by
        have : i ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        rw [hNpq_eq, Finset.mem_singleton] at this; exact hi this
      have hv_l1 : qPoly lam (x' i1) = 0 := by rw [hphi]; exact hpq_p i1 hpq1 hp1 hq1
      have hv_n1 : qPoly nu (x' i1) = 0 := by rw [hpsi]; exact hpq_q i1 hpq1 hp1 hq1
      by_cases hq0_ne : Nq0.Nonempty
      · rcases hq0_ne with ⟨j, hj⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨hpj, hqj⟩
        have hji1 : j ≠ i1 := fun heq ↦ by rw [← heq] at hq1; linarith
        have hd_l : qPolyDeriv lam (x' j) = 0 := by
          have h := hy_eq j; rw [hqj, zero_mul, add_zero] at h
          rw [hphi']; exact (mul_eq_zero.mp h).resolve_left hpj.ne'
        have hlam0 := hvert lam (x' j) (x' i1) (hx'_inj.ne hji1)
          (by rw [hphi]; exact hq0_p j hpj hqj) hd_l hv_l1
        by_cases hp0_ne : Np0.Nonempty
        · rcases hp0_ne with ⟨k, hk⟩
          rcases (Finset.mem_filter.mp hk).2 with ⟨hpk, hqk⟩
          have hki1 : k ≠ i1 := fun heq ↦ by rw [← heq] at hp1; linarith
          have hd_n : qPolyDeriv nu (x' k) = 0 := by
            have h := hy_eq k; rw [hpk, zero_mul, zero_add] at h
            rw [hpsi']; exact (mul_eq_zero.mp h).resolve_left hqk.ne'
          exact ⟨hlam0, hvert nu (x' k) (x' i1) (hx'_inj.ne hki1)
            (by rw [hpsi]; exact hp0_q k hpk hqk) hd_n hv_n1⟩
        · obtain ⟨i2, hi21, hqi2⟩ := hother_p q' hq_nn hq_sum hσQ i1
          have hp_i2_pos : 0 < p' i2 := by
            by_contra hle; have hpz := le_antisymm (not_lt.mp hle) (hp_nn i2)
            exact hp0_ne ⟨i2, Finset.mem_filter.mpr ⟨Finset.mem_univ i2, hpz, hqi2⟩⟩
          have hpq_i2 : p' i2 = q' i2 := by
            by_contra hne; exact hnot_pq i2 hi21 ⟨hne, hp_i2_pos, hqi2⟩
          have hlam_i2 : qPoly lam (x' i2) = 0 := by
            rw [hphi]; dsimp [lam] at hlam0; rw [hlam0.1, hlam0.2.1, hlam0.2.2]; ring
          have hnu_i2 : qPoly nu (x' i2) = 0 := by
            have hs := hpeq_sum i2 hpq_i2 hp_i2_pos
            rw [← hphi, ← hpsi, hlam_i2, zero_add] at hs; exact hs
          have hnu'_i2 : qPolyDeriv nu (x' i2) = 0 := by
            have hy := hy_eq i2
            dsimp [lam] at hlam0
            rw [hlam0.2.1, hlam0.2.2] at hy
            have hm : q' i2 * qPolyDeriv nu (x' i2) = 0 := by rw [hpsi']; linear_combination hy
            exact (mul_eq_zero.mp hm).resolve_left hqi2.ne'
          exact ⟨hlam0, hvert nu (x' i2) (x' i1) (hx'_inj.ne hi21) hnu_i2 hnu'_i2 hv_n1⟩
      · have hex_p0_or_eq : Np0.Nonempty := by
          by_contra hp0_no
          have heq_other : ∀ i ≠ i1, p' i = q' i := fun i hi ↦ by
            by_contra hne
            rcases lt_trichotomy (p' i) (q' i) with hlt | heq | hgt
            · rcases eq_or_lt_of_le (hp_nn i) with hpz | hp_pos
              · exact hp0_no ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpz.symm,
                  lt_of_le_of_lt (hp_nn i) hlt⟩⟩
              · exact hnot_pq i hi ⟨hne, hp_pos, lt_of_le_of_lt (hp_nn i) hlt⟩
            · exact hne heq
            · rcases eq_or_lt_of_le (hq_nn i) with hqz | hq_pos
              · exact hq0_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                  lt_of_le_of_lt (hq_nn i) hgt, hqz.symm⟩⟩
              · exact hnot_pq i hi ⟨hne, lt_of_le_of_lt (hq_nn i) hgt, hq_pos⟩
          have hsp := Finset.add_sum_erase Finset.univ p' (Finset.mem_univ i1)
          have hsq := Finset.add_sum_erase Finset.univ q' (Finset.mem_univ i1)
          have hers : ∑ i ∈ Finset.univ.erase i1, p' i = ∑ i ∈ Finset.univ.erase i1, q' i :=
            Finset.sum_congr rfl fun i hi ↦ heq_other i (Finset.ne_of_mem_erase hi)
          exact hpq1 (by linarith)
        rcases hex_p0_or_eq with ⟨k, hk⟩
        rcases (Finset.mem_filter.mp hk).2 with ⟨hpk, hqk⟩
        have hki1 : k ≠ i1 := fun heq ↦ by rw [← heq] at hp1; linarith
        have hd_n : qPolyDeriv nu (x' k) = 0 := by
          have h := hy_eq k; rw [hpk, zero_mul, zero_add] at h
          rw [hpsi']; exact (mul_eq_zero.mp h).resolve_left hqk.ne'
        have hnu0 := hvert nu (x' k) (x' i1) (hx'_inj.ne hki1)
          (by rw [hpsi]; exact hp0_q k hpk hqk) hd_n hv_n1
        obtain ⟨i2, hi21, hpi2⟩ := hother_p p' hp_nn hp_sum hσP i1
        have hq_i2_pos : 0 < q' i2 := by
          by_contra hle; have hqz := le_antisymm (not_lt.mp hle) (hq_nn i2)
          exact hq0_ne ⟨i2, Finset.mem_filter.mpr ⟨Finset.mem_univ i2, hpi2, hqz⟩⟩
        have hpq_i2 : p' i2 = q' i2 := by
          by_contra hne; exact hnot_pq i2 hi21 ⟨hne, hpi2, hq_i2_pos⟩
        have hnu_i2 : qPoly nu (x' i2) = 0 := by
          rw [hpsi]; dsimp [nu] at hnu0; rw [hnu0.1, hnu0.2.1, hnu0.2.2]; ring
        have hlam_i2 : qPoly lam (x' i2) = 0 := by
          have hs := hpeq_sum i2 hpq_i2 hpi2
          rw [← hphi, ← hpsi, hnu_i2, add_zero] at hs; exact hs
        have hlam'_i2 : qPolyDeriv lam (x' i2) = 0 := by
          have hy := hy_eq i2
          dsimp [nu] at hnu0
          rw [hnu0.2.1, hnu0.2.2] at hy
          have hm : p' i2 * qPolyDeriv lam (x' i2) = 0 := by rw [hphi']; linear_combination hy
          exact (mul_eq_zero.mp hm).resolve_left hpi2.ne'
        exact ⟨hvert lam (x' i2) (x' i1) (hx'_inj.ne hi21) hlam_i2 hlam'_i2 hv_l1, hnu0⟩
    · rw [Finset.card_eq_two] at hcard
      rcases hcard with ⟨i1, i2, h12, hNpq_eq⟩
      have hi1_mem : i1 ∈ Npq := by simp [hNpq_eq]
      have hi2_mem : i2 ∈ Npq := by simp [hNpq_eq]
      rcases (Finset.mem_filter.mp hi1_mem).2 with ⟨hpq1, hp1, hq1⟩
      rcases (Finset.mem_filter.mp hi2_mem).2 with ⟨hpq2, hp2, hq2⟩
      have hnot_pq : ∀ i, i ≠ i1 → i ≠ i2 → ¬ (p' i ≠ q' i ∧ 0 < p' i ∧ 0 < q' i) :=
        fun i hi1 hi2 h ↦ by
          have : i ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          rw [hNpq_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
      have hv_l1 : qPoly lam (x' i1) = 0 := by rw [hphi]; exact hpq_p i1 hpq1 hp1 hq1
      have hv_l2 : qPoly lam (x' i2) = 0 := by rw [hphi]; exact hpq_p i2 hpq2 hp2 hq2
      have hv_n1 : qPoly nu (x' i1) = 0 := by rw [hpsi]; exact hpq_q i1 hpq1 hp1 hq1
      have hv_n2 : qPoly nu (x' i2) = 0 := by rw [hpsi]; exact hpq_q i2 hpq2 hp2 hq2
      by_cases hq0_ne : Nq0.Nonempty
      · rcases hq0_ne with ⟨j, hj⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨hpj, hqj⟩
        have hj1 : j ≠ i1 := fun heq ↦ by rw [← heq] at hq1; linarith
        have hj2 : j ≠ i2 := fun heq ↦ by rw [← heq] at hq2; linarith
        have hlam0 := hthree lam (x' i1) (x' i2) (x' j)
          (hx'_inj.ne h12) (hx'_inj.ne hj1).symm (hx'_inj.ne hj2).symm hv_l1 hv_l2
          (by rw [hphi]; exact hq0_p j hpj hqj)
        have hd_n1 : qPolyDeriv nu (x' i1) = 0 := by
          have hy := hy_eq i1
          dsimp [lam] at hlam0
          rw [hlam0.2.1, hlam0.2.2] at hy
          have hm : q' i1 * qPolyDeriv nu (x' i1) = 0 := by rw [hpsi']; linear_combination hy
          exact (mul_eq_zero.mp hm).resolve_left hq1.ne'
        exact ⟨hlam0, htwo_deriv nu (x' i1) (x' i2) (hx'_inj.ne h12) hv_n1 hv_n2 hd_n1⟩
      · by_cases hp0_ne : Np0.Nonempty
        · rcases hp0_ne with ⟨k, hk⟩
          rcases (Finset.mem_filter.mp hk).2 with ⟨hpk, hqk⟩
          have hk1 : k ≠ i1 := fun heq ↦ by rw [← heq] at hp1; linarith
          have hk2 : k ≠ i2 := fun heq ↦ by rw [← heq] at hp2; linarith
          have hnu0 := hthree nu (x' i1) (x' i2) (x' k)
            (hx'_inj.ne h12) (hx'_inj.ne hk1).symm (hx'_inj.ne hk2).symm hv_n1 hv_n2
            (by rw [hpsi]; exact hp0_q k hpk hqk)
          have hd_l1 : qPolyDeriv lam (x' i1) = 0 := by
            have hy := hy_eq i1
            dsimp [nu] at hnu0
            rw [hnu0.2.1, hnu0.2.2] at hy
            have hm : p' i1 * qPolyDeriv lam (x' i1) = 0 := by rw [hphi']; linear_combination hy
            exact (mul_eq_zero.mp hm).resolve_left hp1.ne'
          exact ⟨htwo_deriv lam (x' i1) (x' i2) (hx'_inj.ne h12) hv_l1 hv_l2 hd_l1, hnu0⟩
        · have hlinP : α 1 + α 2 * (x' i1 + x' i2) = 0 := by
            simp only [qPoly_apply] at hv_l1 hv_l2
            dsimp [lam] at hv_l1 hv_l2
            have hm : (x' i2 - x' i1) * (α 1 + α 2 * (x' i1 + x' i2)) = 0 := by
              linear_combination hv_l2 - hv_l1
            exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hx'_inj.ne h12.symm))
          have hlinQ : α 4 + α 5 * (x' i1 + x' i2) = 0 := by
            simp only [qPoly_apply] at hv_n1 hv_n2
            dsimp [nu] at hv_n1 hv_n2
            have hm : (x' i2 - x' i1) * (α 4 + α 5 * (x' i1 + x' i2)) = 0 := by
              linear_combination hv_n2 - hv_n1
            exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hx'_inj.ne h12.symm))
          by_cases hpeq_ne : Npeq.Nonempty
          · rcases hpeq_ne with ⟨i3, hi3⟩
            rcases (Finset.mem_filter.mp hi3).2 with ⟨hpq3, hp3⟩
            have hi31 : i3 ≠ i1 := fun heq ↦ by rw [heq] at hpq3; exact hpq1 hpq3
            have hi32 : i3 ≠ i2 := fun heq ↦ by rw [heq] at hpq3; exact hpq2 hpq3
            have hsum3 := hpeq_sum i3 hpq3 hp3
            simp only [qPoly_apply] at hv_l1 hv_n1
            dsimp [lam] at hv_l1
            dsimp [nu] at hv_n1
            have ha25 : α 2 + α 5 = 0 := by
              have hm : (α 2 + α 5) * (x' i3 - x' i1) * (x' i3 - x' i2) = 0 := by
                linear_combination hsum3 - hv_l1 - hv_n1 -
                  (x' i3 - x' i1) * (hlinP + hlinQ)
              rcases mul_eq_zero.mp hm with hm1 | h0
              · exact (mul_eq_zero.mp hm1).resolve_right (sub_ne_zero.mpr (hx'_inj.ne hi31))
              · exact False.elim ((sub_ne_zero.mpr (hx'_inj.ne hi32)) h0)
            have ha2 : α 2 = 0 := by
              have hm : (p' i1 - q' i1) * (x' i1 - x' i2) * α 2 = 0 := by
                linear_combination hy_eq i1 - p' i1 * hlinP - q' i1 * hlinQ -
                  q' i1 * (x' i1 - x' i2) * ha25
              rcases mul_eq_zero.mp hm with hm1 | h0
              · exact False.elim (mul_ne_zero (sub_ne_zero.mpr hpq1)
                  (sub_ne_zero.mpr (hx'_inj.ne h12)) hm1)
              · exact h0
            have ha5 : α 5 = 0 := by linarith
            have ha1 : α 1 = 0 := by linear_combination hlinP - (x' i1 + x' i2) * ha2
            have ha4 : α 4 = 0 := by linear_combination hlinQ - (x' i1 + x' i2) * ha5
            have ha0 : α 0 = 0 := by linear_combination hv_l1 - x' i1 * ha1 - x' i1 ^ 2 * ha2
            have ha3 : α 3 = 0 := by linear_combination hv_n1 - x' i1 * ha4 - x' i1 ^ 2 * ha5
            exact ⟨⟨ha0, ha1, ha2⟩, ⟨ha3, ha4, ha5⟩⟩
          · have hother_z : ∀ j, j ≠ i1 → j ≠ i2 → p' j = 0 ∧ q' j = 0 := fun j hj1 hj2 ↦ by
              by_contra hnot
              have hact_j := hact j
              rcases eq_or_lt_of_le (hp_nn j) with hpz | hp_pos
              · exact hp0_ne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpz.symm, by linarith⟩⟩
              · rcases eq_or_lt_of_le (hq_nn j) with hqz | hq_pos
                · exact hq0_ne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_pos, hqz.symm⟩⟩
                · by_cases hpq : p' j = q' j
                  · exact hpeq_ne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos⟩⟩
                  · exact hnot_pq j hj1 hj2 ⟨hpq, hp_pos, hq_pos⟩
            have hp12 : p' i1 + p' i2 = 1 := by
              have hs := Finset.add_sum_erase Finset.univ p' (Finset.mem_univ i1)
              have hs2 := Finset.add_sum_erase (Finset.univ.erase i1) p'
                (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩)
              have hz : ∑ j ∈ (Finset.univ.erase i1).erase i2, p' j = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  rw [Finset.mem_erase, Finset.mem_erase] at hj
                  exact (hother_z j hj.2.1 hj.1).1
              linarith
            have hq12 : q' i1 + q' i2 = 1 := by
              have hs := Finset.add_sum_erase Finset.univ q' (Finset.mem_univ i1)
              have hs2 := Finset.add_sum_erase (Finset.univ.erase i1) q'
                (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩)
              have hz : ∑ j ∈ (Finset.univ.erase i1).erase i2, q' j = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  rw [Finset.mem_erase, Finset.mem_erase] at hj
                  exact (hother_z j hj.2.1 hj.1).2
              linarith
            have hdet : p' i1 * q' i2 - p' i2 * q' i1 ≠ 0 := by
              have hid : p' i1 * q' i2 - p' i2 * q' i1 = p' i1 - q' i1 := by
                linear_combination p' i1 * hq12 - q' i1 * hp12
              rw [hid]; exact sub_ne_zero.mpr hpq1
            have heq_a : p' i1 * α 2 + q' i1 * α 5 = 0 := by
              have hm : (x' i1 - x' i2) * (p' i1 * α 2 + q' i1 * α 5) = 0 := by
                linear_combination hy_eq i1 - p' i1 * hlinP - q' i1 * hlinQ
              exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hx'_inj.ne h12))
            have heq_b : p' i2 * α 2 + q' i2 * α 5 = 0 := by
              have hm : (x' i2 - x' i1) * (p' i2 * α 2 + q' i2 * α 5) = 0 := by
                linear_combination hy_eq i2 - p' i2 * hlinP - q' i2 * hlinQ
              exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hx'_inj.ne h12.symm))
            have ha2 : α 2 = 0 := by
              have hm : (p' i1 * q' i2 - p' i2 * q' i1) * α 2 = 0 := by
                linear_combination q' i2 * heq_a - q' i1 * heq_b
              exact (mul_eq_zero.mp hm).resolve_left hdet
            have ha5 : α 5 = 0 := by
              have hm : (p' i1 * q' i2 - p' i2 * q' i1) * α 5 = 0 := by
                linear_combination p' i1 * heq_b - p' i2 * heq_a
              exact (mul_eq_zero.mp hm).resolve_left hdet
            simp only [qPoly_apply] at hv_l1 hv_n1
            dsimp [lam] at hv_l1
            dsimp [nu] at hv_n1
            have ha1 : α 1 = 0 := by linear_combination hlinP - (x' i1 + x' i2) * ha2
            have ha4 : α 4 = 0 := by linear_combination hlinQ - (x' i1 + x' i2) * ha5
            have ha0 : α 0 = 0 := by linear_combination hv_l1 - x' i1 * ha1 - x' i1 ^ 2 * ha2
            have ha3 : α 3 = 0 := by linear_combination hv_n1 - x' i1 * ha4 - x' i1 ^ 2 * ha5
            exact ⟨⟨ha0, ha1, ha2⟩, ⟨ha3, ha4, ha5⟩⟩

/-- **KKT multiplier extraction for two positive variances (Lemma 3, lines 349–392)**:
when `σP > 0`, `σQ > 0`, `mP ≠ mQ`, and `(x', p', q')` is an active injective local minimizer on
`activeMomentSimplex m mP σP mQ σQ`, applying
`Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ` yields
`KKTSupportConds x' p' q' lam nu s`. -/
theorem extract_kkt_of_activeSupport_isLocalMinOn {m : ℕ} {mP σP mQ σQ : ℝ}
    {x' p' q' : Fin m → ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ)
    (hx'_inj : Function.Injective x')
    (hact : ∀ i, 0 < p' i + q' i)
    (hfeas : (x', p', q') ∈ activeMomentSimplex m mP σP mQ σQ)
    (hloc : IsLocalMinOn
      (fun w : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦
        1 / 2 * ∑ j, |w.2.1 j - w.2.2 j|)
      (activeMomentSimplex m mP σP mQ σQ) (x', p', q')) :
    ∃ (lam nu : Fin 3 → ℝ) (s : Fin m → ℝ), KKTSupportConds x' p' q' lam nu s := by
  classical
  rw [mem_activeMomentSimplex_iff] at hfeas
  rcases hfeas with ⟨hp_nn, hp_sum, hq_nn, hq_sum, hmP, hsP, hmQ, hsQ⟩
  dsimp only at hp_nn hp_sum hq_nn hq_sum hmP hsP hmQ hsQ
  have hpq_ne : p' ≠ q' := fun heq ↦ hm_ne (by rw [← hmP, ← hmQ, heq])
  have hvarP_pos : 0 < ∑ i, p' i * x' i ^ 2 - (∑ i, p' i * x' i) ^ 2 := by
    rw [hmP, hsP]; linarith [sq_pos_of_pos hσP]
  have hvarQ_pos : 0 < ∑ i, q' i * x' i ^ 2 - (∑ i, q' i * x' i) ^ 2 := by
    rw [hmQ, hsQ]; linarith [sq_pos_of_pos hσQ]
  let s : Fin m → ℝ := fun i ↦ if q' i ≤ p' i then 1 else -1
  let NpeqSub := {i : Fin m // p' i = q' i ∧ 0 < p' i}
  let Np0Sub := {k : Fin m // p' k = 0 ∧ 0 < q' k}
  let Nq0Sub := {j : Fin m // 0 < p' j ∧ q' j = 0}
  let E := EuclideanSpace ℝ (Fin (3 * m))
  let objFn : E → ℝ := fun z ↦ 1 / 2 * ∑ i : Fin m, s i * (uCoord m z i - vCoord m z i)
  let eqFn : Fin 6 ⊕ NpeqSub → E → ℝ
    | Sum.inl 0 => fun z ↦ (∑ i : Fin m, uCoord m z i) - 1
    | Sum.inl 1 => fun z ↦ (∑ i : Fin m, uCoord m z i * yCoord m z i) - mP
    | Sum.inl 2 => fun z ↦ (∑ i : Fin m, uCoord m z i * yCoord m z i ^ 2) - (mP ^ 2 + σP ^ 2)
    | Sum.inl 3 => fun z ↦ (∑ i : Fin m, vCoord m z i) - 1
    | Sum.inl 4 => fun z ↦ (∑ i : Fin m, vCoord m z i * yCoord m z i) - mQ
    | Sum.inl 5 => fun z ↦ (∑ i : Fin m, vCoord m z i * yCoord m z i ^ 2) - (mQ ^ 2 + σQ ^ 2)
    | Sum.inr i => fun z ↦ uCoord m z i.1 - vCoord m z i.1
  let ineqFn : Np0Sub ⊕ Nq0Sub → E → ℝ
    | Sum.inl k => fun z ↦ uCoord m z k.1
    | Sum.inr j => fun z ↦ vCoord m z j.1
  let P : NonlinearProgram E (Fin 6 ⊕ NpeqSub) (Np0Sub ⊕ Nq0Sub) :=
    { obj := objFn, eqCon := eqFn, ineqCon := ineqFn }
  let z0 : E := packCoords m x' p' q'
  have hz0_feas : P.IsFeasible z0 := by
    refine ⟨?_, ?_⟩
    · rintro (k | i)
      · fin_cases k <;>
          simp [P, eqFn, z0, yCoord_packCoords, uCoord_packCoords, vCoord_packCoords,
            hp_sum, hmP, hsP, hq_sum, hmQ, hsQ]
      · simp [P, eqFn, z0, uCoord_packCoords, vCoord_packCoords, i.2.1]
    · rintro (k | j)
      · simp [P, ineqFn, z0, uCoord_packCoords, k.2.1]
      · simp [P, ineqFn, z0, vCoord_packCoords, j.2.2]
  have hobj_fderiv : ∀ z : E, HasFDerivAt P.obj
      ((1 / 2 : ℝ) • ∑ i : Fin m, s i •
        (EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i.1, by omega⟩ -
         EuclideanSpace.proj (𝕜 := ℝ) ⟨2 * m + i.1, by omega⟩)) z := by
    intro z
    refine (hasFDerivAt_finset_sum Finset.univ
      (fun i (w : E) ↦ s i * (uCoord m w i - vCoord m w i)) _ z fun i _ ↦ ?_).const_mul (1 / 2)
    exact ((hasFDerivAt_coord ⟨m + i.1, by omega⟩ z).sub
      (hasFDerivAt_coord ⟨2 * m + i.1, by omega⟩ z)).const_mul (s i)
  have heq_fderiv : ∀ (c : Fin 6 ⊕ NpeqSub) (z : E),
      HasFDerivAt (P.eqCon c) (match c with
        | Sum.inl 0 => ∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i.1, by omega⟩
        | Sum.inl 1 => ∑ i : Fin m,
            (z ⟨m + i.1, by omega⟩ • EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1, by omega⟩ +
             z ⟨i.1, by omega⟩ • EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i.1, by omega⟩)
        | Sum.inl 2 => ∑ i : Fin m,
            (z ⟨m + i.1, by omega⟩ • ((2 * z ⟨i.1, by omega⟩ ^ (2 - 1)) •
               EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1, by omega⟩) +
             (z ⟨i.1, by omega⟩ ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i.1, by omega⟩)
        | Sum.inl 3 => ∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) ⟨2 * m + i.1, by omega⟩
        | Sum.inl 4 => ∑ i : Fin m,
            (z ⟨2 * m + i.1, by omega⟩ • EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1, by omega⟩ +
             z ⟨i.1, by omega⟩ • EuclideanSpace.proj (𝕜 := ℝ) ⟨2 * m + i.1, by omega⟩)
        | Sum.inl 5 => ∑ i : Fin m,
            (z ⟨2 * m + i.1, by omega⟩ • ((2 * z ⟨i.1, by omega⟩ ^ (2 - 1)) •
               EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1, by omega⟩) +
             (z ⟨i.1, by omega⟩ ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) ⟨2 * m + i.1, by omega⟩)
        | Sum.inr i => EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i.1, by omega⟩ -
            EuclideanSpace.proj (𝕜 := ℝ) ⟨2 * m + i.1, by omega⟩) z := by
    rintro (k | i) z
    · fin_cases k
      · exact (hasFDerivAt_finset_sum Finset.univ (fun i (w : E) ↦ uCoord m w i) _ z
          fun i _ ↦ hasFDerivAt_coord _ z).sub_const 1
      · exact (hasFDerivAt_finset_sum Finset.univ (fun i (w : E) ↦ uCoord m w i * yCoord m w i) _ z
          fun i _ ↦ hasFDerivAt_weight_mul_y _ _ z).sub_const mP
      · exact (hasFDerivAt_finset_sum Finset.univ
          (fun i (w : E) ↦ uCoord m w i * yCoord m w i ^ 2) _ z
          fun i _ ↦ hasFDerivAt_weight_mul_y_sq _ _ z).sub_const (mP ^ 2 + σP ^ 2)
      · exact (hasFDerivAt_finset_sum Finset.univ (fun i (w : E) ↦ vCoord m w i) _ z
          fun i _ ↦ hasFDerivAt_coord _ z).sub_const 1
      · exact (hasFDerivAt_finset_sum Finset.univ (fun i (w : E) ↦ vCoord m w i * yCoord m w i) _ z
          fun i _ ↦ hasFDerivAt_weight_mul_y _ _ z).sub_const mQ
      · exact (hasFDerivAt_finset_sum Finset.univ
          (fun i (w : E) ↦ vCoord m w i * yCoord m w i ^ 2) _ z
          fun i _ ↦ hasFDerivAt_weight_mul_y_sq _ _ z).sub_const (mQ ^ 2 + σQ ^ 2)
    · exact (hasFDerivAt_coord ⟨m + i.1.1, by omega⟩ z).sub
        (hasFDerivAt_coord ⟨2 * m + i.1.1, by omega⟩ z)
  have hineq_fderiv : ∀ (c : Np0Sub ⊕ Nq0Sub) (z : E),
      HasFDerivAt (P.ineqCon c) (match c with
        | Sum.inl k => EuclideanSpace.proj (𝕜 := ℝ) ⟨m + k.1.1, by omega⟩
        | Sum.inr j => EuclideanSpace.proj (𝕜 := ℝ) ⟨2 * m + j.1.1, by omega⟩) z := by
    rintro (k | j) z <;> exact hasFDerivAt_coord _ z
  have heq_c1 : ∀ c, ContDiffAt ℝ 1 (P.eqCon c) z0 := by
    rintro (k | i)
    · fin_cases k
      · exact (contDiffAt_finset_sum Finset.univ _ z0 fun i _ ↦ contDiffAt_coord _ z0).sub
          contDiffAt_const
      · exact (contDiffAt_finset_sum Finset.univ _ z0 fun i _ ↦
          (contDiffAt_coord _ z0).mul (contDiffAt_coord _ z0)).sub contDiffAt_const
      · exact (contDiffAt_finset_sum Finset.univ _ z0 fun i _ ↦
          (contDiffAt_coord _ z0).mul ((contDiffAt_coord _ z0).pow 2)).sub contDiffAt_const
      · exact (contDiffAt_finset_sum Finset.univ _ z0 fun i _ ↦ contDiffAt_coord _ z0).sub
          contDiffAt_const
      · exact (contDiffAt_finset_sum Finset.univ _ z0 fun i _ ↦
          (contDiffAt_coord _ z0).mul (contDiffAt_coord _ z0)).sub contDiffAt_const
      · exact (contDiffAt_finset_sum Finset.univ _ z0 fun i _ ↦
          (contDiffAt_coord _ z0).mul ((contDiffAt_coord _ z0).pow 2)).sub contDiffAt_const
    · exact (contDiffAt_coord _ z0).sub (contDiffAt_coord _ z0)
  have hineq_c1 : ∀ c, ContDiffAt ℝ 1 (P.ineqCon c) z0 := by
    rintro (k | j) <;> exact contDiffAt_coord _ z0
  have hz0_min : IsLocalMinOn P.obj P.feasibleSet z0 := by
    let unpack : E → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) := fun z ↦
      (yCoord m z, uCoord m z, vCoord m z)
    have hunpack_cont : Continuous unpack :=
      (continuous_pi fun i : Fin m ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin (3 * m))).continuous).prodMk
        ((continuous_pi fun i : Fin m ↦
            (EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (3 * m))).continuous).prodMk
          (continuous_pi fun i : Fin m ↦
            (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * m + i.1, by omega⟩ : Fin (3 * m))).continuous))
    have hunpack_z0 : unpack z0 = (x', p', q') := by
      ext i <;> simp [unpack, z0, yCoord_packCoords, uCoord_packCoords, vCoord_packCoords]
    have hpull := hunpack_cont.tendsto z0
    rw [hunpack_z0] at hpull
    have hloc_ev : ∀ᶠ z in 𝓝 z0, unpack z ∈ activeMomentSimplex m mP σP mQ σQ →
        1 / 2 * ∑ i, |p' i - q' i| ≤ 1 / 2 * ∑ i, |uCoord m z i - vCoord m z i| :=
      hpull.eventually (eventually_nhdsWithin_iff.mp hloc)
    have hpos_u : ∀ᶠ z in 𝓝 z0, ∀ i : Fin m, 0 < p' i → 0 < uCoord m z i :=
      eventually_all.mpr fun i ↦ by
        by_cases hp : 0 < p' i
        · have h0 : 0 < (EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (3 * m))) z0 := by
            change 0 < uCoord m z0 i; rw [uCoord_packCoords]; exact hp
          exact (((EuclideanSpace.proj (𝕜 := ℝ)
            (⟨m + i.1, by omega⟩ : Fin (3 * m))).continuous.tendsto z0).eventually
            (lt_mem_nhds h0)).mono fun z hz _ ↦ hz
        · exact Eventually.of_forall fun _ h ↦ False.elim (hp h)
    have hpos_v : ∀ᶠ z in 𝓝 z0, ∀ i : Fin m, 0 < q' i → 0 < vCoord m z i :=
      eventually_all.mpr fun i ↦ by
        by_cases hq : 0 < q' i
        · have h0 :
              0 < (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * m + i.1, by omega⟩ : Fin (3 * m))) z0 := by
            change 0 < vCoord m z0 i; rw [vCoord_packCoords]; exact hq
          exact (((EuclideanSpace.proj (𝕜 := ℝ)
            (⟨2 * m + i.1, by omega⟩ : Fin (3 * m))).continuous.tendsto z0).eventually
            (lt_mem_nhds h0)).mono fun z hz _ ↦ hz
        · exact Eventually.of_forall fun _ h ↦ False.elim (hq h)
    have hne_sign : ∀ᶠ z in 𝓝 z0, ∀ i : Fin m,
        p' i ≠ q' i → |uCoord m z i - vCoord m z i| = s i * (uCoord m z i - vCoord m z i) :=
      eventually_all.mpr fun i ↦ by
        by_cases hpq : p' i ≠ q' i
        · rcases lt_or_gt_of_ne hpq with hlt | hgt
          · have hs_neg : s i = -1 := by simp [s, not_le.mpr hlt]
            have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (3 * m)) -
                EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * m + i.1, by omega⟩ : Fin (3 * m))) z0 < 0 := by
              have hsub : uCoord m z0 i - vCoord m z0 i < 0 := by
                rw [uCoord_packCoords, vCoord_packCoords]; exact sub_neg.mpr hlt
              exact hsub
            have hcont : Continuous (fun z : E ↦
                (EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (3 * m)) -
                 EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * m + i.1, by omega⟩ : Fin (3 * m))) z) :=
              ((EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (3 * m))).continuous).sub
                ((EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * m + i.1, by omega⟩ : Fin (3 * m))).continuous)
            have hev : ∀ᶠ z in 𝓝 z0, uCoord m z i < vCoord m z i :=
              ((hcont.tendsto z0).eventually (Iio_mem_nhds h0)).mono fun z hz ↦ sub_neg.mp hz
            exact hev.mono fun z hz _ ↦ by
              rw [hs_neg, abs_of_neg (sub_neg.mpr hz)]; ring
          · have hs_pos : s i = 1 := by simp [s, hgt.le]
            have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * m + i.1, by omega⟩ : Fin (3 * m)) -
                EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (3 * m))) z0 < 0 := by
              have hsub : vCoord m z0 i - uCoord m z0 i < 0 := by
                rw [uCoord_packCoords, vCoord_packCoords]; exact sub_neg.mpr hgt
              exact hsub
            have hcont : Continuous (fun z : E ↦
                (EuclideanSpace.proj (𝕜 := ℝ) (⟨2 * m + i.1, by omega⟩ : Fin (3 * m)) -
                 EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (3 * m))) z) :=
              ((EuclideanSpace.proj (𝕜 := ℝ)
                  (⟨2 * m + i.1, by omega⟩ : Fin (3 * m))).continuous).sub
                ((EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (3 * m))).continuous)
            have hev : ∀ᶠ z in 𝓝 z0, vCoord m z i < uCoord m z i :=
              ((hcont.tendsto z0).eventually (Iio_mem_nhds h0)).mono fun z hz ↦ sub_neg.mp hz
            exact hev.mono fun z hz _ ↦ by
              rw [hs_pos, abs_of_pos (sub_pos.mpr hz)]; ring
        · exact Eventually.of_forall fun _ h ↦ False.elim (hpq h)
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [hloc_ev, hpos_u, hpos_v, hne_sign] with z hloc_z hpu hpv hsuv hz_feas
    rcases hz_feas with ⟨heq_z, hineq_z⟩
    have hu_nn_z : ∀ i, 0 ≤ uCoord m z i := fun i ↦ by
      rcases eq_or_lt_of_le (hp_nn i) with hpz | hp_pos
      · rcases eq_or_lt_of_le (hq_nn i) with hqz | hq_pos
        · linarith [hact i]
        · exact hineq_z (Sum.inl ⟨i, hpz.symm, hq_pos⟩)
      · exact (hpu i hp_pos).le
    have hv_nn_z : ∀ i, 0 ≤ vCoord m z i := fun i ↦ by
      rcases eq_or_lt_of_le (hq_nn i) with hqz | hq_pos
      · rcases eq_or_lt_of_le (hp_nn i) with hpz | hp_pos
        · linarith [hact i]
        · exact hineq_z (Sum.inr ⟨i, hp_pos, hqz.symm⟩)
      · exact (hpv i hq_pos).le
    have hunpack_feas : unpack z ∈ activeMomentSimplex m mP σP mQ σQ := by
      rw [mem_activeMomentSimplex_iff]
      refine ⟨hu_nn_z, ?_, hv_nn_z, ?_, ?_, ?_, ?_, ?_⟩
      · have h := heq_z (Sum.inl 0); dsimp [P, eqFn, unpack] at h ⊢; linarith
      · have h := heq_z (Sum.inl 3); dsimp [P, eqFn, unpack] at h ⊢; linarith
      · have h := heq_z (Sum.inl 1); dsimp [P, eqFn, unpack] at h ⊢; linarith
      · have h := heq_z (Sum.inl 2); dsimp [P, eqFn, unpack] at h ⊢; linarith
      · have h := heq_z (Sum.inl 4); dsimp [P, eqFn, unpack] at h ⊢; linarith
      · have h := heq_z (Sum.inl 5); dsimp [P, eqFn, unpack] at h ⊢; linarith
    have hobj_z : P.obj z = 1 / 2 * ∑ i, |uCoord m z i - vCoord m z i| := by
      dsimp [P, objFn]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hpq : p' i = q' i
      · have hp_pos : 0 < p' i := by linarith [hact i]
        have heq_uv : uCoord m z i - vCoord m z i = 0 := heq_z (Sum.inr ⟨i, hpq, hp_pos⟩)
        rw [heq_uv, abs_zero, mul_zero]
      · exact (hsuv i hpq).symm
    have hobj_z0 : P.obj z0 = 1 / 2 * ∑ i, |p' i - q' i| := by
      dsimp [P, objFn]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [z0, uCoord_packCoords, vCoord_packCoords]
      dsimp [s]
      split_ifs with hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_neg (sub_neg.mpr (not_le.mp hle))]; ring
    rw [hobj_z0, hobj_z]
    exact hloc_z hunpack_feas
  have heq_x : ∀ j : Fin m, z0 ⟨j.1, by omega⟩ = x' j :=
    fun j ↦ yCoord_packCoords m x' p' q' j
  have heq_p : ∀ j : Fin m, z0 ⟨m + j.1, by omega⟩ = p' j :=
    fun j ↦ uCoord_packCoords m x' p' q' j
  have heq_q : ∀ j : Fin m, z0 ⟨2 * m + j.1, by omega⟩ = q' j :=
    fun j ↦ vCoord_packCoords m x' p' q' j
  have hproj : ∀ k l : Fin (3 * m),
      (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single l (1 : ℝ)) =
        if l = k then 1 else 0 := fun k l ↦ proj_single_one k l
  have hlicq : P.HasLICQ z0 := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero]
    intro μ lamIneq _ hsum
    have hrew : ∀ idx : Fin (3 * m),
        ((∑ c, μ c • fderiv ℝ (P.eqCon c) z0) + (∑ c, lamIneq c • fderiv ℝ (P.ineqCon c) z0))
          (EuclideanSpace.single idx (1 : ℝ)) = 0 := fun idx ↦ by
      rw [hsum]; rfl
    have hy_eq (i : Fin m) :
        p' i * (μ (Sum.inl 1) + 2 * μ (Sum.inl 2) * x' i) +
        q' i * (μ (Sum.inl 4) + 2 * μ (Sum.inl 5) * x' i) = 0 := by
      have h := hrew ⟨i.1, by omega⟩
      simp only [Fintype.sum_sum_type, Fin.sum_univ_six, Fin.isValue,
        (heq_fderiv _ z0).fderiv, (hineq_fderiv _ z0).fderiv,
        sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul,
        Nat.add_one_sub_one, pow_one] at h
      simp only [hproj, Fin.mk.injEq] at h
      have hne1 : ∀ j : Fin m, ¬ i.1 = m + j.1 := fun j ↦ by omega
      have hne2 : ∀ j : Fin m, ¬ i.1 = 2 * m + j.1 := fun j ↦ by omega
      have heq0 : ∀ j : Fin m, (i.1 = j.1) ↔ j = i := fun j ↦ by
        rw [Fin.ext_iff, eq_comm]
      simp only [hne1, hne2, heq0, ↓reduceIte, mul_zero, add_zero, zero_add, sub_self,
        Finset.sum_const_zero, heq_x, heq_p, heq_q, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ] at h
      linear_combination h
    have hu_eq (i : Fin m) :
        (μ (Sum.inl 0) + μ (Sum.inl 1) * x' i + μ (Sum.inl 2) * x' i ^ 2) +
        (if h : p' i = q' i ∧ 0 < p' i then μ (Sum.inr ⟨i, h⟩) else 0) +
        (if h : p' i = 0 ∧ 0 < q' i then lamIneq (Sum.inl ⟨i, h⟩) else 0) = 0 := by
      have h := hrew ⟨m + i.1, by omega⟩
      simp only [Fintype.sum_sum_type, Fin.sum_univ_six, Fin.isValue,
        (heq_fderiv _ z0).fderiv, (hineq_fderiv _ z0).fderiv,
        sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul,
        Nat.add_one_sub_one, pow_one] at h
      simp only [hproj, Fin.mk.injEq] at h
      have hne0 : ∀ j : Fin m, ¬ m + i.1 = j.1 := fun j ↦ by omega
      have hne2 : ∀ j : Fin m, ¬ m + i.1 = 2 * m + j.1 := fun j ↦ by omega
      have heq1 : ∀ j : Fin m, (m + i.1 = m + j.1) ↔ j = i := fun j ↦ by
        rw [Fin.ext_iff, eq_comm]; omega
      simp only [hne0, hne2, heq1, ↓reduceIte, mul_zero, zero_add, sub_zero,
        Finset.sum_const_zero, heq_x, mul_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ] at h
      rw [show (∑ j : NpeqSub, if j.1 = i then μ (Sum.inr j) else 0) =
          if h : p' i = q' i ∧ 0 < p' i then μ (Sum.inr ⟨i, h⟩) else 0 by
        by_cases hcond : p' i = q' i ∧ 0 < p' i
        · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
          · simp
          · intro j _ hj
            have hne : j.1 ≠ i := fun heq ↦ hj (Subtype.ext heq)
            simp [hne]
          · simp
        · rw [dite_eq_right_of_eq_false (eq_false hcond)]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.1 ≠ i := fun heq ↦ hcond (heq ▸ j.2)
          simp [hne]] at h
      rw [show (∑ k : Np0Sub, if k.1 = i then lamIneq (Sum.inl k) else 0) =
          if h : p' i = 0 ∧ 0 < q' i then lamIneq (Sum.inl ⟨i, h⟩) else 0 by
        by_cases hcond : p' i = 0 ∧ 0 < q' i
        · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
          · simp
          · intro k _ hk
            have hne : k.1 ≠ i := fun heq ↦ hk (Subtype.ext heq)
            simp [hne]
          · simp
        · rw [dite_eq_right_of_eq_false (eq_false hcond)]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : k.1 ≠ i := fun heq ↦ hcond (heq ▸ k.2)
          simp [hne]] at h
      linarith
    have hv_eq (i : Fin m) :
        (μ (Sum.inl 3) + μ (Sum.inl 4) * x' i + μ (Sum.inl 5) * x' i ^ 2) -
        (if h : p' i = q' i ∧ 0 < p' i then μ (Sum.inr ⟨i, h⟩) else 0) +
        (if h : 0 < p' i ∧ q' i = 0 then lamIneq (Sum.inr ⟨i, h⟩) else 0) = 0 := by
      have h := hrew ⟨2 * m + i.1, by omega⟩
      simp only [Fintype.sum_sum_type, Fin.sum_univ_six, Fin.isValue,
        (heq_fderiv _ z0).fderiv, (hineq_fderiv _ z0).fderiv,
        sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul,
        Nat.add_one_sub_one, pow_one] at h
      simp only [hproj, Fin.mk.injEq] at h
      have hne0 : ∀ j : Fin m, ¬ 2 * m + i.1 = j.1 := fun j ↦ by omega
      have hne1 : ∀ j : Fin m, ¬ 2 * m + i.1 = m + j.1 := fun j ↦ by omega
      have heq2 : ∀ j : Fin m, (2 * m + i.1 = 2 * m + j.1) ↔ j = i := fun j ↦ by
        rw [Fin.ext_iff, eq_comm]; omega
      simp only [hne0, hne1, heq2, ↓reduceIte, mul_zero, zero_add, zero_sub,
        Finset.sum_const_zero, heq_x, mul_ite, mul_one, mul_neg, Finset.sum_ite_eq',
        Finset.mem_univ] at h
      rw [show (∑ j : NpeqSub, -if j.1 = i then μ (Sum.inr j) else 0) =
          -(if h : p' i = q' i ∧ 0 < p' i then μ (Sum.inr ⟨i, h⟩) else 0) by
        by_cases hcond : p' i = q' i ∧ 0 < p' i
        · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
          · simp
          · intro j _ hj
            have hne : j.1 ≠ i := fun heq ↦ hj (Subtype.ext heq)
            simp [hne]
          · simp
        · rw [dite_eq_right_of_eq_false (eq_false hcond), neg_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.1 ≠ i := fun heq ↦ hcond (heq ▸ j.2)
          simp [hne]] at h
      rw [show (∑ j : Nq0Sub, if j.1 = i then lamIneq (Sum.inr j) else 0) =
          if h : 0 < p' i ∧ q' i = 0 then lamIneq (Sum.inr ⟨i, h⟩) else 0 by
        by_cases hcond : 0 < p' i ∧ q' i = 0
        · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
          · simp
          · intro j _ hj
            have hne : j.1 ≠ i := fun heq ↦ hj (Subtype.ext heq)
            simp [hne]
          · simp
        · rw [dite_eq_right_of_eq_false (eq_false hcond)]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.1 ≠ i := fun heq ↦ hcond (heq ▸ j.2)
          simp [hne]] at h
      linarith
    have hα0 : ∀ k : Fin 6, μ (Sum.inl k) = 0 :=
      restricted_system_alpha_zero hx'_inj hp_nn hp_sum hq_nn hq_sum hact hpq_ne hvarP_pos hvarQ_pos
        (fun k ↦ μ (Sum.inl k)) hy_eq
        (fun i hne hp hq ↦ by
          have h := hu_eq i
          rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ hne c.1)),
            dite_eq_right_of_eq_false (eq_false (fun c ↦ hp.ne' c.1))] at h
          linarith)
        (fun i hne hp hq ↦ by
          have h := hv_eq i
          rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ hne c.1)),
            dite_eq_right_of_eq_false (eq_false (fun c ↦ hq.ne' c.2))] at h
          linarith)
        (fun i hp hq ↦ by
          have h := hu_eq i
          rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ by linarith [c.1])),
            dite_eq_right_of_eq_false (eq_false (fun c ↦ hp.ne' c.1))] at h
          linarith)
        (fun i hp hq ↦ by
          have h := hv_eq i
          rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ by linarith [c.1])),
            dite_eq_right_of_eq_false (eq_false (fun c ↦ hq.ne' c.2))] at h
          linarith)
        (fun i heq hp ↦ by
          have h1 := hu_eq i; have h2 := hv_eq i
          rw [dite_eq_left_of_eq_true (eq_true ⟨heq, hp⟩),
            dite_eq_right_of_eq_false (eq_false (fun c ↦ hp.ne' c.1))] at h1
          rw [dite_eq_left_of_eq_true (eq_true ⟨heq, hp⟩),
            dite_eq_right_of_eq_false (eq_false (fun c ↦ hp.ne' (heq.trans c.2)))] at h2
          linarith)
    refine ⟨funext ?_, funext ?_⟩
    · rintro (k | i)
      · exact hα0 k
      · have h := hu_eq i.1
        rw [hα0 0, hα0 1, hα0 2, dite_eq_left_of_eq_true (eq_true i.2),
          dite_eq_right_of_eq_false (eq_false (fun c ↦ i.2.2.ne' c.1))] at h
        simp only [Pi.zero_apply, zero_mul, zero_add, add_zero, Subtype.coe_eta] at h ⊢
        linarith
    · rintro (k | j)
      · have h := hu_eq k.1
        rw [hα0 0, hα0 1, hα0 2,
          dite_eq_right_of_eq_false (eq_false (fun c ↦ by linarith [k.2.1, c.2])),
          dite_eq_left_of_eq_true (eq_true k.2)] at h
        simp only [Pi.zero_apply, zero_mul, zero_add, add_zero, Subtype.coe_eta] at h ⊢
        linarith
      · have h := hv_eq j.1
        rw [hα0 3, hα0 4, hα0 5,
          dite_eq_right_of_eq_false (eq_false (fun c ↦ by linarith [j.2.1, j.2.2, c.1])),
          dite_eq_left_of_eq_true (eq_true j.2)] at h
        simp only [Pi.zero_apply, zero_mul, zero_add, add_zero, sub_zero, Subtype.coe_eta] at h ⊢
        linarith
  obtain ⟨μ, lamIneq, hkkt_pt⟩ :=
    P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hz0_feas hz0_min
      (hobj_fderiv z0).differentiableAt heq_c1 hineq_c1 hlicq
  have hstat := hkkt_pt.stationarity
  have hstat_eval : ∀ idx : Fin (3 * m),
      (fderiv ℝ P.obj z0 - (∑ c, μ c • fderiv ℝ (P.eqCon c) z0) -
        (∑ c, lamIneq c • fderiv ℝ (P.ineqCon c) z0))
        (EuclideanSpace.single idx (1 : ℝ)) = 0 := fun idx ↦ by
    rw [hstat]; rfl
  let lam : Fin 3 → ℝ := ![2 * μ (Sum.inl 0), 2 * μ (Sum.inl 1), 2 * μ (Sum.inl 2)]
  let nu : Fin 3 → ℝ := ![2 * μ (Sum.inl 3), 2 * μ (Sum.inl 4), 2 * μ (Sum.inl 5)]
  have hy_stat (i : Fin m) :
      p' i * qPolyDeriv lam (x' i) + q' i * qPolyDeriv nu (x' i) = 0 := by
    have h := hstat_eval ⟨i.1, by omega⟩
    simp only [Fintype.sum_sum_type, Fin.sum_univ_six, Fin.isValue, (hobj_fderiv z0).fderiv,
      (heq_fderiv _ z0).fderiv, (hineq_fderiv _ z0).fderiv,
      sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul,
      Nat.add_one_sub_one, pow_one] at h
    simp only [hproj, Fin.mk.injEq] at h
    have hne1 : ∀ j : Fin m, ¬ i.1 = m + j.1 := fun j ↦ by omega
    have hne2 : ∀ j : Fin m, ¬ i.1 = 2 * m + j.1 := fun j ↦ by omega
    have heq0 : ∀ j : Fin m, (i.1 = j.1) ↔ j = i := fun j ↦ by
      rw [Fin.ext_iff, eq_comm]
    simp only [hne1, hne2, heq0, ↓reduceIte, mul_zero, add_zero, zero_add,
      Finset.sum_const_zero, sub_zero, heq_x, heq_p, heq_q, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ] at h
    simp only [qPolyDeriv_apply]; dsimp [lam, nu]
    linear_combination -2 * h
  have hu_stat (i : Fin m) :
      s i - qPoly lam (x' i) -
      (if h : p' i = q' i ∧ 0 < p' i then 2 * μ (Sum.inr ⟨i, h⟩) else 0) -
      (if h : p' i = 0 ∧ 0 < q' i then 2 * lamIneq (Sum.inl ⟨i, h⟩) else 0) = 0 := by
    have h := hstat_eval ⟨m + i.1, by omega⟩
    simp only [Fintype.sum_sum_type, Fin.sum_univ_six, Fin.isValue, (hobj_fderiv z0).fderiv,
      (heq_fderiv _ z0).fderiv, (hineq_fderiv _ z0).fderiv,
      sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul,
      Nat.add_one_sub_one, pow_one] at h
    simp only [hproj, Fin.mk.injEq] at h
    have hne0 : ∀ j : Fin m, ¬ m + i.1 = j.1 := fun j ↦ by omega
    have hne2 : ∀ j : Fin m, ¬ m + i.1 = 2 * m + j.1 := fun j ↦ by omega
    have heq1 : ∀ j : Fin m, (m + i.1 = m + j.1) ↔ j = i := fun j ↦ by
      rw [Fin.ext_iff, eq_comm]; omega
    simp only [hne0, hne2, heq1, ↓reduceIte, mul_zero, zero_add, sub_zero,
      Finset.sum_const_zero, heq_x, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ] at h
    rw [show (∑ j : NpeqSub, if j.1 = i then μ (Sum.inr j) else 0) =
        if h : p' i = q' i ∧ 0 < p' i then μ (Sum.inr ⟨i, h⟩) else 0 by
      by_cases hcond : p' i = q' i ∧ 0 < p' i
      · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ i from fun heq ↦ hj (Subtype.ext heq)]
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false hcond)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [show j.1 ≠ i from fun heq ↦ hcond (heq ▸ j.2)]] at h
    rw [show (∑ k : Np0Sub, if k.1 = i then lamIneq (Sum.inl k) else 0) =
        if h : p' i = 0 ∧ 0 < q' i then lamIneq (Sum.inl ⟨i, h⟩) else 0 by
      by_cases hcond : p' i = 0 ∧ 0 < q' i
      · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
        · simp
        · intro k _ hk; simp [show k.1 ≠ i from fun heq ↦ hk (Subtype.ext heq)]
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false hcond)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [show k.1 ≠ i from fun heq ↦ hcond (heq ▸ k.2)]] at h
    simp only [qPoly_apply]; dsimp [lam]
    have h2 := congrArg (2 * ·) h
    simp only [mul_sub, mul_add, mul_dite, mul_zero] at h2
    linear_combination h2
  have hv_stat (i : Fin m) :
      -s i - qPoly nu (x' i) +
      (if h : p' i = q' i ∧ 0 < p' i then 2 * μ (Sum.inr ⟨i, h⟩) else 0) -
      (if h : 0 < p' i ∧ q' i = 0 then 2 * lamIneq (Sum.inr ⟨i, h⟩) else 0) = 0 := by
    have h := hstat_eval ⟨2 * m + i.1, by omega⟩
    simp only [Fintype.sum_sum_type, Fin.sum_univ_six, Fin.isValue, (hobj_fderiv z0).fderiv,
      (heq_fderiv _ z0).fderiv, (hineq_fderiv _ z0).fderiv,
      sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul,
      Nat.add_one_sub_one, pow_one] at h
    simp only [hproj, Fin.mk.injEq] at h
    have hne0 : ∀ j : Fin m, ¬ 2 * m + i.1 = j.1 := fun j ↦ by omega
    have hne1 : ∀ j : Fin m, ¬ 2 * m + i.1 = m + j.1 := fun j ↦ by omega
    have heq2 : ∀ j : Fin m, (2 * m + i.1 = 2 * m + j.1) ↔ j = i := fun j ↦ by
      rw [Fin.ext_iff, eq_comm]; omega
    simp only [hne0, hne1, heq2, ↓reduceIte, mul_zero, zero_add, zero_sub,
      Finset.sum_const_zero, heq_x, mul_ite, mul_one, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ] at h
    rw [show (∑ j : NpeqSub, if j.1 = i then μ (Sum.inr j) else 0) =
        if h : p' i = q' i ∧ 0 < p' i then μ (Sum.inr ⟨i, h⟩) else 0 by
      by_cases hcond : p' i = q' i ∧ 0 < p' i
      · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ i from fun heq ↦ hj (Subtype.ext heq)]
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false hcond)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [show j.1 ≠ i from fun heq ↦ hcond (heq ▸ j.2)]] at h
    rw [show (∑ j : Nq0Sub, if j.1 = i then lamIneq (Sum.inr j) else 0) =
        if h : 0 < p' i ∧ q' i = 0 then lamIneq (Sum.inr ⟨i, h⟩) else 0 by
      by_cases hcond : 0 < p' i ∧ q' i = 0
      · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ i from fun heq ↦ hj (Subtype.ext heq)]
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false hcond)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [show j.1 ≠ i from fun heq ↦ hcond (heq ▸ j.2)]] at h
    simp only [qPoly_apply]; dsimp [nu]
    have h2 := congrArg (2 * ·) h
    simp only [mul_sub, mul_add, mul_neg, mul_dite, mul_zero] at h2
    linear_combination h2
  refine ⟨lam, nu, s, hx'_inj, hp_nn, hp_sum, hq_nn, hq_sum, hact, hpq_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp [s]; split_ifs <;> [left; right] <;> rfl
  · intro i hp hq hne
    have h1 := hu_stat i; have h2 := hv_stat i
    rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ hne c.1)),
      dite_eq_right_of_eq_false (eq_false (fun c ↦ hp.ne' c.1))] at h1
    rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ hne c.1)),
      dite_eq_right_of_eq_false (eq_false (fun c ↦ hq.ne' c.2))] at h2
    refine ⟨?_, by linarith, by linarith, hy_stat i⟩
    dsimp [s]; split_ifs with hle
    · rw [one_mul]; exact sub_pos.mpr (lt_of_le_of_ne hle hne.symm)
    · have hlt := not_le.mp hle; linarith
  · intro i hp heq
    have h1 := hu_stat i; have h2 := hv_stat i
    rw [dite_eq_left_of_eq_true (eq_true ⟨heq, hp⟩),
      dite_eq_right_of_eq_false (eq_false (fun c ↦ hp.ne' c.1))] at h1
    rw [dite_eq_left_of_eq_true (eq_true ⟨heq, hp⟩),
      dite_eq_right_of_eq_false (eq_false (fun c ↦ hp.ne' (heq.trans c.2)))] at h2
    refine ⟨by linarith, ?_⟩
    have hy := hy_stat i; rw [← heq] at hy
    have hm : p' i * (qPolyDeriv lam (x' i) + qPolyDeriv nu (x' i)) = 0 := by linear_combination hy
    exact (mul_eq_zero.mp hm).resolve_left hp.ne'
  · intro i hp hq
    have hs1 : s i = 1 := by simp [s, hp.le, hq]
    have h1 := hu_stat i; have h2 := hv_stat i
    rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ by linarith [c.1])),
      dite_eq_right_of_eq_false (eq_false (fun c ↦ hp.ne' c.1)), hs1] at h1
    rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ by linarith [c.1])),
      dite_eq_left_of_eq_true (eq_true ⟨hp, hq⟩), hs1] at h2
    have hlam_i : qPoly lam (x' i) = 1 := by linarith
    have hy := hy_stat i; rw [hq, zero_mul, add_zero] at hy
    have hlam'_i : qPolyDeriv lam (x' i) = 0 := (mul_eq_zero.mp hy).resolve_left hp.ne'
    have hnn := hkkt_pt.2.1 (Sum.inr ⟨i, hp, hq⟩)
    exact ⟨hlam_i, hlam'_i, by linarith⟩
  · intro i hp hq
    have hsm1 : s i = -1 := by simp [s, hp, hq]
    have h1 := hu_stat i; have h2 := hv_stat i
    rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ by linarith [c.1])),
      dite_eq_left_of_eq_true (eq_true ⟨hp, hq⟩), hsm1] at h1
    rw [dite_eq_right_of_eq_false (eq_false (fun c ↦ by linarith [c.1])),
      dite_eq_right_of_eq_false (eq_false (fun c ↦ hq.ne' c.2)), hsm1] at h2
    have hnu_i : qPoly nu (x' i) = 1 := by linarith
    have hy := hy_stat i; rw [hp, zero_mul, zero_add] at hy
    have hnu'_i : qPolyDeriv nu (x' i) = 0 := (mul_eq_zero.mp hy).resolve_left hq.ne'
    have hnn := hkkt_pt.2.1 (Sum.inl ⟨i, hp, hq⟩)
    exact ⟨hnu_i, hnu'_i, by linarith⟩


end Papers.arxiv_2212_05820
