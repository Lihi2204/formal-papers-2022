/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2212_05431.ExtremeInequality
public import Papers.arxiv_2212_05431.ChaosDomination
public import Papers.arxiv_2212_05431.BonamiKiener
import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!
# Chaos `L^p`–`L^2` Bounds, Stechkin's Theorem, Corollary 1.3, and Remark 1.3
Formalization of `arXiv:2212.05431`: `counterexample_theorem_chaos_lp_l2`,
`chaos_lp_bound_of_dMultError`, `chaos_lp_bound_of_multiplicative`,
`chaos_lp_bound_of_multiplicative_orthonormal`, `chaos_lp_bound_of_multiplicative_finset`,
`chaos_lp_bound_of_multiplicative_orthonormal_finset`, `IsConvergenceSystem`,
`IsUnconditionalConvergenceSystem`, `stechkin_unconditional_convergence_of_lp_khintchine`,
`chaos_unconditional_convergence_system`,
`counterexample_corollary_unconditional_convergence_dMultError`, and
`martingale_diff_chaos_unconditional_convergence_system`. -/
public section
open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace
namespace Papers.arxiv_2212_05431
private lemma rpow_div_self' {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp, Real.rpow_one]
private lemma rpow_one_div_self' {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp, Real.rpow_one]
private lemma integrable_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  revert hf; refine Finset.induction_on s (by simp) fun a s ha ih hf ↦ by
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  revert hf; refine Finset.induction_on s (by simp) fun a s ha ih hf ↦ by
    simp_rw [Finset.sum_insert ha]; rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private noncomputable def lpL2CounterexampleAtom : Set ℝ := Ico (1 / 4 : ℝ) (1 / 4 + 1 / 256)
private noncomputable def lpL2CounterexamplePhi (k : ℕ) (x : ℝ) : ℝ :=
  if k < 8 then rademacherFun (k + 1) x
  else if k = 8 then rademacherFun 9 x * lpL2CounterexampleAtom.indicator 1 x
  else 0
private lemma lpL2CounterexampleAtom_eq_dyadic : lpL2CounterexampleAtom = dyadicIco 8 64 := by
  rw [lpL2CounterexampleAtom, dyadicIco_def]; push_cast; norm_num
private lemma integral_rademacher9_lpL2CounterexampleAtom :
    ∫ x, rademacherFun 9 x * lpL2CounterexampleAtom.indicator 1 x ∂unitIcoMeasure = 0 := by
  have hunion : lpL2CounterexampleAtom = dyadicIco 9 128 ∪ dyadicIco 9 129 := by
    rw [lpL2CounterexampleAtom, dyadicIco_def, dyadicIco_def]; push_cast
    convert (Ico_union_Ico_eq_Ico (a := (1 / 4 : ℝ)) (b := 129 / 512) (c := 65 / 256)
      (by norm_num) (by norm_num)).symm using 2 <;> norm_num
  have hint : IntegrableOn (rademacherFun 9) (dyadicIco 9 128 ∪ dyadicIco 9 129) volume := by
    rw [← hunion]; exact IntegrableOn.of_bound measure_Ico_lt_top
      (measurable_rademacherFun 9).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by simp)
  have hdisj : Disjoint (dyadicIco 9 128) (dyadicIco 9 129) := by
    rw [dyadicIco_def, dyadicIco_def]; push_cast
    rw [show ((128 : ℝ) + 1) / 2 ^ 9 = (129 : ℝ) / 2 ^ 9 by norm_num]; exact Ico_disjoint_Ico_same
  have h9 {i} : ∫ x in dyadicIco 9 i, rademacherFun 9 x =
      ∫ x in dyadicIco 9 i, (-1 : ℝ) ^ (i / 2 ^ (9 - 1 - 8)) :=
    setIntegral_congr_fun (by rw [dyadicIco_def]; exact measurableSet_Ico)
      (fun _ hx ↦ rademacherFun_on_dyadicIco hx (by omega : 8 < 9))
  rw [unitIcoMeasure_def, show (fun x ↦ rademacherFun 9 x * lpL2CounterexampleAtom.indicator 1 x) =
      lpL2CounterexampleAtom.indicator (rademacherFun 9) by
        ext x; by_cases hx : x ∈ lpL2CounterexampleAtom <;> simp [hx],
    integral_indicator (by rw [lpL2CounterexampleAtom]; exact measurableSet_Ico),
    Measure.restrict_restrict (by rw [lpL2CounterexampleAtom]; exact measurableSet_Ico),
    inter_eq_left.mpr (fun _ hx ↦ mem_Ico.mpr
      ⟨by linarith [(mem_Ico.mp hx).1], by linarith [(mem_Ico.mp hx).2]⟩), hunion,
    setIntegral_union hdisj (by rw [dyadicIco_def]; exact measurableSet_Ico)
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right), h9, h9]
  simp [Measure.real, dyadicIco_def, Real.volume_Ico]; norm_num
private lemma integral_walshFun_unitIco_eq_zero {m : ℕ} (hm : m ≠ 0) :
    ∫ x, walshFun m x ∂unitIcoMeasure = 0 := by
  obtain ⟨i₀, hi₀⟩ : (dyadicSupport m).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    hm (by rw [← sum_two_pow_dyadicSupport m, hemp, Finset.sum_empty])
  let N := (dyadicSupport m).sup id + 1
  let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ k.1 ∈ dyadicSupport m
  let k₀ : Fin N := ⟨i₀, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi₀)⟩
  have hk₀ : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm,
    show (∫ x in Ioo (0 : ℝ) 1, walshFun m x) =
      ∫ x in Ioo (0 : ℝ) 1, ∏ k ∈ S, rademacherFun (k.1 + 1) x by
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        rw [walshFun_eq_prod_dyadicSupport]; refine Finset.prod_bij (fun k hk ↦ (⟨k,
          Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩ : Fin N))
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) (fun _ _ _ _ ↦ Fin.mk.inj)
          (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2, rfl⟩) (fun _ _ ↦ rfl),
    integral_rademacher_comp_eq_finBool N (fun v ↦ ∏ k ∈ S, v k)]
  let flip : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun ε ↦ Function.update ε k₀ (!ε k₀), invFun := fun ε ↦ Function.update ε k₀ (!ε k₀),
      left_inv := fun ε ↦ by ext j; by_cases hj : j = k₀ <;> simp [hj],
      right_inv := fun ε ↦ by ext j; by_cases hj : j = k₀ <;> simp [hj] }
  have hflip_neg (ε : Fin N → Bool) :
      (∏ k ∈ S, if flip ε k = true then (1 : ℝ) else -1) =
        -∏ k ∈ S, if ε k = true then (1 : ℝ) else -1 := by
    rw [← Finset.mul_prod_erase S (fun k ↦ if flip ε k = true then (1 : ℝ) else -1) hk₀,
      ← Finset.mul_prod_erase S (fun k ↦ if ε k = true then (1 : ℝ) else -1) hk₀]
    have herase : (∏ k ∈ S.erase k₀, if flip ε k = true then (1 : ℝ) else -1) =
        ∏ k ∈ S.erase k₀, if ε k = true then (1 : ℝ) else -1 :=
      Finset.prod_congr rfl fun k hk ↦ by
        simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]; cases hε : ε k₀ <;> simp [flip, hε]
  have hinv := Equiv.sum_comp flip (fun ε : Fin N → Bool ↦ ∏ k ∈ S, if ε k then (1 : ℝ) else -1)
  simp_rw [hflip_neg, Finset.sum_neg_distrib] at hinv; rw [mul_eq_zero]; right; linarith
private lemma lpL2CounterexamplePhi_isMultiplicative :
    IsMultiplicativeSystem unitIcoMeasure lpL2CounterexamplePhi := by
  intro A hAne
  by_cases hge9 : ∃ k ∈ A, 9 ≤ k
  · obtain ⟨k, hkA, hk9⟩ := hge9
    rw [show (fun x ↦ prodSubset lpL2CounterexamplePhi A x) = 0 by
      ext x; rw [prodSubset_def]
      exact Finset.prod_eq_zero hkA (by simp [lpL2CounterexamplePhi, show ¬ k < 8 by omega,
        show k ≠ 8 by omega])]
    simp
  · push Not at hge9
    by_cases h8 : (8 : ℕ) ∈ A
    · let c : ℝ := ∏ k ∈ A.erase 8, (-1 : ℝ) ^ (64 / 2 ^ (8 - 1 - k))
      rw [show (fun x ↦ prodSubset lpL2CounterexamplePhi A x) =
          fun x ↦ c * (rademacherFun 9 x * lpL2CounterexampleAtom.indicator 1 x) by
        ext x; rw [prodSubset_def, ← Finset.mul_prod_erase A _ h8,
          show lpL2CounterexamplePhi 8 x = rademacherFun 9 x * lpL2CounterexampleAtom.indicator 1 x
            by simp [lpL2CounterexamplePhi]]
        by_cases hx : x ∈ lpL2CounterexampleAtom
        · rw [Finset.prod_congr rfl fun k hk ↦ by
            have hk8 : k < 8 := by
              have hlt9 := hge9 k (Finset.mem_of_mem_erase hk)
              have hne8 := Finset.ne_of_mem_erase hk; omega
            simp only [lpL2CounterexamplePhi, hk8, ↓reduceIte]
            exact rademacherFun_on_dyadicIco (by rwa [lpL2CounterexampleAtom_eq_dyadic] at hx) hk8]
          ring
        · simp [indicator_of_notMem hx], integral_const_mul,
        integral_rademacher9_lpL2CounterexampleAtom, mul_zero]
    · obtain ⟨k₀, hk₀⟩ := hAne
      rw [show (fun x ↦ prodSubset lpL2CounterexamplePhi A x) =
          fun x ↦ walshFun (∑ k ∈ A, 2 ^ k) x by
        ext x; rw [← prod_rademacherFun_eq_walshFun A x, prodSubset_def]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk8 : k < 8 := by
          have hlt9 := hge9 k hk; have hne8 : k ≠ 8 := fun h ↦ h8 (h ▸ hk); omega
        simp [lpL2CounterexamplePhi, hk8]]
      exact integral_walshFun_unitIco_eq_zero ((lt_of_lt_of_le (Nat.two_pow_pos k₀)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk₀)).ne')
/-- Counterexample on `[0, 1)` for the `L^2`-norm form of Theorem 1.2 (`\eqref{d10}`): for an
infinite multiplicative system `φ : ℕ → ℝ → ℝ` with `|φ k x| ≤ 1` and a finite degree-`2` chaos
sum `S = ∑ A ∈ ℱ, b A * φ_A`, the bound `‖S‖_p ≤ (p - 1)^{d/2} ‖S‖_2` fails without
`L^2`-orthonormality of `{φ_A}` (`d = 2`, `p = 4`:
`‖S‖_4 = 1/2 > 3/8 = (4 - 1)^{2/2} ‖S‖_2`). -/
theorem counterexample_theorem_chaos_lp_l2 :
    ∃ (φ : ℕ → ℝ → ℝ) (ℱ : Finset (Finset ℕ)) (b : Finset ℕ → ℝ),
      (∀ k, Measurable (φ k)) ∧ (∀ k x, |φ k x| ≤ 1) ∧ IsMultiplicativeSystem unitIcoMeasure φ ∧
      (∀ A ∈ ℱ, A.card = 2) ∧
      let S := fun x ↦ ∑ A ∈ ℱ, b A * prodSubset φ A x
      (∫ x, |S x| ^ (4 : ℝ) ∂unitIcoMeasure) ^ (1 / (4 : ℝ)) = 1 / 2 ∧
      (∫ x, S x ^ 2 ∂unitIcoMeasure) ^ (1 / (2 : ℝ)) = 1 / 8 ∧
      ((4 : ℝ) - 1) ^ ((2 : ℝ) / 2) * (∫ x, S x ^ 2 ∂unitIcoMeasure) ^ (1 / (2 : ℝ)) <
        (∫ x, |S x| ^ (4 : ℝ) ∂unitIcoMeasure) ^ (1 / (4 : ℝ)) := by
  let ℱ : Finset (Finset ℕ) := {{0, 8}, {1, 8}}
  let b : Finset ℕ → ℝ := fun A ↦ if A = {0, 8} then 1 else if A = {1, 8} then -1 else 0
  refine ⟨lpL2CounterexamplePhi, ℱ, b,
    fun k ↦ by
      unfold lpL2CounterexamplePhi; split_ifs
      exacts [measurable_rademacherFun _,
        (measurable_rademacherFun 9).mul (measurable_const.indicator measurableSet_Ico),
        measurable_const],
    fun k x ↦ by
      unfold lpL2CounterexamplePhi; split_ifs
      · exact (abs_rademacherFun _ x).le
      · rw [abs_mul, abs_rademacherFun, one_mul]
        by_cases hx : x ∈ lpL2CounterexampleAtom <;> simp [hx]
      · simp,
    lpL2CounterexamplePhi_isMultiplicative,
    fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA
      · decide
      · rw [Finset.mem_singleton.mp hA]; decide, ?_⟩
  have hS_eq (x : ℝ) : ∑ A ∈ ℱ, b A * prodSubset lpL2CounterexamplePhi A x =
      prodSubset lpL2CounterexamplePhi {0, 8} x - prodSubset lpL2CounterexamplePhi {1, 8} x := by
    rw [show ℱ = {{0, 8}, {1, 8}} from rfl,
      Finset.sum_pair (by decide : ({0, 8} : Finset ℕ) ≠ {1, 8})]
    simp [b, (by decide : ({1, 8} : Finset ℕ) ≠ {0, 8}), sub_eq_add_neg]
  have habs_S (x : ℝ) :
      |∑ A ∈ ℱ, b A * prodSubset lpL2CounterexamplePhi A x| =
        2 * lpL2CounterexampleAtom.indicator 1 x := by
    rw [hS_eq x, prodSubset_insert (φ := lpL2CounterexamplePhi) (A := ({8} : Finset ℕ))
        (i := (0 : ℕ)) (by decide), prodSubset_insert (φ := lpL2CounterexamplePhi)
        (A := ({8} : Finset ℕ)) (i := (1 : ℕ)) (by decide),
      prodSubset_singleton lpL2CounterexamplePhi 8 x]
    by_cases hx : x ∈ lpL2CounterexampleAtom
    · have hx64 : x ∈ dyadicIco 8 64 := by rwa [lpL2CounterexampleAtom_eq_dyadic] at hx
      rw [show lpL2CounterexamplePhi 0 x = 1 by
          simpa [lpL2CounterexamplePhi] using rademacherFun_on_dyadicIco hx64 (by omega : 0 < 8),
        show lpL2CounterexamplePhi 1 x = -1 by
          simpa [lpL2CounterexamplePhi] using rademacherFun_on_dyadicIco hx64 (by omega : 1 < 8)]
      simp only [lpL2CounterexamplePhi, show ¬ (8 : ℕ) < 8 by omega, ↓reduceIte, hx,
        indicator_of_mem, Pi.one_apply, one_mul, neg_mul, sub_neg_eq_add, ← two_mul, abs_mul]
      norm_num
    · simp [lpL2CounterexamplePhi, hx]
  have hLp (q c r : ℝ) (hq : q ≠ 0) (hc : (2 : ℝ) ^ q = c) (hr : c * (1 / 256) = r ^ q)
      (hr0 : 0 ≤ r) :
      (∫ x, |∑ A ∈ ℱ, b A * prodSubset lpL2CounterexamplePhi A x| ^ q ∂unitIcoMeasure) ^
        (1 / q) = r := by
    rw [show (fun x ↦ |∑ A ∈ ℱ, b A * prodSubset lpL2CounterexamplePhi A x| ^ q) =
        fun x ↦ c * lpL2CounterexampleAtom.indicator 1 x by
          ext x; rw [habs_S x]
          by_cases hx : x ∈ lpL2CounterexampleAtom <;> simp [hx, Real.zero_rpow hq, hc],
      unitIcoMeasure_def, lpL2CounterexampleAtom,
      (setIntegral_const_mul_indicator_Ico (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (by norm_num) c).trans (by norm_num : c * (1 / 4 + 1 / 256 - 1 / 4) = c * (1 / 256)), hr]
    exact rpow_div_self' hr0 hq
  have hL4 := hLp 4 16 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL2 : (∫ x, (∑ A ∈ ℱ, b A * prodSubset lpL2CounterexamplePhi A x) ^ 2 ∂unitIcoMeasure) ^
      (1 / (2 : ℝ)) = 1 / 8 := by
    simpa only [Real.rpow_two, sq_abs] using
      hLp 2 4 (1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hL4, hL2, by rw [hL4, hL2]; norm_num⟩
private lemma integral_rademacher_finset_sq {n : ℕ} (S_d : Finset (Finset (Fin n)))
    (b : Finset (Fin n) → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, (∑ S ∈ S_d, b S * ∏ k ∈ S, rademacherFun (k.1 + 1) x) ^ 2 =
      ∑ S ∈ S_d, b S ^ 2 := by
  let embed : Finset (Fin n) → Finset ℕ := fun S ↦ S.map Fin.valEmbedding
  let bℕ : Finset ℕ → ℝ := fun A ↦ b (Finset.univ.filter fun k : Fin n ↦ k.1 ∈ A)
  have hpre (S) : (Finset.univ.filter fun k : Fin n ↦ k.1 ∈ embed S) = S := by
    ext k; simp [embed, Fin.val_inj]
  have hinj : Set.InjOn embed (S_d : Set (Finset (Fin n))) :=
    fun _ _ _ _ h ↦ Finset.map_injective Fin.valEmbedding h
  simp_rw [show ∀ x, ∑ S ∈ S_d, b S * ∏ k ∈ S, rademacherFun (k.1 + 1) x =
      ∑ A ∈ S_d.image embed, bℕ A * ∏ k ∈ A, rademacherFun (k + 1) x by
    intro x; rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun S _ ↦ by
      dsimp only [bℕ, embed]; rw [hpre S, Finset.prod_map]; rfl]
  rw [integral_rademacher_chaos_finset_sq (S_d.image embed) bℕ, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun S _ ↦ by dsimp only [bℕ]; rw [hpre S]
private lemma integral_rademacher_eq_integral_twoValued {n : ℕ} {r : Fin n → ℝ → ℝ}
    (hr_meas : ∀ k, Measurable (r k)) (hr_val : ∀ k x, r k x ∈ ({-1, 1} : Set ℝ))
    (hr_mean : ∀ k, ∫ x, r k x ∂unitIcoMeasure = 0)
    (hr_indep : IsDIndependent n unitIcoMeasure r) (G : (Fin n → ℝ) → ℝ) :
    ∫ x, G (fun k ↦ r k x) ∂unitIcoMeasure =
      ∫ x in Ioo (0 : ℝ) 1, G (fun k : Fin n ↦ rademacherFun (k.1 + 1) x) := by
  rw [integral_rademacher_comp_eq_finBool n G]
  let valOf : (Fin n → Bool) → Fin n → ℝ := fun ε k ↦ if ε k then 1 else -1
  let idxR : ℝ → (Fin n → Bool) := fun x k ↦ if r k x = 1 then true else false
  have hidxR : Measurable idxR := measurable_pi_iff.mpr fun k ↦
    Measurable.ite (hr_meas k (measurableSet_singleton 1)) measurable_const measurable_const
  let E : (Fin n → Bool) → Set ℝ := fun ε ↦ idxR ⁻¹' {ε}
  have hG_eq (x) : G (fun k ↦ r k x) = G (valOf (idxR x)) := by
    congr 1; funext k; simp only [idxR, valOf]
    rcases mem_insert_iff.mp (hr_val k x) with h | h <;> simp_all
  have hG_int : Integrable (fun x ↦ G (fun k ↦ r k x)) unitIcoMeasure := by
    rw [funext hG_eq]; exact Integrable.of_bound ((measurable_of_countable
      fun ε : Fin n → Bool ↦ G (valOf ε)).comp hidxR).aestronglyMeasurable
      (∑ ε : Fin n → Bool, |G (valOf ε)|) (Eventually.of_forall fun x ↦
        (Real.norm_eq_abs _).trans_le (Finset.single_le_sum
          (f := fun ε : Fin n → Bool ↦ |G (valOf ε)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ (idxR x))))
  have hprob (ε : Fin n → Bool) : unitIcoMeasure.real (E ε) = (1 / (2 : ℝ)) ^ n := by
    have hp : unitIcoMeasure (E ε) = ∏ k : Fin n, unitIcoMeasure (r k ⁻¹' {valOf ε k}) := by
      rw [show E ε = ⋂ k : Fin n, r k ⁻¹' {valOf ε k} by
        ext x; simp only [E, mem_preimage, mem_singleton_iff, funext_iff, mem_iInter, idxR, valOf]
        refine forall_congr' fun k ↦ ?_
        rcases mem_insert_iff.mp (hr_val k x) with h | h <;> cases ε k <;> simp_all <;> norm_num]
      simpa using (hr_indep id le_rfl Function.injective_id).measure_inter_preimage_eq_mul
        Finset.univ fun k _ ↦ measurableSet_singleton (valOf ε k)
    rw [Measure.real, hp, ENNReal.toReal_prod, Finset.prod_congr rfl fun k _ ↦ ?_,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h0 : ∫ x, (1 + valOf ε k * r k x) ∂unitIcoMeasure = 1 := by
      rw [integral_add (integrable_const _) ((Integrable.of_bound (hr_meas k).aestronglyMeasurable
        1 (Eventually.of_forall fun x ↦ by
          rcases mem_insert_iff.mp (hr_val k x) with h | h <;> simp_all)).const_mul _),
        integral_const_mul, hr_mean k]; simp
    rw [show (fun x ↦ 1 + valOf ε k * r k x) = (r k ⁻¹' {valOf ε k}).indicator (fun _ ↦ (2 : ℝ)) by
          ext x; rcases mem_insert_iff.mp (hr_val k x) with h | h
          · by_cases hεk : ε k = true <;> simp [valOf, h, hεk, indicator] <;> norm_num
          · rw [mem_singleton_iff] at h
            by_cases hεk : ε k = true <;> simp [valOf, h, hεk, indicator] <;> norm_num,
      integral_indicator (hr_meas k (measurableSet_singleton _)), setIntegral_const, smul_eq_mul,
      Measure.real] at h0; linarith
  rw [show ∫ x, G (fun k ↦ r k x) ∂unitIcoMeasure =
      ∫ x in ⋃ ε ∈ (Finset.univ : Finset (Fin n → Bool)), E ε, G (fun k ↦ r k x) ∂unitIcoMeasure
      by rw [show (⋃ ε ∈ (Finset.univ : Finset (Fin n → Bool)), E ε) = univ by ext x; simp [E],
        Measure.restrict_univ],
    integral_biUnion_finset Finset.univ (fun ε _ ↦ hidxR (measurableSet_singleton ε))
      (fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
      (fun _ _ ↦ hG_int.integrableOn), Finset.mul_sum]
  exact Finset.sum_congr rfl fun ε _ ↦ by
    rw [setIntegral_congr_fun (hidxR (measurableSet_singleton ε)) fun x hx ↦ by
        rw [hG_eq x, show idxR x = ε from hx], setIntegral_const, smul_eq_mul, hprob ε]
    simp [valOf, one_div, inv_pow]
/-- **Theorem 1.2 (`\label{d10}`, repaired `L^p`–`ℓ^2` bound with multiplicative error)**:
For any `d : ℕ`, `2 < p`, measurable `φ : Fin n → Ω → ℝ` with `|φ k ω| ≤ 1`, and real
coefficients `b`, the degree-`d` chaos sum satisfies
`‖∑_{|S|=d} b_S φ_S‖_{L^p(μ)} ≤ (1 + μ_n(φ))^{1/p} (p - 1)^{d/2} (∑_{|S|=d} b_S^2)^{1/2}`. -/
theorem chaos_lp_bound_of_dMultError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k ω, |φ k ω| ≤ 1)
    (b : Finset (Fin n) → ℝ) :
    (∫ ω, |∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d),
        b S * prodSubset φ S ω| ^ p ∂μ) ^ (1 / p) ≤
      (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ n) ^ (1 / p) * (p - 1) ^ ((d : ℝ) / 2) *
        (∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d), b S ^ 2) ^
          (1 / 2 : ℝ) := by
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 0 < p - 1 := ⟨by linarith, by linarith⟩
  let S_d := Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : S_d = ∅ ∨ S_d = {∅} := by
      by_cases hd0 : d = 0
      · right; subst hd0; ext S
        simp only [S_d, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.card_eq_zero, Finset.mem_singleton]
      · left; ext S
        simp only [S_d, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.notMem_empty, iff_false]
        have := S.card_le_univ; simp only [Fintype.card_fin] at this; omega
    rcases hemp with hemp | hemp
    · change (∫ ω, |∑ S ∈ S_d, b S * prodSubset φ S ω| ^ p ∂μ) ^ (1 / p) ≤
        _ * (∑ S ∈ S_d, b S ^ 2) ^ (1 / 2 : ℝ)
      rw [hemp]; simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
    · have hd0 : d = 0 := by
        have hmem : (∅ : Finset (Fin 0)) ∈ S_d := by rw [hemp]; exact Finset.mem_singleton_self ∅
        simpa [S_d] using (Finset.mem_filter.mp hmem).2.symm
      subst hd0
      change (∫ ω, |∑ S ∈ S_d, b S * prodSubset φ S ω| ^ p ∂μ) ^ (1 / p) ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ 0) ^ (1 / p) * (p - 1) ^ (((0 : ℕ) : ℝ) / 2) *
          (∑ S ∈ S_d, b S ^ 2) ^ (1 / 2 : ℝ)
      have herr0 : dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ 0 = 0 :=
        (dMultError_eq_zero_iff μ (fun _ ↦ ⟨by norm_num, by norm_num⟩) φ 0).mpr
          fun _ hSne hScard ↦ absurd (Finset.card_pos.mpr hSne) (by omega)
      rw [hemp, herr0]
      simp only [Finset.sum_singleton, prodSubset_empty, mul_one, integral_const, probReal_univ,
        one_smul, add_zero, Real.one_rpow, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  · obtain ⟨r, hr_meas, hr_val, hr_mean, hr_indep, hdom⟩ :=
      extreme_inequality_rademacher (μ := μ) (n := n) (d := n) hn hφ_meas hφ_bd
        (by rw [show (fun t : Fin n → ℝ ↦ |∑ S ∈ S_d, b S * ∏ k ∈ S, t k| ^ p) =
              fun t : Fin n → ℝ ↦ ‖quasiPoly S_d b t‖ ^ p by
                ext t; simp [quasiPoly_def, smul_eq_mul, mul_comm]]
            exact isSeparatelyConvex_comp_norm_of_map_zero S_d b (convexOn_rpow (by linarith))
              (Real.zero_rpow hp0.ne') (fun _ ht ↦ Real.rpow_nonneg ht p))
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    rw [integral_rademacher_eq_integral_twoValued hr_meas hr_val hr_mean hr_indep
      (fun t : Fin n → ℝ ↦ |∑ S ∈ S_d, b S * ∏ k ∈ S, t k| ^ p)] at hdom
    have hbk := bonami_kiener_rademacher_chaos (d := d) (n := n) hp b
    rw [integral_rademacher_finset_sq S_d b] at hbk
    have hI4d : 0 ≤ ∫ x in Ioo (0 : ℝ) 1,
        |∑ S ∈ S_d, b S * ∏ k ∈ S, rademacherFun (k.1 + 1) x| ^ p :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hbk_p := Real.rpow_le_rpow (Real.rpow_nonneg hI4d _) hbk hp0.le
    rw [rpow_one_div_self' hI4d hp0.ne', Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hp1.le, ← Real.rpow_mul (by positivity)] at hbk_p
    have herr_nn := dMultError_nonneg μ (A := fun _ ↦ -1) (B := fun _ ↦ 1)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) φ n
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (hdom.trans (mul_le_mul_of_nonneg_left hbk_p (by linarith))) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hp1.le, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      mul_assoc, mul_assoc, mul_one_div_cancel hp0.ne', mul_one, mul_one, ← mul_assoc]
/-- **Theorem 1.2 (`\label{d10}`, multiplicative system case)**: When `φ` is a multiplicative
system (`IsMultiplicativeSystem μ φ`), the multiplicative error vanishes and
`‖∑_{|S|=d} b_S φ_S‖_{L^p(μ)} ≤ (p - 1)^{d/2} (∑_{|S|=d} b_S^2)^{1/2}`. -/
theorem chaos_lp_bound_of_multiplicative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k ω, |φ k ω| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem μ φ) (b : Finset (Fin n) → ℝ) :
    (∫ ω, |∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d),
        b S * prodSubset φ S ω| ^ p ∂μ) ^ (1 / p) ≤
      (p - 1) ^ ((d : ℝ) / 2) *
        (∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d), b S ^ 2) ^
          (1 / 2 : ℝ) := by
  have h0 : dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ n = 0 := (dMultError_eq_zero_iff μ
    (A := fun _ ↦ -1) (B := fun _ ↦ 1) (fun _ : Fin n ↦ ⟨by norm_num, by norm_num⟩) φ n).mpr
    ((isMultiplicativeSystem_iff_forall_isDMultiplicative μ φ).mp hφ_mult n)
  simpa [h0] using chaos_lp_bound_of_dMultError (μ := μ) (d := d) hp hφ_meas hφ_bd b
/-- **Theorem 1.2 (`\label{d10}`, orthonormal chaos recovery)**: When `φ` is multiplicative and
`{prodSubset φ S}_{S.card = d}` are `L^2(μ)`-orthonormal, `∑_{|S|=d} b_S^2 = ‖S‖_{L^2(μ)}^2`,
recovering `‖S‖_{L^p(μ)} ≤ (p - 1)^{d/2} ‖S‖_{L^2(μ)}`. -/
theorem chaos_lp_bound_of_multiplicative_orthonormal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k ω, |φ k ω| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem μ φ)
    (horth : ∀ S₁ S₂ : Finset (Fin n), S₁.card = d → S₂.card = d →
      ∫ ω, prodSubset φ S₁ ω * prodSubset φ S₂ ω ∂μ = if S₁ = S₂ then 1 else 0)
    (b : Finset (Fin n) → ℝ) :
    (∫ ω, |∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d),
        b S * prodSubset φ S ω| ^ p ∂μ) ^ (1 / p) ≤
      (p - 1) ^ ((d : ℝ) / 2) *
        (∫ ω, (∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d),
          b S * prodSubset φ S ω) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  let S_d := Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d)
  have hint_prod (S₁ S₂ : Finset (Fin n)) :
      Integrable (fun ω ↦ (b S₁ * b S₂) * (prodSubset φ S₁ ω * prodSubset φ S₂ ω)) μ := by
    refine Integrable.of_bound (((measurable_prodSubset hφ_meas S₁).mul
      (measurable_prodSubset hφ_meas S₂)).const_mul _).aestronglyMeasurable (|b S₁ * b S₂|)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul (b S₁ * b S₂), abs_mul (prodSubset φ S₁ ω)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul
      (by simpa using abs_prodSubset_le (M := fun _ ↦ (1 : ℝ)) hφ_bd S₁ ω)
      (by simpa using abs_prodSubset_le (M := fun _ ↦ (1 : ℝ)) hφ_bd S₂ ω)
      (abs_nonneg _) zero_le_one) (abs_nonneg _)).trans_eq (by ring)
  have hsq (ω : Ω) : (∑ S ∈ S_d, b S * prodSubset φ S ω) ^ 2 = ∑ q ∈ S_d ×ˢ S_d,
      (b q.1 * b q.2) * (prodSubset φ q.1 ω * prodSubset φ q.2 ω) := by
    rw [Finset.sum_product, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun S₁ _ ↦
      (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun S₂ _ ↦ by ring)
  dsimp only [S_d] at hsq; simp_rw [hsq]
  rw [integral_finset_sum' _ fun q _ ↦ hint_prod q.1 q.2, Finset.sum_product,
    Finset.sum_congr rfl fun S₁ hS₁ ↦ (by
      rw [Finset.sum_congr rfl fun S₂ hS₂ ↦ (by
        rw [integral_const_mul, horth S₁ S₂ (Finset.mem_filter.mp hS₁).2
          (Finset.mem_filter.mp hS₂).2]; split_ifs with h12 <;> simp [h12, sq] :
        ∫ ω, (b S₁ * b S₂) * (prodSubset φ S₁ ω * prodSubset φ S₂ ω) ∂μ =
          if S₁ = S₂ then b S₁ ^ 2 else 0),
        Finset.sum_ite_eq (Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d)) S₁]
      split_ifs; rfl :
      ∑ S₂ ∈ S_d, ∫ ω, (b S₁ * b S₂) * (prodSubset φ S₁ ω * prodSubset φ S₂ ω) ∂μ = b S₁ ^ 2)]
  exact chaos_lp_bound_of_multiplicative (d := d) hp hφ_meas hφ_bd hφ_mult b
/-- **Theorem 1.2 (`\eqref{x16}`, `\eqref{d10}`, infinite sequence, a.e.-bounded)**:
For any `d : ℕ`, `2 < p`, a measurable a.e.-bounded multiplicative system `φ : ℕ → Ω → ℝ`
(`∀ n, ∀ᵐ ω ∂μ, |φ n ω| ≤ 1`), a finite family `ℱ : Finset (Finset ℕ)` of `d`-element subsets,
and real coefficients `b : Finset ℕ → ℝ`,
`‖∑ A ∈ ℱ, b A * φ_A‖_{L^p(μ)} ≤ (p - 1)^{d/2} (∑ A ∈ ℱ, b A ^ 2)^{1/2}`. -/
theorem chaos_lp_bound_of_multiplicative_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : ℕ → Ω → ℝ} (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n, ∀ᵐ ω ∂μ, |φ n ω| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem μ φ) (ℱ : Finset (Finset ℕ))
    (hℱ : ∀ A ∈ ℱ, A.card = d) (b : Finset ℕ → ℝ) :
    (∫ ω, |∑ A ∈ ℱ, b A * prodSubset φ A ω| ^ p ∂μ) ^ (1 / p) ≤
      (p - 1) ^ ((d : ℝ) / 2) * (∑ A ∈ ℱ, b A ^ 2) ^ (1 / 2 : ℝ) := by
  let φ' : ℕ → Ω → ℝ := fun n ω ↦ max (-1 : ℝ) (min (1 : ℝ) (φ n ω))
  have hφ'_meas : ∀ n, Measurable (φ' n) := fun n ↦
    measurable_const.max (measurable_const.min (hφ_meas n))
  have hφ'_bd : ∀ n ω, |φ' n ω| ≤ 1 := fun n ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, φ' n ω = φ n ω := ae_all_iff.mpr fun n ↦
    (hφ_bd n).mono fun ω hω ↦ by
      rcases abs_le.mp hω with ⟨hl, hr⟩; simp [φ', min_eq_right hr, max_eq_right hl]
  have hφ'_mult : IsMultiplicativeSystem μ φ' := fun A hA ↦ by
    rw [integral_congr_ae (hall.mono fun ω hω ↦ prodSubset_congr ω fun k _ ↦ hω k)]
    exact hφ_mult A hA
  have hint_eq : ∫ ω, |∑ A ∈ ℱ, b A * prodSubset φ A ω| ^ p ∂μ =
      ∫ ω, |∑ A ∈ ℱ, b A * prodSubset φ' A ω| ^ p ∂μ :=
    integral_congr_ae (hall.mono fun ω hω ↦ congrArg (fun t : ℝ ↦ |t| ^ p)
      (Finset.sum_congr rfl fun A _ ↦ congrArg (b A * ·)
        (prodSubset_congr ω fun k _ ↦ (hω k).symm)))
  let N : ℕ := (ℱ.biUnion id).sup id + 1
  let embedN : Finset (Fin N) → Finset ℕ := fun S ↦ S.map Fin.valEmbedding
  let liftN : Finset ℕ → Finset (Fin N) := fun A ↦ Finset.univ.filter fun k : Fin N ↦ k.1 ∈ A
  have hmemN {A : Finset ℕ} (hA : A ∈ ℱ) {m : ℕ} (hm : m ∈ A) : m < N := by
    have hmem : m ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hm⟩
    have := Finset.le_sup (f := id) hmem; dsimp at this; omega
  have hlift_embed {A : Finset ℕ} (hA : A ∈ ℱ) : embedN (liftN A) = A := by
    ext m; simp only [embedN, liftN, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hm ↦ ⟨⟨m, hmemN hA hm⟩, hm, rfl⟩⟩
  have hembed_lift (S : Finset (Fin N)) : liftN (embedN S) = S := by
    ext k; simp [liftN, embedN, Fin.val_inj]
  have hlift_inj : Set.InjOn liftN (ℱ : Set (Finset ℕ)) := fun A₁ hA₁ A₂ hA₂ h ↦ by
    rw [← hlift_embed hA₁, ← hlift_embed hA₂, h]
  let S_d := Finset.univ.powerset.filter (fun S : Finset (Fin N) ↦ S.card = d)
  let bN : Finset (Fin N) → ℝ := fun S ↦ if embedN S ∈ ℱ then b (embedN S) else 0
  have hsub : ℱ.image liftN ⊆ S_d := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
    simp only [S_d, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    have hcard := congrArg Finset.card (hlift_embed hA)
    simp only [embedN, Finset.card_map] at hcard; exact hcard.trans (hℱ A hA)
  have hzero_off {S : Finset (Fin N)} (hS : S ∉ ℱ.image liftN) : bN S = 0 := by
    have hnot : embedN S ∉ ℱ := fun hmem ↦
      hS (Finset.mem_image.mpr ⟨embedN S, hmem, hembed_lift S⟩)
    simp [bN, hnot]
  have hsum_phi (ω : Ω) :
      ∑ S ∈ S_d, bN S * prodSubset (fun k : Fin N ↦ φ' k.1) S ω =
        ∑ A ∈ ℱ, b A * prodSubset φ' A ω := by
    rw [← Finset.sum_subset hsub (fun S _ hS ↦ by simp [hzero_off hS]),
      Finset.sum_image hlift_inj]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hprod : prodSubset (fun k : Fin N ↦ φ' k.1) (liftN A) ω = prodSubset φ' A ω := by
      conv_rhs => rw [← hlift_embed hA]
      simp [embedN, prodSubset_def]
    simp [bN, hlift_embed hA, hA, hprod]
  have hsum_sq : ∑ S ∈ S_d, bN S ^ 2 = ∑ A ∈ ℱ, b A ^ 2 := by
    rw [← Finset.sum_subset hsub (fun S _ hS ↦ by simp [hzero_off hS]),
      Finset.sum_image hlift_inj]
    exact Finset.sum_congr rfl fun A hA ↦ by simp [bN, hlift_embed hA, hA]
  have hφ'_fin_mult : IsMultiplicativeSystem μ (fun k : Fin N ↦ φ' k.1) := fun S hS ↦ by
    have hprod : prodSubset (fun k : Fin N ↦ φ' k.1) S = prodSubset φ' (embedN S) := by
      ext ω; simp [embedN, prodSubset_def]
    rw [hprod]; exact hφ'_mult (embedN S) hS.map
  rw [hint_eq]
  simpa only [S_d, hsum_phi, hsum_sq] using chaos_lp_bound_of_multiplicative (μ := μ) (n := N)
    (d := d) hp (fun k : Fin N ↦ hφ'_meas k.1) (fun (k : Fin N) ω ↦ hφ'_bd k.1 ω) hφ'_fin_mult bN
/-- **Theorem 1.2 (`\eqref{x16}`, `\eqref{d10}`, infinite sequence, a.e.-bounded, orthonormal)**:
When `φ : ℕ → Ω → ℝ` is a measurable a.e.-bounded multiplicative system and `{φ_A | A ∈ ℱ}` is
`L^2(μ)`-orthonormal, `∑ A ∈ ℱ, b A ^ 2 = ‖S‖_{L^2(μ)}^2`, recovering
`‖S‖_{L^p(μ)} ≤ (p - 1)^{d/2} ‖S‖_{L^2(μ)}`. -/
theorem chaos_lp_bound_of_multiplicative_orthonormal_finset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : ℕ → Ω → ℝ} (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n, ∀ᵐ ω ∂μ, |φ n ω| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem μ φ) (ℱ : Finset (Finset ℕ))
    (hℱ : ∀ A ∈ ℱ, A.card = d)
    (horth : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ,
      ∫ ω, prodSubset φ A₁ ω * prodSubset φ A₂ ω ∂μ = if A₁ = A₂ then 1 else 0)
    (b : Finset ℕ → ℝ) :
    (∫ ω, |∑ A ∈ ℱ, b A * prodSubset φ A ω| ^ p ∂μ) ^ (1 / p) ≤
      (p - 1) ^ ((d : ℝ) / 2) *
        (∫ ω, (∑ A ∈ ℱ, b A * prodSubset φ A ω) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, |φ n ω| ≤ 1 := ae_all_iff.mpr hφ_bd
  have hint_prod (A₁ A₂ : Finset ℕ) :
      Integrable (fun ω ↦ (b A₁ * b A₂) * (prodSubset φ A₁ ω * prodSubset φ A₂ ω)) μ := by
    refine Integrable.of_bound (((measurable_prodSubset hφ_meas A₁).mul
      (measurable_prodSubset hφ_meas A₂)).const_mul _).aestronglyMeasurable (|b A₁ * b A₂|)
      (hall.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul (b A₁ * b A₂), abs_mul (prodSubset φ A₁ ω)]
    have hle1 (A : Finset ℕ) : |prodSubset φ A ω| ≤ 1 := by
      simpa [prodSubset_def] using
        abs_prodSubset_le (φ := fun k (_ : Unit) ↦ φ k ω) (M := fun _ ↦ (1 : ℝ))
          (fun k _ ↦ hω k) A ()
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hle1 A₁) (hle1 A₂) (abs_nonneg _) zero_le_one)
      (abs_nonneg _)).trans_eq (by ring)
  have hsq (ω : Ω) : (∑ A ∈ ℱ, b A * prodSubset φ A ω) ^ 2 = ∑ q ∈ ℱ ×ˢ ℱ,
      (b q.1 * b q.2) * (prodSubset φ q.1 ω * prodSubset φ q.2 ω) := by
    rw [Finset.sum_product, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun A₁ _ ↦
      (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun A₂ _ ↦ by ring)
  simp_rw [hsq]
  rw [integral_finset_sum' _ fun q _ ↦ hint_prod q.1 q.2, Finset.sum_product,
    Finset.sum_congr rfl fun A₁ hA₁ ↦ (by
      rw [Finset.sum_congr rfl fun A₂ hA₂ ↦ (by
        rw [integral_const_mul, horth A₁ hA₁ A₂ hA₂]; split_ifs with h12 <;> simp [h12, sq] :
        ∫ ω, (b A₁ * b A₂) * (prodSubset φ A₁ ω * prodSubset φ A₂ ω) ∂μ =
          if A₁ = A₂ then b A₁ ^ 2 else 0),
        Finset.sum_ite_eq ℱ A₁]
      simp [hA₁] :
      ∑ A₂ ∈ ℱ, ∫ ω, (b A₁ * b A₂) * (prodSubset φ A₁ ω * prodSubset φ A₂ ω) ∂μ = b A₁ ^ 2)]
  exact chaos_lp_bound_of_multiplicative_finset (d := d) hp hφ_meas hφ_bd hφ_mult ℱ hℱ b
/-- A sequence of functions `ψ : ℕ → Ω → ℝ` on `(Ω, μ)` is a convergence system if
`∑ a_n^2 < ∞` implies almost everywhere convergence of `∑ a_n ψ_n(ω)`. -/
def IsConvergenceSystem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ψ : ℕ → Ω → ℝ) :
    Prop := ∀ a : ℕ → ℝ, Summable (fun n ↦ a n ^ 2) →
    ∀ᵐ ω ∂μ, ∃ s : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k * ψ k ω) atTop (nhds s)
/-- Unfolding characterization of `IsConvergenceSystem`. -/
@[simp, grind =]
theorem isConvergenceSystem_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : ℕ → Ω → ℝ) :
    IsConvergenceSystem μ ψ ↔
      ∀ a : ℕ → ℝ, Summable (fun n ↦ a n ^ 2) →
        ∀ᵐ ω ∂μ, ∃ s : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k * ψ k ω) atTop (nhds s) :=
  Iff.rfl
/-- A sequence of functions `ψ : ℕ → Ω → ℝ` on `(Ω, μ)` is an unconditional convergence system if
every permutation `k ↦ ψ (σ k)` is a convergence system. -/
def IsUnconditionalConvergenceSystem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : ℕ → Ω → ℝ) : Prop := ∀ σ : ℕ ≃ ℕ, IsConvergenceSystem μ (fun k ↦ ψ (σ k))
/-- Unfolding characterization of `IsUnconditionalConvergenceSystem`. -/
@[simp, grind =]
theorem isUnconditionalConvergenceSystem_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : ℕ → Ω → ℝ) :
    IsUnconditionalConvergenceSystem μ ψ ↔
      ∀ σ : ℕ ≃ ℕ, IsConvergenceSystem μ (fun k ↦ ψ (σ k)) :=
  Iff.rfl
private lemma three_add_rpow_le {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∀ {u v w : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ w →
      (u + v + w) ^ p ≤ (1 + ε) * w ^ p + Cε * (u ^ p + v ^ p) := by
  obtain ⟨hp1, hq⟩ : 1 ≤ p ∧ 0 < p - 1 := ⟨by linarith, by linarith⟩
  let θ : ℝ := (1 + ε) ^ (-(1 / (p - 1)))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by linarith) _
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr (div_pos zero_lt_one hq)))
  have hθ_pow : θ ^ (1 - p) = 1 + ε := by
    dsimp only [θ]; rw [← Real.rpow_mul (by linarith),
      show -(1 / (p - 1)) * (1 - p) = 1 by field_simp [hq.ne']; ring, Real.rpow_one]
  refine ⟨(1 - θ) ^ (1 - p) * (2 : ℝ) ^ (p - 1), by positivity, fun {u v w} hu hv hw ↦ ?_⟩
  have hc := (convexOn_rpow hp1).2 (mem_Ici.mpr (div_nonneg hw hθ_pos.le)) (mem_Ici.mpr
    (div_nonneg (add_nonneg hu hv) h1θ_pos.le)) hθ_pos.le h1θ_pos.le (add_sub_cancel θ 1)
  simp only [smul_eq_mul, mul_div_cancel₀ _ hθ_pos.ne', mul_div_cancel₀ _ h1θ_pos.ne',
    Real.div_rpow hw hθ_pos.le, Real.div_rpow (add_nonneg hu hv) h1θ_pos.le] at hc
  rw [add_comm w (u + v), show θ * (w ^ p / θ ^ p) = θ ^ (1 - p) * w ^ p by
      rw [Real.rpow_sub hθ_pos, Real.rpow_one]; field_simp,
    show (1 - θ) * ((u + v) ^ p / (1 - θ) ^ p) = (1 - θ) ^ (1 - p) * (u + v) ^ p by
      rw [Real.rpow_sub h1θ_pos, Real.rpow_one]; field_simp, hθ_pow] at hc
  have h2 := mul_le_mul_of_nonneg_left ((convexOn_rpow hp1).2 (mem_Ici.mpr hu) (mem_Ici.mpr hv)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    (Real.rpow_nonneg zero_le_two p)
  have h2pow : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  simp only [smul_eq_mul, ← mul_add, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (add_nonneg hu hv)] at h2
  rw [← mul_assoc, ← Real.mul_rpow zero_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow, one_mul, ← mul_assoc, h2pow] at h2
  exact hc.trans (add_le_add_right ((mul_le_mul_of_nonneg_left (h2.trans_eq (by ring))
    (by positivity : 0 ≤ (1 - θ) ^ (1 - p))).trans_eq (mul_assoc _ _ _).symm) _)
private lemma integrable_finset_sum_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ψ : ℕ → Ω → ℝ} (hψ_meas : ∀ n, Measurable (ψ n)) {p : ℝ} (hp : 1 ≤ p)
    (hψ_lp : ∀ n, Integrable (fun ω ↦ |ψ n ω| ^ p) μ) (I : Finset ℕ) (a : ℕ → ℝ) :
    Integrable (fun ω ↦ |∑ k ∈ I, a k * ψ k ω| ^ p) μ := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · refine (integrable_finset_sum' I fun k _ ↦
      ((hψ_lp k).const_mul (|a k| ^ p)).const_mul ((I.card : ℝ) ^ p)).mono'
      (((Finset.measurable_sum I fun k _ ↦
        measurable_const.mul (hψ_meas k)).norm).pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image I (fun k ↦ |a k| * |ψ k ω|) hIne
    refine (Real.rpow_le_rpow (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul I _ _ fun k hk ↦ by rw [abs_mul]; exact hmax k hk).trans_eq
        (nsmul_eq_mul _ _))) (by linarith)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact Finset.single_le_sum (f := fun k ↦ (I.card : ℝ) ^ p * (|a k| ^ p * |ψ k ω| ^ p))
      (fun _ _ ↦ by positivity) hk₀
private lemma khintchine_reindex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℕ → Ω → ℝ} {p C : ℝ} (hkhin : ∀ (I : Finset ℕ) (a : ℕ → ℝ),
      ∫ ω, |∑ k ∈ I, a k * φ k ω| ^ p ∂μ ≤ (C * (∑ k ∈ I, a k ^ 2) ^ (1 / 2 : ℝ)) ^ p)
    {f : ℕ → ℕ} (hf : Function.Injective f) (g : ℕ → ℕ) (hfg : ∀ k, g (f k) = k)
    (I : Finset ℕ) (a : ℕ → ℝ) :
    ∫ ω, |∑ k ∈ I, a k * φ (f k) ω| ^ p ∂μ ≤ (C * (∑ k ∈ I, a k ^ 2) ^ (1 / 2 : ℝ)) ^ p := by
  have hsum (h : ℕ → ℝ) : ∑ k ∈ I, h k = ∑ j ∈ I.image f, h (g j) := by
    rw [Finset.sum_image hf.injOn]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [hfg]
  have hsum_phi (ω : Ω) : ∑ k ∈ I, a k * φ (f k) ω = ∑ j ∈ I.image f, a (g j) * φ j ω := by
    rw [Finset.sum_image hf.injOn]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [hfg]
  simp_rw [hsum_phi, hsum (fun k ↦ a k ^ 2)]; exact hkhin (I.image f) (fun j ↦ a (g j))
private lemma finite_sup_abs_nonneg {K : ℕ} (f : Fin (K + 1) → ℝ) : 0 ≤ ⨆ N : Fin (K + 1), |f N| :=
  (abs_nonneg _).trans (le_ciSup (f := fun N ↦ |f N|) (finite_range _).bddAbove (0 : Fin (K + 1)))
private lemma moricz_lp_max_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p C : ℝ} (hp : 2 < p) (hC : 0 < C) :
    ∃ A_max : ℝ, 0 < A_max ∧ ∀ {φ : ℕ → Ω → ℝ}, (∀ n, Measurable (φ n)) →
      (∀ n, Integrable (fun ω ↦ |φ n ω| ^ p) μ) → (∀ (I : Finset ℕ) (a : ℕ → ℝ),
        ∫ ω, |∑ k ∈ I, a k * φ k ω| ^ p ∂μ ≤ (C * (∑ k ∈ I, a k ^ 2) ^ (1 / 2 : ℝ)) ^ p) →
      ∀ (M : ℕ) (c : ℕ → ℝ),
        Integrable (fun ω ↦ (⨆ N : Fin (M + 1), |∑ k ∈ Finset.range N.1, c k * φ k ω|) ^ p) μ ∧
        ∫ ω, (⨆ N : Fin (M + 1), |∑ k ∈ Finset.range N.1, c k * φ k ω|) ^ p ∂μ ≤
          A_max * (∑ k ∈ Finset.range M, c k ^ 2) ^ (p / 2) := by
  let ε : ℝ := (1 - (2 : ℝ) ^ (1 - p / 2)) / (2 * (2 : ℝ) ^ (1 - p / 2))
  have hε : 0 < ε := div_pos (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))) (by positivity)
  let ρ : ℝ := (1 + ε) * (2 : ℝ) ^ (1 - p / 2)
  have hρ_lt : ρ < 1 := by
    have h1 : ρ = (1 + (2 : ℝ) ^ (1 - p / 2)) / 2 := by
      dsimp only [ρ, ε]; field_simp [(Real.rpow_pos_of_pos zero_lt_two (1 - p / 2)).ne']; ring
    linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (show 1 - p / 2 < 0 by linarith)]
  obtain ⟨Cε, hCε, h3add⟩ := three_add_rpow_le hp hε
  let A_max : ℝ := (2 * Cε * C ^ p) / (1 - ρ)
  have hA_pos : 0 < A_max := div_pos (by positivity) (by linarith)
  refine ⟨A_max, hA_pos, fun {φ} hφ_meas hφ_lp hkhin M c ↦ ?_⟩
  induction M using Nat.strong_induction_on generalizing φ c with | ind M ih =>
    let M_sup : Ω → ℝ := fun ω ↦ ⨆ N : Fin (M + 1), |∑ k ∈ Finset.range N.1, c k * φ k ω|
    have hM_int : Integrable (fun ω ↦ M_sup ω ^ p) μ := by
      refine (integrable_finset_sum' (Finset.univ : Finset (Fin (M + 1))) fun N _ ↦
        integrable_finset_sum_abs_rpow hφ_meas (by linarith) hφ_lp (Finset.range N.1) c).mono'
        ((Measurable.iSup fun N : Fin (M + 1) ↦ (Finset.measurable_sum (Finset.range N.1)
          fun k _ ↦ measurable_const.mul (hφ_meas k)).norm).pow_const p).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := exists_eq_ciSup_of_finite
        (f := fun N : Fin (M + 1) ↦ |∑ k ∈ Finset.range N.1, c k * φ k ω|)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (finite_sup_abs_nonneg _) p), ← hN₀]
      exact Finset.single_le_sum (f := fun N ↦ |∑ k ∈ Finset.range N.1, c k * φ k ω| ^ p)
        (fun _ _ ↦ by positivity) (Finset.mem_univ N₀)
    refine ⟨hM_int, ?_⟩; set W : ℝ := ∑ k ∈ Finset.range M, c k ^ 2
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ W) with hW0 | hW_pos
    · have hc0 {k} (hk : k < M) : c k = 0 := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hW0.symm k
          (Finset.mem_range.mpr hk))
      have hM0 (ω) : (⨆ N : Fin (M + 1), |∑ k ∈ Finset.range N.1, c k * φ k ω|) = 0 :=
        le_antisymm (ciSup_le fun N ↦ by
          rw [Finset.sum_eq_zero fun k hk ↦ by
            rw [hc0 (by have := N.2; simp at hk; omega), zero_mul], abs_zero])
          (finite_sup_abs_nonneg _)
      dsimp only [W]; rw [← hW0]; simp [hM0, (by linarith : p ≠ 0), (by positivity : p / 2 ≠ 0)]
    · have hW_nn : 0 ≤ W := hW_pos.le
      let S_cut := (Finset.range (M + 1)).filter fun n ↦ W / 2 < ∑ k ∈ Finset.range n, c k ^ 2
      have hM_mem : M ∈ S_cut :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self M), half_lt_self hW_pos⟩
      let n₀ := S_cut.min' ⟨M, hM_mem⟩; have hn₀_mem : n₀ ∈ Finset.range (M + 1) ∧
        W / 2 < ∑ k ∈ Finset.range n₀, c k ^ 2 := Finset.mem_filter.mp (S_cut.min'_mem _)
      have hn₀_pos : 1 ≤ n₀ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        have hlt := hn₀_mem.2; rw [h0] at hlt; simp at hlt; linarith
      let m := n₀ - 1; have hm_lt : m < M := by have := Finset.mem_range.mp hn₀_mem.1; omega
      have hW1 : ∑ k ∈ Finset.range m, c k ^ 2 ≤ W / 2 := not_lt.mp fun hgt ↦
        not_lt_of_ge (Finset.min'_le S_cut m (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hgt⟩)) (by dsimp only [m]; omega)
      have hW2 : ∑ k ∈ Finset.range (M - (m + 1)), c (m + 1 + k) ^ 2 ≤ W / 2 := by
        have hpart : W = ∑ k ∈ Finset.range (m + 1), c k ^ 2 +
            ∑ k ∈ Finset.range (M - (m + 1)), c (m + 1 + k) ^ 2 := by
          dsimp only [W]; rw [← Finset.sum_range_add, show m + 1 + (M - (m + 1)) = M by omega]
        have hgt := hn₀_mem.2; rw [show n₀ = m + 1 by omega] at hgt; linarith
      let M1 : Ω → ℝ := fun ω ↦ ⨆ N : Fin (m + 1), |∑ k ∈ Finset.range N.1, c k * φ k ω|
      let M2 : Ω → ℝ := fun ω ↦ ⨆ N : Fin (M - (m + 1) + 1),
        |∑ k ∈ Finset.range N.1, c (m + 1 + k) * φ (m + 1 + k) ω|
      let S_m : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range m, c k * φ k ω
      obtain ⟨hM1_int, hM1_bd⟩ := ih m hm_lt hφ_meas hφ_lp hkhin c
      obtain ⟨hM2_int, hM2_bd⟩ := ih (M - (m + 1)) (by omega) (fun k ↦ hφ_meas (m + 1 + k))
        (fun k ↦ hφ_lp (m + 1 + k)) (khintchine_reindex hkhin (add_right_injective _)
          (fun j ↦ j - (m + 1)) (fun _ ↦ by omega)) (fun k ↦ c (m + 1 + k))
      have hSm_int := integrable_finset_sum_abs_rpow hφ_meas (by linarith) hφ_lp (Finset.range m) c
      have hcm_int : Integrable (fun ω ↦ |c m * φ m ω| ^ p) μ := by
        simpa only [Finset.sum_singleton] using
          integrable_finset_sum_abs_rpow hφ_meas (by linarith) hφ_lp {m} c
      have hpt (ω) : M_sup ω ^ p ≤
          M1 ω ^ p + ((1 + ε) * M2 ω ^ p + Cε * (|S_m ω| ^ p + |c m * φ m ω| ^ p)) := by
        have h3 := h3add (w := M2 ω) (abs_nonneg (S_m ω)) (abs_nonneg (c m * φ m ω))
          (finite_sup_abs_nonneg _)
        have hpow := Real.rpow_le_rpow (finite_sup_abs_nonneg (K := M) _) (ciSup_le fun N ↦ (by
          by_cases hNm : N.1 ≤ m
          · exact (le_ciSup (finite_range _).bddAbove (f := fun K : Fin (m + 1) ↦
              |∑ k ∈ Finset.range K.1, c k * φ k ω|) ⟨N.1, by omega⟩).trans
              (le_max_left (M1 ω) (|S_m ω| + |c m * φ m ω| + M2 ω))
          · push Not at hNm; rw [← Nat.add_sub_of_le (by omega : m + 1 ≤ N.1),
              Finset.sum_range_add, Finset.sum_range_succ]
            have hle2 : |∑ k ∈ Finset.range (N.1 - (m + 1)),
                c (m + 1 + k) * φ (m + 1 + k) ω| ≤ M2 ω := le_ciSup (finite_range _).bddAbove
              (f := fun K : Fin (M - (m + 1) + 1) ↦
                |∑ k ∈ Finset.range K.1, c (m + 1 + k) * φ (m + 1 + k) ω|)
              ⟨N.1 - (m + 1), by have := N.2; omega⟩
            have htri := (abs_add_le ((∑ k ∈ Finset.range m, c k * φ k ω) + c m * φ m ω)
              (∑ k ∈ Finset.range (N.1 - (m + 1)), c (m + 1 + k) * φ (m + 1 + k) ω)).trans
              ((add_le_add_left (abs_add_le _ _) _).trans (add_le_add_right hle2 _))
            exact htri.trans (le_max_right (M1 ω) (|S_m ω| + |c m * φ m ω| + M2 ω)) :
          |∑ k ∈ Finset.range N.1, c k * φ k ω| ≤ max (M1 ω) (|S_m ω| + |c m * φ m ω| + M2 ω)))
          (by linarith : (0 : ℝ) ≤ p); dsimp only [M_sup]
        have h1nn : 0 ≤ M1 ω ^ p := Real.rpow_nonneg (finite_sup_abs_nonneg _) p
        have hM2nn : 0 ≤ M2 ω := finite_sup_abs_nonneg _
        have h2nn : 0 ≤ (1 + ε) * M2 ω ^ p + Cε * (|S_m ω| ^ p + |c m * φ m ω| ^ p) := by positivity
        rcases max_cases (M1 ω) (|S_m ω| + |c m * φ m ω| + M2 ω) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · rw [hmax] at hpow; exact hpow.trans (le_add_of_nonneg_right h2nn)
        · rw [hmax] at hpow; exact hpow.trans (h3.trans (le_add_of_nonneg_left h1nn))
      have hblock_p {I : Finset ℕ} (hIW : ∑ k ∈ I, c k ^ 2 ≤ W) :
          ∫ ω, |∑ k ∈ I, c k * φ k ω| ^ p ∂μ ≤ C ^ p * W ^ (p / 2) := by
        refine (hkhin I c).trans (le_of_eq_of_le (by rw [Real.mul_rpow hC.le (by positivity),
          ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * p = p / 2 by ring])
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hIW (by linarith))
            (by positivity)))
      have h1 := hM1_bd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hW1 (by linarith)) hA_pos.le)
      have h2 := hM2_bd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hW2 (by linarith)) hA_pos.le)
      rw [div_eq_inv_mul W 2] at h1 h2
      have hM12 : ∫ ω, M1 ω ^ p ∂μ + (1 + ε) * ∫ ω, M2 ω ^ p ∂μ ≤ ρ * A_max * W ^ (p / 2) := by
        have hsum12 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + ε))
        rw [Real.mul_rpow (by norm_num) hW_nn, Real.inv_rpow (by norm_num)] at hsum12
        have hcoeff : (2 + ε) * ((2 : ℝ) ^ (p / 2))⁻¹ ≤ ρ := by
          dsimp only [ρ]
          rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two]
          nlinarith [inv_pos.mpr (Real.rpow_pos_of_pos zero_lt_two (p / 2))]
        exact hsum12.trans ((le_of_eq (show A_max * ((2 ^ (p / 2))⁻¹ * W ^ (p / 2)) +
            (1 + ε) * (A_max * ((2 ^ (p / 2))⁻¹ * W ^ (p / 2))) =
            ((2 + ε) * ((2 : ℝ) ^ (p / 2))⁻¹) * (A_max * W ^ (p / 2)) by ring)).trans
          ((mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hA_pos.le (by positivity))).trans_eq
            (by ring)))
      have hSm_bd := hblock_p (hW1.trans (half_le_self hW_nn))
      have hcm_bd : ∫ ω, |c m * φ m ω| ^ p ∂μ ≤ C ^ p * W ^ (p / 2) := by
        simpa using hblock_p (show ∑ k ∈ ({m} : Finset ℕ), c k ^ 2 ≤ W by
          simpa using Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hm_lt))
      have hint_rhs2 : Integrable (fun ω ↦ Cε * (|S_m ω| ^ p + |c m * φ m ω| ^ p)) μ :=
        (hSm_int.add hcm_int).const_mul Cε
      have hint_rhs1 : Integrable (fun ω ↦ (1 + ε) * M2 ω ^ p +
          Cε * (|S_m ω| ^ p + |c m * φ m ω| ^ p)) μ := (hM2_int.const_mul (1 + ε)).add hint_rhs2
      refine (integral_mono hM_int (hM1_int.add hint_rhs1) hpt).trans ?_; simp only [Pi.add_apply]
      rw [integral_add hM1_int hint_rhs1, integral_add (hM2_int.const_mul (1 + ε)) hint_rhs2,
        integral_const_mul, integral_const_mul, integral_add hSm_int hcm_int]
      have hfin : (ρ * A_max + 2 * Cε * C ^ p) * W ^ (p / 2) = A_max * W ^ (p / 2) := by
        congr 1; dsimp only [A_max]; field_simp [show 1 - ρ ≠ 0 by linarith]; ring
      linarith [mul_le_mul_of_nonneg_left (add_le_add hSm_bd hcm_bd) hCε.le]
private lemma isConvergenceSystem_of_lp_khintchine {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) {p C : ℝ} (hp : 2 < p) (hC : 0 < C)
    (hφ_lp : ∀ n, Integrable (fun ω ↦ |φ n ω| ^ p) μ) (hkhin : ∀ (I : Finset ℕ) (a : ℕ → ℝ),
      ∫ ω, |∑ k ∈ I, a k * φ k ω| ^ p ∂μ ≤ (C * (∑ k ∈ I, a k ^ 2) ^ (1 / 2 : ℝ)) ^ p) :
    IsConvergenceSystem μ φ := by
  intro c hc_sum; obtain ⟨A_max, hA_pos, hmax⟩ := moricz_lp_max_le (μ := μ) hp hC
  have hex_next (n₀ m : ℕ) : ∃ n₁ > n₀, ∑' k : ℕ, c (n₁ + k) ^ 2 ≤ (1 / 4 : ℝ) ^ m := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add fun k ↦ c k ^ 2)
      ((1 / 4 : ℝ) ^ m) (by positivity)
    have h1 := hN (max N (n₀ + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at h1
    exact ⟨max N (n₀ + 1), by omega, by simpa only [Nat.add_comm (max N (n₀ + 1))] using h1.le⟩
  let N_seq : ℕ → ℕ := Nat.rec (Classical.choose (hex_next 0 0))
    (fun m prev ↦ Classical.choose (hex_next prev (m + 1)))
  have hN_mono : StrictMono N_seq := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hex_next (N_seq m) (m + 1))).1
  have hN_tail (m : ℕ) : ∑' k : ℕ, c (N_seq m + k) ^ 2 ≤ (1 / 4 : ℝ) ^ m := Nat.rec
    (Classical.choose_spec (hex_next 0 0)).2
    (fun m _ ↦ (Classical.choose_spec (hex_next (N_seq m) (m + 1))).2) m
  let θ : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_lt : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let D : ℕ → Ω → ℝ := fun m ω ↦ ⨆ j : Fin (N_seq (m + 1) - N_seq m + 1),
    |∑ k ∈ Finset.range j.1, c (N_seq m + k) * φ (N_seq m + k) ω|
  let E : ℕ → Set Ω := fun m ↦ {ω | θ ^ m ≤ D m ω}
  have hE_ne_top : (∑' m, μ (E m)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one (x := 1 / 2) (by norm_num)
        (by norm_num) (by linarith : 0 < p / 2))).mul_left A_max) ▸ ENNReal.ofReal_ne_top)
      (tsum_le_tsum fun m ↦ ?_)
    obtain ⟨hDm_int, hDm_bd⟩ := hmax (fun k ↦ hφ_meas (N_seq m + k)) (fun k ↦ hφ_lp (N_seq m + k))
      (khintchine_reindex hkhin (add_right_injective _) (fun j ↦ j - N_seq m) (fun _ ↦ by omega))
      (N_seq (m + 1) - N_seq m) (fun k ↦ c (N_seq m + k))
    have hpart_le := (Summable.sum_le_tsum (Finset.range (N_seq (m + 1) - N_seq m))
      (fun _ _ ↦ sq_nonneg _) (by
        simpa [Nat.add_comm] using (summable_nat_add_iff (N_seq m)).mpr hc_sum)).trans (hN_tail m)
    have h2 : ((1 / 4 : ℝ) ^ m) ^ (p / 2) = (θ ^ m) ^ p * ((1 / 2 : ℝ) ^ (p / 2)) ^ m := by
      dsimp only [θ]; rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul,
        ← Real.rpow_natCast (1 / 2 : ℝ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (p / 2)) m,
        ← Real.rpow_mul (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      congr 1; push_cast; ring
    have hpos_pow : 0 < (θ ^ m) ^ p := Real.rpow_pos_of_pos (pow_pos hθ_pos m) p
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E m))]
    refine ENNReal.ofReal_le_ofReal (((le_div_iff₀' hpos_pow).mpr (((mul_le_mul_of_nonneg_left
      (measureReal_mono (fun _ hω ↦ Real.rpow_le_rpow (pow_nonneg hθ_pos.le m) hω (by linarith))
        (measure_ne_top μ _)) hpos_pow.le).trans (mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (finite_sup_abs_nonneg _) p)
        hDm_int ((θ ^ m) ^ p))).trans
        (hDm_bd.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hpart_le
          (by linarith)) hA_pos.le).trans_eq (by rw [h2]; exact mul_left_comm _ _ _))))).trans_eq
      (mul_div_cancel_left₀ _ hpos_pow.ne'))
  have hae : ∀ᵐ ω ∂μ, ω ∉ limsup E atTop := by
    simp only [ae_iff, Classical.not_not]; exact measure_limsup_atTop_eq_zero hE_ne_top
  filter_upwards [hae] with ω hnot_limsup
  simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion,
    not_forall, not_exists] at hnot_limsup
  obtain ⟨M₀, hM₀⟩ := hnot_limsup; let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, c k * φ k ω
  have htail_k (m : ℕ) (hm : M₀ ≤ m) (k : ℕ) : ∀ N, N_seq m ≤ N → N ≤ N_seq (m + k) →
      |S N - S (N_seq m)| ≤ ∑ j ∈ Finset.range k, θ ^ (m + j) := by
    induction k with
    | zero => intro N hN1 hN2; rw [Nat.add_zero] at hN2; simp [show N = N_seq m by omega]
    | succ k ih =>
      intro N hN1 hN2; rcases le_or_gt N (N_seq (m + k)) with hle | hgt
      · exact (ih N hN1 hle).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ k)) fun _ _ _ ↦ pow_nonneg hθ_pos.le _)
      · rw [Finset.sum_range_succ, add_comm]
        have hstep : |S N - S (N_seq (m + k))| ≤ θ ^ (m + k) := by
          have hdiff : S N - S (N_seq (m + k)) = ∑ j ∈ Finset.range (N - N_seq (m + k)),
              c (N_seq (m + k) + j) * φ (N_seq (m + k) + j) ω := by
            dsimp only [S]; (conv_lhs => rw [← Nat.add_sub_of_le (by omega : N_seq (m + k) ≤ N),
              Finset.sum_range_add]); ring
          rw [hdiff]
          exact (le_ciSup (finite_range _).bddAbove (f := fun j : Fin (N_seq (m + k + 1) -
            N_seq (m + k) + 1) ↦ |∑ i ∈ Finset.range j.1, c (N_seq (m + k) + i) *
              φ (N_seq (m + k) + i) ω|) ⟨N - N_seq (m + k), by
                have := hN2; rw [← Nat.add_assoc] at this; omega⟩).trans
            (not_le.mp (hM₀ (m + k) (by omega))).le
        exact (abs_sub_le (S N) (S (N_seq (m + k))) (S (N_seq m))).trans
          (add_le_add hstep (ih (N_seq (m + k)) (hN_mono.monotone (Nat.le_add_right m k)) le_rfl))
  have htail_bound (m N : ℕ) (hm : M₀ ≤ m) (hN : N_seq m ≤ N) :
      |S N - S (N_seq m)| ≤ θ ^ m * (1 - θ)⁻¹ := by
    refine (htail_k m hm N N hN ((by omega : N ≤ m + N).trans (hN_mono.id_le (m + N)))).trans ?_
    rw [show ∑ j ∈ Finset.range N, θ ^ (m + j) = θ ^ m * ∑ j ∈ Finset.range N, θ ^ j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_add θ m j]
    exact mul_le_mul_of_nonneg_left (((Summable.sum_le_tsum (Finset.range N)
      (fun _ _ ↦ pow_nonneg hθ_pos.le _) (summable_geometric_of_lt_one hθ_pos.le hθ_lt)).trans_eq
      (tsum_geometric_of_lt_one hθ_pos.le hθ_lt))) (pow_nonneg hθ_pos.le m)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul_const
      (1 - θ)⁻¹).const_mul 2 : Tendsto (fun m : ℕ ↦ 2 * (θ ^ m * (1 - θ)⁻¹)) atTop (nhds 0)) ε hε
  have hm : 2 * (θ ^ max M₀ M₁ * (1 - θ)⁻¹) < ε := by
    have h1 := hM₁ (max M₀ M₁) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg
      (pow_nonneg hθ_pos.le _) (inv_nonneg.mpr (sub_nonneg.mpr hθ_lt.le))))] at h1; exact h1
  refine ⟨N_seq (max M₀ M₁), fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  rw [Real.dist_eq]; exact (abs_sub_le (S n₁) (S (N_seq (max M₀ M₁))) (S n₂)).trans_lt (by
    rw [abs_sub_comm (S (N_seq (max M₀ M₁))) (S n₂)]; linarith [htail_bound (max M₀ M₁) n₁
      (le_max_left _ _) hn₁, htail_bound (max M₀ M₁) n₂ (le_max_left _ _) hn₂])
/-- **Stechkin's theorem (`\cite{Ste}`, `main.tex:270–274`)**: Any sequence of measurable
functions `ψ : ℕ → Ω → ℝ` on a probability space `(Ω, μ)` with `ψ_n ∈ L^p(μ)` satisfying an
`L^p` Khintchine inequality (`p > 2`) is an unconditional convergence system. -/
theorem stechkin_unconditional_convergence_of_lp_khintchine {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : ℕ → Ω → ℝ}
    (hψ_meas : ∀ n, Measurable (φ n)) {p C : ℝ} (hp : 2 < p) (hC : 0 < C)
    (hψ_lp : ∀ n, Integrable (fun ω ↦ |φ n ω| ^ p) μ) (hkhin : ∀ (I : Finset ℕ) (a : ℕ → ℝ),
      ∫ ω, |∑ k ∈ I, a k * φ k ω| ^ p ∂μ ≤ (C * (∑ k ∈ I, a k ^ 2) ^ (1 / 2 : ℝ)) ^ p) :
    IsUnconditionalConvergenceSystem μ φ := fun σ ↦ isConvergenceSystem_of_lp_khintchine
      (fun k ↦ hψ_meas (σ k)) hp hC (fun k ↦ hψ_lp (σ k))
      (khintchine_reindex hkhin σ.injective σ.symm (fun k ↦ σ.symm_apply_apply k))
private lemma rademacher_chaos_l4_bound {I : Finset ℕ} {A : ℕ → Finset ℕ}
    (hA_inj : Function.Injective A) {d' : ℕ} (hd'_pos : 0 < d')
    (hA_card : ∀ n, (A n).Nonempty ∧ (A n).card ≤ d') (bN : ℕ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, |∑ n ∈ I, bN n * ∏ k ∈ A n, rademacherFun (k + 1) x| ^ (4 : ℝ) ≤
      (d' : ℝ) ^ 4 * (3 : ℝ) ^ (2 * d') * (∑ n ∈ I, bN n ^ 2) ^ 2 := by
  let D_set := Finset.Icc 1 d'; have hD_card : D_set.card = d' := by simp [D_set]
  let S_deg : ℕ → ℝ → ℝ := fun j x ↦
    ∑ n ∈ I.filter (fun n ↦ (A n).card = j), bN n * ∏ k ∈ A n, rademacherFun (k + 1) x
  have hS_meas (j : ℕ) : Measurable (S_deg j) := Finset.measurable_sum _ fun n _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun k _ ↦ measurable_rademacherFun (k + 1))
  have hdeg_bk (j) (hj : j ∈ D_set) : ∫ x in Ioo (0 : ℝ) 1, |S_deg j x| ^ (4 : ℝ) ≤
      (3 : ℝ) ^ (2 * d') * (∑ n ∈ I.filter (fun n ↦ (A n).card = j), bN n ^ 2) ^ 2 := by
    have hj_le : j ≤ d' := (Finset.mem_Icc.mp hj).2; let I_j := I.filter fun n ↦ (A n).card = j
    let b_j : Finset ℕ → ℝ := fun B ↦ ∑ n ∈ I_j.filter (fun n ↦ A n = B), bN n
    have hS_eq (x) : S_deg j x = ∑ B ∈ I_j.image A, b_j B * ∏ k ∈ B, rademacherFun (k + 1) x := by
      dsimp only [S_deg, b_j]; rw [← Finset.sum_fiberwise_of_maps_to (s := I_j) (t := I_j.image A)
        (g := A) (fun _ hn ↦ Finset.mem_image_of_mem A hn)]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun n hn ↦ by
        rw [(Finset.mem_filter.mp hn).2]).trans (Finset.sum_mul _ _ _).symm
    have hcard_j : ∀ B ∈ I_j.image A, B.card = j := fun B hB ↦ by
      rcases Finset.mem_image.mp hB with ⟨n, hn, rfl⟩; exact (Finset.mem_filter.mp hn).2
    have hbk := bonami_kiener_rademacher_chaos_finset (d := j) (by norm_num : (2 : ℝ) < 4)
      (I_j.image A) hcard_j b_j
    rw [integral_rademacher_chaos_finset_sq (I_j.image A) b_j] at hbk; simp_rw [← hS_eq] at hbk
    have hI4 : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, |S_deg j x| ^ (4 : ℝ) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
    have hbk4 := Real.rpow_le_rpow (Real.rpow_nonneg hI4 (1 / 4)) hbk (by norm_num : (0 : ℝ) ≤ 4)
    rw [rpow_one_div_self' hI4 (by norm_num), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
      show ((j : ℝ) / 2) * 4 = (2 * j : ℕ) by push_cast; ring,
      show (1 / 2 : ℝ) * 4 = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      show ((4 : ℝ) - 1) ^ (2 * j) = (3 : ℝ) ^ (2 * j) by norm_num] at hbk4
    have hbj_sq : ∑ B ∈ I_j.image A, b_j B ^ 2 = ∑ n ∈ I_j, bN n ^ 2 := (Finset.sum_image
      hA_inj.injOn).trans (Finset.sum_congr rfl fun n hn ↦ by
        dsimp only [b_j]; rw [show I_j.filter (fun n' ↦ A n' = A n) = {n} by
          ext n'; simp only [Finset.mem_filter, hA_inj.eq_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨hn, rfl⟩⟩, Finset.sum_singleton])
    rw [hbj_sq] at hbk4; exact hbk4.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _))
  simp_rw [show ∀ x, ∑ n ∈ I, bN n * ∏ k ∈ A n, rademacherFun (k + 1) x = ∑ j ∈ D_set, S_deg j x by
    intro x; exact (Finset.sum_fiberwise_of_maps_to (s := I) (t := D_set) (g := fun n ↦ (A n).card)
      (fun n _ ↦ Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hA_card n).1, (hA_card n).2⟩)
      (fun n ↦ bN n * ∏ k ∈ A n, rademacherFun (k + 1) x)).symm]
  have hpt_deg (x) : |∑ j ∈ D_set, S_deg j x| ^ (4 : ℝ) ≤
      (d' : ℝ) ^ 3 * ∑ j ∈ D_set, |S_deg j x| ^ (4 : ℝ) := by
    have hd'_posR : (0 : ℝ) < d' := Nat.cast_pos.mpr hd'_pos
    have hconv := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 4)).map_sum_le (t := D_set)
      (w := fun _ ↦ (d' : ℝ)⁻¹) (p := fun j ↦ |S_deg j x|) (fun _ _ ↦ inv_nonneg.mpr hd'_posR.le)
      (by simp [hD_card, mul_inv_cancel₀ hd'_posR.ne']) (fun _ _ ↦ mem_Ici.mpr (abs_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hd'_posR.le)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg hd'_posR.le 4)
    rw [← mul_assoc, ← Real.mul_rpow hd'_posR.le (inv_nonneg.mpr hd'_posR.le),
      mul_inv_cancel₀ hd'_posR.ne', Real.one_rpow, one_mul, ← mul_assoc,
      show (d' : ℝ) ^ (4 : ℝ) * (d' : ℝ)⁻¹ = (d' : ℝ) ^ 3 by
        rw [show (4 : ℝ) = (3 : ℝ) + 1 by norm_num, Real.rpow_add hd'_posR, Real.rpow_one,
          show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; field_simp] at hmul
    exact (Real.rpow_le_rpow (abs_nonneg _)
      (Finset.abs_sum_le_sum_abs _ D_set) (by norm_num)).trans hmul
  have hint_deg (j : ℕ) : IntegrableOn (fun x ↦ |S_deg j x| ^ (4 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top ((hS_meas j).norm.pow_const 4).aestronglyMeasurable
      ((∑ n ∈ I.filter fun n ↦ (A n).card = j, |bN n|) ^ (4 : ℝ)) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun n _ ↦ by simp [abs_mul, Finset.abs_prod, abs_rademacherFun]))
          (by norm_num))
  have hint_rhs : IntegrableOn (fun x ↦ (d' : ℝ) ^ 3 * ∑ j ∈ D_set, |S_deg j x| ^ (4 : ℝ))
      (Ioo (0 : ℝ) 1) volume := (integrable_finset_sum' D_set fun j _ ↦ hint_deg j).const_mul _
  refine (setIntegral_mono_on (hint_rhs.mono'
    ((Finset.measurable_sum D_set fun j _ ↦ hS_meas j).norm.pow_const 4).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt_deg x))
    hint_rhs measurableSet_Ioo fun x _ ↦ hpt_deg x).trans ?_
  rw [integral_const_mul, integral_finset_sum' D_set fun j _ ↦ hint_deg j]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ (hdeg_bk j hj).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _) 2)
      (by positivity))) (by positivity)).trans_eq ?_
  simp [Finset.sum_const, hD_card, nsmul_eq_mul]; ring
/-- **Corollary 1.3**: If `φ : ℕ → Ω → ℝ` is measurable with `|φ n ω| ≤ M` (`0 < M`)
and finite `∞`-multiplicative error `infMultError μ (fun _ ↦ -M) (fun _ ↦ M) φ < ⊤`, then for any
`1 ≤ d` and any injective sequence `A : ℕ → Finset ℕ` of nonempty sets with `(A n).card ≤ d`, the
product family `n ↦ prodSubset φ (A n)` is an unconditional convergence system. -/
theorem chaos_unconditional_convergence_system {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : ℕ → Ω → ℝ} (hφ_meas : ∀ n, Measurable (φ n))
    {M : ℝ} (hM : 0 < M) (hφ_bd : ∀ n ω, |φ n ω| ≤ M)
    (herr : infMultError μ (fun _ ↦ -M) (fun _ ↦ M) φ < ⊤)
    {d : ℕ} (hd : 1 ≤ d) {A : ℕ → Finset ℕ} (hA_inj : Function.Injective A)
    (hA_card : ∀ n, (A n).Nonempty ∧ (A n).card ≤ d) :
    IsUnconditionalConvergenceSystem μ (fun n ↦ prodSubset φ (A n)) := by
  let φ' : ℕ → Ω → ℝ := fun n ω ↦ φ n ω / M
  have herr' : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ' < ⊤ := by
    convert herr using 1; simp only [infMultError_def]; refine tsum_congr fun S ↦ ?_; congr 1
    rw [Finset.prod_eq_one fun _ _ ↦ by simp [truncScale_def],
      show ∏ j ∈ S.1, (truncScale (fun _ ↦ -M) (fun _ ↦ M) j)⁻¹ = M⁻¹ ^ S.1.card by
        rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [truncScale_def],
      show prodSubset φ' S.1 = fun ω ↦ M⁻¹ ^ S.1.card * prodSubset φ S.1 ω by ext ω; simp only
        [prodSubset_def, φ', div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, mul_comm],
      one_mul, integral_const_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hM.le) _)]
  let E : ℝ := (infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ').toReal
  let d' : ℕ := max d 2; let M₁ : ℝ := max 1 M
  let C4 : ℝ := (1 + E) * (d' : ℝ) ^ 4 * (3 : ℝ) ^ (2 * d') * M₁ ^ (4 * d')
  refine stechkin_unconditional_convergence_of_lp_khintchine (μ := μ) (C := C4 ^ (1 / (4 : ℝ)))
    (fun n ↦ measurable_prodSubset hφ_meas (A n)) (by norm_num : (2 : ℝ) < 4) (by positivity)
    (fun n ↦ Integrable.of_bound
      (((measurable_prodSubset hφ_meas (A n)).norm).pow_const 4).aestronglyMeasurable
      ((M ^ (A n).card) ^ (4 : ℝ)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact Real.rpow_le_rpow (abs_nonneg _)
          (by simpa using abs_prodSubset_le (M := fun _ ↦ M) hφ_bd (A n) ω) (by norm_num)))
    (fun I a ↦ ?_)
  rcases I.eq_empty_or_nonempty with rfl | _; · simp [Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
  · let N : ℕ := (I.biUnion A).sup id + 2
    let embedN : Finset (Fin N) → Finset ℕ := fun S ↦ S.map Fin.valEmbedding
    let liftN : Finset ℕ → Finset (Fin N) := fun B ↦ Finset.univ.filter fun k : Fin N ↦ k.1 ∈ B
    have hmemN {n m} (hn : n ∈ I) (hm : m ∈ A n) : m < N := by
      have := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨n, hn, hm⟩); dsimp at this; omega
    have hlift_spec (n) (hn : n ∈ I) : embedN (liftN (A n)) = A n := by
      ext m; simp only [embedN, liftN, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.valEmbedding_apply]
      exact ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hm ↦ ⟨⟨m, hmemN hn hm⟩, hm, rfl⟩⟩
    let bN : ℕ → ℝ := fun n ↦ a n * M ^ (A n).card
    obtain ⟨r, hr_meas, hr_val, hr_mean, hr_indep, hdom⟩ :=
      chaos_convex_domination_of_map_zero (μ := μ) (n := N) (d := N) (by omega)
        (fun k : Fin N ↦ (hφ_meas k.1).div_const M) (fun (k : Fin N) ω ↦ by
          rw [abs_div, abs_of_pos hM]; exact (div_le_one hM).mpr (hφ_bd k.1 ω))
        (fun k : Fin I.card ↦ liftN (A (I.equivFin.symm k).1))
        (fun k : Fin I.card ↦ bN (I.equivFin.symm k).1)
        (Φ := fun t : ℝ ↦ t ^ (4 : ℝ)) (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 4))
        (Real.zero_rpow (by norm_num)) (fun _ ht ↦ Real.rpow_nonneg ht _)
    have hsum_lift (f : ℕ → ℝ) : ∑ k : Fin I.card, f (I.equivFin.symm k : ℕ) = ∑ n ∈ I, f n :=
      (Equiv.sum_comp I.equivFin.symm (fun n : I ↦ f (n : ℕ))).trans (I.sum_coe_sort f)
    have hlhs_rw : (fun ω ↦ |∑ n ∈ I, a n * prodSubset φ (A n) ω| ^ (4 : ℝ)) =
        fun ω ↦ ‖∑ k : Fin I.card, prodSubset (fun i : Fin N ↦ φ' i.1)
          (liftN (A (I.equivFin.symm k).1)) ω • bN (I.equivFin.symm k).1‖ ^ (4 : ℝ) := by
      ext ω; simp only [Real.norm_eq_abs, smul_eq_mul]
      rw [← hsum_lift (fun n ↦ a n * prodSubset φ (A n) ω)]; congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcard := congrArg Finset.card (hlift_spec (I.equivFin.symm k).1 (I.equivFin.symm k).2)
      simp only [embedN, Finset.card_map] at hcard
      conv_lhs => rw [← hlift_spec (I.equivFin.symm k).1 (I.equivFin.symm k).2]
      simp only [bN, prodSubset_def, embedN, Finset.prod_map, Fin.valEmbedding_apply, φ',
        div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [← mul_assoc _ (a _), mul_right_comm _ (M⁻¹ ^ _), mul_assoc _ (M⁻¹ ^ _), ← mul_pow,
        inv_mul_cancel₀ hM.ne', one_pow, mul_one]; ring
    have herr_le : dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) (fun k : Fin N ↦ φ' k.1) N ≤ E := by
      let ℱN := Finset.univ.powerset.filter (fun S : Finset (Fin N) ↦ S.Nonempty ∧ S.card ≤ N)
      let f_emb : ℱN → {T : Finset ℕ // T.Nonempty} := fun S ↦
        ⟨embedN S.1, (Finset.mem_filter.mp S.2).2.1.map⟩
      let g_emb : {T : Finset ℕ // T.Nonempty} → ℝ≥0∞ := fun T ↦
        ENNReal.ofReal |∫ ω, prodSubset φ' T.1 ω ∂μ|
      rw [← ENNReal.toReal_ofReal (dMultError_nonneg μ (fun _ ↦ ⟨by norm_num, by norm_num⟩) _ N)]
      refine ENNReal.toReal_mono herr'.ne ?_
      rw [dMultError_def, multErrorSet_def, infMultError_def,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by simp [truncScale_def, abs_nonneg],
        Finset.filter_true_of_mem fun S hS ↦ (Finset.mem_filter.mp hS).2.1]
      simp only [truncScale_def, neg_neg, min_self, inv_one, Finset.prod_const_one, one_mul]
      rw [← Finset.sum_coe_sort ℱN, Finset.sum_congr rfl fun S _ ↦ (by
        simp only [g_emb, show prodSubset (fun k : Fin N ↦ φ' k.1) S.1 = prodSubset φ' (f_emb S).1
          by ext ω; simp [f_emb, embedN, prodSubset_def]] :
        ENNReal.ofReal |∫ ω, prodSubset (fun k : Fin N ↦ φ' k.1) S.1 ω ∂μ| = g_emb (f_emb S))]
      exact (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Finset.map_injective
        Fin.valEmbedding (congrArg Subtype.val h))).symm.trans_le (sum_le_tsum _)
    have hrad_rw : ∫ x, ‖∑ k : Fin I.card, prodSubset r (liftN (A (I.equivFin.symm k).1)) x •
          bN (I.equivFin.symm k).1‖ ^ (4 : ℝ) ∂unitIcoMeasure =
        ∫ x in Ioo (0 : ℝ) 1, |∑ n ∈ I, bN n * ∏ k ∈ A n, rademacherFun (k + 1) x| ^ (4 : ℝ) := by
      simp_rw [prodSubset_def]; rw [integral_rademacher_eq_integral_twoValued hr_meas hr_val hr_mean
        hr_indep (fun t : Fin N → ℝ ↦ ‖∑ k : Fin I.card,
          (∏ i ∈ liftN (A (I.equivFin.symm k).1), t i) • bN (I.equivFin.symm k).1‖ ^ (4 : ℝ))]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      simp only [Real.norm_eq_abs, smul_eq_mul]
      rw [← hsum_lift (fun n ↦ bN n * ∏ k ∈ A n, rademacherFun (k + 1) x)]; congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_comm]; congr 1
      conv_rhs => rw [← hlift_spec (I.equivFin.symm k).1 (I.equivFin.symm k).2]; simp [embedN]
    have hbN_sq2 : (∑ n ∈ I, bN n ^ 2) ^ 2 ≤ M₁ ^ (4 * d') * (∑ n ∈ I, a n ^ 2) ^ 2 :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ((Finset.sum_le_sum fun n _ ↦ by
        dsimp only [bN]; rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ hM.le (le_max_right 1 M) ((A n).card * 2)).trans (pow_le_pow_right₀
            (le_max_left 1 M) (Nat.mul_le_mul_right 2 ((hA_card n).2.trans (le_max_left d 2)))))
          (sq_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
        2).trans_eq (by rw [mul_pow, ← pow_mul]; ring)
    rw [hlhs_rw]; refine ((hdom.trans_eq (by rw [hrad_rw])).trans (mul_le_mul
      (add_le_add_right herr_le 1) ((rademacher_chaos_l4_bound (I := I) hA_inj
        (lt_of_lt_of_le zero_lt_one (hd.trans (le_max_left d 2)))
        (fun n ↦ ⟨(hA_card n).1, (hA_card n).2.trans (le_max_left d 2)⟩) bN).trans
        (mul_le_mul_of_nonneg_left hbN_sq2 (by positivity)))
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
      (by linarith [show 0 ≤ E from ENNReal.toReal_nonneg]))).trans_eq ?_
    rw [show (1 + E) * ((d' : ℝ) ^ 4 * (3 : ℝ) ^ (2 * d') * (M₁ ^ (4 * d') *
          (∑ n ∈ I, a n ^ 2) ^ 2)) = C4 * (∑ n ∈ I, a n ^ 2) ^ 2 by dsimp only [C4]; ring,
      Real.mul_rpow (by positivity) (by positivity),
      rpow_one_div_self' (by positivity) (by norm_num), ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * 4 = (2 : ℕ) by norm_num, Real.rpow_natCast]

private lemma rademacherFun_sq_one (k : ℕ) (x : ℝ) :
    MeasureTheory.rademacherFun k x ^ 2 = 1 := by
  rw [← sq_abs, MeasureTheory.abs_rademacherFun, one_pow]

private lemma integral_prod_rademacherFun_unitIco_eq_zero {T : Finset ℕ} (hT : T.Nonempty) :
    ∫ x, (∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) ∂unitIcoMeasure = 0 := by
  rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm]
  have hT_ne : T ≠ ∅ := hT.ne_empty
  have h1 : ∀ x : ℝ, (1 + ∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) ^ 2 =
      2 + 2 * ∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x := fun x ↦ by
    have hsq : (∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun k _ ↦ rademacherFun_sq_one (k + 1) x
    linarith [show (1 + ∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) ^ 2 =
      1 + 2 * (∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) +
        (∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) ^ 2 by ring]
  have hint_prod : IntegrableOn (fun x ↦ ∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x)
      (Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top
      (Finset.measurable_prod T fun k _ ↦
        MeasureTheory.measurable_rademacherFun (k + 1)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact (Finset.prod_eq_one fun k _ ↦ MeasureTheory.abs_rademacherFun (k + 1) x).le)
  have hsq_int : ∫ x in Ioo (0 : ℝ) 1,
      (1 + ∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) ^ 2 = 2 := by
    have hsum_eq : ∀ x : ℝ, (1 + ∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) =
        ∑ S ∈ ({∅, T} : Finset (Finset ℕ)),
          (1 : ℝ) * ∏ k ∈ S, MeasureTheory.rademacherFun (k + 1) x := fun x ↦ by
      rw [Finset.sum_pair hT_ne.symm]; simp
    simp_rw [hsum_eq]
    rw [integral_rademacher_chaos_finset_sq (ℱ := {∅, T}) (b := fun _ ↦ 1),
      Finset.sum_pair hT_ne.symm]
    norm_num
  have h2 : ∫ x in Ioo (0 : ℝ) 1, (2 + 2 * ∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x) =
      2 + 2 * ∫ x in Ioo (0 : ℝ) 1, ∏ k ∈ T, MeasureTheory.rademacherFun (k + 1) x := by
    rw [integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (hint_prod.const_mul 2),
      integral_const_mul, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]
    norm_num
  simp_rw [h1] at hsq_int
  linarith

/-- Counterexample for Corollary 1.3 under `μ_d(φ) < ∞` alone: finiteness of
`μ_d(φ)` (`d = 2`, `M = 1`) does not imply that `{φ_{A_m}}` is an unconditional convergence
system: for `φ_{2m} = r_{m+2}` and `φ_{2m+1} = r_1 r_{m+2}`, `φ` is `2`-multiplicative
(`μ_2(φ) = 0`), while `A_m = {2m, 2m+1}` gives `φ_{A_m} = r_1` for all `m`, so
`∑ (m + 1)⁻¹ φ_{A_m}` diverges everywhere on `[0, 1)`. -/
theorem counterexample_corollary_unconditional_convergence_dMultError :
    ∃ (φ : ℕ → ℝ → ℝ) (A : ℕ → Finset ℕ),
      (∀ n, Measurable (φ n)) ∧ (∀ n x, |φ n x| ≤ 1) ∧
      IsDMultiplicative 2 unitIcoMeasure φ ∧
      dMultErrorInf unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ 2 = 0 ∧
      (∀ N : ℕ, dMultError unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1)
        (fun k : Fin N ↦ φ k.1) 2 = 0) ∧
      Function.Injective A ∧ (∀ m, (A m).Nonempty ∧ (A m).card ≤ 2) ∧
      ¬ IsUnconditionalConvergenceSystem unitIcoMeasure (fun m ↦ prodSubset φ (A m)) := by
  let φ : ℕ → ℝ → ℝ := fun n x ↦
    if Even n then MeasureTheory.rademacherFun (n / 2 + 2) x
    else MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun (n / 2 + 2) x
  let A : ℕ → Finset ℕ := fun m ↦ {2 * m, 2 * m + 1}
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦ by
    dsimp only [φ]; split_ifs
    · exact MeasureTheory.measurable_rademacherFun _
    · exact (MeasureTheory.measurable_rademacherFun 1).mul
        (MeasureTheory.measurable_rademacherFun _)
  have hφ_bd : ∀ n x, |φ n x| ≤ 1 := fun n x ↦ by
    dsimp only [φ]; split_ifs
    · exact (MeasureTheory.abs_rademacherFun _ x).le
    · rw [abs_mul, MeasureTheory.abs_rademacherFun, MeasureTheory.abs_rademacherFun, mul_one]
  have hφ_dmult : IsDMultiplicative 2 unitIcoMeasure φ := by
    intro S hSne hScard
    rcases (by have := Finset.card_pos.mpr hSne; omega : S.card = 1 ∨ S.card = 2) with hc1 | hc2
    · obtain ⟨n, rfl⟩ := Finset.card_eq_one.mp hc1
      simp only [prodSubset_singleton]
      by_cases hev : Even n
      · have heq : φ n = fun x ↦ ∏ k ∈ ({n / 2 + 1} : Finset ℕ),
            MeasureTheory.rademacherFun (k + 1) x := by ext x; simp [φ, hev]
        rw [heq]; exact integral_prod_rademacherFun_unitIco_eq_zero ⟨n / 2 + 1, by simp⟩
      · have heq : φ n = fun x ↦ ∏ k ∈ ({0, n / 2 + 1} : Finset ℕ),
            MeasureTheory.rademacherFun (k + 1) x := by
          ext x; simp [φ, hev, Finset.prod_pair (by omega : (0 : ℕ) ≠ n / 2 + 1)]
        rw [heq]; exact integral_prod_rademacherFun_unitIco_eq_zero ⟨0, by simp⟩
    · obtain ⟨n₁, n₂, hne, rfl⟩ := Finset.card_eq_two.mp hc2
      have hpair_lt : ∀ a b : ℕ, a < b →
          ∫ x, prodSubset φ {a, b} x ∂unitIcoMeasure = 0 := by
        intro a b hlt
        simp only [prodSubset_def, Finset.prod_pair hlt.ne]
        by_cases hdiv : a / 2 = b / 2
        · have heva : Even a := Nat.even_iff.mpr (by omega)
          have hoddb : ¬ Even b := by rw [Nat.even_iff]; omega
          have heq : (fun x ↦ φ a x * φ b x) = fun x ↦
              ∏ k ∈ ({0} : Finset ℕ), MeasureTheory.rademacherFun (k + 1) x := by
            ext x; dsimp only [φ]
            simp only [heva, hoddb, ↓reduceIte, ← hdiv, Finset.prod_singleton]
            rw [show MeasureTheory.rademacherFun (a / 2 + 2) x *
                  (MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun (a / 2 + 2) x) =
                MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun (a / 2 + 2) x ^ 2 by
                  ring,
              rademacherFun_sq_one, mul_one]
          rw [heq]; exact integral_prod_rademacherFun_unitIco_eq_zero ⟨0, by simp⟩
        · let j₁ : ℕ := a / 2 + 1
          let j₂ : ℕ := b / 2 + 1
          have hj12 : j₁ ≠ j₂ := by omega
          by_cases he1 : Even a <;> by_cases he2 : Even b
          · have heq : (fun x ↦ φ a x * φ b x) = fun x ↦
                ∏ k ∈ ({j₁, j₂} : Finset ℕ), MeasureTheory.rademacherFun (k + 1) x := by
              ext x; simp [φ, he1, he2, Finset.prod_pair hj12, j₁, j₂]
            rw [heq]; exact integral_prod_rademacherFun_unitIco_eq_zero ⟨j₁, by simp⟩
          · have h0j : (0 : ℕ) ∉ ({j₁, j₂} : Finset ℕ) := by simp [j₁, j₂]
            have heq : (fun x ↦ φ a x * φ b x) = fun x ↦
                ∏ k ∈ insert (0 : ℕ) {j₁, j₂}, MeasureTheory.rademacherFun (k + 1) x := by
              ext x; simp only [φ, he1, he2, ↓reduceIte, Finset.prod_insert h0j,
                Finset.prod_pair hj12, j₁, j₂]; ring
            rw [heq]; exact integral_prod_rademacherFun_unitIco_eq_zero ⟨0, by simp⟩
          · have h0j : (0 : ℕ) ∉ ({j₁, j₂} : Finset ℕ) := by simp [j₁, j₂]
            have heq : (fun x ↦ φ a x * φ b x) = fun x ↦
                ∏ k ∈ insert (0 : ℕ) {j₁, j₂}, MeasureTheory.rademacherFun (k + 1) x := by
              ext x; simp only [φ, he1, he2, ↓reduceIte, Finset.prod_insert h0j,
                Finset.prod_pair hj12, j₁, j₂]; ring
            rw [heq]; exact integral_prod_rademacherFun_unitIco_eq_zero ⟨0, by simp⟩
          · have heq : (fun x ↦ φ a x * φ b x) = fun x ↦
                ∏ k ∈ ({j₁, j₂} : Finset ℕ), MeasureTheory.rademacherFun (k + 1) x := by
              ext x; simp only [φ, he1, he2, ↓reduceIte, Finset.prod_pair hj12, j₁, j₂]
              rw [show MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun (a / 2 + 2) x *
                    (MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun (b / 2 + 2) x) =
                  MeasureTheory.rademacherFun 1 x ^ 2 *
                    (MeasureTheory.rademacherFun (a / 2 + 2) x *
                      MeasureTheory.rademacherFun (b / 2 + 2) x) by ring,
                rademacherFun_sq_one, one_mul]
            rw [heq]; exact integral_prod_rademacherFun_unitIco_eq_zero ⟨j₁, by simp⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair_lt n₁ n₂ hlt
      · rw [Finset.pair_comm]; exact hpair_lt n₂ n₁ hgt
  refine ⟨φ, A, hφ_meas, hφ_bd, hφ_dmult,
    (dMultErrorInf_eq_zero_iff unitIcoMeasure (fun _ ↦ ⟨by norm_num, by norm_num⟩) φ 2).mpr
      hφ_dmult,
    fun N ↦ ?_, fun m₁ m₂ hA ↦ ?_,
    fun m ↦ ⟨⟨2 * m, by simp [A]⟩, by simp [A, Finset.card_pair (by omega : 2 * m ≠ 2 * m + 1)]⟩,
    fun hunc ↦ ?_⟩
  · rw [dMultError_eq_zero_iff unitIcoMeasure (fun _ ↦ ⟨by norm_num, by norm_num⟩)]
    intro S hSne hScard
    have hmap : prodSubset (fun k : Fin N ↦ φ k.1) S = prodSubset φ (S.map Fin.valEmbedding) := by
      ext x; simp [prodSubset_def]
    rw [hmap]
    exact hφ_dmult (S.map Fin.valEmbedding) hSne.map (by simpa using hScard)
  · have hmem : 2 * m₁ ∈ A m₂ := hA ▸ (by simp [A])
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  · have hprod_A : ∀ m x, prodSubset φ (A m) x = MeasureTheory.rademacherFun 1 x := by
      intro m x
      have hne : 2 * m ≠ 2 * m + 1 := by omega
      have hev : Even (2 * m) := even_two_mul m
      have hodd : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
      simp only [A, prodSubset_def, Finset.prod_pair hne]
      dsimp only [φ]; simp only [hev, hodd, ↓reduceIte, Nat.mul_div_right m two_pos,
        show (2 * m + 1) / 2 = m by omega]
      rw [show MeasureTheory.rademacherFun (m + 2) x *
            (MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun (m + 2) x) =
          MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun (m + 2) x ^ 2 by ring,
        rademacherFun_sq_one, mul_one]
    have hsum2 : Summable (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) ^ 2) := by
      simpa using Real.summable_one_div_nat_add_rpow 1 (2 : ℝ)
    have hae := hunc (Equiv.refl ℕ) (fun m ↦ 1 / ((m : ℝ) + 1)) hsum2
    obtain ⟨x, s, hs⟩ := hae.exists
    simp only [Equiv.refl_apply, hprod_A] at hs
    have hs' : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)))
        atTop (nhds (MeasureTheory.rademacherFun 1 x * s)) := by
      have hmul := hs.const_mul (MeasureTheory.rademacherFun 1 x)
      refine hmul.congr fun N ↦ ?_
      rw [← Finset.sum_mul, mul_comm _ (MeasureTheory.rademacherFun 1 x), ← mul_assoc, ← sq,
        rademacherFun_sq_one, one_mul]
    have hsum1 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr hs' |>.summable
    have hnot : ¬ Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) := by
      have h1 : ¬ Summable (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).not.mpr
            Real.not_summable_natCast_inv
      simpa [one_div] using h1
    exact hnot hsum1

/-- **Remark 1.3**: Any bounded adapted martingale difference sequence `φ : ℕ → Ω → ℝ` forms a
multiplicative system (`μ_∞(φ) = 0`), so for any `1 ≤ d` and any injective sequence
`A : ℕ → Finset ℕ` of nonempty sets with `(A n).card ≤ d`, the chaos family
`n ↦ prodSubset φ (A n)` is an unconditional convergence system. -/
theorem martingale_diff_chaos_unconditional_convergence_system
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ n, ℱ n ≤ mΩ)
    {φ : ℕ → Ω → ℝ} {M : ℝ} (hM : 0 < M) (hφ_bd : ∀ n ω, |φ n ω| ≤ M)
    (hφ_adapt : ∀ n, StronglyMeasurable[ℱ (n + 1)] (φ n))
    (hφ_mean0 : ∫ ω, φ 0 ω ∂μ = 0)
    (hφ_mart : ∀ n, μ[φ (n + 1) | ℱ (n + 1)] =ᵐ[μ] 0)
    {d : ℕ} (hd : 1 ≤ d) {A : ℕ → Finset ℕ} (hA_inj : Function.Injective A)
    (hA_card : ∀ n, (A n).Nonempty ∧ (A n).card ≤ d) :
    IsUnconditionalConvergenceSystem μ (fun n ↦ prodSubset φ (A n)) := by
  have hφ_mult : IsMultiplicativeSystem μ φ :=
    isMultiplicativeSystem_of_martingaleDiff hℱ_mono hℱ_le hφ_bd hφ_adapt hφ_mean0 hφ_mart
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦
    ((hφ_adapt n).mono (hℱ_le (n + 1))).measurable
  have herr : infMultError μ (fun _ ↦ -M) (fun _ ↦ M) φ < ⊤ := by
    rw [infMultError_eq_zero_of_isMultiplicativeSystem μ (fun _ ↦ ⟨neg_lt_zero.mpr hM, hM⟩) hφ_mult]
    exact ENNReal.zero_lt_top
  exact chaos_unconditional_convergence_system hφ_meas hM hφ_bd herr hd hA_inj hA_card

end Papers.arxiv_2212_05431
