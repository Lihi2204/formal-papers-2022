module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2212_11280.AsymmetricHumpsAndNonexistence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2212_11280.MultiHumpMinimalPeriod
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-! # Simplex Fixed-Point Coexistence and Complete Characterization (Theorem 2.6)

Arbitrary-weight `m`-hump (`m ≥ 2`) Brouwer fixed-point existence of nontrivial `T`-periodic
coexistence states for `humpChainAB`, its reductions to all four alternating `k + ℓ ≥ 4`
configurations (`(m, m)` `AB`/`BA`, `(m + 1, m)` `AB`, `(m, m + 1)` `BA`), and the complete
if-and-only-if characterization of `T`-periodic coexistence states and minimal-period subharmonics
of all orders `n ≥ 2` (`\label{th2.6}` of `arXiv:2212.11280v1`, `LG-MH-Z4.tex`), proved under
standard Lean axioms. -/

public section
namespace Papers.arxiv_2212_11280
open Function intervalIntegral MeasureTheory Real Set

/-! ### 1. Brouwer Fixed-Point Existence for Arbitrary-Weight `m`-Hump Chains (`m ≥ 2`) -/

private lemma cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_lt_succ_fin {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    (∑ j : Fin n, if j.1 < k + 1 then f j else 0) =
      (∑ j : Fin n, if j.1 < k then f j else 0) + f ⟨k, hk⟩ := by
  have hsplit : ∀ j : Fin n, (if j.1 < k + 1 then f j else 0) =
      (if j.1 < k then f j else 0) + (if j = ⟨k, hk⟩ then f j else 0) := fun j ↦ by
    by_cases h1 : j.1 < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, show j.1 < k + 1 by omega, hne]
    · by_cases h2 : j.1 = k
      · simp [show j = ⟨k, hk⟩ from Fin.ext h2]
      · have hnotle : ¬ j.1 ≤ k := by omega
        have hne : j ≠ ⟨k, hk⟩ := fun h ↦ h2 (congrArg Fin.val h)
        simp [h1, hnotle, hne]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

private lemma sum_fin_eq_lt_add_last {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ j : Fin (m + 1), f j) =
      (∑ j : Fin (m + 1), if j.1 < m then f j else 0) + f (Fin.last m) := by
  rw [show Fin.last m = ⟨m, Nat.lt_succ_self m⟩ from rfl,
    ← sum_lt_succ_fin f m (Nat.lt_succ_self m)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]

private lemma exp_neg_half_lt_of_log_lt {lam a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : (2 / a) * max (log (2 * c)) 0 < lam) : exp (-((1 / 2) * lam * a)) < 1 / (2 * c) := by
  have h1 : (2 / a) * log (2 * c) < lam :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg zero_le_two ha.le)) h
  have h2 : log (2 * c) < (1 / 2) * lam * a := by
    have hm := mul_lt_mul_of_pos_right h1 ha
    have heq : (2 / a) * log (2 * c) * a = 2 * log (2 * c) := by field_simp [ha.ne']
    linarith
  rw [exp_neg, lt_div_iff₀ (mul_pos two_pos hc), inv_mul_eq_div, div_lt_one (exp_pos _)]
  rwa [← exp_log (mul_pos two_pos hc), exp_lt_exp]

private lemma exists_humpChainAB_fixedPoint_succ {m : ℕ} (hm : 1 ≤ m) {A B : Fin (m + 1) → ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ p ∈ posQuadrant,
      p ≠ (1, 1) ∧ humpChainAB lam (m + 1) A B p = p := by
  let Atot : ℝ := ∑ i : Fin (m + 1), A i; let Btot : ℝ := ∑ i : Fin (m + 1), B i
  have hAtot : 0 < Atot := Finset.sum_pos (fun i _ ↦ hA i) ⟨0, Finset.mem_univ _⟩
  have hBtot : 0 < Btot := Finset.sum_pos (fun i _ ↦ hB i) ⟨0, Finset.mem_univ _⟩
  let cA := (2 / A (Fin.last m)) * max (log (2 * (Btot / B (Fin.last m)))) 0
  let cB := (2 / B 0) * max (log (2 * (Atot / A 0))) 0
  let lam_star : ℝ := max cA cB + 1
  have hlam_star_pos : 0 < lam_star := by
    have hcA : 0 ≤ cA := mul_nonneg (div_nonneg zero_le_two (hA _).le) (le_max_right _ _)
    linarith [le_max_left cA cB]
  refine ⟨lam_star, hlam_star_pos, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam_star_pos.trans hlam
  have hexpA := exp_neg_half_lt_of_log_lt (hA (Fin.last m)) (div_pos hBtot (hB _))
    (show cA < lam by dsimp only [lam_star] at hlam; linarith [le_max_left cA cB])
  have hexpB := exp_neg_half_lt_of_log_lt (hB 0) (div_pos hAtot (hA 0))
    (show cB < lam by dsimp only [lam_star] at hlam; linarith [le_max_right cA cB])
  let K : Set (Fin (m + 1) → ℝ) :=
    {v | (∀ i, 0 ≤ v i) ∧ (∑ i, A i * v i = Atot) ∧ (∀ i : Fin (m + 1), 1 ≤ i.1 → v i ≤ 1 / 2)}
  have hK_bound : ∀ v ∈ K, ∀ i, v i ≤ Atot / A i := fun v hv i ↦ by
    rw [le_div_iff₀ (hA i), mul_comm]
    exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA j).le (hv.1 j))
      (Finset.mem_univ i)).trans_eq hv.2.1
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i} := by
      rw [show {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i} =
        ⋂ i, (fun v : Fin (m + 1) → ℝ ↦ v i) ⁻¹' Ici 0 by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    have h2 : IsClosed {v : Fin (m + 1) → ℝ | ∑ i, A i * v i = Atot} :=
      isClosed_singleton.preimage
        (cont_finset_sum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))
    have h3 : IsClosed {v : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), 1 ≤ i.1 → v i ≤ 1 / 2} := by
      rw [show {v : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), 1 ≤ i.1 → v i ≤ 1 / 2} =
        ⋂ i : {i : Fin (m + 1) // 1 ≤ i.1},
          (fun v : Fin (m + 1) → ℝ ↦ v i.1) ⁻¹' Iic (1 / 2) by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_apply i.1)
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun i ↦ isCompact_Icc (a := (0 : ℝ)) (b := Atot / A i)).of_isClosed_subset
      hK_closed fun v hv i _ ↦ ⟨hv.1 i, hK_bound v hv i⟩
  have hK_convex : Convex ℝ K := fun v hv w hw a b ha hb hab ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hv.1 i)) (mul_nonneg hb (hw.1 i)), by
      have hrew : ∑ i : Fin (m + 1), A i * (a * v i + b * w i) =
          a * (∑ i, A i * v i) + b * (∑ i, A i * w i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.2.1, hw.2.1, ← add_mul, hab] using hrew,
    fun i hi ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  nlinarith [hv.2.2 i hi, hw.2.2 i hi]⟩
  have hK_ne : K.Nonempty := by
    refine ⟨fun i ↦ if i.1 = 0 then Atot / A 0 else 0,
      fun i ↦ by dsimp only; split_ifs; exacts [div_nonneg hAtot.le (hA 0).le, le_rfl], ?_,
      fun i hi ↦ by simp [show i.1 ≠ 0 by omega]⟩
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, ↓reduceIte]; exact mul_div_cancel₀ Atot (hA 0).ne'
    · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · simp
  let W : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i v ↦ ∑ j : Fin (m + 1), if j ≤ i then (1 - v j) * lam * A j else 0
  let uRel : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i v ↦ exp (W i v)
  let denom : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ ∑ i : Fin (m + 1), B i * uRel i v
  have hdenom_pos : ∀ v, 0 < denom v := fun v ↦
    Finset.sum_pos (fun i _ ↦ mul_pos (hB i) (exp_pos _)) ⟨0, Finset.mem_univ _⟩
  let u0 : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ Btot / denom v
  let uMid : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i v ↦ u0 v * uRel i v
  let rawNext : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i v ↦
    if h : 1 ≤ i.1 then v ⟨i.1 - 1, by omega⟩ *
      exp ((uMid ⟨i.1 - 1, by omega⟩ v - 1) * lam * B ⟨i.1 - 1, by omega⟩) else 0
  let F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun v i ↦
    if 1 ≤ i.1 then rawNext i v
    else (Atot - ∑ j : Fin (m + 1), if 1 ≤ j.1 then A j * rawNext j v else 0) / A 0
  have hW_cont (i : Fin (m + 1)) : Continuous (W i) := cont_finset_sum _ fun j _ ↦ by
    by_cases hji : j ≤ i <;> simp only [hji, ↓reduceIte]
    · exact ((continuous_const.sub (continuous_apply j)).mul continuous_const).mul continuous_const
    · exact continuous_const
  have huMid_cont (i : Fin (m + 1)) : Continuous (uMid i) :=
    (continuous_const.div (cont_finset_sum _ fun k _ ↦
      continuous_const.mul (continuous_exp.comp (hW_cont k))) fun v ↦ (hdenom_pos v).ne').mul
      (continuous_exp.comp (hW_cont i))
  have hraw_cont (i : Fin (m + 1)) : Continuous (rawNext i) := by
    by_cases hi : 1 ≤ i.1 <;> simp only [rawNext, hi, ↓reduceDIte]
    · exact (continuous_apply _).mul (continuous_exp.comp
        ((((huMid_cont _).sub continuous_const).mul continuous_const).mul continuous_const))
    · exact continuous_const
  have hF_cont : Continuous F := continuous_pi fun i ↦ by
    by_cases hi : 1 ≤ i.1 <;> simp only [F, hi, ↓reduceIte]
    · exact hraw_cont i
    · refine (continuous_const.sub (cont_finset_sum _ fun j _ ↦ ?_)).div_const _
      by_cases hj : 1 ≤ j.1 <;> simp only [hj, ↓reduceIte]
      · exact continuous_const.mul (hraw_cont j)
      · exact continuous_const
  have hW_last : ∀ v ∈ K, W (Fin.last m) v = 0 := fun v hv ↦ by
    have hrew : W (Fin.last m) v = lam * (Atot - ∑ j : Fin (m + 1), A j * v j) := by
      dsimp only [W, Atot]; rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.le_last]; ring
    rw [hrew, hv.2.1, sub_self, mul_zero]
  have huMid_lt_half : ∀ v ∈ K, ∀ j : Fin (m + 1), j < Fin.last m → uMid j v < 1 / 2 := by
    intro v hv j hj
    have hsub : W (Fin.last m) v - W j v =
        ∑ k : Fin (m + 1), if j < k then (1 - v k) * lam * A k else 0 := by
      dsimp only [W]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by
        simp only [Fin.le_last, ↓reduceIte]
        by_cases hkj : k ≤ j <;> simp [hkj, not_lt.mpr, lt_of_not_ge]
    have hlast_le := Finset.single_le_sum (f := fun k : Fin (m + 1) ↦
        if j < k then (1 - v k) * lam * A k else 0) (fun k _ ↦ by
      split_ifs with hjk
      · exact mul_nonneg (mul_nonneg (by linarith [hv.2.2 k (by have := Fin.lt_def.mp hjk; omega)])
          hlam_pos.le) (hA k).le
      · exact le_rfl) (Finset.mem_univ (Fin.last m))
    simp only [hj, ↓reduceIte] at hlast_le
    have hWj : W j v ≤ -((1 / 2) * lam * A (Fin.last m)) := by
      have h1 : (1 / 2) * lam * A (Fin.last m) ≤ (1 - v (Fin.last m)) * lam * A (Fin.last m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith [hv.2.2 (Fin.last m) (by simpa using hm)]) hlam_pos.le) (hA _).le
      linarith [hW_last v hv]
    have hdenom_ge : B (Fin.last m) ≤ denom v := by
      simpa only [uRel, hW_last v hv, exp_zero, mul_one] using Finset.single_le_sum
        (f := fun k : Fin (m + 1) ↦ B k * uRel k v)
        (fun k _ ↦ mul_nonneg (hB k).le (exp_pos _).le) (Finset.mem_univ (Fin.last m))
    calc uMid j v = u0 v * exp (W j v) := rfl
      _ ≤ (Btot / B (Fin.last m)) * exp (W j v) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hBtot.le (hB _) hdenom_ge)
            (exp_pos _).le
      _ < (Btot / B (Fin.last m)) * (1 / (2 * (Btot / B (Fin.last m)))) :=
          mul_lt_mul_of_pos_left ((exp_le_exp.mpr hWj).trans_lt hexpA) (div_pos hBtot (hB _))
      _ = 1 / 2 := by field_simp [(hB (Fin.last m)).ne', hBtot.ne']
  have hraw_bounds : ∀ v ∈ K, ∀ i : Fin (m + 1), 1 ≤ i.1 →
      0 ≤ rawNext i v ∧ rawNext i v ≤ 1 / 2 := by
    intro v hv i hi; simp only [rawNext, hi, ↓reduceDIte]
    set p : Fin (m + 1) := ⟨i.1 - 1, by omega⟩
    have hu_lt := huMid_lt_half v hv p (Fin.lt_def.mpr (by dsimp [p]; have := i.isLt; simp; omega))
    refine ⟨mul_nonneg (hv.1 p) (exp_pos _).le, ?_⟩
    by_cases hp0 : p.1 = 0
    · rw [show p = 0 from Fin.ext hp0] at hu_lt ⊢
      calc v 0 * exp ((uMid 0 v - 1) * lam * B 0)
          ≤ (Atot / A 0) * exp (-((1 / 2) * lam * B 0)) :=
            mul_le_mul (hK_bound v hv 0) (exp_le_exp.mpr (by nlinarith [mul_pos hlam_pos (hB 0)]))
              (exp_pos _).le (div_nonneg hAtot.le (hA 0).le)
        _ ≤ (Atot / A 0) * (1 / (2 * (Atot / A 0))) :=
            mul_le_mul_of_nonneg_left hexpB.le (div_nonneg hAtot.le (hA 0).le)
        _ = 1 / 2 := by field_simp [(hA 0).ne', hAtot.ne']
    · have hexp1 : exp ((uMid p v - 1) * lam * B p) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [mul_pos hlam_pos (hB p)])
      nlinarith [hv.1 p, hv.2.2 p (by omega), exp_pos ((uMid p v - 1) * lam * B p)]
  have hnot1 : ¬ (1 ≤ (0 : Fin (m + 1)).1) := by simp
  have hF0_pos : ∀ v ∈ K, 0 < F v 0 := fun v hv ↦ by
    simp only [F, hnot1, ↓reduceIte]; refine div_pos ?_ (hA 0)
    have hS : ∑ j : Fin (m + 1), (if 1 ≤ j.1 then A j * rawNext j v else 0) ≤
        ∑ j : Fin (m + 1), if 1 ≤ j.1 then A j * (1 / 2) else 0 := Finset.sum_le_sum fun j _ ↦ by
      split_ifs with hj; exacts [mul_le_mul_of_nonneg_left (hraw_bounds v hv j hj).2 (hA j).le,
        le_rfl]
    have hS2 : ∑ j : Fin (m + 1), (if 1 ≤ j.1 then A j * (1 / 2) else 0) =
        (Atot - A 0) * (1 / 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      simp only [hnot1, ↓reduceIte, zero_add]
      have h1 : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (if 1 ≤ j.1 then A j * (1 / 2) else 0) =
          (∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), A j) * (1 / 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ 0 := by simpa using Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
        simp [show 1 ≤ j.1 by omega]
      linarith [Finset.add_sum_erase Finset.univ A (Finset.mem_univ (0 : Fin (m + 1)))]
    linarith [hA 0, Finset.single_le_sum (fun j _ ↦ (hA j).le) (Finset.mem_univ (0 : Fin (m + 1)))]
  have hF_maps : MapsTo F K K := fun v hv ↦
    ⟨fun i ↦ by
      by_cases hi : 1 ≤ i.1
      · simp only [F, hi, ↓reduceIte]; exact (hraw_bounds v hv i hi).1
      · rw [show i = 0 from Fin.ext (by simp; omega)]; exact (hF0_pos v hv).le,
    by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
       have h0 : A 0 * F v 0 = Atot -
           ∑ j : Fin (m + 1), if 1 ≤ j.1 then A j * rawNext j v else 0 := by
         simp only [F, hnot1, ↓reduceIte]; exact mul_div_cancel₀ _ (hA 0).ne'
       have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), A j * F v j =
           ∑ j : Fin (m + 1), if 1 ≤ j.1 then A j * rawNext j v else 0 := by
         rw [← Finset.add_sum_erase _ (fun j : Fin (m + 1) ↦
           if 1 ≤ j.1 then A j * rawNext j v else 0) (Finset.mem_univ 0)]
         simp only [hnot1, ↓reduceIte, zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
         have hne : j.1 ≠ 0 := by simpa using Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
         simp [F, show 1 ≤ j.1 by omega]
       linarith,
    fun i hi ↦ by simp only [F, hi, ↓reduceIte]; exact (hraw_bounds v hv i hi).2⟩
  obtain ⟨vstar, hvK, hvfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    hK_compact hK_convex hK_ne hF_cont.continuousOn hF_maps
  have hv_step (k : ℕ) (hk : k + 1 < m + 1) : vstar ⟨k + 1, hk⟩ = vstar ⟨k, by omega⟩ *
      exp ((uMid ⟨k, by omega⟩ vstar - 1) * lam * B ⟨k, by omega⟩) := by
    have h1 := congrFun hvfix ⟨k + 1, hk⟩
    simp only [F, rawNext, Nat.le_add_left 1 k, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel] at h1
    exact h1.symm
  have hv_pos : ∀ (k : ℕ) (hk : k < m + 1), 0 < vstar ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; rw [show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, ← hvfix]
              exact hF0_pos vstar hvK
    | succ k ih => intro hk; rw [hv_step k hk]; exact mul_pos (ih (by omega)) (exp_pos _)
  refine ⟨(u0 vstar, vstar 0), ⟨div_pos hBtot (hdenom_pos vstar), hv_pos 0 (by omega)⟩, ?_, ?_⟩
  · intro heq
    have hu1 : u0 vstar = 1 := congrArg Prod.fst heq
    have hv0_1 : vstar 0 = 1 := congrArg Prod.snd heq
    have hW0 : W 0 vstar = 0 := by
      dsimp only [W]; rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [hv0_1]
      · intro j _ hj; simp [show ¬ j ≤ 0 from fun h ↦ hj (le_antisymm h (Fin.zero_le j))]
      · simp
    have h1 := hv_step 0 (by omega)
    simp only [show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl, hv0_1, uMid, uRel, hu1, hW0,
      exp_zero, mul_one, sub_self, zero_mul] at h1
    linarith [hvK.2.2 ⟨1, by omega⟩ le_rfl]
  · let Wpre : ℕ → ℝ := fun k ↦
      ∑ j : Fin (m + 1), if j.1 < k then (1 - vstar j) * lam * A j else 0
    have hWpre_eq_W (k : ℕ) (hk : k < m + 1) :
        (∑ j : Fin (m + 1), if j.1 < k + 1 then (1 - vstar j) * lam * A j else 0) =
          W ⟨k, hk⟩ vstar := Finset.sum_congr rfl fun j _ ↦ by
      simp [show j.1 < k + 1 ↔ j ≤ ⟨k, hk⟩ by rw [Fin.le_def]; dsimp; omega]
    have hfold : ∀ (k : ℕ) (hk : k < m + 1),
        Fin.foldl k (fun q (i : Fin k) ↦
          singleHumpMapAB lam (A ⟨i.1, by omega⟩) (B ⟨i.1, by omega⟩) q) (u0 vstar, vstar 0) =
        (u0 vstar * exp (Wpre k), vstar ⟨k, hk⟩) := fun k ↦ by
      induction k with
      | zero => intro _; simp [Wpre]
      | succ k ih =>
        intro hk; rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), singleHumpMapAB_apply, alphaShear_apply, betaShear_apply]
        have hu : u0 vstar * exp (Wpre k) *
            exp ((1 - vstar ⟨k, by omega⟩) * lam * A ⟨k, by omega⟩) = uMid ⟨k, by omega⟩ vstar := by
          dsimp only [uMid, uRel, Wpre]
          rw [mul_assoc, ← exp_add, ← sum_lt_succ_fin (fun j ↦ (1 - vstar j) * lam * A j) k
            (by omega), hWpre_eq_W k (by omega)]
        exact Prod.ext (hu.trans (by dsimp only [uMid, uRel, Wpre]; rw [← hWpre_eq_W k (by omega)]))
          (by dsimp only; rw [hu, ← hv_step k hk])
    have hv_prod : ∀ (k : ℕ) (hk : k < m + 1), vstar ⟨k, hk⟩ = vstar 0 *
        exp (∑ j : Fin (m + 1), if j.1 < k then (uMid j vstar - 1) * lam * B j else 0) := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; rw [hv_step k hk, ih (by omega), mul_assoc, ← exp_add,
          ← sum_lt_succ_fin (fun j ↦ (uMid j vstar - 1) * lam * B j) k (by omega)]
    rw [humpChainAB_succ_last]
    have hpre_eq : humpChainAB lam m (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc)
        (u0 vstar, vstar 0) = (u0 vstar * exp (Wpre m), vstar (Fin.last m)) := by
      rw [humpChainAB_apply]; exact hfold m (Nat.lt_succ_self m)
    rw [hpre_eq, singleHumpMapAB_apply, alphaShear_apply, betaShear_apply]; dsimp only
    have hu_last : u0 vstar * exp (Wpre m) *
        exp ((1 - vstar (Fin.last m)) * lam * A (Fin.last m)) = u0 vstar := by
      dsimp only [Wpre]
      rw [mul_assoc, ← exp_add, show Fin.last m = ⟨m, Nat.lt_succ_self m⟩ from rfl,
        ← sum_lt_succ_fin (fun j ↦ (1 - vstar j) * lam * A j) m (Nat.lt_succ_self m),
        hWpre_eq_W m (Nat.lt_succ_self m), show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) =
          Fin.last m from rfl, hW_last vstar hvK, exp_zero, mul_one]
    have hB_sum_zero : ∑ j : Fin (m + 1), (uMid j vstar - 1) * lam * B j = 0 := by
      have h1 : ∑ j : Fin (m + 1), (uMid j vstar - 1) * lam * B j =
          lam * ((∑ j : Fin (m + 1), B j * uMid j vstar) - Btot) := by
        dsimp only [Btot]; rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ j : Fin (m + 1), B j * uMid j vstar = Btot := by
        have hpull : ∑ j : Fin (m + 1), B j * uMid j vstar = u0 vstar * denom vstar := by
          dsimp only [uMid, denom]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpull]; exact div_mul_cancel₀ Btot (hdenom_pos vstar).ne'
      rw [h1, h2, sub_self, mul_zero]
    refine Prod.ext hu_last ?_
    rw [hu_last, show u0 vstar = uMid (Fin.last m) vstar by simp [uMid, uRel, hW_last vstar hvK],
      show vstar (Fin.last m) = vstar ⟨m, Nat.lt_succ_self m⟩ from rfl,
      hv_prod m (Nat.lt_succ_self m), mul_assoc, ← exp_add,
      ← sum_fin_eq_lt_add_last (fun j ↦ (uMid j vstar - 1) * lam * B j), hB_sum_zero,
      exp_zero, mul_one]

/-- Arbitrary-weight `m`-hump `AB` fixed-point existence (`m ≥ 2`): for all sufficiently large
`λ > 0`, `humpChainAB lam m A B` admits a nontrivial fixed point in `posQuadrant`. -/
theorem exists_humpChainAB_fixedPoint {m : ℕ} (hm : 2 ≤ m) {A B : Fin m → ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ p ∈ posQuadrant,
      p ≠ (1, 1) ∧ humpChainAB lam m A B p = p := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact exists_humpChainAB_fixedPoint_succ (by omega) hA hB

/-! ### 2. Arbitrary-Weight `k + ℓ ≥ 4` Existence of `T`-Periodic Coexistence States -/

private lemma isNonconstantSol_of_nontrivialCoexistence {T ω lam : ℝ} (hlam : 0 < lam)
    {α β : ℝ → ℝ} (hα_pos : 0 < ∫ s in 0..T, α s) (hβ_pos : 0 < ∫ s in 0..T, β s)
    {z : ℝ → ℝ × ℝ} (hz : IsNontrivialCoexistenceState ω lam α β z) : IsNonconstantSol z := by
  by_contra hnc; rw [isNonconstantSol_iff] at hnc; push Not at hnc
  have hvf (t : ℝ) : volterraField lam α β t (z 0) = 0 := by
    have hd1 := (hasDerivAt_const t (z 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall hnc)
    have hd2 := hz.1.1.2 t; rw [hnc t] at hd2; exact hd2.unique hd1
  rcases ne_or_eq (z 0).2 1 with hv | hv
  · have hα0 : ∀ s ∈ uIcc 0 T, α s = 0 := fun s _ ↦ by
      have h1 := congrArg Prod.fst (hvf s); rw [volterraField_apply] at h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
        (sub_ne_zero.mpr hv.symm))).resolve_right (hz.1.2 0).1.ne')).resolve_left hlam.ne'
    linarith [show ∫ s in 0..T, α s = 0 by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) hα0]; simp]
  · have hu : (z 0).1 ≠ 1 := fun hu1 ↦ hz.2 (Prod.ext hu1 hv)
    have hβ0 : ∀ s ∈ uIcc 0 T, β s = 0 := fun s _ ↦ by
      have h2 := congrArg Prod.snd (hvf s); rw [volterraField_apply] at h2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right
        (fun h ↦ hu (by linarith)))).resolve_right (hz.1.2 0).2.ne')).resolve_left hlam.ne'
    linarith [show ∫ s in 0..T, β s = 0 by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) hβ0]; simp]

private lemma isNontrivialCoexistence_of_nonconstant {T ω lam : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {z : ℝ → ℝ × ℝ} (hz : IsCoexistenceState ω lam α β z)
    (hnc : IsNonconstantSol z) : IsNontrivialCoexistenceState ω lam α β z :=
  ⟨hz, fun h0 ↦ let ⟨t, ht⟩ := hnc
    ht (((eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz.2 hz.1.2 0 t).trans
      (by rw [h0, volterraFlow_equilibrium hw.2.1 hw.2.2.1])).trans h0.symm)⟩

private lemma integral_pos_of_fin_sum {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n)
    {w : ℝ → ℝ} {wᵢ : Fin n → ℝ → ℝ} (hc : ∀ i, ContinuousOn (wᵢ i) (Icc 0 T))
    (hsum : ∀ t ∈ Icc 0 T, w t = ∑ i, wᵢ i t) (hpos : ∀ i, 0 < ∫ s in 0..T, wᵢ i s) :
    0 < ∫ s in 0..T, w s := by
  rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ hsum),
    intervalIntegral.integral_finsetSum fun i _ ↦ (hc i).intervalIntegrable_of_Icc hT]
  exact Finset.sum_pos (fun i _ ↦ hpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma exists_coexistence_of_poincare_fixed {T lam : ℝ} (hlam : 0 < lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (hα_pos : 0 < ∫ s in 0..T, α s)
    (hβ_pos : 0 < ∫ s in 0..T, β s) {p : ℝ × ℝ} (hp : p ∈ posQuadrant) (hne : p ≠ (1, 1))
    (hfix : volterraPoincareMap T lam α β p = p) :
    ∃ z : ℝ → ℝ × ℝ, IsNontrivialCoexistenceState T lam α β z ∧ IsNonconstantSol z := by
  let z : ℝ → ℝ × ℝ := fun t ↦ volterraFlow lam α β 0 t p
  have hz_coex : IsCoexistenceState T lam α β z := by
    have h1 := (isCoexistenceState_volterraFlow_iff_iterate_eq hlam.le hw le_rfl hp).mpr
      (by simpa using hfix)
    simpa [z] using h1
  have hz_nt : IsNontrivialCoexistenceState T lam α β z :=
    ⟨hz_coex, by simpa [z, volterraFlow_init lam α β 0 hp] using hne⟩
  exact ⟨z, hz_nt, isNonconstantSol_of_nontrivialCoexistence hlam hα_pos hβ_pos hz_nt⟩

private lemma exists_humpChainBA_fixedPoint {m : ℕ} (hm : 2 ≤ m) {A B : Fin m → ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ p ∈ posQuadrant,
      p ≠ (1, 1) ∧ humpChainBA lam m A B p = p := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨ls, hls, hex⟩ :=
    exists_humpChainAB_fixedPoint hm hA (fun i ↦ hB ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩)
  refine ⟨ls, hls, fun lam hlam ↦ ?_⟩; obtain ⟨q, hq, hqne, hqfix⟩ := hex lam hlam
  let B0 : ℝ := B ⟨0, hm1⟩
  refine ⟨betaShear (-lam) B0 q, ⟨hq.1, mul_pos hq.2 (exp_pos _)⟩,
    mt (betaShear_eq_one_iff (-lam) B0).mp hqne, betaShear_injective lam B0 ?_⟩
  rw [betaShear_humpChainBA_conj hm1 lam A B q, hqfix,
    show betaShear lam B0 (betaShear (-lam) B0 q) = q by simpa using betaShear_inv (-lam) B0 q]

/-- Arbitrary-weight `m`-hump `AB` (`m ≥ 2`, `k + ℓ = 2m ≥ 4`) existence of a nonconstant
`T`-periodic coexistence state for all sufficiently large `λ`. -/
theorem exists_T_periodic_coexistenceState_AB {m : ℕ} (hm : 2 ≤ m) {T : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (t0 t1 t2 t3 : Fin m → ℝ) (αᵢ βᵢ : Fin m → ℝ → ℝ)
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩)
    (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T))
    (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → βᵢ j t = 0)
    (hA : ∀ i, 0 < ∫ s in 0..T, αᵢ i s) (hB : ∀ j, 0 < ∫ s in 0..T, βᵢ j s) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ z : ℝ → ℝ × ℝ,
      IsNontrivialCoexistenceState T lam α β z ∧ IsNonconstantSol z := by
  obtain ⟨ls, hls, hex⟩ := exists_humpChainAB_fixedPoint hm hA hB
  refine ⟨ls, hls, fun lam hlam ↦ ?_⟩; obtain ⟨p, hp, hne, hfix⟩ := hex lam hlam
  exact exists_coexistence_of_poincare_fixed (hls.trans hlam) hw
    (integral_pos_of_fin_sum hw.1.le (by omega) hα_c hα_sum hA)
    (integral_pos_of_fin_sum hw.1.le (by omega) hβ_c hβ_sum hB) hp hne <| by
      rw [volterraPoincareMap_eq_humpChainAB (hls.trans hlam).le hw t0 t1 t2 t3 αᵢ βᵢ ht ht_link
        hα_c hβ_c hα_sum hβ_sum hα_supp hβ_supp hp, hfix]

/-- Arbitrary-weight `m`-hump `BA` (`m ≥ 2`, `k + ℓ = 2m ≥ 4`) existence of a nonconstant
`T`-periodic coexistence state for all sufficiently large `λ`. -/
theorem exists_T_periodic_coexistenceState_BA {m : ℕ} (hm : 2 ≤ m) {T : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (t0 t1 t2 t3 : Fin m → ℝ) (βᵢ αᵢ : Fin m → ℝ → ℝ)
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩)
    (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T))
    (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → βᵢ j t = 0)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0)
    (hB : ∀ j, 0 < ∫ s in 0..T, βᵢ j s) (hA : ∀ i, 0 < ∫ s in 0..T, αᵢ i s) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ z : ℝ → ℝ × ℝ,
      IsNontrivialCoexistenceState T lam α β z ∧ IsNonconstantSol z := by
  obtain ⟨ls, hls, hex⟩ := exists_humpChainBA_fixedPoint hm hA hB
  refine ⟨ls, hls, fun lam hlam ↦ ?_⟩; obtain ⟨p, hp, hne, hfix⟩ := hex lam hlam
  exact exists_coexistence_of_poincare_fixed (hls.trans hlam) hw
    (integral_pos_of_fin_sum hw.1.le (by omega) hα_c hα_sum hA)
    (integral_pos_of_fin_sum hw.1.le (by omega) hβ_c hβ_sum hB) hp hne <| by
      rw [volterraPoincareMap_eq_humpChainBA (hls.trans hlam).le hw t0 t1 t2 t3 βᵢ αᵢ ht ht_link
        hβ_c hα_c hβ_sum hα_sum hβ_supp hα_supp hp, hfix]

/-- Arbitrary-weight asymmetric `(m + 1, m)` `AB` (`m ≥ 2`, `k + ℓ = 2m + 1 ≥ 5`) existence of a
nonconstant `T`-periodic coexistence state for all sufficiently large `λ`. -/
theorem exists_T_periodic_coexistenceState_asymmAB {m : ℕ} (hm : 2 ≤ m) {T : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (t0 t1 : Fin (m + 1) → ℝ) (t2 t3 : Fin m → ℝ)
    (αᵢ : Fin (m + 1) → ℝ → ℝ) (βᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T)) (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T))
    (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t) (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → αᵢ i t = 0)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → βᵢ j t = 0)
    (hA : ∀ i, 0 < ∫ s in 0..T, αᵢ i s) (hB : ∀ j, 0 < ∫ s in 0..T, βᵢ j s) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ z : ℝ → ℝ × ℝ,
      IsNontrivialCoexistenceState T lam α β z ∧ IsNonconstantSol z := by
  let Amerge : Fin m → ℝ := fun i ↦ if i.1 = 0 then
    (∫ s in 0..T, αᵢ 0 s) + ∫ s in 0..T, αᵢ (Fin.last m) s else ∫ s in 0..T, αᵢ i.castSucc s
  obtain ⟨ls, hls, hex⟩ := exists_humpChainAB_fixedPoint (A := Amerge) hm (fun i ↦ by
    dsimp only [Amerge]; split_ifs; exacts [add_pos (hA 0) (hA (Fin.last m)), hA i.castSucc]) hB
  refine ⟨ls, hls, fun lam hlam ↦ ?_⟩; obtain ⟨q, hq, hqne, hqfix⟩ := hex lam hlam
  let Alast : ℝ := ∫ s in 0..T, αᵢ (Fin.last m) s; let p : ℝ × ℝ := alphaShear lam Alast q
  have hp : p ∈ posQuadrant := ⟨mul_pos hq.1 (exp_pos _), hq.2⟩
  exact exists_coexistence_of_poincare_fixed (hls.trans hlam) hw
    (integral_pos_of_fin_sum hw.1.le (by omega) hα_c hα_sum hA)
    (integral_pos_of_fin_sum hw.1.le (by omega) hβ_c hβ_sum hB) hp
    (mt (alphaShear_eq_one_iff lam Alast).mp hqne) <| by
      rw [volterraPoincareMap_eq_asymmAB_conj (hls.trans hlam).le hw (by omega) t0 t1 t2 t3 αᵢ βᵢ
        ht_first ht_pair ht_last hα_c hβ_c hα_sum hβ_sum hα_supp hβ_supp hp]
      dsimp only [p]; rw [alphaShear_inv lam Alast q]; exact congrArg (alphaShear lam Alast) hqfix

/-- Arbitrary-weight asymmetric `(m, m + 1)` `BA` (`m ≥ 2`, `k + ℓ = 2m + 1 ≥ 5`) existence of a
nonconstant `T`-periodic coexistence state for all sufficiently large `λ`. -/
theorem exists_T_periodic_coexistenceState_asymmBA {m : ℕ} (hm : 2 ≤ m) {T : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (t0 t1 : Fin (m + 1) → ℝ) (t2 t3 : Fin m → ℝ)
    (βᵢ : Fin (m + 1) → ℝ → ℝ) (αᵢ : Fin m → ℝ → ℝ) (ht_first : 0 ≤ t0 0)
    (ht_pair : ∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ)
    (ht_last : t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T)
    (hβ_c : ∀ j, ContinuousOn (βᵢ j) (Icc 0 T)) (hα_c : ∀ i, ContinuousOn (αᵢ i) (Icc 0 T))
    (hβ_sum : ∀ t ∈ Icc 0 T, β t = ∑ j, βᵢ j t) (hα_sum : ∀ t ∈ Icc 0 T, α t = ∑ i, αᵢ i t)
    (hβ_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 j) (t1 j) → βᵢ j t = 0)
    (hα_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 i) (t3 i) → αᵢ i t = 0)
    (hB : ∀ j, 0 < ∫ s in 0..T, βᵢ j s) (hA : ∀ i, 0 < ∫ s in 0..T, αᵢ i s) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ z : ℝ → ℝ × ℝ,
      IsNontrivialCoexistenceState T lam α β z ∧ IsNonconstantSol z := by
  let Bmerge : Fin m → ℝ := fun j ↦ if j.1 = 0 then
    (∫ s in 0..T, βᵢ 0 s) + ∫ s in 0..T, βᵢ (Fin.last m) s else ∫ s in 0..T, βᵢ j.castSucc s
  obtain ⟨ls, hls, hex⟩ := exists_humpChainBA_fixedPoint (B := Bmerge) hm hA (fun j ↦ by
    dsimp only [Bmerge]; split_ifs; exacts [add_pos (hB 0) (hB (Fin.last m)), hB j.castSucc])
  refine ⟨ls, hls, fun lam hlam ↦ ?_⟩; obtain ⟨r, hr, hrne, hrfix⟩ := hex lam hlam
  let Blast : ℝ := ∫ s in 0..T, βᵢ (Fin.last m) s; let p : ℝ × ℝ := betaShear lam Blast r
  have hp : p ∈ posQuadrant := ⟨hr.1, mul_pos hr.2 (exp_pos _)⟩
  exact exists_coexistence_of_poincare_fixed (hls.trans hlam) hw
    (integral_pos_of_fin_sum hw.1.le (by omega) hα_c hα_sum hA)
    (integral_pos_of_fin_sum hw.1.le (by omega) hβ_c hβ_sum hB) hp
    (mt (betaShear_eq_one_iff lam Blast).mp hrne) <| by
      rw [volterraPoincareMap_eq_asymmBA_conj (hls.trans hlam).le hw (by omega) t0 t1 t2 t3 βᵢ αᵢ
        ht_first ht_pair ht_last hβ_c hα_c hβ_sum hα_sum hβ_supp hα_supp hp]
      dsimp only [p]; rw [betaShear_inv lam Blast r]; exact congrArg (betaShear lam Blast) hrfix

/-! ### 3. Unified Alternating Configurations and Theorem 2.6 -/

/-- Equal-count `(m, m)` alternating disjoint-support decomposition of `(w₀, w₁)` on `[0, T]` with
positive hump integrals satisfying an auxiliary mass predicate `P`. -/
@[expose] def AltHumpDecomp (T : ℝ) (w₀ w₁ : ℝ → ℝ) (m : ℕ)
    (P : (Fin m → ℝ) → (Fin m → ℝ) → Prop) : Prop :=
  1 ≤ m ∧ ∃ (t0 t1 t2 t3 : Fin m → ℝ) (w₀ᵢ w₁ᵢ : Fin m → ℝ → ℝ),
    (∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T) ∧
    (∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩) ∧
    (∀ i, ContinuousOn (w₀ᵢ i) (Icc 0 T)) ∧ (∀ j, ContinuousOn (w₁ᵢ j) (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, w₀ t = ∑ i, w₀ᵢ i t) ∧ (∀ t ∈ Icc 0 T, w₁ t = ∑ j, w₁ᵢ j t) ∧
    (∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → w₀ᵢ i t = 0) ∧
    (∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → w₁ᵢ j t = 0) ∧
    (∀ i, 0 < ∫ s in 0..T, w₀ᵢ i s) ∧ (∀ j, 0 < ∫ s in 0..T, w₁ᵢ j s) ∧
    P (fun i ↦ ∫ s in 0..T, w₀ᵢ i s) (fun j ↦ ∫ s in 0..T, w₁ᵢ j s)

/-- Asymmetric `(m + 1, m)` alternating disjoint-support decomposition of `(w₀, w₁)` on `[0, T]`
with positive hump integrals satisfying an auxiliary mass predicate `P`. -/
@[expose] def AsymmHumpDecomp (T : ℝ) (w₀ w₁ : ℝ → ℝ) (m : ℕ)
    (P : (Fin (m + 1) → ℝ) → (Fin m → ℝ) → Prop) : Prop :=
  1 ≤ m ∧ ∃ (t0 t1 : Fin (m + 1) → ℝ) (t2 t3 : Fin m → ℝ)
      (w₀ᵢ : Fin (m + 1) → ℝ → ℝ) (w₁ᵢ : Fin m → ℝ → ℝ),
    0 ≤ t0 0 ∧ (∀ i : Fin m, t0 i.castSucc < t1 i.castSucc ∧ t1 i.castSucc ≤ t2 i ∧
      t2 i < t3 i ∧ t3 i ≤ t0 i.succ) ∧ (t0 (Fin.last m) < t1 (Fin.last m) ∧ t1 (Fin.last m) ≤ T) ∧
    (∀ i, ContinuousOn (w₀ᵢ i) (Icc 0 T)) ∧ (∀ j, ContinuousOn (w₁ᵢ j) (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, w₀ t = ∑ i, w₀ᵢ i t) ∧ (∀ t ∈ Icc 0 T, w₁ t = ∑ j, w₁ᵢ j t) ∧
    (∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → w₀ᵢ i t = 0) ∧
    (∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → w₁ᵢ j t = 0) ∧
    (∀ i, 0 < ∫ s in 0..T, w₀ᵢ i s) ∧ (∀ j, 0 < ∫ s in 0..T, w₁ᵢ j s) ∧
    P (fun i ↦ ∫ s in 0..T, w₀ᵢ i s) (fun j ↦ ∫ s in 0..T, w₁ᵢ j s)

/-- Unified alternating disjoint-support degenerate weight configuration with `k` `α`-humps and
`ℓ` `β`-humps (`|k - ℓ| ≤ 1`) on `[0, T]`. -/
@[expose] def DegenerateAltConfig (T : ℝ) (α β : ℝ → ℝ) (k ℓ : ℕ) : Prop :=
  AdmissibleWeights T α β ∧
    ((k = 0 ∧ ℓ = 0 ∧ (∀ t ∈ Icc 0 T, α t = 0) ∧ (∀ t ∈ Icc 0 T, β t = 0)) ∨
     (k = 1 ∧ ℓ = 0 ∧ (∃ t0 t1, 0 ≤ t0 ∧ t0 < t1 ∧ t1 ≤ T ∧
        (∀ t ∈ Icc 0 T, t ∉ Icc t0 t1 → α t = 0) ∧ 0 < ∫ s in 0..T, α s) ∧
        (∀ t ∈ Icc 0 T, β t = 0)) ∨
     (k = 0 ∧ ℓ = 1 ∧ (∀ t ∈ Icc 0 T, α t = 0) ∧ (∃ t0 t1, 0 ≤ t0 ∧ t0 < t1 ∧ t1 ≤ T ∧
        (∀ t ∈ Icc 0 T, t ∉ Icc t0 t1 → β t = 0) ∧ 0 < ∫ s in 0..T, β s)) ∨
     (k = ℓ ∧ (AltHumpDecomp T α β k (fun _ _ ↦ True) ∨ AltHumpDecomp T β α k (fun _ _ ↦ True))) ∨
     (k = ℓ + 1 ∧ AsymmHumpDecomp T α β ℓ (fun _ _ ↦ True)) ∨
     (ℓ = k + 1 ∧ AsymmHumpDecomp T β α k (fun _ _ ↦ True)))

/-- Symmetric equal-mass (`M > 0`) alternating configuration (`2 ≤ k + ℓ`, `|k - ℓ| ≤ 1`)
encoding `\eqref{ii.25}`, `\eqref{ii.39}`, and `\eqref{ii.40}`. -/
@[expose] def SymmetricDegenerateAltConfig (T : ℝ) (α β : ℝ → ℝ) (k ℓ : ℕ) (M : ℝ) : Prop :=
  AdmissibleWeights T α β ∧ 0 < M ∧
    ((k = ℓ ∧ (AltHumpDecomp T α β k (fun A B ↦ (∀ i, A i = M) ∧ (∀ j, B j = M)) ∨
        AltHumpDecomp T β α k (fun B A ↦ (∀ j, B j = M) ∧ (∀ i, A i = M)))) ∨
     (k = ℓ + 1 ∧ AsymmHumpDecomp T α β ℓ (fun A B ↦
        A 0 + A (Fin.last ℓ) = M ∧ (∀ i : Fin ℓ, i.1 ≠ 0 → A i.castSucc = M) ∧ ∀ j, B j = M)) ∨
     (ℓ = k + 1 ∧ AsymmHumpDecomp T β α k (fun B A ↦
        B 0 + B (Fin.last k) = M ∧ (∀ j : Fin k, j.1 ≠ 0 → B j.castSucc = M) ∧ ∀ i, A i = M)))

/-- Canonical equal-mass symmetry condition (`0 < M`) across all `(k, ℓ)` with `|k - ℓ| ≤ 1`:
requires `SymmetricDegenerateAltConfig T α β k ℓ M` whenever `2 ≤ k + ℓ`. -/
def SymmMassCond (T : ℝ) (α β : ℝ → ℝ) (k ℓ : ℕ) (M : ℝ) : Prop :=
  0 < M ∧ (2 ≤ k + ℓ → SymmetricDegenerateAltConfig T α β k ℓ M)

theorem symmMassCond_def (T : ℝ) (α β : ℝ → ℝ) (k ℓ : ℕ) (M : ℝ) :
    SymmMassCond T α β k ℓ M = (0 < M ∧ (2 ≤ k + ℓ → SymmetricDegenerateAltConfig T α β k ℓ M)) :=
  by rfl

@[simp, grind =] theorem symmMassCond_iff {T : ℝ} {α β : ℝ → ℝ} {k ℓ : ℕ} {M : ℝ} :
    SymmMassCond T α β k ℓ M ↔ 0 < M ∧ (2 ≤ k + ℓ → SymmetricDegenerateAltConfig T α β k ℓ M) := by
  rfl

private lemma altHumpDecomp_nonneg {T : ℝ} {w₀ w₁ : ℝ → ℝ} {m : ℕ}
    (hw₀ : ∀ t, 0 ≤ w₀ t) (hw₁ : ∀ t, 0 ≤ w₁ t) {t0 t1 t2 t3 : Fin m → ℝ} {w₀ᵢ w₁ᵢ : Fin m → ℝ → ℝ}
    (ht : ∀ i : Fin m, 0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ t2 i ∧ t2 i < t3 i ∧ t3 i ≤ T)
    (ht_link : ∀ i : ℕ, ∀ hi : i + 1 < m, t3 ⟨i, by omega⟩ ≤ t0 ⟨i + 1, hi⟩)
    (hw₀_sum : ∀ t ∈ Icc 0 T, w₀ t = ∑ i, w₀ᵢ i t) (hw₁_sum : ∀ t ∈ Icc 0 T, w₁ t = ∑ j, w₁ᵢ j t)
    (hw₀_supp : ∀ i, ∀ t ∈ Icc 0 T, t ∉ Icc (t0 i) (t1 i) → w₀ᵢ i t = 0)
    (hw₁_supp : ∀ j, ∀ t ∈ Icc 0 T, t ∉ Icc (t2 j) (t3 j) → w₁ᵢ j t = 0) :
    ∀ i : Fin m, ∀ t ∈ Icc 0 T, 0 ≤ w₀ᵢ i t ∧ 0 ≤ w₁ᵢ i t := by
  have hlink : ∀ a b : ℕ, ∀ (ha : a < m) (hb : b < m), a < b → t3 ⟨a, ha⟩ ≤ t0 ⟨b, hb⟩ := by
    intro a b ha hb hab; induction b with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · exact ht_link a hb
      · have hkt := ht ⟨k, by omega⟩
        exact (ih (by omega) hlt).trans
          (by linarith [hkt.2.1, hkt.2.2.1, hkt.2.2.2.1, ht_link k hb])
  intro i t htI; constructor
  · by_cases hm : t ∈ Icc (t0 i) (t1 i)
    · have heq : w₀ t = w₀ᵢ i t := by
        rw [hw₀_sum t htI]
        refine Finset.sum_eq_single i (fun j _ hj ↦ hw₀_supp j t htI fun hmj ↦ ?_) (by simp)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · linarith [hlink j.1 i.1 j.isLt i.isLt hlt, (ht j).2.2.1, (ht j).2.2.2.1, hm.1, hmj.2]
        · linarith [hlink i.1 j.1 i.isLt j.isLt hgt, (ht i).2.2.1, (ht i).2.2.2.1, hm.2, hmj.1]
      linarith [hw₀ t]
    · rw [hw₀_supp i t htI hm]
  · by_cases hm : t ∈ Icc (t2 i) (t3 i)
    · have heq : w₁ t = w₁ᵢ i t := by
        rw [hw₁_sum t htI]
        refine Finset.sum_eq_single i (fun j _ hj ↦ hw₁_supp j t htI fun hmj ↦ ?_) (by simp)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · linarith [hlink j.1 i.1 j.isLt i.isLt hlt, (ht i).2.1, (ht i).2.2.1, hm.1, hmj.2]
        · linarith [hlink i.1 j.1 i.isLt j.isLt hgt, (ht j).2.1, (ht j).2.2.1, hm.2, hmj.1]
      linarith [hw₁ t]
    · rw [hw₁_supp i t htI hm]

private lemma single_hump_extract {T : ℝ} (hT : 0 ≤ T) {w₀ w₁ : ℝ → ℝ}
    {P : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Prop} (h : AltHumpDecomp T w₀ w₁ 1 P) :
    ∃ t0 t1 t2 t3 : ℝ, (0 ≤ t0 ∧ t0 < t1 ∧ t1 ≤ t2 ∧ t2 < t3 ∧ t3 ≤ T) ∧
      (∀ t ∈ Icc 0 T, t ∉ Icc t0 t1 → w₀ t = 0) ∧ (∀ t ∈ Icc 0 T, t ∉ Icc t2 t3 → w₁ t = 0) ∧
      0 < ∫ s in 0..T, w₀ s ∧ 0 < ∫ s in 0..T, w₁ s ∧
      P (fun _ ↦ ∫ s in 0..T, w₀ s) (fun _ ↦ ∫ s in 0..T, w₁ s) := by
  obtain ⟨_, t0, t1, t2, t3, w₀ᵢ, w₁ᵢ, ht, _, _, _, h0s, h1s, h0_s, h1_s, hI0, hI1, hP⟩ := h
  have h0eq : ∀ t ∈ Icc 0 T, w₀ t = w₀ᵢ 0 t := fun t htI ↦ by
    simpa [Fin.sum_univ_one] using h0s t htI
  have h1eq : ∀ t ∈ Icc 0 T, w₁ t = w₁ᵢ 0 t := fun t htI ↦ by
    simpa [Fin.sum_univ_one] using h1s t htI
  have hi0 : ∫ s in 0..T, w₀ s = ∫ s in 0..T, w₀ᵢ 0 s :=
    intervalIntegral.integral_congr (uIcc_of_le hT ▸ h0eq)
  have hi1 : ∫ s in 0..T, w₁ s = ∫ s in 0..T, w₁ᵢ 0 s :=
    intervalIntegral.integral_congr (uIcc_of_le hT ▸ h1eq)
  refine ⟨t0 0, t1 0, t2 0, t3 0, ht 0,
    fun t htI hn ↦ (h0eq t htI).trans (h0_s 0 t htI hn),
    fun t htI hn ↦ (h1eq t htI).trans (h1_s 0 t htI hn), hi0 ▸ hI0 0, hi1 ▸ hI1 0, ?_⟩
  convert hP using 1 <;> (funext i; fin_cases i; simp [hi0, hi1])

/-- Theorem 2.6 (`\label{th2.6}`, part 1): across all alternating disjoint-support configurations
with `|k - ℓ| ≤ 1`, the system admits a nonconstant `T`-periodic coexistence state for all
sufficiently large `λ` if and only if `k + ℓ ≥ 4`. -/
theorem theorem2_6_T_periodic_iff {T : ℝ} {α β : ℝ → ℝ} {k ℓ : ℕ}
    (hcfg : DegenerateAltConfig T α β k ℓ) :
    (∃ lam_star > 0, ∀ lam > lam_star, ∃ z : ℝ → ℝ × ℝ,
      IsCoexistenceState T lam α β z ∧ IsNonconstantSol z) ↔ 4 ≤ k + ℓ := by
  obtain ⟨hw, hbr⟩ := hcfg; constructor
  · rintro ⟨ls, hls, hex⟩; obtain ⟨z, hz, hnc⟩ := hex (ls + 1) (by linarith)
    have hlam : 0 < ls + 1 := by linarith
    have hz1 : IsCoexistenceState (((1 : ℕ) : ℝ) * T) (ls + 1) α β z := by simpa using hz
    by_contra hlt; push Not at hlt
    rcases hbr with ⟨rfl, rfl, _, hβ0⟩ | ⟨rfl, rfl, _, hβ0⟩ | ⟨rfl, rfl, hα0, _⟩ |
      ⟨rfl, hAB | hBA⟩ | ⟨rfl, hAsAB⟩ | ⟨rfl, hAsBA⟩
    · exact lemma2_2_i_nonconstant le_rfl hw (Or.inl hβ0) hz1 hnc
    · exact lemma2_2_i_nonconstant le_rfl hw (Or.inl hβ0) hz1 hnc
    · exact lemma2_2_i_nonconstant le_rfl hw (Or.inr hα0) hz1 hnc
    · have hk1 : 1 ≤ k := hAB.1; have hk_eq : k = 1 := by omega
      subst hk_eq
      obtain ⟨t0, t1, t2, t3, ht, hαs, hβs, hA0, hB0, _⟩ := single_hump_extract hw.1.le hAB
      have hconst := (singleHumpAB_unique_T_periodic hlam hw ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
        ht.2.2.2.2 hαs hβs hA0 hB0).mp hz
      obtain ⟨t, htne⟩ := hnc; exact htne ((hconst t).trans (hconst 0).symm)
    · have hk1 : 1 ≤ k := hBA.1; have hk_eq : k = 1 := by omega
      subst hk_eq
      obtain ⟨t0, t1, t2, t3, ht, hβs, hαs, hB0, hA0, _⟩ := single_hump_extract hw.1.le hBA
      have hconst := (singleHumpBA_unique_T_periodic hlam hw ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
        ht.2.2.2.2 hβs hαs hA0 hB0).mp hz
      obtain ⟨t, htne⟩ := hnc; exact htne ((hconst t).trans (hconst 0).symm)
    · obtain ⟨hℓ1, t0, t1, t2, t3, αᵢ, βᵢ, ht0, htp, htl, hαc, hβc, hαs, hβs, hα_s, hβ_s, hA, hB,
        _⟩ := hAsAB
      have hℓ_eq : ℓ = 1 := by omega
      subst hℓ_eq
      exact lemma2_2_ii hlam hw (Or.inl ⟨t0, t1, t2, t3, αᵢ, βᵢ, ht0, htp 0, htl, hαc, hβc, hαs,
        hβs, hα_s, hβ_s, hA, hB⟩) ⟨z, isNontrivialCoexistence_of_nonconstant hw hz hnc⟩
    · obtain ⟨hk1, t0, t1, t2, t3, βᵢ, αᵢ, ht0, htp, htl, hβc, hαc, hβs, hαs, hβ_s, hα_s, hB, hA,
        _⟩ := hAsBA
      have hk_eq : k = 1 := by omega
      subst hk_eq
      exact lemma2_2_ii hlam hw (Or.inr ⟨t0, t1, t2, t3, βᵢ, αᵢ, ht0, htp 0, htl, hβc, hαc, hβs,
        hαs, hβ_s, hα_s, hB, hA⟩) ⟨z, isNontrivialCoexistence_of_nonconstant hw hz hnc⟩
  · intro hge
    rcases hbr with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
      ⟨rfl, hAB | hBA⟩ | ⟨rfl, hAsAB⟩ | ⟨rfl, hAsBA⟩
    · omega
    · omega
    · omega
    · obtain ⟨_, t0, t1, t2, t3, αᵢ, βᵢ, ht, hlink, hαc, hβc, hαs, hβs, hα_s, hβ_s, hA, hB, _⟩ :=
        hAB
      obtain ⟨ls, hls, hex⟩ := exists_T_periodic_coexistenceState_AB (by omega) hw t0 t1 t2 t3
        αᵢ βᵢ ht hlink hαc hβc hαs hβs hα_s hβ_s hA hB
      exact ⟨ls, hls, fun lam hlam ↦ let ⟨z, hz, hnc⟩ := hex lam hlam; ⟨z, hz.1, hnc⟩⟩
    · obtain ⟨_, t0, t1, t2, t3, βᵢ, αᵢ, ht, hlink, hβc, hαc, hβs, hαs, hβ_s, hα_s, hB, hA, _⟩ :=
        hBA
      obtain ⟨ls, hls, hex⟩ := exists_T_periodic_coexistenceState_BA (by omega) hw t0 t1 t2 t3
        βᵢ αᵢ ht hlink hβc hαc hβs hαs hβ_s hα_s hB hA
      exact ⟨ls, hls, fun lam hlam ↦ let ⟨z, hz, hnc⟩ := hex lam hlam; ⟨z, hz.1, hnc⟩⟩
    · obtain ⟨_, t0, t1, t2, t3, αᵢ, βᵢ, ht0, htp, htl, hαc, hβc, hαs, hβs, hα_s, hβ_s, hA, hB,
        _⟩ := hAsAB
      obtain ⟨ls, hls, hex⟩ := exists_T_periodic_coexistenceState_asymmAB (by omega) hw t0 t1 t2 t3
        αᵢ βᵢ ht0 htp htl hαc hβc hαs hβs hα_s hβ_s hA hB
      exact ⟨ls, hls, fun lam hlam ↦ let ⟨z, hz, hnc⟩ := hex lam hlam; ⟨z, hz.1, hnc⟩⟩
    · obtain ⟨_, t0, t1, t2, t3, βᵢ, αᵢ, ht0, htp, htl, hβc, hαc, hβs, hαs, hβ_s, hα_s, hB, hA,
        _⟩ := hAsBA
      obtain ⟨ls, hls, hex⟩ := exists_T_periodic_coexistenceState_asymmBA (by omega) hw t0 t1 t2 t3
        βᵢ αᵢ ht0 htp htl hβc hαc hβs hαs hβ_s hα_s hB hA
      exact ⟨ls, hls, fun lam hlam ↦ let ⟨z, hz, hnc⟩ := hex lam hlam; ⟨z, hz.1, hnc⟩⟩

private lemma exists_minPeriod_two_of_conj {T lam : ℝ} (hlam : 0 < lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (hα_pos : 0 < ∫ s in 0..T, α s)
    (hβ_pos : 0 < ∫ s in 0..T, β s) (S Sinv G : ℝ × ℝ → ℝ × ℝ)
    (hS_pos : ∀ {q}, 0 < q.1 ∧ 0 < q.2 → 0 < (S q).1 ∧ 0 < (S q).2)
    (hS_inv : ∀ q, Sinv (S q) = q) (hS_one : ∀ {q}, S q = (1, 1) → q = (1, 1))
    (hG_pos : ∀ {q}, 0 < q.1 ∧ 0 < q.2 → 0 < (G q).1 ∧ 0 < (G q).2)
    (hP_eq : ∀ {p}, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = S (G (Sinv p)))
    (hG_fix1 : ∀ {q}, 0 < q.1 ∧ 0 < q.2 → G q = q → q = (1, 1))
    {q : ℝ × ℝ} (hq_pos : 0 < q.1 ∧ 0 < q.2) (hq_ne : q ≠ (1, 1)) (hq_sq : G^[2] q = q) :
    ∃ z : ℝ → ℝ × ℝ, IsNontrivialCoexistenceState (((2 : ℕ) : ℝ) * T) lam α β z ∧
      HasMinimalPeriodMultiple 2 T z := by
  let p : ℝ × ℝ := S q; have hp : 0 < p.1 ∧ 0 < p.2 := hS_pos hq_pos
  have hP2 : (volterraPoincareMap T lam α β)^[2] p = p := by
    simp only [iterate_succ_apply', iterate_zero, id_eq]
    rw [hP_eq hp, show Sinv p = q from hS_inv q, hP_eq (hS_pos (hG_pos hq_pos)), hS_inv]
    simpa [iterate_succ_apply', iterate_zero, id_eq] using congrArg S hq_sq
  let z : ℝ → ℝ × ℝ := fun t ↦ volterraFlow lam α β 0 t p
  have hz_coex : IsCoexistenceState (((2 : ℕ) : ℝ) * T) lam α β z :=
    (isCoexistenceState_volterraFlow_iff_iterate_eq hlam.le hw (by omega) hp).mpr hP2
  have hz_nt : IsNontrivialCoexistenceState (((2 : ℕ) : ℝ) * T) lam α β z :=
    ⟨hz_coex, by simpa [z, volterraFlow_init lam α β 0 hp] using mt hS_one hq_ne⟩
  refine ⟨z, hz_nt, by omega, isNonconstantSol_of_nontrivialCoexistence hlam hα_pos hβ_pos hz_nt,
    hz_coex.1.1, fun d hd1 hd2 hper ↦ ?_⟩
  have hd_eq : d = 1 := by omega
  subst hd_eq
  have hP1 : volterraPoincareMap T lam α β p = p := by
    simpa using (isCoexistenceState_volterraFlow_iff_iterate_eq hlam.le hw le_rfl hp).mp
      ⟨⟨hper, hz_coex.1.2⟩, hz_coex.2⟩
  rw [hP_eq hp, show Sinv p = q from hS_inv q] at hP1
  exact hq_ne (hG_fix1 hq_pos (by have := congrArg Sinv hP1; rwa [hS_inv, hS_inv] at this))

private lemma exists_minPeriod_two_of_twoT_ncard {T lam : ℝ} (hlam : 0 < lam) {α β : ℝ → ℝ}
    (hα_pos : 0 < ∫ s in 0..T, α s) (hβ_pos : 0 < ∫ s in 0..T, β s)
    (hnc : {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z}.ncard = 2)
    (huniq : ∀ z, IsCoexistenceState T lam α β z → ∀ t, z t = (1, 1)) :
    ∃ z : ℝ → ℝ × ℝ, IsNontrivialCoexistenceState (((2 : ℕ) : ℝ) * T) lam α β z ∧
      HasMinimalPeriodMultiple 2 T z := by
  obtain ⟨z, _, _, hpair⟩ := Set.ncard_eq_two.mp hnc
  have hz : z ∈ {w : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β w} :=
    hpair ▸ Or.inl rfl
  have hz' : IsNontrivialCoexistenceState (((2 : ℕ) : ℝ) * T) lam α β z := by simpa using hz
  refine ⟨z, hz', by omega, isNonconstantSol_of_nontrivialCoexistence hlam hα_pos hβ_pos hz',
    hz'.1.1.1, fun d hd1 hd2 hper ↦ ?_⟩
  have hd_eq : d = 1 := by omega
  subst hd_eq
  exact hz.2 (huniq z ⟨⟨by simpa using hper, hz.1.1.2⟩, hz.1.2⟩ 0)

/-- Existence of minimal-period `nT`-subharmonics (`n ≥ 2`) for every `λ > 2 / M` under any
symmetric equal-mass alternating configuration (`2 ≤ k + ℓ`, `|k - ℓ| ≤ 1`). -/
theorem exists_minimalPeriod_subharmonic_of_symmetric {T M : ℝ} {α β : ℝ → ℝ} {k ℓ : ℕ}
    (hsym : SymmetricDegenerateAltConfig T α β k ℓ M) :
    ∀ lam > 2 / M, ∀ n : ℕ, 2 ≤ n → ∃ z : ℝ → ℝ × ℝ,
      IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ HasMinimalPeriodMultiple n T z := by
  obtain ⟨hw, hM, hbr⟩ := hsym; intro lam hlam n hn
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hM) hlam
  have hlam_sqrt : 2 / √(M * M) < lam := by rwa [sqrt_mul_self hM.le]
  rcases hbr with ⟨rfl, hAB | hBA⟩ | ⟨rfl, hAsAB⟩ | ⟨rfl, hAsBA⟩
  · by_cases hnk : 2 < n * k
    · obtain ⟨hk1, t0, t1, t2, t3, αᵢ, βᵢ, ht, hlink, hαc, hβc, hαs, hβs, hα_s, hβ_s, _, _,
        hAeq, hBeq⟩ := hAB
      obtain ⟨S, hSc, hSm⟩ := theorem2_4_AB (by omega) hnk hw
        ⟨hk1, fun i ↦ ⟨hαc i, hβc i⟩, altHumpDecomp_nonneg hw.alpha_nonneg hw.beta_nonneg ht hlink
          hαs hβs hα_s hβ_s, fun t htI ↦ ⟨hαs t htI, hβs t htI⟩, ht,
          fun i hi ↦ hlink i.1 hi, hα_s, hβ_s⟩ hM hAeq hBeq hlam
      obtain ⟨z, hzS⟩ := Finset.card_pos.mp (hSc.symm ▸ Nat.totient_pos.mpr (by positivity))
      exact ⟨z, (hSm z hzS).1, (hSm z hzS).2.1⟩
    · have hk1 : 1 ≤ k := hAB.1; have hn2 : n = 2 := by nlinarith
      have hk_eq : k = 1 := by nlinarith
      subst hn2; subst hk_eq
      obtain ⟨t0, t1, t2, t3, ht, hαs, hβs, hA0, hB0, hAeq, hBeq⟩ := single_hump_extract hw.1.le hAB
      exact exists_minPeriod_two_of_twoT_ncard hlam_pos hA0 hB0
        (singleHumpAB_twoT_ncard hw ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 hαs hβs hA0 hB0
          (by simpa only [show ∫ s in 0..T, α s = M from hAeq 0,
            show ∫ s in 0..T, β s = M from hBeq 0] using hlam_sqrt)).2
        fun _ hz ↦ (singleHumpAB_unique_T_periodic hlam_pos hw ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
          ht.2.2.2.2 hαs hβs hA0 hB0).mp hz
  · by_cases hnk : 2 < n * k
    · obtain ⟨hk1, t0, t1, t2, t3, βᵢ, αᵢ, ht, hlink, hβc, hαc, hβs, hαs, hβ_s, hα_s, _, _,
        hBeq, hAeq⟩ := hBA
      have hnn := altHumpDecomp_nonneg hw.beta_nonneg hw.alpha_nonneg ht hlink hβs hαs hβ_s hα_s
      obtain ⟨S, hSc, hSm⟩ := theorem2_4_BA (by omega) hnk hw
        ⟨hk1, fun i ↦ ⟨hαc i, hβc i⟩, fun i t htI ↦ ⟨(hnn i t htI).2, (hnn i t htI).1⟩,
          fun t htI ↦ ⟨hαs t htI, hβs t htI⟩, ht, fun i hi ↦ hlink i.1 hi, hβ_s, hα_s⟩
        hM hAeq hBeq hlam
      obtain ⟨z, hzS⟩ := Finset.card_pos.mp (hSc.symm ▸ Nat.totient_pos.mpr (by positivity))
      exact ⟨z, (hSm z hzS).1, (hSm z hzS).2.1⟩
    · have hk1 : 1 ≤ k := hBA.1; have hn2 : n = 2 := by nlinarith
      have hk_eq : k = 1 := by nlinarith
      subst hn2; subst hk_eq
      obtain ⟨t0, t1, t2, t3, ht, hβs, hαs, hB0, hA0, hBeq, hAeq⟩ := single_hump_extract hw.1.le hBA
      exact exists_minPeriod_two_of_twoT_ncard hlam_pos hA0 hB0
        (singleHumpBA_twoT_ncard hw ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 hβs hαs hA0 hB0
          (by simpa only [show ∫ s in 0..T, α s = M from hAeq 0,
            show ∫ s in 0..T, β s = M from hBeq 0] using hlam_sqrt)).2
        fun _ hz ↦ (singleHumpBA_unique_T_periodic hlam_pos hw ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
          ht.2.2.2.2 hβs hαs hA0 hB0).mp hz
  · obtain ⟨hℓ1, t0, t1, t2, t3, αᵢ, βᵢ, ht0, htp, htl, hαc, hβc, hαs, hβs, hα_s, hβ_s, hA, hB,
      hsum0, hAeq, hBeq⟩ := hAsAB
    have hM_eq : ∫ s in 0..T, (αᵢ 0 s + αᵢ (Fin.last ℓ) s) = M := by
      rw [intervalIntegral.integral_add ((hαc 0).intervalIntegrable_of_Icc hw.1.le)
        ((hαc (Fin.last ℓ)).intervalIntegrable_of_Icc hw.1.le), hsum0]
    by_cases hnℓ : 2 < n * ℓ
    · obtain ⟨S, hSc, hSm⟩ := theorem2_5_minimalPeriod_AB (by omega) hℓ1 hnℓ hw t0 t1 t2 t3 αᵢ βᵢ
        ht0 htp htl hαc hβc hαs hβs hα_s hβ_s (hM_eq ▸ hM) (fun i hi ↦ (hAeq i hi).trans hM_eq.symm)
        (fun j ↦ (hBeq j).trans hM_eq.symm) (hM_eq ▸ hlam)
      obtain ⟨z, hzS⟩ := Finset.card_pos.mp (hSc.symm ▸ Nat.totient_pos.mpr (by positivity))
      exact ⟨z, hSm z hzS⟩
    · have hn2 : n = 2 := by nlinarith
      have hℓ_eq : ℓ = 1 := by nlinarith
      subst hn2; subst hℓ_eq
      obtain ⟨q, _, _, hpair⟩ :=
        Set.ncard_eq_two.mp (ncard_singleHumpMapAB_sq_fixed hM hM hlam_sqrt)
      have hqm : q ∈ {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ p ≠ (1, 1) ∧
          (singleHumpMapAB lam M M)^[2] p = p} := hpair ▸ Or.inl rfl
      let Alast : ℝ := ∫ s in 0..T, αᵢ (Fin.last 1) s
      exact exists_minPeriod_two_of_conj hlam_pos hw
        (integral_pos_of_fin_sum hw.1.le (by omega) hαc hαs hA)
        (integral_pos_of_fin_sum hw.1.le le_rfl hβc hβs hB)
        (alphaShear lam Alast) (alphaShear (-lam) Alast) (singleHumpMapAB lam M M)
        (fun h ↦ ⟨mul_pos h.1 (exp_pos _), h.2⟩) (alphaShear_inv lam Alast)
        (alphaShear_eq_one_iff lam Alast).mp
        (fun h ↦ (bijOn_singleHumpMapAB_posQuadrant lam M M).mapsTo h)
        (fun {p} hp ↦ by
          rw [volterraPoincareMap_eq_asymmAB_conj hlam_pos.le hw le_rfl t0 t1 t2 t3 αᵢ βᵢ ht0 htp
            htl hαc hβc hαs hβs hα_s hβ_s hp, humpChainAB_one]
          simp only [Fin.val_zero, ↓reduceIte, hsum0, hBeq 0, Alast])
        (fun hq ↦ (singleHumpMapAB_fixed_iff hlam_pos.ne' hM.ne' hM.ne' hq).mp)
        hqm.1 hqm.2.1 hqm.2.2
  · obtain ⟨hk1, t0, t1, t2, t3, βᵢ, αᵢ, ht0, htp, htl, hβc, hαc, hβs, hαs, hβ_s, hα_s, hB, hA,
      hsum0, hBeq, hAeq⟩ := hAsBA
    have hM_eq : ∫ s in 0..T, (βᵢ 0 s + βᵢ (Fin.last k) s) = M := by
      rw [intervalIntegral.integral_add ((hβc 0).intervalIntegrable_of_Icc hw.1.le)
        ((hβc (Fin.last k)).intervalIntegrable_of_Icc hw.1.le), hsum0]
    by_cases hnk : 2 < n * k
    · obtain ⟨S, hSc, hSm⟩ := theorem2_5_minimalPeriod_BA (by omega) hk1 hnk hw t0 t1 t2 t3 βᵢ αᵢ
        ht0 htp htl hβc hαc hβs hαs hβ_s hα_s (hM_eq ▸ hM) (fun j hj ↦ (hBeq j hj).trans hM_eq.symm)
        (fun i ↦ (hAeq i).trans hM_eq.symm) (hM_eq ▸ hlam)
      obtain ⟨z, hzS⟩ := Finset.card_pos.mp (hSc.symm ▸ Nat.totient_pos.mpr (by positivity))
      exact ⟨z, hSm z hzS⟩
    · have hn2 : n = 2 := by nlinarith
      have hk_eq : k = 1 := by nlinarith
      subst hn2; subst hk_eq
      obtain ⟨q, _, _, hpair⟩ :=
        Set.ncard_eq_two.mp (ncard_singleHumpMapBA_sq_fixed hM hM hlam_sqrt)
      have hqm : q ∈ {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ p ≠ (1, 1) ∧
          (singleHumpMapBA lam M M)^[2] p = p} := hpair ▸ Or.inl rfl
      let Blast : ℝ := ∫ s in 0..T, βᵢ (Fin.last 1) s
      exact exists_minPeriod_two_of_conj hlam_pos hw
        (integral_pos_of_fin_sum hw.1.le le_rfl hαc hαs hA)
        (integral_pos_of_fin_sum hw.1.le (by omega) hβc hβs hB)
        (betaShear lam Blast) (betaShear (-lam) Blast) (singleHumpMapBA lam M M)
        (fun h ↦ ⟨h.1, mul_pos h.2 (exp_pos _)⟩) (betaShear_inv lam Blast)
        (betaShear_eq_one_iff lam Blast).mp
        (fun h ↦ (bijOn_singleHumpMapBA_posQuadrant lam M M).mapsTo h)
        (fun {p} hp ↦ by
          rw [volterraPoincareMap_eq_asymmBA_conj hlam_pos.le hw le_rfl t0 t1 t2 t3 βᵢ αᵢ ht0 htp
            htl hβc hαc hβs hαs hβ_s hα_s hp, humpChainBA_one]
          simp only [Fin.val_zero, ↓reduceIte, hsum0, hAeq 0, Blast])
        (fun hq ↦ (singleHumpMapBA_fixed_iff hlam_pos.ne' hM.ne' hM.ne' hq).mp)
        hqm.1 hqm.2.1 hqm.2.2

/-- Nonexistence of minimal-period `nT`-subharmonics (`n ≥ 2`) for any `λ > 0` whenever
`k + ℓ ≤ 1`. -/
theorem no_minimalPeriod_subharmonic_of_sum_le_one {T : ℝ} {α β : ℝ → ℝ} {k ℓ : ℕ}
    (hcfg : DegenerateAltConfig T α β k ℓ) (hle : k + ℓ ≤ 1) :
    ∀ lam > 0, ∀ n : ℕ, 2 ≤ n → ¬ ∃ z : ℝ → ℝ × ℝ,
      IsCoexistenceState ((n : ℝ) * T) lam α β z ∧ HasMinimalPeriodMultiple n T z := by
  obtain ⟨hw, hbr⟩ := hcfg; intro lam _ n hn ⟨z, hz, hmp⟩
  have h0 : (∀ t ∈ Icc 0 T, β t = 0) ∨ (∀ t ∈ Icc 0 T, α t = 0) := by
    rcases hbr with ⟨_, _, _, hβ0⟩ | ⟨_, _, _, hβ0⟩ | ⟨_, _, hα0, _⟩ |
      ⟨rfl, hAB | hBA⟩ | ⟨rfl, hAsAB⟩ | ⟨rfl, hAsBA⟩
    · exact Or.inl hβ0
    · exact Or.inl hβ0
    · exact Or.inr hα0
    · exact (by have := hAB.1; omega)
    · exact (by have := hBA.1; omega)
    · exact (by have := hAsAB.1; omega)
    · exact (by have := hAsBA.1; omega)
  exact lemma2_2_i_nonconstant (by omega) hw h0 hz hmp.2.1

/-- Theorem 2.6 (`\label{th2.6}`, part 2): across all alternating disjoint-support configurations
with `|k - ℓ| ≤ 1` satisfying the equal-mass condition `SymmMassCond T α β k ℓ M` (`0 < M`), the
system admits minimal-period `nT`-subharmonics for every `λ > 2 / M` and every `n ≥ 2` if and only
if `k + ℓ ≥ 2`. -/
theorem theorem2_6_subharmonics_iff {T M : ℝ} {α β : ℝ → ℝ} {k ℓ : ℕ}
    (hcfg : DegenerateAltConfig T α β k ℓ) (hsym : SymmMassCond T α β k ℓ M) :
    (∀ lam > 2 / M, ∀ n : ℕ, 2 ≤ n → ∃ z : ℝ → ℝ × ℝ,
      IsNontrivialCoexistenceState ((n : ℝ) * T) lam α β z ∧ HasMinimalPeriodMultiple n T z) ↔
    2 ≤ k + ℓ := by
  refine ⟨fun hex ↦ ?_, fun hge ↦ exists_minimalPeriod_subharmonic_of_symmetric (hsym.2 hge)⟩
  by_contra hlt; push Not at hlt
  have hlam_pos : 0 < 2 / M + 1 := by linarith [div_pos two_pos hsym.1]
  obtain ⟨z, hz, hmp⟩ := hex (2 / M + 1) (by linarith) 2 le_rfl
  exact no_minimalPeriod_subharmonic_of_sum_le_one hcfg (by omega) (2 / M + 1) hlam_pos 2 le_rfl
    ⟨z, hz.1, hmp⟩

/-- Unconditional intended-domain non-vacuity witness for Theorem 2.6 and
Theorem 2.3/2.4 (`\label{th2.3}`–`\label{th2.4}`): explicit continuous `1`-periodic weights
`(α, β)` with `k = ℓ = 2` alternating positive humps of equal mass `M > 0`, simultaneously
inhabiting `DegenerateAltConfig`, `SymmetricDegenerateAltConfig`, and `SymmMassCond`. -/
theorem symmetricDegenerateAltConfig_nonvacuous_witness :
    ∃ (T : ℝ) (α β : ℝ → ℝ) (M : ℝ), 0 < M ∧
      DegenerateAltConfig T α β 2 2 ∧
      SymmetricDegenerateAltConfig T α β 2 2 M ∧
      SymmMassCond T α β 2 2 M := by
  let α : ℝ → ℝ := fun t ↦ max 0 (sin (4 * π * t))
  let β : ℝ → ℝ := fun t ↦ max 0 (-sin (4 * π * t))
  have hα_c : Continuous α :=
    continuous_const.max (continuous_sin.comp (continuous_const.mul continuous_id))
  have hβ_c : Continuous β :=
    continuous_const.max (continuous_sin.comp (continuous_const.mul continuous_id)).neg
  have hsin_per : ∀ t, sin (4 * π * (t + 1)) = sin (4 * π * t) := fun t ↦ by
    rw [show 4 * π * (t + 1) = 4 * π * t + 2 * π + 2 * π by ring, sin_add_two_pi, sin_add_two_pi]
  have hw : AdmissibleWeights 1 α β := ⟨zero_lt_one, hα_c, hβ_c,
    fun t ↦ by dsimp [α]; rw [hsin_per], fun t ↦ by dsimp [β]; rw [hsin_per],
    fun _ ↦ ⟨le_max_left _ _, le_max_left _ _⟩⟩
  let t0 : Fin 2 → ℝ := fun i ↦ (i : ℝ) / 2
  let t1 : Fin 2 → ℝ := fun i ↦ (i : ℝ) / 2 + 1 / 4
  let t2 : Fin 2 → ℝ := fun i ↦ (i : ℝ) / 2 + 1 / 4
  let t3 : Fin 2 → ℝ := fun i ↦ (i : ℝ) / 2 + 1 / 2
  let w₀ᵢ : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then (if t ≤ 1 / 2 then α t else 0)
    else (if 1 / 2 ≤ t then α t else 0)
  let w₁ᵢ : Fin 2 → ℝ → ℝ := fun j t ↦ if j = 0 then (if t ≤ 1 / 2 then β t else 0)
    else (if 1 / 2 ≤ t then β t else 0)
  have hα0 : ∀ k : ℕ, α ((k : ℝ) / 4) = 0 := fun k ↦ by
    dsimp [α]; rw [show 4 * π * ((k : ℝ) / 4) = (k : ℝ) * π by ring, sin_nat_mul_pi, max_self]
  have hβ0 : ∀ k : ℕ, β ((k : ℝ) / 4) = 0 := fun k ↦ by
    dsimp [β]
    rw [show 4 * π * ((k : ℝ) / 4) = (k : ℝ) * π by ring, sin_nat_mul_pi, neg_zero, max_self]
  have hα0_2 : α (1 / 2) = 0 := by have h := hα0 2; norm_num at h; exact h
  have hβ0_2 : β (1 / 2) = 0 := by have h := hβ0 2; norm_num at h; exact h
  have hw₀_c : ∀ i, Continuous (w₀ᵢ i) := fun i ↦ by
    fin_cases i <;> dsimp [w₀ᵢ]
    · exact hα_c.if_le continuous_const continuous_id continuous_const
        (fun _ ht ↦ by rw [ht, hα0_2])
    · exact hα_c.if_le continuous_const continuous_const continuous_id
        (fun _ ht ↦ by rw [← ht, hα0_2])
  have hw₁_c : ∀ j, Continuous (w₁ᵢ j) := fun j ↦ by
    fin_cases j <;> dsimp [w₁ᵢ]
    · exact hβ_c.if_le continuous_const continuous_id continuous_const
        (fun _ ht ↦ by rw [ht, hβ0_2])
    · exact hβ_c.if_le continuous_const continuous_const continuous_id
        (fun _ ht ↦ by rw [← ht, hβ0_2])
  have hα_mid : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), α t = 0 := fun t ht ↦ by
    dsimp [α]; rw [max_eq_left_iff]; have h := sin_sub_pi (4 * π * t)
    have hge : 0 ≤ sin (4 * π * t - π) :=
      sin_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩
    linarith
  have hα_end : ∀ t ∈ Icc (3 / 4 : ℝ) 1, α t = 0 := fun t ht ↦ by
    dsimp [α]; rw [max_eq_left_iff]
    have h1 := sin_sub_two_pi (4 * π * t); have h2 := sin_sub_pi (4 * π * t - 2 * π)
    have hge : 0 ≤ sin (4 * π * t - 2 * π - π) :=
      sin_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩
    linarith
  have hβ_beg : ∀ t ∈ Icc (0 : ℝ) (1 / 4), β t = 0 := fun t ht ↦ by
    dsimp [β]; rw [max_eq_left_iff, neg_nonpos]
    exact sin_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩
  have hβ_mid : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), β t = 0 := fun t ht ↦ by
    dsimp [β]; rw [max_eq_left_iff, neg_nonpos, ← sin_sub_two_pi]
    exact sin_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩
  have hsum_α : ∀ t ∈ Icc (0 : ℝ) 1, α t = ∑ i : Fin 2, w₀ᵢ i t := fun t _ ↦ by
    rw [Fin.sum_univ_two]; dsimp [w₀ᵢ]
    split_ifs with h1 h2
    · obtain rfl := le_antisymm h1 h2; rw [hα0_2]; ring
    · ring
    · ring
    · exfalso; linarith
  have hsum_β : ∀ t ∈ Icc (0 : ℝ) 1, β t = ∑ j : Fin 2, w₁ᵢ j t := fun t _ ↦ by
    rw [Fin.sum_univ_two]; dsimp [w₁ᵢ]
    split_ifs with h1 h2
    · obtain rfl := le_antisymm h1 h2; rw [hβ0_2]; ring
    · ring
    · ring
    · exfalso; linarith
  have hw₀_supp : ∀ i : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (t0 i) (t1 i) → w₀ᵢ i t = 0 :=
    fun i t ht hnot ↦ by
      fin_cases i <;> dsimp [w₀ᵢ, t0, t1] at hnot ⊢ <;> push_cast at hnot <;> norm_num at hnot
      · split_ifs with hle
        · exact hα_mid t ⟨by linarith [hnot ht.1], hle⟩
        · rfl
      · split_ifs with hge
        · exact hα_end t ⟨by linarith [hnot hge], ht.2⟩
        · rfl
  have hw₁_supp : ∀ j : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (t2 j) (t3 j) → w₁ᵢ j t = 0 :=
    fun j t ht hnot ↦ by
      fin_cases j <;> dsimp [w₁ᵢ, t2, t3] at hnot ⊢ <;> push_cast at hnot <;> norm_num at hnot
      · split_ifs with hle
        · exact hβ_beg t ⟨ht.1, by by_contra hgt; linarith [hnot (le_of_not_ge hgt), hle]⟩
        · rfl
      · split_ifs with hge
        · exact hβ_mid t ⟨hge, by by_contra hgt; linarith [hnot (le_of_not_ge hgt), ht.2]⟩
        · rfl
  let M : ℝ := ∫ s in (0 : ℝ)..1, w₀ᵢ 0 s
  have hM_pos : 0 < M := by
    refine intervalIntegral.integral_pos zero_lt_one
      (hw₀_c 0).continuousOn
      (fun s _ ↦ by dsimp [w₀ᵢ]; split_ifs <;> [exact le_max_left _ _; exact le_rfl])
      ⟨(1 / 8 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [w₀ᵢ, α]; split_ifs with h
    · rw [show 4 * π * (1 / 8 : ℝ) = π / 2 by ring, sin_pi_div_two]; norm_num
    · exfalso; apply h; norm_num
  have hA1 : (∫ s in (0 : ℝ)..1, w₀ᵢ 1 s) = M := by
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
      ((hw₀_c 1).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 2))
      ((hw₀_c 1).intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) 1)).symm
    have hsp0 := (intervalIntegral.integral_add_adjacent_intervals
      ((hw₀_c 0).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 2))
      ((hw₀_c 0).intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) 1)).symm
    have hz1 : (∫ s in (0 : ℝ)..(1 / 2), w₀ᵢ 1 s) = 0 := by
      have hc : (∫ s in (0 : ℝ)..(1 / 2), w₀ᵢ 1 s) = ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
          dsimp [w₀ᵢ]; split_ifs with hle
          · obtain rfl := le_antisymm hs.2 hle; exact hα0_2
          · rfl
      simpa using hc
    have hz0 : (∫ s in (1 / 2 : ℝ)..1, w₀ᵢ 0 s) = 0 := by
      have hc : (∫ s in (1 / 2 : ℝ)..1, w₀ᵢ 0 s) = ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
          exact hw₀_supp 0 s ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
            (fun h ↦ by dsimp [t0, t1] at h; push_cast at h; norm_num at h; linarith [hs.1, h.2])
      simpa using hc
    have hshift : (∫ s in (1 / 2 : ℝ)..1, w₀ᵢ 1 s) = ∫ s in (0 : ℝ)..(1 / 2), w₀ᵢ 0 s := by
      have hc := intervalIntegral.integral_comp_add_right (w₀ᵢ 1) (1 / 2 : ℝ) (a := 0) (b := 1 / 2)
      rw [zero_add] at hc
      calc
        (∫ s in (1 / 2 : ℝ)..1, w₀ᵢ 1 s) = ∫ s in (0 : ℝ)..(1 / 2), w₀ᵢ 1 (s + 1 / 2) := by
          convert hc.symm using 2; norm_num
        _ = ∫ s in (0 : ℝ)..(1 / 2), w₀ᵢ 0 s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
          dsimp [w₀ᵢ, α]; split_ifs with h1 h2
          · rw [show 4 * π * (s + 1 / 2) = 4 * π * s + 2 * π by ring, sin_add_two_pi]
          · exfalso; norm_num at hs h1 h2; linarith [hs.1, hs.2]
          · exfalso; norm_num at hs h1; linarith [hs.1, hs.2]
          · rfl
    dsimp [M]; linarith
  have hB_eq : ∀ j : Fin 2, (∫ s in (0 : ℝ)..1, w₁ᵢ j s) = M := fun j ↦ by
    have hshift_all : (∫ s in (0 : ℝ)..1, β (s + 1 / 4)) = ∫ s in (0 : ℝ)..1, α s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [α, β]
      rw [show 4 * π * (s + 1 / 4) = 4 * π * s + π by ring, sin_add_pi, neg_neg]
    have hβ_tot : (∫ s in (0 : ℝ)..1, β s) = ∫ s in (0 : ℝ)..1, α s := by
      have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
        (hβ_c.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (3 / 4))
        (hβ_c.intervalIntegrable (μ := MeasureTheory.volume) (3 / 4 : ℝ) 1)).symm
      have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
        (hβ_c.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 4))
        (hβ_c.intervalIntegrable (μ := MeasureTheory.volume) (1 / 4 : ℝ) 1)).symm
      have hc1 := intervalIntegral.integral_comp_add_right β (1 / 4 : ℝ) (a := 0) (b := 3 / 4)
      rw [zero_add] at hc1
      have hpart1 : (∫ s in (0 : ℝ)..(3 / 4), β (s + 1 / 4)) = ∫ s in (1 / 4 : ℝ)..1, β s := by
        convert hc1 using 2; norm_num
      have hpart2 : (∫ s in (3 / 4 : ℝ)..1, β (s + 1 / 4)) = ∫ s in (0 : ℝ)..(1 / 4), β s := by
        have hper_eq : (∫ u in (3 / 4 : ℝ)..1, β (u + 1 / 4)) =
            ∫ u in (3 / 4 : ℝ)..1, β (u - 3 / 4) :=
          intervalIntegral.integral_congr fun u _ ↦ by
            dsimp [β]; rw [show 4 * π * (u + 1 / 4) = 4 * π * (u - 3 / 4 + 1) by ring, hsin_per]
        have hc2 := intervalIntegral.integral_comp_sub_right β (3 / 4 : ℝ) (a := 3 / 4) (b := 1)
        rw [hper_eq, hc2]
        norm_num
      have hsplit_shift := (intervalIntegral.integral_add_adjacent_intervals
        ((hβ_c.comp (continuous_id.add (continuous_const (y := (1 / 4 : ℝ))))).intervalIntegrable
          (μ := MeasureTheory.volume) (0 : ℝ) (3 / 4))
        ((hβ_c.comp (continuous_id.add (continuous_const (y := (1 / 4 : ℝ))))).intervalIntegrable
          (μ := MeasureTheory.volume) (3 / 4 : ℝ) 1)).symm
      dsimp only [Function.comp_apply, Pi.add_apply, id_eq] at hsplit_shift
      linarith
    have hB01 : (∫ s in (0 : ℝ)..1, w₁ᵢ 1 s) = ∫ s in (0 : ℝ)..1, w₁ᵢ 0 s := by
      have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
        ((hw₁_c 1).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 2))
        ((hw₁_c 1).intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) 1)).symm
      have hsp0 := (intervalIntegral.integral_add_adjacent_intervals
        ((hw₁_c 0).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 2))
        ((hw₁_c 0).intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) 1)).symm
      have hz1 : (∫ s in (0 : ℝ)..(1 / 2), w₁ᵢ 1 s) = 0 := by
        have hc : (∫ s in (0 : ℝ)..(1 / 2), w₁ᵢ 1 s) = ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
            exact hw₁_supp 1 s ⟨hs.1, hs.2.trans (by norm_num)⟩
              (fun h ↦ by dsimp [t2, t3] at h; push_cast at h; norm_num at h; linarith [hs.2, h.1])
        simpa using hc
      have hz0 : (∫ s in (1 / 2 : ℝ)..1, w₁ᵢ 0 s) = 0 := by
        have hc : (∫ s in (1 / 2 : ℝ)..1, w₁ᵢ 0 s) = ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
            dsimp [w₁ᵢ]; split_ifs with hle
            · obtain rfl := le_antisymm hle hs.1; exact hβ0_2
            · rfl
        simpa using hc
      have hsh : (∫ s in (1 / 2 : ℝ)..1, w₁ᵢ 1 s) = ∫ s in (0 : ℝ)..(1 / 2), w₁ᵢ 0 s := by
        have hc := intervalIntegral.integral_comp_add_right (w₁ᵢ 1) (1 / 2 : ℝ) (a := 0) (b :=
          1 / 2)
        rw [zero_add] at hc
        calc
          (∫ s in (1 / 2 : ℝ)..1, w₁ᵢ 1 s) = ∫ s in (0 : ℝ)..(1 / 2), w₁ᵢ 1 (s + 1 / 2) := by
            convert hc.symm using 2; norm_num
          _ = ∫ s in (0 : ℝ)..(1 / 2), w₁ᵢ 0 s := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
            dsimp [w₁ᵢ, β]; split_ifs with h1 h2
            · rw [show 4 * π * (s + 1 / 2) = 4 * π * s + 2 * π by ring, sin_add_two_pi]
            · exfalso; norm_num at hs h1 h2; linarith [hs.1, hs.2]
            · exfalso; norm_num at hs h1; linarith [hs.1, hs.2]
            · rfl
      linarith
    have hsum_int_α : (∫ s in (0 : ℝ)..1, α s) = M + M := by
      have hc : (∫ s in (0 : ℝ)..1, α s) = ∫ s in (0 : ℝ)..1, (w₀ᵢ 0 s + w₀ᵢ 1 s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs
          simpa [Fin.sum_univ_two] using hsum_α s hs
      rw [hc, intervalIntegral.integral_add ((hw₀_c 0).intervalIntegrable _ _)
        ((hw₀_c 1).intervalIntegrable _ _), hA1]
    have hsum_int_β : (∫ s in (0 : ℝ)..1, β s) =
        (∫ s in (0 : ℝ)..1, w₁ᵢ 0 s) + ∫ s in (0 : ℝ)..1, w₁ᵢ 1 s := by
      have hc : (∫ s in (0 : ℝ)..1, β s) = ∫ s in (0 : ℝ)..1, (w₁ᵢ 0 s + w₁ᵢ 1 s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs
          simpa [Fin.sum_univ_two] using hsum_β s hs
      rw [hc, intervalIntegral.integral_add ((hw₁_c 0).intervalIntegrable _ _)
        ((hw₁_c 1).intervalIntegrable _ _)]
    fin_cases j <;> dsimp <;> linarith
  have hA_eq : ∀ i : Fin 2, (∫ s in (0 : ℝ)..1, w₀ᵢ i s) = M := fun i ↦ by
    fin_cases i
    · rfl
    · exact hA1
  have halt : ∀ (P : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop),
      P (fun i ↦ ∫ s in (0 : ℝ)..1, w₀ᵢ i s) (fun j ↦ ∫ s in (0 : ℝ)..1, w₁ᵢ j s) →
      AltHumpDecomp 1 α β 2 P := fun P hP ↦
    ⟨by omega, t0, t1, t2, t3, w₀ᵢ, w₁ᵢ,
      fun i ↦ by fin_cases i <;> dsimp [t0, t1, t2, t3] <;> norm_num,
      fun i hi ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · dsimp [t0, t3]; norm_num
        · omega,
      fun i ↦ (hw₀_c i).continuousOn, fun j ↦ (hw₁_c j).continuousOn,
      hsum_α, hsum_β, hw₀_supp, hw₁_supp,
      fun i ↦ by rw [hA_eq i]; exact hM_pos, fun j ↦ by rw [hB_eq j]; exact hM_pos, hP⟩
  have hsym : SymmetricDegenerateAltConfig 1 α β 2 2 M :=
    ⟨hw, hM_pos, Or.inl ⟨rfl, Or.inl (halt _ ⟨hA_eq, hB_eq⟩)⟩⟩
  exact ⟨1, α, β, M, hM_pos, ⟨hw, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (halt _ trivial)⟩)))⟩,
    hsym, ⟨hM_pos, fun _ ↦ hsym⟩⟩

end Papers.arxiv_2212_11280
