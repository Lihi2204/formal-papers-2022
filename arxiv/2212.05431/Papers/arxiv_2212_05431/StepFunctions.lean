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

public import PaperLib.Analysis.Convex.HessianTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Step Functions on Half-Open Intervals and Annihilating Extensions

Step functions on half-open real intervals `[a, b)` and annihilating step extensions for
bounded measurable systems on `[0, 1)`:

1. **Step functions on `[a, b)`**: `IsStepFunOn`, equivalence `isStepFunOn_iff_sum_indicator`
   with finite linear combinations of half-open interval indicators, common monotone partition
   refinement `IsStepFunOn.commonPartition`, closure under `+`, `•`, `*`, coordinate clamping
   `IsStepFunOn.clamp`, domain rescaling `IsStepFunOn.rescale`, measurability, and integrability.
2. **Annihilating step extension**: `exists_stepExtension_annihilating`, extending
   bounded measurable functions `φ_k : [0, 1) → [A_k, B_k]` to `[0, 1 + μ)` via a step function
   on `[1, 1 + μ)` whose subinterval sign patterns annihilate all nonempty `S ∈ M`.

## Source correspondence

- Specification file: `main.tex`.
- Section 2: `IsStepFunOn`, `isStepFunOn_iff_sum_indicator`,
  `exists_stepExtension_annihilating`.

## Formalization Notes

None.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2212_05431

lemma ite_mem_pos {α β : Type*} {s : Set α} [DecidablePred (· ∈ s)] {x : α}
    (hx : x ∈ s) (a b : β) : (if x ∈ s then a else b) = a := by
  by_cases h : x ∈ s
  · simp [h]
  · exact absurd hx h

lemma ite_mem_neg {α β : Type*} {s : Set α} [DecidablePred (· ∈ s)] {x : α}
    (hx : x ∉ s) (a b : β) : (if x ∈ s then a else b) = b := by
  by_cases h : x ∈ s
  · exact absurd h hx
  · simp [h]

lemma bound_le_one_add_sum_max {n : ℕ} {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) {k : Fin n} {y : ℝ} (hy : y ∈ Set.Icc (A k) (B k)) :
    |y| ≤ 1 + ∑ i : Fin n, (max (-A i) (B i) + 1) := by
  have habs : |y| ≤ max (-A k) (B k) :=
    abs_le.mpr ⟨by linarith [hy.1, le_max_left (-A k) (B k)],
      hy.2.trans (le_max_right (-A k) (B k))⟩
  have hle : max (-A k) (B k) ≤ ∑ i : Fin n, (max (-A i) (B i) + 1) :=
    (le_add_of_nonneg_right zero_le_one).trans
      (Finset.single_le_sum (f := fun i : Fin n ↦ max (-A i) (B i) + 1)
        (fun i _ ↦ by linarith [(hAB i).2, le_max_right (-A i) (B i)]) (Finset.mem_univ k))
  linarith

lemma one_le_one_add_sum_max {n : ℕ} {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) :
    1 ≤ 1 + ∑ i : Fin n, (max (-A i) (B i) + 1) := by
  have hsum : 0 ≤ ∑ i : Fin n, (max (-A i) (B i) + 1) :=
    Finset.sum_nonneg fun i _ ↦ by linarith [(hAB i).2, le_max_right (-A i) (B i)]
  linarith

lemma prod_abs_le_pow {ι : Type*} (S : Finset ι) {f : ι → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ j ∈ S, |f j| ≤ R) :
    ∏ j ∈ S, |f j| ≤ R ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hR

lemma integrableOn_Ico_prod {n : ℕ} {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) (S : Finset (Fin n)) {h : Fin n → ℝ → ℝ}
    (hh_meas : ∀ k, Measurable (h k)) {b : ℝ}
    (hh_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) b, h k x ∈ Set.Icc (A k) (B k)) :
    IntegrableOn (fun x ↦ ∏ j ∈ S, h j x) (Set.Ico (0 : ℝ) b) := by
  let R : ℝ := 1 + ∑ i : Fin n, (max (-A i) (B i) + 1)
  have hR0 : 0 ≤ R := zero_le_one.trans (one_le_one_add_sum_max hAB)
  refine IntegrableOn.of_bound measure_Ico_lt_top
    (Finset.measurable_prod S fun j _ ↦ hh_meas j).aestronglyMeasurable (R ^ S.card) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact prod_abs_le_pow S hR0 fun j _ ↦ bound_le_one_add_sum_max hAB (hh_mem j x hx)

lemma setIntegral_const_mul_indicator_Ico {s t α β : ℝ}
    (hsub : Set.Ico α β ⊆ Set.Ico s t) (hαβ : α ≤ β) (c : ℝ) :
    ∫ x in Set.Ico s t, c * (Set.Ico α β).indicator 1 x = c * (β - α) := by
  rw [integral_const_mul, integral_indicator measurableSet_Ico]
  simp only [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ)]

/-! ### Step functions on half-open intervals `[a, b)` -/

/-- A real-valued function `f : ℝ → ℝ` is a step function on `[a, b)` if it vanishes outside
`[a, b)` and is constant on each half-open subinterval `[x_j, x_{j+1})` of a finite monotone
partition `a = x_0 ≤ x_1 ≤ ... ≤ x_m = b`. -/
def IsStepFunOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (x : Fin (m + 1) → ℝ) (v : Fin m → ℝ),
    x 0 = a ∧ x (Fin.last m) = b ∧ Monotone x ∧
    (∀ t ∉ Set.Ico a b, f t = 0) ∧
    ∀ j : Fin m, ∀ t ∈ Set.Ico (x j.castSucc) (x j.succ), f t = v j

/-- Definitional unfolding of `IsStepFunOn`. -/
theorem isStepFunOn_def {a b : ℝ} {f : ℝ → ℝ} :
    IsStepFunOn a b f ↔
      ∃ (m : ℕ) (x : Fin (m + 1) → ℝ) (v : Fin m → ℝ),
        x 0 = a ∧ x (Fin.last m) = b ∧ Monotone x ∧
        (∀ t ∉ Set.Ico a b, f t = 0) ∧
        ∀ j : Fin m, ∀ t ∈ Set.Ico (x j.castSucc) (x j.succ), f t = v j :=
  Iff.rfl

/-- Any step function on `[a, b)` forces `a ≤ b`. -/
theorem IsStepFunOn.le {a b : ℝ} {f : ℝ → ℝ} (hf : IsStepFunOn a b f) : a ≤ b := by
  rcases hf with ⟨m, x, _, h0, hlast, hmono, _, _⟩
  calc a = x 0 := h0.symm
    _ ≤ x (Fin.last m) := hmono (Fin.zero_le _)
    _ = b := hlast

/-- A step function on `[a, b)` vanishes outside `Set.Ico a b`. -/
theorem IsStepFunOn.eq_zero_of_notMem {a b : ℝ} {f : ℝ → ℝ} (hf : IsStepFunOn a b f) {t : ℝ}
    (ht : t ∉ Set.Ico a b) : f t = 0 := by
  rcases hf with ⟨_, _, _, _, _, _, hout, _⟩
  exact hout t ht

/-- The zero function is a step function on `[a, b)` whenever `a ≤ b`. -/
theorem isStepFunOn_zero {a b : ℝ} (hab : a ≤ b) : IsStepFunOn a b 0 := by
  refine ⟨1, ![a, b], ![0], rfl, rfl, ?_, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact le_rfl | exact hab | exact absurd hij (by decide)

/-- A scaled indicator function `t ↦ c * (Set.Ico α β).indicator 1 t` with `a ≤ α ≤ β ≤ b` is a
step function on `[a, b)`. -/
theorem isStepFunOn_indicator {a b α β : ℝ} (ha : a ≤ α) (hαβ : α ≤ β) (hb : β ≤ b) (c : ℝ) :
    IsStepFunOn a b (fun t ↦ c * (Set.Ico α β).indicator 1 t) := by
  let x : Fin 4 → ℝ := ![a, α, β, b]
  let v : Fin 3 → ℝ := ![0, c, 0]
  refine ⟨3, x, v, rfl, rfl, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [x]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro t ht
    have ht' : t ∉ Set.Ico α β := fun h ↦ ht ⟨ha.trans h.1, h.2.trans_le hb⟩
    simp [Set.indicator_of_notMem ht']
  · rintro ⟨_ | _ | _ | j, hj⟩ t ht
    · have ht' : t ∉ Set.Ico α β := fun h ↦ not_lt_of_ge h.1 ht.2
      simp [v, Set.indicator_of_notMem ht']
    · have ht' : t ∈ Set.Ico α β := ht
      simp [v, Set.indicator_of_mem ht']
    · have ht' : t ∉ Set.Ico α β := fun h ↦ not_lt_of_ge ht.1 h.2
      simp [v, Set.indicator_of_notMem ht']
    · omega

lemma exists_unique_subinterval {m : ℕ} {x : Fin (m + 1) → ℝ} (hmono : Monotone x)
    {t : ℝ} (ht : t ∈ Set.Ico (x 0) (x (Fin.last m))) :
    ∃! j : Fin m, t ∈ Set.Ico (x j.castSucc) (x j.succ) := by
  induction m with
  | zero =>
    exfalso
    exact not_lt_of_ge ht.1 ht.2
  | succ m ih =>
    by_cases htm : t < x (Fin.last m).castSucc
    · obtain ⟨j, hj, hj_uniq⟩ := ih (fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab))
        ⟨ht.1, htm⟩
      refine ⟨j.castSucc, hj, fun k hk ↦ ?_⟩
      cases k using Fin.lastCases with
      | last =>
        exfalso
        exact not_lt_of_ge hk.1 htm
      | cast k =>
        exact congrArg Fin.castSucc (hj_uniq k hk)
    · push Not at htm
      refine ⟨Fin.last m, ⟨htm, ht.2⟩, fun k hk ↦ ?_⟩
      cases k using Fin.lastCases with
      | last => rfl
      | cast k =>
        exfalso
        have hle : x k.castSucc.succ ≤ x (Fin.last m).castSucc :=
          hmono (Fin.le_iff_val_le_val.mpr k.2)
        have hk2 : t < x k.castSucc.succ := by simpa using hk.2
        exact not_lt_of_ge (hle.trans htm) hk2

lemma iUnion_Ico_partition {m : ℕ} {x : Fin (m + 1) → ℝ} (hmono : Monotone x) :
    (⋃ j : Fin m, Set.Ico (x j.castSucc) (x j.succ)) = Set.Ico (x 0) (x (Fin.last m)) := by
  ext t
  simp only [Set.mem_iUnion]
  refine ⟨?_, fun ht ↦ (exists_unique_subinterval hmono ht).exists⟩
  rintro ⟨j, hj⟩
  exact ⟨(hmono (Fin.zero_le _)).trans hj.1, hj.2.trans_le (hmono (Fin.le_last _))⟩

lemma subinterval_subset_Ico {a b : ℝ} {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx0 : x 0 = a) (hxlast : x (Fin.last m) = b) (hmono : Monotone x) (j : Fin m) :
    Set.Ico (x j.castSucc) (x j.succ) ⊆ Set.Ico a b := by
  intro s hs
  refine ⟨?_, ?_⟩
  · calc a = x 0 := hx0.symm
      _ ≤ x j.castSucc := hmono (Fin.zero_le _)
      _ ≤ s := hs.1
  · calc s < x j.succ := hs.2
      _ ≤ x (Fin.last m) := hmono (Fin.le_last _)
      _ = b := hxlast

lemma pairwiseDisjoint_Ico_partition {m : ℕ} {x : Fin (m + 1) → ℝ} (hmono : Monotone x) :
    Pairwise (Function.onFun Disjoint fun j : Fin m ↦ Set.Ico (x j.castSucc) (x j.succ)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro t hti htj
  have ht : t ∈ Set.Ico (x 0) (x (Fin.last m)) :=
    ⟨(hmono (Fin.zero_le _)).trans hti.1, hti.2.trans_le (hmono (Fin.le_last _))⟩
  exact hij ((exists_unique_subinterval hmono ht).unique hti htj)

private lemma exists_sorted_partition_of_finset {a b : ℝ} (P : Finset ℝ)
    (ha : a ∈ P) (hb : b ∈ P) (hP : ∀ p ∈ P, p ∈ Set.Icc a b) :
    ∃ (m : ℕ) (x : Fin (m + 1) → ℝ),
      x 0 = a ∧ x (Fin.last m) = b ∧ StrictMono x ∧
      (∀ r : Fin (m + 1), x r ∈ P) ∧
      (∀ p ∈ P, ∃ r : Fin (m + 1), x r = p) ∧
      (∀ j : Fin m, ∀ p ∈ P, p ∉ Set.Ioo (x j.castSucc) (x j.succ)) := by
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨a, ha⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e : Fin (m + 1) ≃o P := P.orderIsoOfFin hm
  let x : Fin (m + 1) → ℝ := fun r ↦ (e r).1
  have hx_strict : StrictMono x := fun i j hij ↦ e.strictMono hij
  have hx_mem : ∀ r, x r ∈ P := fun r ↦ (e r).2
  have hx_surj : ∀ p ∈ P, ∃ r : Fin (m + 1), x r = p := fun p hp ↦
    ⟨e.symm ⟨p, hp⟩, by simp [x]⟩
  have hx0 : x 0 = a := by
    apply le_antisymm
    · obtain ⟨r, hr⟩ := hx_surj a ha
      rw [← hr]
      exact hx_strict.monotone (Fin.zero_le r)
    · exact (hP (x 0) (hx_mem 0)).1
  have hxlast : x (Fin.last m) = b := by
    apply le_antisymm
    · exact (hP (x (Fin.last m)) (hx_mem (Fin.last m))).2
    · obtain ⟨r, hr⟩ := hx_surj b hb
      rw [← hr]
      exact hx_strict.monotone (Fin.le_last r)
  refine ⟨m, x, hx0, hxlast, hx_strict, hx_mem, hx_surj, ?_⟩
  intro j p hp hloo
  obtain ⟨r, rfl⟩ := hx_surj p hp
  have h1 : (j : ℕ) < (r : ℕ) := hx_strict.lt_iff_lt.mp hloo.1
  have h2 : (r : ℕ) < (j : ℕ) + 1 := hx_strict.lt_iff_lt.mp hloo.2
  omega

private lemma constant_on_refined_subinterval {a b : ℝ} {g : ℝ → ℝ}
    {P : Finset ℝ} {m : ℕ} {x : Fin (m + 1) → ℝ} (hx0 : x 0 = a) (hxlast : x (Fin.last m) = b)
    (hx_strict : StrictMono x)
    (hx_no_P : ∀ j : Fin m, ∀ p ∈ P, p ∉ Set.Ioo (x j.castSucc) (x j.succ))
    {m₀ : ℕ} {y : Fin (m₀ + 1) → ℝ} {w : Fin m₀ → ℝ}
    (hy0 : y 0 = a) (hylast : y (Fin.last m₀) = b) (hymono : Monotone y)
    (hy_in_P : ∀ r : Fin (m₀ + 1), y r ∈ P)
    (hw : ∀ r : Fin m₀, ∀ t ∈ Set.Ico (y r.castSucc) (y r.succ), g t = w r) :
    ∀ j : Fin m, ∃ c : ℝ, ∀ t ∈ Set.Ico (x j.castSucc) (x j.succ), g t = c := by
  intro j
  have hlt : x j.castSucc < x j.succ := hx_strict Fin.castSucc_lt_succ
  have hleft_mem : x j.castSucc ∈ Set.Ico (y 0) (y (Fin.last m₀)) := by
    rw [hy0, hylast]
    exact ⟨hx0 ▸ hx_strict.monotone (Fin.zero_le _),
      hlt.trans_le (hxlast ▸ hx_strict.monotone (Fin.le_last _))⟩
  obtain ⟨r, hr, _⟩ := exists_unique_subinterval hymono hleft_mem
  refine ⟨w r, fun t ht ↦ hw r t ⟨hr.1.trans ht.1, ?_⟩⟩
  refine ht.2.trans_le ?_
  by_contra hnot
  push Not at hnot
  exact hx_no_P j (y r.succ) (hy_in_P r.succ) ⟨hr.2, hnot⟩

/-- Given a finite family of step functions on `[a, b)` (with `a ≤ b`), there is a single monotone
partition of `[a, b)` on whose subintervals every function in the family is constant. -/
theorem IsStepFunOn.commonPartition {a b : ℝ} (hab : a ≤ b) {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ k, IsStepFunOn a b (f k)) :
    ∃ (m : ℕ) (x : Fin (m + 1) → ℝ) (v : Fin n → Fin m → ℝ),
      x 0 = a ∧ x (Fin.last m) = b ∧ Monotone x ∧
      ∀ k : Fin n, ∀ j : Fin m, ∀ t ∈ Set.Ico (x j.castSucc) (x j.succ), f k t = v k j := by
  choose m_k x_k v_k hx0_k hxlast_k hmono_k _ hval_k using hf
  let P : Finset ℝ :=
    insert a (insert b (Finset.univ.biUnion fun k : Fin n ↦ Finset.univ.image (x_k k)))
  have haP : a ∈ P := Finset.mem_insert_self _ _
  have hbP : b ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hP_sub : ∀ p ∈ P, p ∈ Set.Icc a b := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      true_and] at hp
    rcases hp with rfl | rfl | ⟨k, r, rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact ⟨hx0_k k ▸ hmono_k k (Fin.zero_le r), hxlast_k k ▸ hmono_k k (Fin.le_last r)⟩
  obtain ⟨m, x, hx0, hxlast, hx_strict, _, _, hx_no_P⟩ :=
    exists_sorted_partition_of_finset P haP hbP hP_sub
  have hconst : ∀ k : Fin n, ∀ j : Fin m,
      ∃ c : ℝ, ∀ t ∈ Set.Ico (x j.castSucc) (x j.succ), f k t = c := by
    intro k j
    refine constant_on_refined_subinterval hx0 hxlast hx_strict hx_no_P
      (hx0_k k) (hxlast_k k) (hmono_k k) ?_ (hval_k k) j
    intro r
    simp only [P, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      true_and]
    right; right
    exact ⟨k, r, rfl⟩
  choose v hv using hconst
  exact ⟨m, x, v, hx0, hxlast, hx_strict.monotone, hv⟩

/-- The sum of two step functions on `[a, b)` is a step function on `[a, b)`. -/
theorem IsStepFunOn.add {a b : ℝ} {f g : ℝ → ℝ} (hf : IsStepFunOn a b f)
    (hg : IsStepFunOn a b g) : IsStepFunOn a b (f + g) := by
  obtain ⟨m, x, v, hx0, hxlast, hmono, hval⟩ :=
    IsStepFunOn.commonPartition hf.le (f := ![f, g]) (fun k ↦ by fin_cases k <;> assumption)
  refine ⟨m, x, fun j ↦ v 0 j + v 1 j, hx0, hxlast, hmono, ?_, ?_⟩
  · intro t ht
    simp [hf.eq_zero_of_notMem ht, hg.eq_zero_of_notMem ht]
  · intro j t ht
    have hv0 : f t = v 0 j := hval 0 j t ht
    have hv1 : g t = v 1 j := hval 1 j t ht
    simp [hv0, hv1]

/-- A scalar multiple of a step function on `[a, b)` is a step function on `[a, b)`. -/
theorem IsStepFunOn.smul {a b : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : IsStepFunOn a b f) :
    IsStepFunOn a b (c • f) := by
  rcases hf with ⟨m, x, v, hx0, hxlast, hmono, hout, hval⟩
  refine ⟨m, x, fun j ↦ c * v j, hx0, hxlast, hmono, ?_, ?_⟩
  · intro t ht
    simp [hout t ht]
  · intro j t ht
    simp [hval j t ht]

/-- The difference of two step functions on `[a, b)` is a step function on `[a, b)`. -/
theorem IsStepFunOn.sub {a b : ℝ} {f g : ℝ → ℝ} (hf : IsStepFunOn a b f)
    (hg : IsStepFunOn a b g) : IsStepFunOn a b (f - g) := by
  rw [sub_eq_add_neg]
  simpa using hf.add (hg.smul (-1))

/-- The product of two step functions on `[a, b)` is a step function on `[a, b)`. -/
theorem IsStepFunOn.mul {a b : ℝ} {f g : ℝ → ℝ} (hf : IsStepFunOn a b f)
    (hg : IsStepFunOn a b g) : IsStepFunOn a b (f * g) := by
  obtain ⟨m, x, v, hx0, hxlast, hmono, hval⟩ :=
    IsStepFunOn.commonPartition hf.le (f := ![f, g]) (fun k ↦ by fin_cases k <;> assumption)
  refine ⟨m, x, fun j ↦ v 0 j * v 1 j, hx0, hxlast, hmono, ?_, ?_⟩
  · intro t ht
    simp [hf.eq_zero_of_notMem ht]
  · intro j t ht
    have hv0 : f t = v 0 j := hval 0 j t ht
    have hv1 : g t = v 1 j := hval 1 j t ht
    simp [hv0, hv1]

/-- Clamping a step function on `[a, b)` to `[A, B]` with `A ≤ 0 ≤ B` yields a step function on
`[a, b)`. -/
theorem IsStepFunOn.clamp {a b A B : ℝ} {f : ℝ → ℝ} (hf : IsStepFunOn a b f)
    (hA : A ≤ 0) (hB : 0 ≤ B) : IsStepFunOn a b (fun t ↦ max A (min B (f t))) := by
  rcases hf with ⟨m, x, v, hx0, hxlast, hmono, hout, hval⟩
  refine ⟨m, x, fun j ↦ max A (min B (v j)), hx0, hxlast, hmono, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [hout t ht, min_eq_right hB, max_eq_right hA]
  · intro j t ht
    dsimp only
    rw [hval j t ht]

/-- Step functions on `[a, b)` are precisely the functions vanishing outside `[a, b)` that can be
written as finite linear combinations of indicator functions of subintervals `[α_i, β_i) ⊆ [a, b)`.
-/
theorem isStepFunOn_iff_sum_indicator {a b : ℝ} {f : ℝ → ℝ} :
    IsStepFunOn a b f ↔
      a ≤ b ∧ ∃ (k : ℕ) (c α β : Fin k → ℝ),
        (∀ i, a ≤ α i ∧ α i ≤ β i ∧ β i ≤ b) ∧
        ∀ t, f t = ∑ i, c i * (Set.Ico (α i) (β i)).indicator 1 t := by
  constructor
  · intro hf
    have hab : a ≤ b := hf.le
    rcases hf with ⟨m, x, v, hx0, hxlast, hmono, hout, hval⟩
    refine ⟨hab, m, v, fun j ↦ x j.castSucc, fun j ↦ x j.succ, ?_, ?_⟩
    · intro j
      exact ⟨hx0 ▸ hmono (Fin.zero_le _), hmono (Fin.castSucc_le_succ j),
        hxlast ▸ hmono (Fin.le_last _)⟩
    · intro t
      by_cases ht : t ∈ Set.Ico a b
      · have ht' : t ∈ Set.Ico (x 0) (x (Fin.last m)) := by rwa [hx0, hxlast]
        obtain ⟨j₀, hj₀, hj₀_uniq⟩ := exists_unique_subinterval hmono ht'
        rw [hval j₀ t hj₀, Finset.sum_eq_single j₀]
        · simp [Set.indicator_of_mem hj₀]
        · intro j _ hne
          simp [Set.indicator_of_notMem (fun h ↦ hne (hj₀_uniq j h))]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      · rw [hout t ht]
        symm
        apply Finset.sum_eq_zero
        intro j _
        exact mul_eq_zero_of_right _
          (Set.indicator_of_notMem (fun h ↦ ht (subinterval_subset_Ico hx0 hxlast hmono j h)) 1)
  · rintro ⟨hab, k, c, α, β, hbounds, hsum⟩
    have hfun : f = fun t ↦ ∑ i : Fin k, c i * (Set.Ico (α i) (β i)).indicator 1 t :=
      funext hsum
    rw [hfun]
    clear hfun hsum f
    induction k with
    | zero =>
      convert isStepFunOn_zero hab using 1
      ext t
      simp
    | succ k ih =>
      have hsplit :
          (fun t ↦ ∑ i : Fin (k + 1), c i * (Set.Ico (α i) (β i)).indicator 1 t) =
            (fun t ↦ ∑ i : Fin k,
              c i.castSucc * (Set.Ico (α i.castSucc) (β i.castSucc)).indicator 1 t) +
            (fun t ↦
              c (Fin.last k) * (Set.Ico (α (Fin.last k)) (β (Fin.last k))).indicator 1 t) := by
        ext t
        rw [Pi.add_apply, Fin.sum_univ_castSucc]
      rw [hsplit]
      exact (ih (fun i ↦ c i.castSucc) (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc)
        (fun i ↦ hbounds i.castSucc)).add
        (isStepFunOn_indicator (hbounds (Fin.last k)).1 (hbounds (Fin.last k)).2.1
          (hbounds (Fin.last k)).2.2 (c (Fin.last k)))

/-- Every step function on `[a, b)` is Borel measurable. -/
theorem IsStepFunOn.measurable {a b : ℝ} {f : ℝ → ℝ} (hf : IsStepFunOn a b f) :
    Measurable f := by
  obtain ⟨_, k, c, α, β, _, hsum⟩ := isStepFunOn_iff_sum_indicator.mp hf
  have hfun : f = fun t ↦ ∑ i : Fin k, c i * (Set.Ico (α i) (β i)).indicator 1 t := funext hsum
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Ico)

/-- Every step function on `[a, b)` is integrable on any subset `s ⊆ ℝ`. -/
theorem IsStepFunOn.integrableOn {a b : ℝ} {f : ℝ → ℝ} (hf : IsStepFunOn a b f) (s : Set ℝ) :
    IntegrableOn f s := by
  obtain ⟨_, k, c, α, β, _, hsum⟩ := isStepFunOn_iff_sum_indicator.mp hf
  have hfun : f = fun t ↦ ∑ i : Fin k, c i * (Set.Ico (α i) (β i)).indicator 1 t := funext hsum
  rw [hfun]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).integrableOn
  refine Integrable.const_mul ?_ (c i)
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := measure_Ico_lt_top.ne)

/-- Integral formula for a step function on `[a, b)` over `Set.Ico a b`. -/
theorem IsStepFunOn.integral_Ico {a b : ℝ} {f : ℝ → ℝ} {m : ℕ} {x : Fin (m + 1) → ℝ}
    {v : Fin m → ℝ} (hx0 : x 0 = a) (hxlast : x (Fin.last m) = b) (hmono : Monotone x)
    (hval : ∀ j : Fin m, ∀ t ∈ Set.Ico (x j.castSucc) (x j.succ), f t = v j) :
    ∫ t in Set.Ico a b, f t = ∑ j : Fin m, v j * (x j.succ - x j.castSucc) := by
  have heq : Set.EqOn f
      (fun t ↦ ∑ j : Fin m, v j * (Set.Ico (x j.castSucc) (x j.succ)).indicator 1 t)
      (Set.Ico a b) := by
    intro t ht
    have ht' : t ∈ Set.Ico (x 0) (x (Fin.last m)) := by rwa [hx0, hxlast]
    obtain ⟨j₀, hj₀, hj₀_uniq⟩ := exists_unique_subinterval hmono ht'
    dsimp only
    rw [hval j₀ t hj₀, Finset.sum_eq_single j₀]
    · simp [Set.indicator_of_mem hj₀]
    · intro j _ hne
      simp [Set.indicator_of_notMem (fun h ↦ hne (hj₀_uniq j h))]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  rw [setIntegral_congr_fun measurableSet_Ico heq, integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact setIntegral_const_mul_indicator_Ico
      (subinterval_subset_Ico hx0 hxlast hmono j) (hmono (Fin.castSucc_le_succ j)) (v j)
  · intro j _
    refine (Integrable.integrableOn ?_).const_mul (v j)
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (hs := measure_Ico_lt_top.ne)

/-- Extending a step function on `[a', b')` by zero to a larger interval `[a, b)` preserves
`IsStepFunOn`. -/
theorem IsStepFunOn.extend_Ico {a a' b' b : ℝ} (ha : a ≤ a') (hb : b' ≤ b) {f : ℝ → ℝ}
    (hf : IsStepFunOn a' b' f) : IsStepFunOn a b f := by
  obtain ⟨ha'b', k, c, α, β, hbounds, hsum⟩ := isStepFunOn_iff_sum_indicator.mp hf
  exact isStepFunOn_iff_sum_indicator.mpr
    ⟨ha.trans (ha'b'.trans hb), k, c, α, β,
      fun i ↦ ⟨ha.trans (hbounds i).1, (hbounds i).2.1, (hbounds i).2.2.trans hb⟩, hsum⟩

/-- Finite sums of step functions on `[a, b)` (`a ≤ b`) are step functions on `[a, b)`. -/
theorem IsStepFunOn.finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ} (hab : a ≤ b)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IsStepFunOn a b (f i)) :
    IsStepFunOn a b (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert isStepFunOn_zero hab using 1
    ext t
    simp
  | insert i s hi ih =>
    have hfun : (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t := by
      ext t
      simp [Finset.sum_insert hi]
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Rescaling a step function from `[0, 1 + μ)` (`0 ≤ μ`) onto `[0, 1)` yields a step function on
`[0, 1)`. -/
theorem IsStepFunOn.rescale {μ : ℝ} (hμ : 0 ≤ μ) {f : ℝ → ℝ}
    (hf : IsStepFunOn 0 (1 + μ) f) :
    IsStepFunOn 0 1 (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then f ((1 + μ) * t) else 0) := by
  have hpos : 0 < 1 + μ := by linarith
  rcases hf with ⟨m, x, v, hx0, hxlast, hmono, _, hval⟩
  refine ⟨m, fun i ↦ x i / (1 + μ), v, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; simp [hx0]
  · dsimp only
    calc x (Fin.last m) / (1 + μ) = (1 + μ) / (1 + μ) := by rw [hxlast]
      _ = 1 := div_self hpos.ne'
  · intro i j hij
    exact div_le_div_of_nonneg_right (hmono hij) hpos.le
  · intro t ht
    dsimp only
    exact ite_mem_neg ht _ _
  · intro j t ht
    dsimp only at ht ⊢
    have hupper : x j.succ / (1 + μ) ≤ 1 := by
      rw [div_le_one hpos, ← hxlast]
      exact hmono (Fin.le_last _)
    have hsub : Set.Ico (x j.castSucc / (1 + μ)) (x j.succ / (1 + μ)) ⊆ Set.Ico (0 : ℝ) 1 := by
      intro s hs
      refine ⟨?_, hs.2.trans_le hupper⟩
      calc (0 : ℝ) = x 0 / (1 + μ) := by simp [hx0]
        _ ≤ x j.castSucc / (1 + μ) := div_le_div_of_nonneg_right (hmono (Fin.zero_le _)) hpos.le
        _ ≤ s := hs.1
    rw [ite_mem_pos (hsub ht)]
    apply hval j
    rw [Set.mem_Ico] at ht ⊢
    exact ⟨(div_le_iff₀' hpos).mp ht.1, (lt_div_iff₀' hpos).mp ht.2⟩

lemma integral_Ico_partition {a b : ℝ} {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx0 : x 0 = a) (hxlast : x (Fin.last m) = b) (hmono : Monotone x)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ico a b)) :
    ∫ t in Set.Ico a b, g t = ∑ j : Fin m, ∫ t in Set.Ico (x j.castSucc) (x j.succ), g t := by
  have hunion :
      (⋃ j ∈ (Finset.univ : Finset (Fin m)), Set.Ico (x j.castSucc) (x j.succ)) =
        Set.Ico a b := by
    simpa [hx0, hxlast] using iUnion_Ico_partition hmono
  rw [← hunion]
  refine integral_biUnion_finset Finset.univ
    (fun _ _ ↦ measurableSet_Ico)
    (fun i _ j _ hij ↦ pairwiseDisjoint_Ico_partition hmono hij)
    (fun j _ ↦ hg.mono_set (subinterval_subset_Ico hx0 hxlast hmono j))

lemma integral_Ico_mul_left {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ) :
    ∫ t in Set.Ico (0 : ℝ) 1, h (c * t) = c⁻¹ * ∫ u in Set.Ico (0 : ℝ) c, h u := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left h hc.ne', mul_zero, mul_one,
    intervalIntegral.integral_of_le hc.le, ← MeasureTheory.integral_Ico_eq_integral_Ioc,
    smul_eq_mul]

/-! ### Annihilating step extension on `[0, 1 + μ)` -/

private lemma xor_two_pow_lt {d m r : ℕ} (hm : m < d) (hr : r < 2 ^ d) :
    r ^^^ (1 <<< m) < 2 ^ d := by
  rw [Nat.one_shiftLeft]
  exact Nat.xor_lt_two_pow hr (Nat.pow_lt_pow_right (by omega) hm)

private lemma testBit_xor_one_shiftLeft_self (r m : ℕ) :
    (r ^^^ (1 <<< m)).testBit m = !r.testBit m := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  cases r.testBit m <;> simp

private lemma testBit_xor_one_shiftLeft_of_ne {r m k : ℕ} (hmk : m ≠ k) :
    (r ^^^ (1 <<< m)).testBit k = r.testBit k := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false hmk]
  cases r.testBit k <;> simp

private lemma xor_one_shiftLeft_involutive (m r : ℕ) :
    (r ^^^ (1 <<< m)) ^^^ (1 <<< m) = r := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma exists_singleSet_annihilating_block {n : ℕ} {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) (S : Finset (Fin n)) (hS : S.Nonempty)
    {p₀ p₁ : ℝ} (I_S : ℝ)
    (hlen : p₁ - p₀ = (∏ j ∈ S, (min (-A j) (B j))⁻¹) * |I_S|) :
    ∃ ψ : Fin n → ℝ → ℝ,
      (∀ k, IsStepFunOn p₀ p₁ (ψ k)) ∧
      (∀ k, ∀ x ∈ Set.Ico p₀ p₁, ψ k x ∈ Set.Icc (A k) (B k)) ∧
      (∫ x in Set.Ico p₀ p₁, ∏ j ∈ S, ψ j x = -I_S) ∧
      (∀ T : Finset (Fin n), T.Nonempty → T ≠ S → ∫ x in Set.Ico p₀ p₁, ∏ j ∈ T, ψ j x = 0) := by
  classical
  let C : Fin n → ℝ := fun k ↦ min (-A k) (B k)
  have hC_pos : ∀ k, 0 < C k := fun k ↦ lt_min (neg_pos.mpr (hAB k).1) (hAB k).2
  have hC_mem : ∀ k, -C k ∈ Set.Icc (A k) (B k) ∧ C k ∈ Set.Icc (A k) (B k) := by
    intro k
    have h0 : 0 ≤ C k := (hC_pos k).le
    have h1 : C k ≤ -A k := min_le_left _ _
    have h2 : C k ≤ B k := min_le_right _ _
    exact ⟨⟨by linarith, by linarith [(hAB k).2]⟩, ⟨by linarith [(hAB k).1], h2⟩⟩
  have hα_nonneg : 0 ≤ p₁ - p₀ := by
    rw [hlen]
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hC_pos j).le) (abs_nonneg I_S)
  have hp₀p₁ : p₀ ≤ p₁ := sub_nonneg.mp hα_nonneg
  let j₀ : Fin n := S.min' hS
  have hj₀ : j₀ ∈ S := Finset.min'_mem S hS
  let S' : Finset (Fin n) := S.erase j₀
  have hS_insert : insert j₀ S' = S := Finset.insert_erase hj₀
  have hj₀_notMem : j₀ ∉ S' := Finset.notMem_erase j₀ S
  let d : ℕ := S'.card
  let K : ℕ := 2 ^ d
  have hK_pos : 0 < K := Nat.two_pow_pos d
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  let e' : Fin d ≃ S' := S'.equivFin.symm
  let σ : ℝ := if 0 ≤ I_S then -1 else 1
  have hσ_abs : σ * |I_S| = -I_S := by
    dsimp only [σ]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · push Not at h; rw [abs_of_neg h]; ring
  let bitSign : Fin K → Fin d → ℝ := fun r m ↦ if r.1.testBit m.1 then -1 else 1
  let sgn : Fin K → Fin n → ℝ := fun r j ↦
    if hj : j ∈ S' then bitSign r (e'.symm ⟨j, hj⟩)
    else if j = j₀ then σ * ∏ m : Fin d, bitSign r m
    else 0
  let val : Fin K → Fin n → ℝ := fun r j ↦ sgn r j * C j
  let q : Fin (K + 1) → ℝ := fun i ↦ p₀ + (i : ℝ) * ((p₁ - p₀) / (K : ℝ))
  have hq0 : q 0 = p₀ := by simp [q]
  have hqlast : q (Fin.last K) = p₁ := by
    dsimp only [q, Fin.val_last]
    rw [mul_div_cancel₀ (p₁ - p₀) hK_ne]
    ring
  have hq_mono : Monotone q := by
    intro i₁ i₂ hij
    dsimp only [q]
    gcongr
    exact Nat.cast_le.mpr hij
  have hq_step : ∀ r : Fin K, q r.succ - q r.castSucc = (p₁ - p₀) / (K : ℝ) := by
    intro r
    dsimp only [q, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  let ψ : Fin n → ℝ → ℝ := fun k x ↦
    ∑ r : Fin K, val r k * (Set.Ico (q r.castSucc) (q r.succ)).indicator 1 x
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro k
    refine isStepFunOn_iff_sum_indicator.mpr ⟨hp₀p₁, K, fun r ↦ val r k,
      fun r ↦ q r.castSucc, fun r ↦ q r.succ, ?_, fun _ ↦ rfl⟩
    intro r
    exact ⟨hq0 ▸ hq_mono (Fin.zero_le _), hq_mono (Fin.castSucc_le_succ r),
      hqlast ▸ hq_mono (Fin.le_last _)⟩
  · intro k x hx
    have hx' : x ∈ Set.Ico (q 0) (q (Fin.last K)) := by rwa [hq0, hqlast]
    obtain ⟨r₀, hr₀, hr₀_uniq⟩ := exists_unique_subinterval hq_mono hx'
    have hψx : ψ k x = val r₀ k := by
      dsimp only [ψ]
      rw [Finset.sum_eq_single r₀]
      · simp [Set.indicator_of_mem hr₀]
      · intro r _ hne
        simp [Set.indicator_of_notMem (fun h ↦ hne (hr₀_uniq r h))]
      · intro hmem
        exact absurd (Finset.mem_univ r₀) hmem
    rw [hψx]
    dsimp only [val, sgn]
    split_ifs with hkS' hkj₀
    · dsimp only [bitSign]
      split_ifs
      · simpa using (hC_mem k).1
      · simpa using (hC_mem k).2
    · have hprod_sign :
          (∏ m : Fin d, bitSign r₀ m) = 1 ∨ (∏ m : Fin d, bitSign r₀ m) = -1 := by
        have h1 : ∀ m : Fin d, bitSign r₀ m = 1 ∨ bitSign r₀ m = -1 := by
          intro m; dsimp only [bitSign]; split_ifs <;> simp
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | insert m s hm ih =>
          rw [Finset.prod_insert hm]
          rcases h1 m with hm1 | hm1 <;> rcases ih with hs1 | hs1 <;> simp [hm1, hs1]
      dsimp only [σ]
      rcases hprod_sign with hp | hp <;> split_ifs <;> simp [hp]
      · simpa using (hC_mem k).1
      · simpa using (hC_mem k).2
      · simpa using (hC_mem k).2
      · simpa using (hC_mem k).1
    · simp [(hAB k).1.le, (hAB k).2.le]
  · have hprod_val : ∀ r : Fin K, ∀ t ∈ Set.Ico (q r.castSucc) (q r.succ),
        (∏ j ∈ S, ψ j t) = ∏ j ∈ S, val r j := by
      intro r t ht
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [ψ]
      rw [Finset.sum_eq_single r]
      · simp [Set.indicator_of_mem ht]
      · intro r' _ hne
        have hdisj := pairwiseDisjoint_Ico_partition hq_mono hne
        rw [Function.onFun, Set.disjoint_left] at hdisj
        simp [Set.indicator_of_notMem (fun h ↦ hdisj h ht)]
      · intro hmem
        exact absurd (Finset.mem_univ r) hmem
    rw [IsStepFunOn.integral_Ico hq0 hqlast hq_mono hprod_val]
    have hval_S : ∀ r : Fin K, ∏ j ∈ S, val r j = σ * ∏ j ∈ S, C j := by
      intro r
      calc ∏ j ∈ S, val r j
          = (∏ j ∈ S, sgn r j) * ∏ j ∈ S, C j := Finset.prod_mul_distrib
        _ = (sgn r j₀ * ∏ j ∈ S', sgn r j) * ∏ j ∈ S, C j := by
            rw [← hS_insert, Finset.prod_insert hj₀_notMem]
        _ = ((σ * ∏ m : Fin d, bitSign r m) * ∏ m : Fin d, bitSign r m) * ∏ j ∈ S, C j := by
            congr 2
            · simp [sgn, hj₀_notMem]
            · symm
              refine Finset.prod_bij (fun m _ ↦ (e' m).1) (fun m _ ↦ (e' m).2) ?_ ?_ ?_
              · intro m₁ _ m₂ _ h
                exact e'.injective (Subtype.ext h)
              · intro j hj
                exact ⟨e'.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩
              · intro m _
                have hm_mem : (e' m).1 ∈ S' := (e' m).2
                simp [sgn, hm_mem]
        _ = σ * ∏ j ∈ S, C j := by
            have hsq_prod : (∏ m : Fin d, bitSign r m) * (∏ m : Fin d, bitSign r m) = 1 := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_eq_one fun m _ ↦ ?_
              dsimp only [bitSign]
              split_ifs <;> norm_num
            rw [mul_assoc σ, hsq_prod, mul_one]
    simp_rw [hval_S, hq_step]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_comm (K : ℝ), mul_assoc, mul_div_cancel₀ _ hK_ne, hlen]
    calc (σ * ∏ j ∈ S, C j) * ((∏ j ∈ S, (C j)⁻¹) * |I_S|)
        = (σ * |I_S|) * ((∏ j ∈ S, (C j)⁻¹) * ∏ j ∈ S, C j) := by ring
      _ = (σ * |I_S|) * ∏ j ∈ S, ((C j)⁻¹ * C j) := by rw [← Finset.prod_mul_distrib]
      _ = -I_S := by
          rw [hσ_abs, Finset.prod_eq_one (fun j _ ↦ inv_mul_cancel₀ (hC_pos j).ne'), mul_one]
  · intro T hT hTS
    by_cases hT_sub : T ⊆ S
    · have hprod_step_val : ∀ r : Fin K, ∀ t ∈ Set.Ico (q r.castSucc) (q r.succ),
          (∏ j ∈ T, ψ j t) = ∏ j ∈ T, val r j := by
        intro r t ht
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [ψ]
        rw [Finset.sum_eq_single r]
        · simp [Set.indicator_of_mem ht]
        · intro r' _ hne
          have hdisj := pairwiseDisjoint_Ico_partition hq_mono hne
          rw [Function.onFun, Set.disjoint_left] at hdisj
          simp [Set.indicator_of_notMem (fun h ↦ hdisj h ht)]
        · intro hmem
          exact absurd (Finset.mem_univ r) hmem
      rw [IsStepFunOn.integral_Ico hq0 hqlast hq_mono hprod_step_val]
      simp_rw [hq_step, ← Finset.sum_mul]
      suffices hzero : ∑ r : Fin K, ∏ j ∈ T, val r j = 0 by rw [hzero, zero_mul]
      have hex_bit : ∃ m₁ : Fin d, ∀ r : Fin K,
          ∏ j ∈ T, val ⟨r.1 ^^^ (1 <<< m₁.1), xor_two_pow_lt m₁.2 r.2⟩ j =
            -(∏ j ∈ T, val r j) := by
        by_cases hj₀T : j₀ ∈ T
        · have hdiff : (S \ T).Nonempty :=
            Finset.sdiff_nonempty.mpr (fun h ↦ hTS (Finset.Subset.antisymm hT_sub h))
          obtain ⟨j₁, hj₁⟩ := hdiff
          rw [Finset.mem_sdiff] at hj₁
          have hj₁_ne : j₁ ≠ j₀ := fun h ↦ hj₁.2 (h ▸ hj₀T)
          have hj₁S' : j₁ ∈ S' := Finset.mem_erase.mpr ⟨hj₁_ne, hj₁.1⟩
          let m₁ : Fin d := e'.symm ⟨j₁, hj₁S'⟩
          refine ⟨m₁, fun r ↦ ?_⟩
          let r' : Fin K := ⟨r.1 ^^^ (1 <<< m₁.1), xor_two_pow_lt m₁.2 r.2⟩
          have hbit_flip : bitSign r' m₁ = -bitSign r m₁ := by
            dsimp only [bitSign, r']
            rw [testBit_xor_one_shiftLeft_self]
            cases r.1.testBit m₁.1 <;> simp
          have hbit_same : ∀ m : Fin d, m ≠ m₁ → bitSign r' m = bitSign r m := by
            intro m hm
            dsimp only [bitSign, r']
            rw [testBit_xor_one_shiftLeft_of_ne (fun h ↦ hm (Fin.ext h.symm))]
          have hprod_flip : ∏ m : Fin d, bitSign r' m = -(∏ m : Fin d, bitSign r m) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁), hbit_flip]
            have hrest : ∏ m ∈ Finset.univ.erase m₁, bitSign r' m =
                ∏ m ∈ Finset.univ.erase m₁, bitSign r m :=
              Finset.prod_congr rfl fun m hm ↦ hbit_same m (Finset.ne_of_mem_erase hm)
            rw [hrest]; ring
          have hsgn_j₀ : sgn r' j₀ = -sgn r j₀ := by
            simp only [sgn, hj₀_notMem, ↓reduceDIte, ↓reduceIte, hprod_flip]
            ring
          have hsgn_other : ∀ j ∈ T.erase j₀, sgn r' j = sgn r j := by
            intro j hj
            have hne_j₀ : j ≠ j₀ := Finset.ne_of_mem_erase hj
            have hjT : j ∈ T := Finset.mem_of_mem_erase hj
            have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hne_j₀, hT_sub hjT⟩
            have hm_ne : e'.symm ⟨j, hjS'⟩ ≠ m₁ := by
              intro h
              have heq_sub : (⟨j, hjS'⟩ : S') = ⟨j₁, hj₁S'⟩ := e'.symm.injective h
              have heq_val : j = j₁ := congrArg Subtype.val heq_sub
              exact hj₁.2 (heq_val ▸ hjT)
            simp only [sgn, hjS', ↓reduceDIte, hbit_same _ hm_ne]
          rw [← Finset.mul_prod_erase T _ hj₀T, ← Finset.mul_prod_erase T _ hj₀T]
          dsimp only [val]
          rw [hsgn_j₀]
          have hrest_T : ∏ j ∈ T.erase j₀, sgn r' j * C j = ∏ j ∈ T.erase j₀, sgn r j * C j :=
            Finset.prod_congr rfl fun j hj ↦ by rw [hsgn_other j hj]
          rw [hrest_T]; ring
        · obtain ⟨j₂, hj₂T⟩ := hT
          have hj₂_ne : j₂ ≠ j₀ := fun h ↦ hj₀T (h ▸ hj₂T)
          have hj₂S' : j₂ ∈ S' := Finset.mem_erase.mpr ⟨hj₂_ne, hT_sub hj₂T⟩
          let m₁ : Fin d := e'.symm ⟨j₂, hj₂S'⟩
          refine ⟨m₁, fun r ↦ ?_⟩
          let r' : Fin K := ⟨r.1 ^^^ (1 <<< m₁.1), xor_two_pow_lt m₁.2 r.2⟩
          have hbit_flip : bitSign r' m₁ = -bitSign r m₁ := by
            dsimp only [bitSign, r']
            rw [testBit_xor_one_shiftLeft_self]
            cases r.1.testBit m₁.1 <;> simp
          have hbit_same : ∀ m : Fin d, m ≠ m₁ → bitSign r' m = bitSign r m := by
            intro m hm
            dsimp only [bitSign, r']
            rw [testBit_xor_one_shiftLeft_of_ne (fun h ↦ hm (Fin.ext h.symm))]
          have hsgn_j₂ : sgn r' j₂ = -sgn r j₂ := by
            simp only [sgn, hj₂S', ↓reduceDIte, m₁, hbit_flip]
          have hsgn_other : ∀ j ∈ T.erase j₂, sgn r' j = sgn r j := by
            intro j hj
            have hne_j₂ : j ≠ j₂ := Finset.ne_of_mem_erase hj
            have hjT : j ∈ T := Finset.mem_of_mem_erase hj
            have hne_j₀ : j ≠ j₀ := fun h ↦ hj₀T (h ▸ hjT)
            have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hne_j₀, hT_sub hjT⟩
            have hm_ne : e'.symm ⟨j, hjS'⟩ ≠ m₁ := by
              intro h
              have heq_sub : (⟨j, hjS'⟩ : S') = ⟨j₂, hj₂S'⟩ := e'.symm.injective h
              have heq_val : j = j₂ := congrArg Subtype.val heq_sub
              exact hne_j₂ heq_val
            simp only [sgn, hjS', ↓reduceDIte, hbit_same _ hm_ne]
          rw [← Finset.mul_prod_erase T _ hj₂T, ← Finset.mul_prod_erase T _ hj₂T]
          dsimp only [val]
          rw [hsgn_j₂]
          have hrest_T : ∏ j ∈ T.erase j₂, sgn r' j * C j = ∏ j ∈ T.erase j₂, sgn r j * C j :=
            Finset.prod_congr rfl fun j hj ↦ by rw [hsgn_other j hj]
          rw [hrest_T]; ring
      obtain ⟨m₁, hflip⟩ := hex_bit
      let flip : Fin K ≃ Fin K :=
        { toFun := fun r ↦ ⟨r.1 ^^^ (1 <<< m₁.1), xor_two_pow_lt m₁.2 r.2⟩
          invFun := fun r ↦ ⟨r.1 ^^^ (1 <<< m₁.1), xor_two_pow_lt m₁.2 r.2⟩
          left_inv := fun r ↦ Fin.ext (xor_one_shiftLeft_involutive m₁.1 r.1)
          right_inv := fun r ↦ Fin.ext (xor_one_shiftLeft_involutive m₁.1 r.1) }
      have hsum_eq : ∑ r : Fin K, ∏ j ∈ T, val (flip r) j = ∑ r : Fin K, ∏ j ∈ T, val r j :=
        Equiv.sum_comp flip (fun r ↦ ∏ j ∈ T, val r j)
      have hsum_neg :
          ∑ r : Fin K, ∏ j ∈ T, val (flip r) j = -(∑ r : Fin K, ∏ j ∈ T, val r j) := by
        calc ∑ r : Fin K, ∏ j ∈ T, val (flip r) j
            = ∑ r : Fin K, -(∏ j ∈ T, val r j) := Finset.sum_congr rfl fun r _ ↦ hflip r
          _ = -(∑ r : Fin K, ∏ j ∈ T, val r j) :=
            Finset.sum_neg_distrib (f := fun r ↦ ∏ j ∈ T, val r j)
      linarith
    · rw [Finset.not_subset] at hT_sub
      obtain ⟨j₁, hj₁T, hj₁S⟩ := hT_sub
      have hj₁S' : j₁ ∉ S' := fun h ↦ hj₁S (Finset.mem_of_mem_erase h)
      have hj₁_ne : j₁ ≠ j₀ := fun h ↦ hj₁S (h ▸ hj₀)
      have hψ_zero : ψ j₁ = 0 := by
        ext x
        dsimp only [ψ]
        apply Finset.sum_eq_zero
        intro r _
        simp [val, sgn, hj₁S', hj₁_ne]
      have hprod_zero : (fun x ↦ ∏ j ∈ T, ψ j x) = 0 := by
        ext x
        rw [Pi.zero_apply]
        exact Finset.prod_eq_zero hj₁T (by simp [hψ_zero])
      rw [hprod_zero]
      simp

/-- **Lemma 2.1**: Any system `φ_k : [0, 1) → [A_k, B_k]` (`A_k < 0 < B_k`) of
measurable functions can be extended to `[0, 1 + μ)`, where `μ` is the multiplicative error
associated with a family `M` of subsets of `Fin n`, so that each `φExt_k` is a step function on
`[1, 1 + μ)`, takes values in `[A_k, B_k]` throughout `[0, 1 + μ)`, and satisfies
`∫_{[0, 1 + μ)} ∏_{j ∈ S} φExt_j = 0` for every nonempty `S ∈ M`. -/
theorem exists_stepExtension_annihilating {n : ℕ} {A B : Fin n → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k) {φ : Fin n → ℝ → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k))
    (hφ_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, φ k x ∈ Set.Icc (A k) (B k))
    (M : Finset (Finset (Fin n))) :
    let C : Fin n → ℝ := fun k ↦ min (-A k) (B k)
    let μ : ℝ := ∑ S ∈ M.filter Finset.Nonempty,
      (∏ j ∈ S, (C j)⁻¹) * |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, φ j x|
    ∃ φExt : Fin n → ℝ → ℝ,
      (∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, φExt k x = φ k x) ∧
      (∀ k, IsStepFunOn 1 (1 + μ) (fun x ↦ if x ∈ Set.Ico 1 (1 + μ) then φExt k x else 0)) ∧
      (∀ k, ∀ x ∈ Set.Ico (0 : ℝ) (1 + μ), φExt k x ∈ Set.Icc (A k) (B k)) ∧
      (∀ S ∈ M, S.Nonempty → ∫ x in Set.Ico (0 : ℝ) (1 + μ), ∏ j ∈ S, φExt j x = 0) := by
  classical
  dsimp only
  let C : Fin n → ℝ := fun k ↦ min (-A k) (B k)
  have hC_pos : ∀ k, 0 < C k := fun k ↦ lt_min (neg_pos.mpr (hAB k).1) (hAB k).2
  let ℱ : Finset (Finset (Fin n)) := M.filter Finset.Nonempty
  let N : ℕ := ℱ.card
  let e : Fin N ≃ ℱ := ℱ.equivFin.symm
  let S_of : Fin N → Finset (Fin n) := fun i ↦ (e i).1
  have hS_ne : ∀ i : Fin N, (S_of i).Nonempty := fun i ↦ (Finset.mem_filter.mp (e i).2).2
  let I_of : Fin N → ℝ := fun i ↦ ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S_of i, φ j x
  let α : Fin N → ℝ := fun i ↦ (∏ j ∈ S_of i, (C j)⁻¹) * |I_of i|
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hC_pos j).le) (abs_nonneg _)
  let μ : ℝ := ∑ S ∈ ℱ, (∏ j ∈ S, (C j)⁻¹) * |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, φ j x|
  have hμ_eq : μ = ∑ i : Fin N, α i := by
    have hcoe : μ =
        ∑ S : ℱ, (∏ j ∈ S.1, (C j)⁻¹) * |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S.1, φ j x| :=
      (Finset.sum_coe_sort ℱ
        (fun S ↦ (∏ j ∈ S, (C j)⁻¹) * |∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, φ j x|)).symm
    rw [hcoe, ← Equiv.sum_comp e]
  have hμ_nonneg : 0 ≤ μ := hμ_eq ▸ Finset.sum_nonneg fun i _ ↦ hα_nonneg i
  let p : Fin (N + 1) → ℝ := fun r ↦ 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < r.1), α i
  have hp0 : p 0 = 1 := by simp [p]
  have hplast : p (Fin.last N) = 1 + μ := by
    dsimp only [p, Fin.val_last]
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ i.1 < N) = Finset.univ := by
      ext i; simp
    rw [hfilt, hμ_eq]
  have hp_mono : Monotone p := by
    intro r₁ r₂ hr
    dsimp only [p]
    refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
      (fun i _ _ ↦ hα_nonneg i)) 1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Nat.lt_of_lt_of_le hi hr
  have hp_diff : ∀ i : Fin N, p i.succ - p i.castSucc = α i := by
    intro i
    dsimp only [p, Fin.val_succ, Fin.val_castSucc]
    have hfilt : Finset.univ.filter (fun k : Fin N ↦ k.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun k : Fin N ↦ k.1 < i.1)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < i.1) := by simp
    rw [hfilt, Finset.sum_insert hnot]
    ring
  have hex_block : ∀ i : Fin N, ∃ ψ : Fin n → ℝ → ℝ,
      (∀ k, IsStepFunOn (p i.castSucc) (p i.succ) (ψ k)) ∧
      (∀ k, ∀ x ∈ Set.Ico (p i.castSucc) (p i.succ), ψ k x ∈ Set.Icc (A k) (B k)) ∧
      (∫ x in Set.Ico (p i.castSucc) (p i.succ), ∏ j ∈ S_of i, ψ j x = -I_of i) ∧
      (∀ T : Finset (Fin n), T.Nonempty → T ≠ S_of i →
        ∫ x in Set.Ico (p i.castSucc) (p i.succ), ∏ j ∈ T, ψ j x = 0) :=
    fun i ↦ exists_singleSet_annihilating_block hAB (S_of i) (hS_ne i) (I_of i) (hp_diff i)
  choose ψ hψ_step hψ_mem hψ_self hψ_other using hex_block
  let φExt : Fin n → ℝ → ℝ := fun k x ↦
    if x ∈ Set.Ico (0 : ℝ) 1 then φ k x else ∑ i : Fin N, ψ i k x
  have hp_ge1 : ∀ i : Fin N, 1 ≤ p i.castSucc := fun i ↦
    hp0 ▸ hp_mono (Fin.zero_le _)
  have hp_le1μ : ∀ i : Fin N, p i.succ ≤ 1 + μ := fun i ↦
    hplast ▸ hp_mono (Fin.le_last _)
  have hstep_tail : ∀ k, IsStepFunOn 1 (1 + μ)
      (fun x ↦ if x ∈ Set.Ico 1 (1 + μ) then φExt k x else 0) := by
    intro k
    have heq : (fun x ↦ if x ∈ Set.Ico 1 (1 + μ) then φExt k x else 0) =
        fun x ↦ ∑ i : Fin N, ψ i k x := by
      ext x
      by_cases hx : x ∈ Set.Ico 1 (1 + μ)
      · have hx01 : x ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hx.1 h.2
        dsimp only [φExt]
        rw [ite_mem_pos hx, ite_mem_neg hx01]
      · rw [ite_mem_neg hx]
        symm
        exact Finset.sum_eq_zero fun i _ ↦ (hψ_step i k).eq_zero_of_notMem fun hxi ↦
          hx ⟨(hp_ge1 i).trans hxi.1, hxi.2.trans_le (hp_le1μ i)⟩
    rw [heq]
    exact IsStepFunOn.finset_sum Finset.univ (by linarith) fun i _ ↦
      (hψ_step i k).extend_Ico (hp_ge1 i) (hp_le1μ i)
  have hφExt_mem : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) (1 + μ), φExt k x ∈ Set.Icc (A k) (B k) := by
    intro k x hx
    by_cases hx01 : x ∈ Set.Ico (0 : ℝ) 1
    · dsimp only [φExt]
      rw [ite_mem_pos hx01]
      exact hφ_mem k x hx01
    · have hx1 : x ∈ Set.Ico 1 (1 + μ) := ⟨not_lt.mp (fun h ↦ hx01 ⟨hx.1, h⟩), hx.2⟩
      have hx1' : x ∈ Set.Ico (p 0) (p (Fin.last N)) := by rwa [hp0, hplast]
      obtain ⟨i₀, hi₀, hi₀_uniq⟩ := exists_unique_subinterval hp_mono hx1'
      have hval : φExt k x = ψ i₀ k x := by
        dsimp only [φExt]
        rw [ite_mem_neg hx01, Finset.sum_eq_single i₀]
        · intro i _ hne
          exact (hψ_step i k).eq_zero_of_notMem (fun h ↦ hne (hi₀_uniq i h))
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      rw [hval]
      exact hψ_mem i₀ k x hi₀
  refine ⟨φExt, fun _ _ hx ↦ ite_mem_pos hx _ _, hstep_tail, hφExt_mem, ?_⟩
  intro S hSM hS
  have hSℱ : S ∈ ℱ := Finset.mem_filter.mpr ⟨hSM, hS⟩
  let i₀ : Fin N := e.symm ⟨S, hSℱ⟩
  have hi₀_eq : S_of i₀ = S := by simp [S_of, i₀]
  have hφExt_meas : ∀ j : Fin n, Measurable (φExt j) := by
    intro j
    have heq_meas : φExt j = fun x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then φ j x else
        if x ∈ Set.Ico 1 (1 + μ) then φExt j x else 0 := by
      ext x
      by_cases hx01 : x ∈ Set.Ico (0 : ℝ) 1
      · dsimp only [φExt]
        rw [ite_mem_pos hx01, ite_mem_pos hx01]
      · rw [ite_mem_neg hx01]
        by_cases hx1 : x ∈ Set.Ico 1 (1 + μ)
        · rw [ite_mem_pos hx1]
        · rw [ite_mem_neg hx1]
          dsimp only [φExt]
          rw [ite_mem_neg hx01]
          exact Finset.sum_eq_zero fun i _ ↦ (hψ_step i j).eq_zero_of_notMem fun h ↦
            hx1 ⟨(hp_ge1 i).trans h.1, h.2.trans_le (hp_le1μ i)⟩
    rw [heq_meas]
    exact (hφ_meas j).ite measurableSet_Ico (hstep_tail j).measurable
  have hint_all : IntegrableOn (fun x ↦ ∏ j ∈ S, φExt j x) (Set.Ico (0 : ℝ) (1 + μ)) :=
    integrableOn_Ico_prod hAB S hφExt_meas hφExt_mem
  have hunion : Set.Ico (0 : ℝ) (1 + μ) = Set.Ico (0 : ℝ) 1 ∪ Set.Ico 1 (1 + μ) :=
    (Set.Ico_union_Ico_eq_Ico zero_le_one (by linarith)).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ico 1 (1 + μ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [hunion, setIntegral_union hdisj measurableSet_Ico
    (hint_all.mono_set (by rw [hunion]; exact Set.subset_union_left))
    (hint_all.mono_set (by rw [hunion]; exact Set.subset_union_right))]
  have hfirst : ∫ x in Set.Ico (0 : ℝ) 1, ∏ j ∈ S, φExt j x = I_of i₀ := by
    have hS_eq : S = S_of i₀ := hi₀_eq.symm
    rw [hS_eq]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [φExt]
    exact ite_mem_pos hx _ _
  have hsecond : ∫ x in Set.Ico 1 (1 + μ), ∏ j ∈ S, φExt j x = -I_of i₀ := by
    rw [integral_Ico_partition hp0 hplast hp_mono
      (hint_all.mono_set (by rw [hunion]; exact Set.subset_union_right))]
    have hterm : ∀ i : Fin N, ∫ x in Set.Ico (p i.castSucc) (p i.succ), ∏ j ∈ S, φExt j x =
        ∫ x in Set.Ico (p i.castSucc) (p i.succ), ∏ j ∈ S, ψ i j x := by
      intro i
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      have hx1 : x ∈ Set.Ico 1 (1 + μ) := ⟨(hp_ge1 i).trans hx.1, hx.2.trans_le (hp_le1μ i)⟩
      have hx01 : x ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hx1.1 h.2
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [φExt]
      rw [ite_mem_neg hx01, Finset.sum_eq_single i]
      · intro i' _ hne
        have hdisj_i := pairwiseDisjoint_Ico_partition hp_mono hne
        rw [Function.onFun, Set.disjoint_left] at hdisj_i
        exact (hψ_step i' j).eq_zero_of_notMem (fun h ↦ hdisj_i h hx)
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    simp_rw [hterm]
    rw [Finset.sum_eq_single i₀]
    · rw [← hi₀_eq]
      exact hψ_self i₀
    · intro i _ hne
      exact hψ_other i S hS fun h ↦ hne (e.injective (Subtype.ext (h.symm.trans hi₀_eq.symm)))
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [hfirst, hsecond, add_neg_cancel]

end Papers.arxiv_2212_05431

end
