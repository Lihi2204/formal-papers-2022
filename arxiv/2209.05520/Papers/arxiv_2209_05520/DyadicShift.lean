module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.AnnulusPatching
public import Papers.arxiv_2209_05520.ScaledCost
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Dyadic Shift Averaging (Geometric Backbone of Lemma 3 / `lem:bounded-distance`)

Provides the zero-geometry radial clamping and cyclic dyadic shift analysis:
- `dyadicPartTag M s j`: partitions dyadic annuli `j : ℤ` under shift `s < M` into buffer annuli
  `j ≡ s (mod M)` and interior bands `s + q * M < j < s + (q + 1) * M`.
- `dyadicPartTag_ratio_le`: every nonempty part has `maxDist ≤ 2^M * minDist`.
- `exists_good_dyadic_shift`: combining radial clamping with `sum_opt_annuli_le` yields a shift
  `s < M` with `∑_U opt(I.subinstance U) ≤ (1 + 48 / M) * opt I`.
- `two_pow_le_boundedDistConst`: `2 ^ ⌈96 / ε⌉₊ ≤ boundedDistConst ε` for `0 < ε ≤ 2^(-100)`.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Modular Arithmetic Helpers for Cyclic Dyadic Shifts -/

private theorem intModNat_mul_add_clean (q : ℤ) {s M : ℕ} (hs : s < M) :
    intModNat (q * (M : ℤ) + (s : ℤ)) M = s ∧
      intFloorDivNat (q * (M : ℤ) + (s : ℤ)) M = q := by
  have hM : 0 < M := by omega
  obtain ⟨heq, hlt⟩ := intFloorDivNat_spec (q * (M : ℤ) + (s : ℤ)) hM
  set q' := intFloorDivNat (q * (M : ℤ) + (s : ℤ)) M
  set r' := intModNat (q * (M : ℤ) + (s : ℤ)) M
  have hdiff : (q' - q) * (M : ℤ) = (s : ℤ) - (r' : ℤ) := by linarith
  have hq_eq : q' = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hltq | hgtq
    · have : (q' - q) * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
      omega
    · have : (M : ℤ) ≤ (q' - q) * (M : ℤ) := by nlinarith
      omega
  have hr_eq : r' = s := by rw [hq_eq] at hdiff; omega
  exact ⟨hr_eq, hq_eq⟩

private theorem eq_mul_add_of_intModNat_eq {j : ℤ} {s M : ℕ} (hs : s < M)
    (hmod : intModNat j M = s) :
    j = intFloorDivNat (j - (s : ℤ)) M * (M : ℤ) + (s : ℤ) := by
  have hM : 0 < M := by omega
  obtain ⟨heq, _⟩ := intFloorDivNat_spec j hM
  rw [hmod] at heq
  have hsub : j - (s : ℤ) = intFloorDivNat j M * (M : ℤ) + (0 : ℤ) := by linarith
  have hq : intFloorDivNat (j - (s : ℤ)) M = intFloorDivNat j M := by
    rw [hsub]
    exact (intModNat_mul_add_clean (intFloorDivNat j M) hM).2
  rw [hq]; linarith

/-! ### Radial Clamping and Telescoping Charge -/

/-- Radial distance from `O` clamped to the dyadic interval `[2^j, 2^{j+1}]`. -/
private noncomputable def clampRad (O : Plane) (j : ℤ) (p : Plane) : ℝ :=
  min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) (dist p O))

/-- Radial crossing charge of an edge `(a, b)` across the dyadic annulus `[2^j, 2^{j+1}]`. -/
private noncomputable def radialCharge (O : Plane) (j : ℤ) (a b : Plane) : ℝ :=
  |clampRad O j b - clampRad O j a|

private theorem radialCharge_nonneg (O : Plane) (j : ℤ) (a b : Plane) :
    0 ≤ radialCharge O j a b := abs_nonneg _

private theorem radialCharge_triangle (O : Plane) (j : ℤ) (a b c : Plane) :
    radialCharge O j a c ≤ radialCharge O j a b + radialCharge O j b c := by
  unfold radialCharge
  have h : clampRad O j c - clampRad O j a =
      (clampRad O j c - clampRad O j b) + (clampRad O j b - clampRad O j a) := by ring
  rw [h]
  linarith [abs_add_le (clampRad O j c - clampRad O j b) (clampRad O j b - clampRad O j a)]

private theorem clampRad_diff_eq (j : ℤ) (r : ℝ) :
    min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) r) - (2 : ℝ) ^ j =
      min r ((2 : ℝ) ^ (j + 1)) - min r ((2 : ℝ) ^ j) := by
  have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  by_cases h1 : r ≤ (2 : ℝ) ^ j
  · have h2 : r ≤ (2 : ℝ) ^ (j + 1) := h1.trans hle
    simp [max_eq_left h1, min_eq_left h2, min_eq_left h1]
  · push Not at h1
    by_cases h2 : r ≤ (2 : ℝ) ^ (j + 1)
    · simp [max_eq_right h1.le, min_eq_right h2, min_eq_left h2, min_eq_right h1.le]
    · push Not at h2
      simp [max_eq_right h1.le, min_eq_left h2.le, min_eq_right h2.le, min_eq_right h1.le]

private theorem sum_radialCharge_le (O : Plane) (J : Finset ℤ) (a b : Plane) :
    ∑ j ∈ J, radialCharge O j a b ≤ dist a b := by
  by_cases hJe : J = ∅
  · rw [hJe, Finset.sum_empty]; exact dist_nonneg
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJe
  have hrad_diff : |dist b O - dist a O| ≤ dist a b := by
    rw [abs_le]
    constructor
    · linarith [dist_triangle a b O, dist_comm a b]
    · linarith [dist_triangle b a O, dist_comm b a]
  suffices hmono : ∀ r1 r2 : ℝ, r1 ≤ r2 →
      ∑ j ∈ J, |min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) r2) -
        min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) r1)| ≤ r2 - r1 by
    rcases le_total (dist a O) (dist b O) with hle | hle
    · have h1 := hmono (dist a O) (dist b O) hle
      rw [abs_of_nonneg (by linarith)] at hrad_diff
      exact h1.trans hrad_diff
    · have h1 := hmono (dist b O) (dist a O) hle
      have hsym : ∀ j : ℤ,
          radialCharge O j a b =
            |min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) (dist a O)) -
              min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) (dist b O))| := fun j => by
        unfold radialCharge clampRad; rw [abs_sub_comm]
      simp_rw [hsym]
      rw [abs_of_nonpos (by linarith)] at hrad_diff
      linarith
  intro r1 r2 hr
  let g : ℤ → ℝ := fun j => min r2 ((2 : ℝ) ^ j) - min r1 ((2 : ℝ) ^ j)
  have hterm : ∀ j : ℤ,
      |min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) r2) -
        min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) r1)| = g (j + 1) - g j := by
    intro j
    have hge : min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) r1) ≤
        min ((2 : ℝ) ^ (j + 1)) (max ((2 : ℝ) ^ j) r2) :=
      min_le_min_left _ (max_le_max_left _ hr)
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have h1 := clampRad_diff_eq j r1
    have h2 := clampRad_diff_eq j r2
    dsimp [g]; linarith
  have hnn : ∀ j : ℤ, 0 ≤ g (j + 1) - g j := fun j => by
    rw [← hterm j]; exact abs_nonneg _
  set lo := J.min' hJne
  set hi := J.max' hJne
  have hsub : J ⊆ Finset.Icc lo hi := fun j hj =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le J j hj, Finset.le_max' J j hj⟩
  have hle_icc : ∑ j ∈ J, (g (j + 1) - g j) ≤ ∑ j ∈ Finset.Icc lo hi, (g (j + 1) - g j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnn j
  have htele : ∀ n : ℕ,
      ∑ j ∈ Finset.Icc lo (lo + (n : ℤ)), (g (j + 1) - g j) = g (lo + (n : ℤ) + 1) - g lo := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc lo (lo + ((n + 1 : ℕ) : ℤ)) =
          insert (lo + ((n + 1 : ℕ) : ℤ)) (Finset.Icc lo (lo + (n : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : lo + ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc lo (lo + (n : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, ih]
      have hcast : lo + ((n + 1 : ℕ) : ℤ) = lo + (n : ℤ) + 1 := by omega
      rw [hcast]; ring
  have hlo_le_hi : lo ≤ hi := Finset.min'_le J hi (Finset.max'_mem J hJne)
  set N : ℕ := (hi - lo).toNat
  have hhi_eq : hi = lo + (N : ℤ) := by dsimp [N]; omega
  simp_rw [hterm]
  refine hle_icc.trans ?_
  rw [hhi_eq, htele N]
  have hg_hi : g (lo + (N : ℤ) + 1) ≤ r2 - r1 := by
    dsimp [g]
    rcases le_total r2 ((2 : ℝ) ^ (lo + (N : ℤ) + 1)) with h2 | h2
    · rw [min_eq_left h2, min_eq_left (hr.trans h2)]
    · rcases le_total r1 ((2 : ℝ) ^ (lo + (N : ℤ) + 1)) with h1 | h1
      · rw [min_eq_right h2, min_eq_left h1]; linarith
      · rw [min_eq_right h2, min_eq_right h1]; linarith
  have hg_lo : 0 ≤ g lo := by
    dsimp [g]; linarith [min_le_min_right ((2 : ℝ) ^ lo) hr]
  linarith

/-- Radial walk charge along a walk from `a` through `l` to `b` for annulus `j`. -/
private noncomputable def radialWalkCharge (O : Plane) (j : ℤ) : Plane → List Plane → Plane → ℝ
  | a, [], b => radialCharge O j a b
  | a, x :: xs, b => radialCharge O j a x + radialWalkCharge O j x xs b

private theorem radialWalkCharge_nonneg (O : Plane) (j : ℤ) (a : Plane) (l : List Plane)
    (b : Plane) : 0 ≤ radialWalkCharge O j a l b := by
  induction l generalizing a with
  | nil => exact radialCharge_nonneg O j a b
  | cons x xs ih => exact add_nonneg (radialCharge_nonneg O j a x) (ih x)

private theorem radialWalkCharge_sublist_le (O : Plane) (j : ℤ) {l1 l2 : List Plane}
    (h : l1.Sublist l2) (a b : Plane) :
    radialWalkCharge O j a l1 b ≤ radialWalkCharge O j a l2 b := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons x _ ih =>
    rename_i l1' l2' _
    simp only [radialWalkCharge]
    have htri : radialWalkCharge O j a l1' b ≤
        radialCharge O j a x + radialWalkCharge O j x l1' b := by
      cases l1' with
      | nil => exact radialCharge_triangle O j a x b
      | cons y ys =>
        simp only [radialWalkCharge]
        linarith [radialCharge_triangle O j a x y]
    linarith [ih x]
  | cons_cons x _ ih =>
    simp only [radialWalkCharge]
    linarith [ih x]

private theorem sum_radialWalkCharge_le (O : Plane) (J : Finset ℤ) (a : Plane) (l : List Plane)
    (b : Plane) :
    ∑ j ∈ J, radialWalkCharge O j a l b ≤ walkCostPoints a l b := by
  induction l generalizing a with
  | nil => simpa [radialWalkCharge, walkCostPoints_nil] using sum_radialCharge_le O J a b
  | cons x xs ih =>
    simp only [radialWalkCharge, walkCostPoints_cons, Finset.sum_add_distrib]
    linarith [sum_radialCharge_le O J a x, ih x]

/-! ### Maximal Consecutive Same-Band Runs -/

/-- Split a list into maximal consecutive runs sharing the same integer key. -/
private def splitRunsBy {α : Type*} (key : α → ℤ) : List α → List (List α)
  | [] => []
  | a :: as =>
    match splitRunsBy key as with
    | [] => [[a]]
    | r :: rs =>
      match r with
      | [] => [[a]]
      | b :: bs => if key a = key b then (a :: b :: bs) :: rs else [a] :: (b :: bs) :: rs

private theorem splitRunsBy_cons_head {α : Type*} (key : α → ℤ) (a : α) (as : List α) :
    ∃ r0 rs, splitRunsBy key (a :: as) = (a :: r0) :: rs := by
  unfold splitRunsBy
  cases h : splitRunsBy key as with
  | nil => exact ⟨[], [], rfl⟩
  | cons r rs =>
    cases r with
    | nil => exact ⟨[], [], rfl⟩
    | cons b bs =>
      dsimp only
      by_cases heq : key a = key b
      · exact ⟨b :: bs, rs, by simp [heq]⟩
      · exact ⟨[], (b :: bs) :: rs, by simp [heq]⟩

private theorem splitRunsBy_flatten {α : Type*} (key : α → ℤ) (l : List α) :
    (splitRunsBy key l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      obtain ⟨r0, rs, hr⟩ := splitRunsBy_cons_head key b bs
      rw [hr] at ih
      have hstep : splitRunsBy key (a :: b :: bs) =
          if key a = key b then (a :: b :: r0) :: rs else [a] :: (b :: r0) :: rs := by
        conv_lhs => unfold splitRunsBy
        rw [hr]
      rw [hstep]
      by_cases heq : key a = key b <;> (simp only [heq, ↓reduceIte]; simp [← ih])

private theorem splitRunsBy_nonempty_and_uniform {α : Type*} (key : α → ℤ) (l : List α) :
    ∀ r ∈ splitRunsBy key l, r ≠ [] ∧ ∀ x ∈ r, ∀ y ∈ r, key x = key y := by
  induction l with
  | nil => intro _ h; exact (nomatch h)
  | cons a as ih =>
    unfold splitRunsBy
    cases h : splitRunsBy key as with
    | nil =>
      intro r hr; rw [List.mem_singleton.mp hr]
      exact ⟨by simp, fun x hx y hy => by rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]⟩
    | cons r0 rs =>
      have ih' : ∀ r ∈ r0 :: rs, r ≠ [] ∧ ∀ x ∈ r, ∀ y ∈ r, key x = key y := by
        simpa [h] using ih
      cases r0 with
      | nil => exact absurd rfl (ih' [] List.mem_cons_self).1
      | cons b bs =>
        dsimp only
        by_cases heq : key a = key b
        · simp only [heq, ↓reduceIte]
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrs
          · refine ⟨by simp, fun x hx y hy => ?_⟩
            have hb_all := (ih' (b :: bs) List.mem_cons_self).2
            rcases List.mem_cons.mp hx with rfl | hx' <;>
              rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · rw [heq]; exact hb_all b List.mem_cons_self y hy'
            · rw [heq]; exact hb_all x hx' b List.mem_cons_self
            · exact hb_all x hx' y hy'
          · exact ih' r (List.mem_cons_of_mem _ hrs)
        · simp only [heq, ↓reduceIte]
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrs
          · exact ⟨by simp, fun x hx y hy => by
              rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]⟩
          · exact ih' r hrs

private theorem splitRunsBy_tourCost_le {α : Type*} (O : Plane) (Jbuf : Finset ℤ)
    (key : α → ℤ) (pos : α → Plane)
    (hcross : ∀ a b : α, key a ≠ key b →
      dist (pos a) O + dist O (pos b) - dist (pos a) (pos b) ≤
        2 * ∑ j ∈ Jbuf, radialCharge O j (pos a) (pos b)) :
    ∀ l : List α,
      ((splitRunsBy key l).map fun r => tourCostPoints O (r.map pos)).sum ≤
        tourCostPoints O (l.map pos) +
          2 * ∑ j ∈ Jbuf, radialWalkCharge O j O (l.map pos) O := by
  intro l
  cases l with
  | nil =>
    simp only [splitRunsBy, List.map_nil, List.sum_nil, tourCostPoints_nil, zero_add]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => radialWalkCharge_nonneg O j _ _ _)
  | cons a as =>
    suffices hopen : ∀ (x : α) (xs : List α),
        ((splitRunsBy key (x :: xs)).map fun r => tourCostPoints O (r.map pos)).sum ≤
          tourCostPoints O ((x :: xs).map pos) +
            2 * ∑ j ∈ Jbuf, radialWalkCharge O j (pos x) (xs.map pos) O by
      have h1 := hopen a as
      have h2 : ∑ j ∈ Jbuf, radialWalkCharge O j (pos a) (as.map pos) O ≤
          ∑ j ∈ Jbuf, radialWalkCharge O j O ((a :: as).map pos) O := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [List.map_cons, radialWalkCharge]
        linarith [radialCharge_nonneg O j O (pos a)]
      linarith
    intro x xs
    induction xs generalizing x with
    | nil =>
      simp only [splitRunsBy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hnn : 0 ≤ 2 * ∑ j ∈ Jbuf, radialWalkCharge O j (pos x) [] O :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => radialWalkCharge_nonneg O j _ _ _)
      linarith
    | cons y ys ih =>
      obtain ⟨r0, rs, hr⟩ := splitRunsBy_cons_head key y ys
      have hih := ih y
      rw [hr] at hih
      have hstep : splitRunsBy key (x :: y :: ys) =
          if key x = key y then (x :: y :: r0) :: rs else [x] :: (y :: r0) :: rs := by
        conv_lhs => unfold splitRunsBy
        rw [hr]
      rw [hstep]
      have htour_xy : tourCostPoints O ((x :: y :: ys).map pos) =
          tourCostPoints O ((y :: ys).map pos) +
            (dist O (pos x) + dist (pos x) (pos y) - dist O (pos y)) := by
        simp only [List.map_cons, tourCostPoints_cons, walkCostPoints_cons]
        ring
      have hrad_xy : ∑ j ∈ Jbuf, radialWalkCharge O j (pos x) ((y :: ys).map pos) O =
          (∑ j ∈ Jbuf, radialCharge O j (pos x) (pos y)) +
            ∑ j ∈ Jbuf, radialWalkCharge O j (pos y) (ys.map pos) O := by
        simp only [List.map_cons, radialWalkCharge, Finset.sum_add_distrib]
      simp only [List.map_cons] at htour_xy hrad_xy
      by_cases heq : key x = key y
      · simp only [heq, ↓reduceIte, List.map_cons, List.sum_cons] at hih ⊢
        have hrun : tourCostPoints O (pos x :: pos y :: r0.map pos) =
            tourCostPoints O (pos y :: r0.map pos) +
              (dist O (pos x) + dist (pos x) (pos y) - dist O (pos y)) := by
          simp only [tourCostPoints_cons, walkCostPoints_cons]; ring
        have hnn : 0 ≤ ∑ j ∈ Jbuf, radialCharge O j (pos x) (pos y) :=
          Finset.sum_nonneg fun j _ => radialCharge_nonneg O j _ _
        rw [hrun, htour_xy, hrad_xy]
        linarith
      · simp only [heq, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          tourCostPoints_singleton] at hih ⊢
        have hcr := hcross x y heq
        rw [htour_xy, hrad_xy]
        have hdcomm : dist O (pos x) = dist (pos x) O := dist_comm _ _
        linarith

/-! ### Cyclic Dyadic Part Tagging and Shift Averaging -/

/-- Tag identifying a part under cyclic dyadic shift `s < M`: `(band q, isBuffer)`. -/
@[expose] def dyadicPartTag (M s : ℕ) (j : ℤ) : ℤ × Bool :=
  (intFloorDivNat (j - (s : ℤ)) M, decide (intModNat j M = s))

/-- Every nonempty part tagged by `dyadicPartTag M s` has distance ratio at most `2^M`. -/
theorem dyadicPartTag_ratio_le {I : CVRPInstance} {M s : ℕ} (hM : 2 ≤ M) (hs : s < M)
    (jOf : Fin I.n → ℤ)
    (hj : ∀ v : Fin I.n, (2 : ℝ) ^ (jOf v) ≤ I.depotDist v ∧ I.depotDist v < (2 : ℝ) ^ (jOf v + 1))
    (U : List (Fin I.n)) (tag : ℤ × Bool)
    (htag : ∀ v ∈ U, dyadicPartTag M s (jOf v) = tag)
    (hpos : 0 < (I.subinstance U).n) :
    0 < (I.subinstance U).minDist hpos ∧
      (I.subinstance U).maxDist hpos ≤ (2 : ℝ) ^ M * (I.subinstance U).minDist hpos := by
  have hMpos : 0 < M := by omega
  rcases tag with ⟨q, isBuf⟩
  have hbounds : ∀ v ∈ U,
      (if isBuf then (2 : ℝ) ^ (q * (M : ℤ) + (s : ℤ))
        else (2 : ℝ) ^ (q * (M : ℤ) + (s : ℤ) + 1)) ≤ I.depotDist v ∧
      I.depotDist v <
        (if isBuf then (2 : ℝ) ^ (q * (M : ℤ) + (s : ℤ) + 1)
          else (2 : ℝ) ^ ((q + 1) * (M : ℤ) + (s : ℤ))) := by
    intro v hv
    have hvtag := htag v hv
    unfold dyadicPartTag at hvtag
    have hq_eq : intFloorDivNat (jOf v - (s : ℤ)) M = q := congrArg Prod.fst hvtag
    have hb_eq : decide (intModNat (jOf v) M = s) = isBuf := congrArg Prod.snd hvtag
    have hqb := intFloorDivNat_bounds (jOf v - (s : ℤ)) hMpos
    rw [hq_eq] at hqb
    have hlo : q * (M : ℤ) + (s : ℤ) ≤ jOf v := by linarith [hqb.1]
    have hhi : jOf v < (q + 1) * (M : ℤ) + (s : ℤ) := by linarith [hqb.2]
    cases isBuf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne_mod : intModNat (jOf v) M ≠ s := by
        intro heq; rw [heq] at hb_eq; simp at hb_eq
      have hne_lo : jOf v ≠ q * (M : ℤ) + (s : ℤ) := by
        intro heq; rw [heq] at hne_mod; exact hne_mod (intModNat_mul_add_clean q hs).1
      have hlo1 : q * (M : ℤ) + (s : ℤ) + 1 ≤ jOf v := by omega
      have hhi1 : jOf v + 1 ≤ (q + 1) * (M : ℤ) + (s : ℤ) := by omega
      exact ⟨(zpow_le_zpow_right₀ (by norm_num) hlo1).trans (hj v).1,
        (hj v).2.trans_le (zpow_le_zpow_right₀ (by norm_num) hhi1)⟩
    · simp only [↓reduceIte]
      have heq_mod : intModNat (jOf v) M = s := of_decide_eq_true hb_eq
      have hjeq : jOf v = q * (M : ℤ) + (s : ℤ) := by
        have h := eq_mul_add_of_intModNat_eq hs heq_mod
        rwa [hq_eq] at h
      rw [← hjeq]
      exact hj v
  obtain ⟨iMin, hiMin⟩ := (I.subinstance U).exists_depotDist_eq_minDist hpos
  obtain ⟨iMax, hiMax⟩ := (I.subinstance U).exists_depotDist_eq_maxDist hpos
  have hvMin := hbounds (U.get iMin) (List.get_mem U iMin)
  have hvMax := hbounds (U.get iMax) (List.get_mem U iMax)
  have hdMin : (I.subinstance U).minDist hpos = I.depotDist (U.get iMin) := by
    rw [← hiMin, CVRPInstance.depotDist_eq, CVRPInstance.depotDist_eq]; rfl
  have hdMax : (I.subinstance U).maxDist hpos = I.depotDist (U.get iMax) := by
    rw [← hiMax, CVRPInstance.depotDist_eq, CVRPInstance.depotDist_eq]; rfl
  rw [hdMin, hdMax]
  cases isBuf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hvMin hvMax
    have hlo_pos : (0 : ℝ) < (2 : ℝ) ^ (q * (M : ℤ) + (s : ℤ) + 1) := zpow_pos (by norm_num) _
    have hratio : (2 : ℝ) ^ ((q + 1) * (M : ℤ) + (s : ℤ)) ≤
        (2 : ℝ) ^ M * (2 : ℝ) ^ (q * (M : ℤ) + (s : ℤ) + 1) := by
      rw [← zpow_natCast (2 : ℝ) M, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by linarith)
    exact ⟨lt_of_lt_of_le hlo_pos hvMin.1,
      hvMax.2.le.trans (hratio.trans (mul_le_mul_of_nonneg_left hvMin.1 (by positivity)))⟩
  · simp only [↓reduceIte] at hvMin hvMax
    have hlo_pos : (0 : ℝ) < (2 : ℝ) ^ (q * (M : ℤ) + (s : ℤ)) := zpow_pos (by norm_num) _
    have hratio : (2 : ℝ) ^ (q * (M : ℤ) + (s : ℤ) + 1) ≤
        (2 : ℝ) ^ M * (2 : ℝ) ^ (q * (M : ℤ) + (s : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) M, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact ⟨lt_of_lt_of_le hlo_pos hvMin.1,
      hvMax.2.le.trans (hratio.trans (mul_le_mul_of_nonneg_left hvMin.1 (by positivity)))⟩

private theorem filter_filter_and {α : Type*} (p q : α → Bool) (l : List α) :
    (l.filter p).filter q = l.filter fun x => p x && q x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

/-- **Dyadic Shift Existence Theorem**: for any instance `I` with positive terminal distances
and dyadic annulus indices `jOf v`, and any integer `M ≥ 2`, there exists a shift `s < M`
such that the sum of optimal costs across all nonempty parts induced by `dyadicPartTag M s`
is at most `(1 + 48 / M) * opt I`. -/
theorem exists_good_dyadic_shift (I : CVRPInstance) {M : ℕ} (hM : 2 ≤ M)
    (jOf : Fin I.n → ℤ)
    (hj : ∀ v : Fin I.n,
      (2 : ℝ) ^ (jOf v) ≤ I.depotDist v ∧ I.depotDist v < (2 : ℝ) ^ (jOf v + 1)) :
    let partOf (s : ℕ) (tag : ℤ × Bool) : List (Fin I.n) :=
      (List.finRange I.n).filter fun v => decide (dyadicPartTag M s (jOf v) = tag)
    let tagsOf (s : ℕ) : Finset (ℤ × Bool) :=
      Finset.univ.image fun v : Fin I.n => dyadicPartTag M s (jOf v)
    ∃ s < M,
      ∑ tag ∈ tagsOf s, opt (I.subinstance (partOf s tag)) ≤
        (1 + 48 / (M : ℝ)) * opt I := by
  intro partOf tagsOf
  have hMpos : 0 < M := by omega
  obtain ⟨OPT, hOPT_feas, hOPT_cost⟩ := exists_optimal I
  by_cases hn0 : I.n = 0
  · refine ⟨0, hMpos, ?_⟩
    have hempty : tagsOf 0 = ∅ := by
      ext tag; simp only [tagsOf, Finset.mem_image, Finset.notMem_empty, iff_false, not_exists]
      intro v; exact absurd v.2 (by omega)
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg (by positivity) (opt_nonneg I)
  have hn_pos : 0 < I.n := Nat.pos_of_ne_zero hn0
  let Jocc : Finset ℤ := Finset.univ.image jOf
  have hJocc_ne : Jocc.Nonempty :=
    ⟨jOf ⟨0, hn_pos⟩, Finset.mem_image.mpr ⟨⟨0, hn_pos⟩, Finset.mem_univ _, rfl⟩⟩
  let jLo : ℤ := Jocc.min' hJocc_ne
  let jHi : ℤ := Jocc.max' hJocc_ne
  let Jspan : Finset ℤ := Finset.Icc jLo jHi
  have hj_mem_span : ∀ v : Fin I.n, jOf v ∈ Jspan := fun v => by
    have hv : jOf v ∈ Jocc := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le Jocc _ hv, Finset.le_max' Jocc _ hv⟩
  let Jbuf (s : ℕ) : Finset ℤ := Jspan.filter fun j => intModNat j M = s
  -- Step 1: Bound the sum of interior-band optimal costs for each shift `s < M`.
  have hband_bound : ∀ s < M,
      ∑ tag ∈ (tagsOf s).filter (fun tag => tag.2 = false),
          opt (I.subinstance (partOf s tag)) ≤
        opt I + 2 * ∑ j ∈ Jbuf s,
          (OPT.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum := by
    intro s hs
    let bands := (tagsOf s).filter fun tag => tag.2 = false
    let isNonBufNat (i : ℕ) : Bool :=
      if h : i < I.n then decide (intModNat (jOf ⟨i, h⟩) M ≠ s) else false
    let bandKey (i : ℕ) : ℤ :=
      if h : i < I.n then intFloorDivNat (jOf ⟨i, h⟩ - (s : ℤ)) M else 0
    let runsOf (t : List ℕ) : List (List ℕ) :=
      splitRunsBy bandKey (t.filter isNonBufNat)
    let allRuns : List (List ℕ) := OPT.flatMap runsOf
    have hcross : ∀ a b : ℕ, isNonBufNat a = true → isNonBufNat b = true →
        bandKey a ≠ bandKey b →
        dist (I.posNat a) I.depot + dist I.depot (I.posNat b) - dist (I.posNat a) (I.posNat b) ≤
          2 * ∑ j ∈ Jbuf s, radialCharge I.depot j (I.posNat a) (I.posNat b) := by
      intro a b ha hb hne
      have halt : a < I.n := by by_contra h; simp [isNonBufNat, h] at ha
      have hblt : b < I.n := by by_contra h; simp [isNonBufNat, h] at hb
      rw [I.posNat_of_lt halt, I.posNat_of_lt hblt]
      set va : Fin I.n := ⟨a, halt⟩
      set vb : Fin I.n := ⟨b, hblt⟩
      have hja := hj va
      have hjb := hj vb
      rw [CVRPInstance.depotDist_eq] at hja hjb
      set qa := intFloorDivNat (jOf va - (s : ℤ)) M
      set qb := intFloorDivNat (jOf vb - (s : ℤ)) M
      have hqne : qa ≠ qb := by simpa [bandKey, halt, hblt, va, vb, qa, qb] using hne
      have hqa_b := intFloorDivNat_bounds (jOf va - (s : ℤ)) hMpos
      have hqb_b := intFloorDivNat_bounds (jOf vb - (s : ℤ)) hMpos
      have hma_ne : intModNat (jOf va) M ≠ s := by simpa [isNonBufNat, halt, va] using ha
      have hmb_ne : intModNat (jOf vb) M ≠ s := by simpa [isNonBufNat, hblt, vb] using hb
      have hex_jstar : ∃ jstar ∈ Jbuf s,
          (dist (I.pos va) I.depot < (2 : ℝ) ^ jstar ∧
            (2 : ℝ) ^ (jstar + 1) ≤ dist (I.pos vb) I.depot) ∨
          (dist (I.pos vb) I.depot < (2 : ℝ) ^ jstar ∧
            (2 : ℝ) ^ (jstar + 1) ≤ dist (I.pos va) I.depot) := by
        rcases lt_or_gt_of_ne hqne with hlt | hgt
        · let jstar : ℤ := (qa + 1) * (M : ℤ) + (s : ℤ)
          have hja_lt : jOf va + 1 ≤ jstar := by dsimp [jstar]; linarith [hqa_b.2]
          have hjb_gt : jstar + 1 ≤ jOf vb := by
            have h1 : qa + 1 ≤ qb := by omega
            have h2 : (qa + 1) * (M : ℤ) ≤ qb * (M : ℤ) := by nlinarith
            have hge : jstar ≤ jOf vb := by dsimp [jstar]; linarith [hqb_b.1]
            have hne' : jOf vb ≠ jstar := by
              intro heq; rw [heq] at hmb_ne; exact hmb_ne (intModNat_mul_add_clean (qa + 1) hs).1
            omega
          have hjstar_span : jstar ∈ Jspan := by
            have ha_s := Finset.mem_Icc.mp (hj_mem_span va)
            have hb_s := Finset.mem_Icc.mp (hj_mem_span vb)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          refine ⟨jstar,
            Finset.mem_filter.mpr ⟨hjstar_span, (intModNat_mul_add_clean (qa + 1) hs).1⟩,
            Or.inl ⟨?_, ?_⟩⟩
          · exact hja.2.trans_le (zpow_le_zpow_right₀ (by norm_num) hja_lt)
          · exact (zpow_le_zpow_right₀ (by norm_num) hjb_gt).trans hjb.1
        · let jstar : ℤ := (qb + 1) * (M : ℤ) + (s : ℤ)
          have hjb_lt : jOf vb + 1 ≤ jstar := by dsimp [jstar]; linarith [hqb_b.2]
          have hja_gt : jstar + 1 ≤ jOf va := by
            have h1 : qb + 1 ≤ qa := by omega
            have h2 : (qb + 1) * (M : ℤ) ≤ qa * (M : ℤ) := by nlinarith
            have hge : jstar ≤ jOf va := by dsimp [jstar]; linarith [hqa_b.1]
            have hne' : jOf va ≠ jstar := by
              intro heq; rw [heq] at hma_ne; exact hma_ne (intModNat_mul_add_clean (qb + 1) hs).1
            omega
          have hjstar_span : jstar ∈ Jspan := by
            have ha_s := Finset.mem_Icc.mp (hj_mem_span va)
            have hb_s := Finset.mem_Icc.mp (hj_mem_span vb)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          refine ⟨jstar,
            Finset.mem_filter.mpr ⟨hjstar_span, (intModNat_mul_add_clean (qb + 1) hs).1⟩,
            Or.inr ⟨?_, ?_⟩⟩
          · exact hjb.2.trans_le (zpow_le_zpow_right₀ (by norm_num) hjb_lt)
          · exact (zpow_le_zpow_right₀ (by norm_num) hja_gt).trans hja.1
      obtain ⟨jstar, hjstar_mem, hcases⟩ := hex_jstar
      have hsingle_le : radialCharge I.depot jstar (I.pos va) (I.pos vb) ≤
          ∑ j ∈ Jbuf s, radialCharge I.depot j (I.pos va) (I.pos vb) :=
        Finset.single_le_sum (fun j _ => radialCharge_nonneg I.depot j _ _) hjstar_mem
      have hpow2 : (2 : ℝ) ^ (jstar + 1) = 2 * (2 : ℝ) ^ jstar := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ jstar := zpow_pos (by norm_num) jstar
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hcl1 : clampRad I.depot jstar (I.pos va) = (2 : ℝ) ^ jstar := by
          unfold clampRad; rw [max_eq_left h1.le, min_eq_right (by linarith)]
        have hcl2 : clampRad I.depot jstar (I.pos vb) = (2 : ℝ) ^ (jstar + 1) := by
          unfold clampRad; rw [max_eq_right (by linarith), min_eq_left h2]
        have hrc : radialCharge I.depot jstar (I.pos va) (I.pos vb) = (2 : ℝ) ^ jstar := by
          unfold radialCharge; rw [hcl1, hcl2, hpow2,
            show 2 * (2 : ℝ) ^ jstar - (2 : ℝ) ^ jstar = (2 : ℝ) ^ jstar by ring,
            abs_of_pos h2pos]
        have htri := dist_triangle (I.pos vb) (I.pos va) I.depot
        rw [dist_comm (I.pos vb) (I.pos va), dist_comm (I.pos vb) I.depot] at htri
        linarith
      · have hcl1 : clampRad I.depot jstar (I.pos vb) = (2 : ℝ) ^ jstar := by
          unfold clampRad; rw [max_eq_left h1.le, min_eq_right (by linarith)]
        have hcl2 : clampRad I.depot jstar (I.pos va) = (2 : ℝ) ^ (jstar + 1) := by
          unfold clampRad; rw [max_eq_right (by linarith), min_eq_left h2]
        have hrc : radialCharge I.depot jstar (I.pos va) (I.pos vb) = (2 : ℝ) ^ jstar := by
          unfold radialCharge; rw [hcl1, hcl2, hpow2,
            show (2 : ℝ) ^ jstar - 2 * (2 : ℝ) ^ jstar = -(2 : ℝ) ^ jstar by ring,
            abs_neg, abs_of_pos h2pos]
        have htri := dist_triangle (I.pos va) (I.pos vb) I.depot
        have hcomm2 : dist I.depot (I.pos vb) = dist (I.pos vb) I.depot := dist_comm _ _
        linarith
    have hallRuns_cost : (allRuns.map (tourCost I)).sum ≤
        opt I + 2 * ∑ j ∈ Jbuf s,
          (OPT.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum := by
      have hper_tour : ∀ t ∈ OPT,
          ((runsOf t).map (tourCost I)).sum ≤
            tourCost I t +
              2 * ∑ j ∈ Jbuf s, radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot := by
        intro t ht
        set tA := t.filter isNonBufNat
        let tA_sub : List {i : ℕ // isNonBufNat i = true} :=
          tA.pmap (fun i hi => ⟨i, hi⟩) (fun i hi => (List.mem_filter.mp hi).2)
        have hsub_map : tA_sub.map Subtype.val = tA := by
          dsimp [tA_sub]; rw [List.map_pmap]; simp
        have hruns_eq : (runsOf t).map (fun r => tourCost I r) =
            (splitRunsBy (fun x : {i : ℕ // isNonBufNat i = true} => bandKey x.1) tA_sub).map
              (fun r => tourCostPoints I.depot (r.map fun x => I.posNat x.1)) := by
          have hcomm : ∀ (l : List {i : ℕ // isNonBufNat i = true}),
              splitRunsBy bandKey (l.map Subtype.val) =
                (splitRunsBy (fun x => bandKey x.1) l).map (List.map Subtype.val) := by
            intro l
            induction l with
            | nil => rfl
            | cons a as ih =>
              simp only [List.map_cons]
              conv_lhs => unfold splitRunsBy
              conv_rhs => unfold splitRunsBy
              rw [ih]
              cases h : splitRunsBy (fun x => bandKey x.1) as with
              | nil => simp
              | cons r rs =>
                cases r with
                | nil => simp
                | cons b bs =>
                  dsimp only
                  by_cases heq : bandKey a.1 = bandKey b.1 <;> simp [heq]
          dsimp only [runsOf]
          change (splitRunsBy bandKey tA).map (fun r => tourCost I r) = _
          rw [← hsub_map, hcomm, List.map_map]
          refine List.map_congr_left fun r _ => ?_
          simp only [Function.comp_apply, tourCost_eq, List.map_map]
          rfl
        rw [hruns_eq]
        have hsplit := splitRunsBy_tourCost_le I.depot (Jbuf s)
          (fun x : {i : ℕ // isNonBufNat i = true} => bandKey x.1)
          (fun x => I.posNat x.1)
          (fun a b hne => hcross a.1 b.1 a.2 b.2 hne) tA_sub
        have hmap_sub : tA_sub.map (fun x => I.posNat x.1) = tA.map I.posNat := by
          rw [← hsub_map, List.map_map]; rfl
        rw [hmap_sub] at hsplit
        have hsublist : (tA.map I.posNat).Sublist (t.map I.posNat) :=
          (List.filter_sublist).map I.posNat
        have hcost_le : tourCostPoints I.depot (tA.map I.posNat) ≤ tourCost I t := by
          rw [tourCost_eq]; exact tourCostPoints_sublist_le hsublist
        have hrad_le : ∑ j ∈ Jbuf s, radialWalkCharge I.depot j I.depot (tA.map I.posNat) I.depot ≤
            ∑ j ∈ Jbuf s, radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot :=
          Finset.sum_le_sum fun j _ => radialWalkCharge_sublist_le I.depot j hsublist _ _
        linarith
      have hflat_sum : (allRuns.map (tourCost I)).sum =
          (OPT.map fun t => ((runsOf t).map (tourCost I)).sum).sum := by
        dsimp only [allRuns]
        have hgen : ∀ L : List (List ℕ),
            ((L.flatMap runsOf).map (tourCost I)).sum =
              (L.map fun t => ((runsOf t).map (tourCost I)).sum).sum := by
          intro L; induction L with
          | nil => simp
          | cons t ts ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
        exact hgen OPT
      have hsum_comm : ∑ j ∈ Jbuf s,
            (OPT.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum =
          (OPT.map fun t =>
            ∑ j ∈ Jbuf s, radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum := by
        have hgen : ∀ L : List (List ℕ),
            ∑ j ∈ Jbuf s,
              (L.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum =
            (L.map fun t =>
              ∑ j ∈ Jbuf s, radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum := by
          intro L; induction L with
          | nil => simp
          | cons t ts ih => simp [Finset.sum_add_distrib, ih]
        exact hgen OPT
      rw [hflat_sum, hsum_comm, ← hOPT_cost, solCost_eq]
      have hmul : 2 * (OPT.map fun t =>
            ∑ j ∈ Jbuf s, radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum =
          (OPT.map fun t =>
            2 * ∑ j ∈ Jbuf s, radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum := by
        rw [list_sum_mul_left_real, List.map_map]; rfl
      rw [hmul]
      have hadd : ∀ L : List (List ℕ),
          (L.map (tourCost I)).sum +
            (L.map fun t =>
              2 * ∑ j ∈ Jbuf s, radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum =
          (L.map fun t => tourCost I t +
              2 * ∑ j ∈ Jbuf s,
                radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum := by
        intro L; induction L with
        | nil => simp
        | cons t ts ih => simp only [List.map_cons, List.sum_cons]; linarith
      rw [hadd OPT]
      exact List.sum_le_sum hper_tour
    have hrun_props : ∀ r ∈ allRuns,
        r ≠ [] ∧ (∀ i ∈ r, i < I.n ∧ isNonBufNat i = true) ∧
        (∀ i ∈ r, ∀ k ∈ r, bandKey i = bandKey k) ∧ tourDemand I r ≤ 1 := by
      intro r hr
      obtain ⟨t, htOPT, hrt⟩ := List.mem_flatMap.mp hr
      have hsp := splitRunsBy_nonempty_and_uniform bandKey (t.filter isNonBufNat) r hrt
      have hsub_r : r.Sublist (t.filter isNonBufNat) := by
        have hfl := splitRunsBy_flatten bandKey (t.filter isNonBufNat)
        rw [← hfl]; exact List.sublist_flatten_of_mem hrt
      have hsub_t : r.Sublist t := hsub_r.trans List.filter_sublist
      refine ⟨hsp.1, fun i hi => ?_, hsp.2, ?_⟩
      · have hfilt := List.mem_filter.mp (hsub_r.subset hi)
        exact ⟨hOPT_feas.mem_lt htOPT hfilt.1, hfilt.2⟩
      · calc
          tourDemand I r = (r.map I.demandNat).sum := tourDemand_eq I r
          _ ≤ (t.map I.demandNat).sum :=
            List.Sublist.sum_le_sum (hsub_t.map I.demandNat) fun x hx => by
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact I.demandNat_nonneg i
          _ = tourDemand I t := (tourDemand_eq I t).symm
          _ ≤ 1 := hOPT_feas.cap t htOPT
    have hopt_band : ∀ tag ∈ bands,
        opt (I.subinstance (partOf s tag)) ≤
          ((allRuns.filter fun r => decide (bandKey (r.headD 0) = tag.1)).map
            (tourCost I)).sum := by
      intro tag htag
      have htag_f : tag.2 = false := (Finset.mem_filter.mp htag).2
      set U := partOf s tag
      have hUnd : U.Nodup := (List.nodup_finRange I.n).filter _
      let runs_q := allRuns.filter fun r => decide (bandKey (r.headD 0) = tag.1)
      let reindex (i : ℕ) : ℕ :=
        if h : i < I.n then U.idxOf ⟨i, h⟩ else 0
      let S_q : CVRPSolution := runs_q.map fun r => r.map reindex
      have hmem_U : ∀ r ∈ runs_q, ∀ i ∈ r, ∃ hi : i < I.n, ⟨i, hi⟩ ∈ U := by
        intro r hr i hi
        have hrf := List.mem_filter.mp hr
        have hp := hrun_props r hrf.1
        have hhead_mem : r.headD 0 ∈ r := by
          cases r with
          | nil => exact absurd rfl hp.1
          | cons a _ => exact List.mem_cons_self
        have hkey_eq : bandKey i = tag.1 := by
          rw [hp.2.2.1 i hi (r.headD 0) hhead_mem]
          exact of_decide_eq_true hrf.2
        have hlt := (hp.2.1 i hi).1
        have hnb := (hp.2.1 i hi).2
        refine ⟨hlt, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩⟩
        have hq1 : intFloorDivNat (jOf ⟨i, hlt⟩ - (s : ℤ)) M = tag.1 := by
          simpa [bandKey, hlt] using hkey_eq
        have hne_s : intModNat (jOf ⟨i, hlt⟩) M ≠ s := by
          simpa [isNonBufNat, hlt] using hnb
        have hb1 : decide (intModNat (jOf ⟨i, hlt⟩) M = s) = false := decide_eq_false hne_s
        unfold dyadicPartTag
        exact Prod.ext hq1 (hb1.trans htag_f.symm)
      have hreindex_pos : ∀ r ∈ runs_q, ∀ i ∈ r,
          (I.subinstance U).posNat (reindex i) = I.posNat i := by
        intro r hr i hi
        obtain ⟨hi_lt, hvU⟩ := hmem_U r hr i hi
        have hidx_lt : U.idxOf ⟨i, hi_lt⟩ < U.length := List.idxOf_lt_length_iff.mpr hvU
        have hget : U[U.idxOf ⟨i, hi_lt⟩]'hidx_lt = ⟨i, hi_lt⟩ := List.getElem_idxOf hidx_lt
        simp only [reindex, hi_lt, ↓reduceDIte]
        rw [(I.subinstance U).posNat_of_lt hidx_lt, I.posNat_of_lt hi_lt]
        change I.pos (U[U.idxOf ⟨i, hi_lt⟩]'hidx_lt) = I.pos ⟨i, hi_lt⟩
        rw [hget]
      have hreindex_dem : ∀ r ∈ runs_q, ∀ i ∈ r,
          (I.subinstance U).demandNat (reindex i) = I.demandNat i := by
        intro r hr i hi
        obtain ⟨hi_lt, hvU⟩ := hmem_U r hr i hi
        have hidx_lt : U.idxOf ⟨i, hi_lt⟩ < U.length := List.idxOf_lt_length_iff.mpr hvU
        have hget : U[U.idxOf ⟨i, hi_lt⟩]'hidx_lt = ⟨i, hi_lt⟩ := List.getElem_idxOf hidx_lt
        simp only [reindex, hi_lt, ↓reduceDIte]
        rw [(I.subinstance U).demandNat_of_lt hidx_lt, I.demandNat_of_lt hi_lt]
        change I.demand (U[U.idxOf ⟨i, hi_lt⟩]'hidx_lt) = I.demand ⟨i, hi_lt⟩
        rw [hget]
      have hSq_feas : Feasible (I.subinstance U) S_q := by
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
          have hne := (hrun_props r (List.mem_filter.mp hr).1).1
          simp [hne]
        · have hflat_allRuns : allRuns.flatten.Perm (OPT.flatten.filter isNonBufNat) := by
            have hgen : ∀ L : List (List ℕ),
                (L.flatMap runsOf).flatten.Perm (L.flatten.filter isNonBufNat) := by
              intro L; induction L with
              | nil => simp
              | cons t ts ih =>
                simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons,
                  List.filter_append, runsOf, splitRunsBy_flatten]
                exact List.Perm.append_left _ ih
            exact hgen OPT
          have hflat_runs_q : runs_q.flatten.Perm
              (allRuns.flatten.filter fun i => decide (bandKey i = tag.1)) := by
            have hperm_flt : ∀ L : List (List ℕ),
                (∀ r ∈ L, r ≠ [] ∧ ∀ i ∈ r, ∀ k ∈ r, bandKey i = bandKey k) →
                (L.filter fun r => decide (bandKey (r.headD 0) = tag.1)).flatten =
                  L.flatten.filter fun i => decide (bandKey i = tag.1) := by
              intro L hL
              induction L with
              | nil => simp
              | cons r rs ih =>
                have hr_p := hL r List.mem_cons_self
                have hhd : r.headD 0 ∈ r := by
                  cases r with
                  | nil => exact absurd rfl hr_p.1
                  | cons a _ => exact List.mem_cons_self
                have hflt_r : r.filter (fun i => decide (bandKey i = tag.1)) =
                    if decide (bandKey (r.headD 0) = tag.1) then r else [] := by
                  split_ifs with hb
                  · rw [List.filter_eq_self]
                    intro i hi
                    rw [hr_p.2 i hi (r.headD 0) hhd]; exact hb
                  · rw [List.filter_eq_nil_iff]
                    intro i hi
                    rw [hr_p.2 i hi (r.headD 0) hhd]; exact hb
                simp only [List.filter_cons, List.flatten_cons, List.filter_append, hflt_r]
                split_ifs with hb
                · simp only [List.flatten_cons]
                  rw [ih fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')]
                · simp only [List.nil_append]
                  rw [ih fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')]
            rw [hperm_flt allRuns fun r hr => ⟨(hrun_props r hr).1, (hrun_props r hr).2.2.1⟩]
          have hflat_U : runs_q.flatten.Perm (U.map Fin.val) := by
            have h1 : runs_q.flatten.Perm
                ((List.range I.n).filter
                  fun i => isNonBufNat i && decide (bandKey i = tag.1)) := by
              have h2 := hflat_runs_q.trans (hflat_allRuns.filter _)
              have h3 := h2.trans ((hOPT_feas.covers_exact.filter _).filter _)
              rw [filter_filter_and] at h3
              exact h3
            have hU_eq_flt : U.map Fin.val =
                (List.range I.n).filter (fun i => isNonBufNat i && decide (bandKey i = tag.1)) := by
              dsimp only [U, partOf]
              rw [← map_val_finRange I.n, List.filter_map]
              congr 1
              refine List.filter_congr fun v _ => ?_
              simp only [Function.comp_apply, isNonBufNat, bandKey, v.2, ↓reduceDIte, dyadicPartTag]
              rw [Bool.eq_iff_iff, Bool.and_eq_true]
              constructor
              · intro heq
                have heq' := of_decide_eq_true heq
                have h1 := congrArg Prod.fst heq'
                have h2 := congrArg Prod.snd heq'
                rw [htag_f] at h2
                exact ⟨decide_eq_true (of_decide_eq_false h2), decide_eq_true h1⟩
              · rintro ⟨hne, hq⟩
                exact decide_eq_true (Prod.ext (of_decide_eq_true hq)
                  (by rw [htag_f, decide_eq_false (of_decide_eq_true hne)]))
            rw [hU_eq_flt]; exact h1
          have hSq_flat : S_q.flatten = runs_q.flatten.map reindex := by
            have hgen : ∀ L : List (List ℕ),
                (L.map fun r => r.map reindex).flatten = L.flatten.map reindex := by
              intro L; induction L with
              | nil => simp
              | cons r rs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
            exact hgen runs_q
          rw [hSq_flat]
          have hperm_idx := hflat_U.map reindex
          have hU_map_re : (U.map Fin.val).map reindex = List.range U.length := by
            rw [List.map_map]
            refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
            simp only [List.length_map] at hk1
            simp only [List.getElem_map, List.getElem_range, Function.comp_apply, reindex,
              (U[k]).2, ↓reduceDIte]
            exact idxOf_getElem_of_nodup hUnd k hk1
          rw [hU_map_re] at hperm_idx
          exact hperm_idx
        · intro t ht
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
          rw [tourDemand_eq, List.map_map]
          have heq : r.map ((I.subinstance U).demandNat ∘ reindex) = r.map I.demandNat :=
            List.map_congr_left fun i hi => hreindex_dem r hr i hi
          rw [heq, ← tourDemand_eq]
          exact (hrun_props r (List.mem_filter.mp hr).1).2.2.2
      have hSq_cost : solCost (I.subinstance U) S_q = (runs_q.map (tourCost I)).sum := by
        dsimp only [S_q]
        rw [solCost_eq, List.map_map]
        congr 1
        refine List.map_congr_left fun r hr => ?_
        simp only [Function.comp_apply, tourCost_eq, List.map_map]
        have hpos_eq : r.map ((I.subinstance U).posNat ∘ reindex) = r.map I.posNat :=
          List.map_congr_left fun i hi => hreindex_pos r hr i hi
        rw [hpos_eq]; rfl
      rw [← hSq_cost]
      exact opt_le_solCost hSq_feas
    have hsum_bands_le :
        ∑ tag ∈ bands, ((allRuns.filter fun r => decide (bandKey (r.headD 0) = tag.1)).map
            (tourCost I)).sum ≤ (allRuns.map (tourCost I)).sum := by
      have hgen : ∀ L : List (List ℕ),
          ∑ tag ∈ bands, ((L.filter fun r => decide (bandKey (r.headD 0) = tag.1)).map
              (tourCost I)).sum ≤ (L.map (tourCost I)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons r rs ih =>
          have hsplit : ∀ tag ∈ bands,
              (((r :: rs).filter fun x => decide (bandKey (x.headD 0) = tag.1)).map
                (tourCost I)).sum =
              (if bandKey (r.headD 0) = tag.1 then tourCost I r else 0) +
              ((rs.filter fun x => decide (bandKey (x.headD 0) = tag.1)).map (tourCost I)).sum := by
            intro tag _
            simp only [List.filter_cons]
            by_cases h1 : bandKey (r.headD 0) = tag.1
            · simp only [h1, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
            · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
          have hsingle : ∑ tag ∈ bands, (if bandKey (r.headD 0) = tag.1 then tourCost I r else 0) ≤
              tourCost I r := by
            by_cases hex : (bandKey (r.headD 0), false) ∈ bands
            · have honly : ∀ tag ∈ bands,
                  (if bandKey (r.headD 0) = tag.1 then tourCost I r else 0) =
                    if tag = (bandKey (r.headD 0), false) then tourCost I r else 0 := by
                intro tag htag
                have ht2 : tag.2 = false := (Finset.mem_filter.mp htag).2
                by_cases h1 : bandKey (r.headD 0) = tag.1
                · have h2 : tag = (bandKey (r.headD 0), false) := Prod.ext h1.symm ht2
                  rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
                    ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
                · have h2 : tag ≠ (bandKey (r.headD 0), false) :=
                    fun h => h1 (congrArg Prod.fst h).symm
                  simp only [h1, h2, ↓reduceIte]
              rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq' bands (bandKey (r.headD 0), false)]
              simp only [hex, ↓reduceIte]
              exact le_rfl
            · have hzero : ∀ tag ∈ bands,
                  (if bandKey (r.headD 0) = tag.1 then tourCost I r else 0) = 0 := by
                intro tag htag
                by_cases h1 : bandKey (r.headD 0) = tag.1
                · have ht2 : tag.2 = false := (Finset.mem_filter.mp htag).2
                  have htag_eq : tag = (bandKey (r.headD 0), false) := Prod.ext h1.symm ht2
                  exact absurd (htag_eq ▸ htag) hex
                · simp only [h1, ↓reduceIte]
              rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
              exact tourCost_nonneg I r
          linarith
      exact hgen allRuns
    exact (Finset.sum_le_sum hopt_band).trans (hsum_bands_le.trans hallRuns_cost)
  -- Step 2: Bound total buffer-annulus optimal cost across ALL `s ∈ range M` (`≤ 46 * opt I`).
  let annPart (j : ℤ) : List (Fin I.n) := (List.finRange I.n).filter fun v => decide (jOf v = j)
  have hbuf_total :
      ∑ s ∈ Finset.range M,
          ∑ tag ∈ (tagsOf s).filter (fun tag => tag.2 = true),
            opt (I.subinstance (partOf s tag)) ≤ 46 * opt I := by
    have hinner_eq : ∀ s ∈ Finset.range M,
        ∑ tag ∈ (tagsOf s).filter (fun tag => tag.2 = true),
            opt (I.subinstance (partOf s tag)) =
          ∑ j ∈ Jocc.filter (fun j => intModNat j M = s),
            opt (I.subinstance (annPart j)) := by
      intro s hs
      have hs_lt : s < M := Finset.mem_range.mp hs
      refine Finset.sum_bij (fun tag _ => tag.1 * (M : ℤ) + (s : ℤ)) ?_ ?_ ?_ ?_
      · intro tag htag
        have hmem := (Finset.mem_filter.mp htag).1
        have htrue := (Finset.mem_filter.mp htag).2
        obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp hmem
        unfold dyadicPartTag at hv_eq
        have hq : intFloorDivNat (jOf v - (s : ℤ)) M = tag.1 := congrArg Prod.fst hv_eq
        have hm : intModNat (jOf v) M = s :=
          of_decide_eq_true ((congrArg Prod.snd hv_eq).trans htrue)
        have hj_eq : jOf v = tag.1 * (M : ℤ) + (s : ℤ) := by
          have h := eq_mul_add_of_intModNat_eq hs_lt hm
          rwa [hq] at h
        rw [← hj_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hm⟩
      · intro a ha b hb heq
        have ha2 : a.2 = true := (Finset.mem_filter.mp ha).2
        have hb2 : b.2 = true := (Finset.mem_filter.mp hb).2
        have h1 : a.1 = b.1 := by nlinarith
        exact Prod.ext h1 (ha2.trans hb2.symm)
      · intro j hjf
        obtain ⟨hj_occ, hmod⟩ := Finset.mem_filter.mp hjf
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj_occ
        refine ⟨dyadicPartTag M s (jOf v), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩,
            by simp [dyadicPartTag, hmod]⟩
        · exact (eq_mul_add_of_intModNat_eq hs_lt hmod).symm
      · intro tag htag
        have htrue : tag.2 = true := (Finset.mem_filter.mp htag).2
        congr 2
        dsimp only [partOf, annPart]
        refine List.filter_congr fun v _ => ?_
        simp only [dyadicPartTag]
        rw [Bool.eq_iff_iff]
        constructor
        · intro heq
          have heq' := of_decide_eq_true heq
          have hq : intFloorDivNat (jOf v - (s : ℤ)) M = tag.1 := congrArg Prod.fst heq'
          have hm : intModNat (jOf v) M = s :=
            of_decide_eq_true ((congrArg Prod.snd heq').trans htrue)
          have h := eq_mul_add_of_intModNat_eq hs_lt hm
          rw [hq] at h
          exact decide_eq_true h
        · intro heq
          have heq' := of_decide_eq_true heq
          have hmod : intModNat (jOf v) M = s := by
            rw [heq']; exact (intModNat_mul_add_clean tag.1 hs_lt).1
          have hq : intFloorDivNat (jOf v - (s : ℤ)) M = tag.1 := by
            rw [heq', add_sub_cancel_right]
            have h0 : tag.1 * (M : ℤ) = tag.1 * (M : ℤ) + ((0 : ℕ) : ℤ) := by simp
            rw [h0]
            exact (intModNat_mul_add_clean tag.1 hMpos).2
          exact decide_eq_true (Prod.ext hq (by rw [htrue, decide_eq_true hmod]))
    rw [Finset.sum_congr rfl hinner_eq]
    have hfiber : ∑ s ∈ Finset.range M,
          ∑ j ∈ Jocc.filter (fun j => intModNat j M = s), opt (I.subinstance (annPart j)) =
        ∑ j ∈ Jocc, opt (I.subinstance (annPart j)) :=
      Finset.sum_fiberwise_of_maps_to
        (g := fun j => intModNat j M)
        (fun j _ => Finset.mem_range.mpr (intFloorDivNat_spec j hMpos).2)
        (fun j => opt (I.subinstance (annPart j)))
    rw [hfiber]
    exact sum_opt_annuli_le I Jocc annPart
      (fun j _ => (List.nodup_finRange I.n).filter _)
      (fun j _ v hv => by
        have heq : jOf v = j := of_decide_eq_true (List.mem_filter.mp hv).2
        rw [← heq]; exact hj v)
      (fun j1 _ j2 _ hne v hv1 hv2 => by
        have h1 : jOf v = j1 := of_decide_eq_true (List.mem_filter.mp hv1).2
        have h2 : jOf v = j2 := of_decide_eq_true (List.mem_filter.mp hv2).2
        exact hne (h1.symm.trans h2))
  -- Step 3: Bound total radial walk charge across ALL `s ∈ range M` (`≤ opt I`).
  have hrad_total :
      ∑ s ∈ Finset.range M, ∑ j ∈ Jbuf s,
          (OPT.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum ≤
        opt I := by
    have hfiber : ∑ s ∈ Finset.range M, ∑ j ∈ Jbuf s,
          (OPT.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum =
        ∑ j ∈ Jspan,
          (OPT.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum :=
      Finset.sum_fiberwise_of_maps_to
        (g := fun j => intModNat j M)
        (fun j _ => Finset.mem_range.mpr (intFloorDivNat_spec j hMpos).2)
        (fun j =>
          (OPT.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum)
    rw [hfiber, ← hOPT_cost, solCost_eq]
    have hcomm : ∀ L : List (List ℕ),
        ∑ j ∈ Jspan,
            (L.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum =
        (L.map fun t =>
            ∑ j ∈ Jspan, radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum := by
      intro L; induction L with
      | nil => simp
      | cons t ts ih => simp [Finset.sum_add_distrib, ih]
    rw [hcomm]
    refine List.sum_le_sum fun t _ => ?_
    have h1 := sum_radialWalkCharge_le I.depot Jspan I.depot (t.map I.posNat) I.depot
    have h2 : walkCostPoints I.depot (t.map I.posNat) I.depot = tourCost I t := by
      rw [tourCost_eq]
      cases h : t.map I.posNat with
      | nil => simp [walkCostPoints_nil, tourCostPoints_nil]
      | cons p ps => rw [tourCostPoints_cons]
    linarith
  -- Step 4: Sum over `s ∈ Finset.range M` and apply pigeonhole!
  have hsum_all :
      ∑ s ∈ Finset.range M, ∑ tag ∈ tagsOf s, opt (I.subinstance (partOf s tag)) ≤
        ((M : ℝ) + 48) * opt I := by
    have hsplit : ∀ s ∈ Finset.range M,
        ∑ tag ∈ tagsOf s, opt (I.subinstance (partOf s tag)) =
          (∑ tag ∈ (tagsOf s).filter (fun tag => tag.2 = false),
            opt (I.subinstance (partOf s tag))) +
          (∑ tag ∈ (tagsOf s).filter (fun tag => tag.2 = true),
            opt (I.subinstance (partOf s tag))) := fun s _ => by
      have hpart := (Finset.sum_filter_add_sum_filter_not (tagsOf s)
        (fun tag : ℤ × Bool => tag.2 = false)
        (fun tag => opt (I.subinstance (partOf s tag)))).symm
      rw [hpart]
      congr 2
      ext tag
      simp only [Finset.mem_filter]
      cases tag.2 <;> simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hbands_sum :
        ∑ s ∈ Finset.range M,
            ∑ tag ∈ (tagsOf s).filter (fun tag => tag.2 = false),
              opt (I.subinstance (partOf s tag)) ≤
          (M : ℝ) * opt I + 2 * opt I := by
      have h1 : ∑ s ∈ Finset.range M,
            ∑ tag ∈ (tagsOf s).filter (fun tag => tag.2 = false),
              opt (I.subinstance (partOf s tag)) ≤
          ∑ s ∈ Finset.range M, (opt I + 2 * ∑ j ∈ Jbuf s,
            (OPT.map fun t => radialWalkCharge I.depot j I.depot (t.map I.posNat) I.depot).sum) :=
        Finset.sum_le_sum fun s hs => hband_bound s (Finset.mem_range.mp hs)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum] at h1
      linarith
    linarith
  by_contra hnone
  push Not at hnone
  have hstrict : ∑ s ∈ Finset.range M, ((1 + 48 / (M : ℝ)) * opt I) <
      ∑ s ∈ Finset.range M, ∑ tag ∈ tagsOf s, opt (I.subinstance (partOf s tag)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hMpos.ne')
      fun s hs => hnone s (Finset.mem_range.mp hs)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hcancel : (M : ℝ) * ((1 + 48 / (M : ℝ)) * opt I) = ((M : ℝ) + 48) * opt I := by
    field_simp [hMne]
  linarith

/-- Upper bound `2 ^ ⌈96 / ε⌉₊ ≤ boundedDistConst ε` for all `0 < ε ≤ 2 ^ (-100)`. -/
theorem two_pow_le_boundedDistConst {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ (2 : ℝ) ^ (-100 : ℤ)) :
    (2 : ℝ) ^ (Nat.ceil (96 / ε)) ≤ boundedDistConst ε := by
  rw [boundedDistConst_eq]
  set x : ℝ := 1 / ε
  have hx_ge : (2 : ℝ) ^ (100 : ℕ) ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hε0]
    have hmul : (2 : ℝ) ^ (100 : ℕ) * (2 : ℝ) ^ (-100 : ℤ) = 1 := by
      rw [← zpow_natCast (2 : ℝ) 100, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 100]
  have hx_pos : 0 < x := by positivity
  have hx_ge1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith
  have hM_le : (Nat.ceil (96 / ε) : ℝ) ≤ 97 * x := by
    have hlt : (Nat.ceil (96 / ε) : ℝ) < 96 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h96 : 96 / ε = 96 * x := by dsimp [x]; ring
    linarith
  have h2_97_le_x : (2 : ℝ) ^ (97 : ℝ) ≤ x := by
    have h1 : (2 : ℝ) ^ (97 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show (97 : ℝ) = ((97 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  calc
    (2 : ℝ) ^ (Nat.ceil (96 / ε)) = (2 : ℝ) ^ ((Nat.ceil (96 / ε) : ℝ)) :=
      (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (97 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
    _ = ((2 : ℝ) ^ (97 : ℝ)) ^ x := by rw [← Real.rpow_mul (by norm_num)]
    _ ≤ x ^ x := Real.rpow_le_rpow (by positivity) h2_97_le_x hx_pos.le

end Papers.arxiv_2209_05520
