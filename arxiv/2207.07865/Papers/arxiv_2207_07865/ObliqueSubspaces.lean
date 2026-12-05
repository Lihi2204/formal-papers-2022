module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.Metric
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases

/-!
# Section 2.3: Oblique Subspaces and Inherited Taxicab Metrics

This module formalizes the oblique-plane results of Section 2.3 (`subspacesec`) of
*A new perspective on taxicab conic sections* (`arXiv:2207.07865`):

* Planes containing a single coordinate axis (`oneAxisPlane`) intersect `σ₁(0)` in rhombi and
  inherit a taxicab metric in stretched coordinates (`oneAxisPlaneIsometryEquiv`), yet no ambient
  taxicab isometry maps them to a coordinate plane
  (`not_exists_isometryEquiv_oneAxisPlane_coordPlane`).
* Planes containing no coordinate axis (`diagonalPlane`, `unitSumPlane`, `obliquePlane`) intersect
  `σ₁(0)` in hexagons (`obliquePlane_sphere_six_vertices`) and do not inherit a taxicab metric
  (`not_isometryEquiv_diagonalPlane`, `not_isometryEquiv_unitSumPlane`,
  `not_isometryEquiv_obliquePlane`).
-/

public section

namespace Papers.arxiv_2207_07865

open scoped BigOperators

section Subspaces

/-- Plane containing the `x₀`-axis (`A₁ * x₁ + A₂ * x₂ = 0`, with `A₁, A₂ ≠ 0`). -/
def oneAxisPlane (A₁ A₂ : ℝ) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | A₁ * x 1 + A₂ * x 2 = 0}

theorem oneAxisPlane_def (A₁ A₂ : ℝ) :
    oneAxisPlane A₁ A₂ = {x | A₁ * x 1 + A₂ * x 2 = 0} := by rfl

@[simp]
theorem mem_oneAxisPlane_iff {A₁ A₂ : ℝ} {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ oneAxisPlane A₁ A₂ ↔ A₁ * x 1 + A₂ * x 2 = 0 := by rfl

/-- Stretched-coordinate isometry equivalence from `oneAxisPlane A₁ A₂` (`A₁, A₂ ≠ 0`) onto
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
noncomputable def oneAxisPlaneIsometryEquiv {A₁ A₂ : ℝ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    oneAxisPlane A₁ A₂ ≃ᵢ PiLp 1 (fun _ : Fin 2 ↦ ℝ) where
  toFun x := mkVec2 (x.1 0) (((|A₁| + |A₂|) / |A₂|) * x.1 1)
  invFun u := ⟨mkVec3 (u 0) (|A₂| / (|A₁| + |A₂|) * u 1)
    (-(A₁ / A₂) * (|A₂| / (|A₁| + |A₂|) * u 1)), by
      simp only [mem_oneAxisPlane_iff, mkVec3_one, mkVec3_two]
      field_simp [hA₂]
      ring⟩
  left_inv x := by
    have hd : |A₁| + |A₂| ≠ 0 := (add_pos (abs_pos.mpr hA₁) (abs_pos.mpr hA₂)).ne'
    have hA₂' : |A₂| ≠ 0 := abs_ne_zero.mpr hA₂
    have hx : A₁ * x.1 1 + A₂ * x.1 2 = 0 := x.2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, mkVec3_zero, mkVec2_zero]
    · simp only [Fin.mk_one, mkVec3_one, mkVec2_one]
      field_simp [hd, hA₂']
    · simp only [Fin.reduceFinMk, mkVec3_two, mkVec2_one]
      field_simp [hd, hA₂', hA₂]
      linarith
  right_inv u := by
    have hd : |A₁| + |A₂| ≠ 0 := (add_pos (abs_pos.mpr hA₁) (abs_pos.mpr hA₂)).ne'
    have hA₂' : |A₂| ≠ 0 := abs_ne_zero.mpr hA₂
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, mkVec2_zero, mkVec3_zero]
    · simp only [Fin.mk_one, mkVec2_one, mkVec3_one]
      field_simp [hd, hA₂']
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    change dist (mkVec2 (x.1 0) (((|A₁| + |A₂|) / |A₂|) * x.1 1))
      (mkVec2 (y.1 0) (((|A₁| + |A₂|) / |A₂|) * y.1 1)) = dist x.1 y.1
    rw [dist_taxicab_fin2, dist_taxicab_fin3]
    simp only [mkVec2_zero, mkVec2_one]
    have hx : A₁ * x.1 1 + A₂ * x.1 2 = 0 := x.2
    have hy : A₁ * y.1 1 + A₂ * y.1 2 = 0 := y.2
    have hdiff2 : x.1 2 - y.1 2 = -(A₁ / A₂) * (x.1 1 - y.1 1) := by
      have : A₂ * (x.1 2 - y.1 2) = -(A₁ * (x.1 1 - y.1 1)) := by linarith
      field_simp [hA₂]
      linarith
    have hd_nonneg : 0 ≤ (|A₁| + |A₂|) / |A₂| := by positivity
    have hA₂' : |A₂| ≠ 0 := abs_ne_zero.mpr hA₂
    have hterm : |((|A₁| + |A₂|) / |A₂|) * x.1 1 - ((|A₁| + |A₂|) / |A₂|) * y.1 1| =
        |x.1 1 - y.1 1| + |x.1 2 - y.1 2| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hd_nonneg, hdiff2, abs_mul, abs_neg, abs_div]
      field_simp [hA₂']
      ring
    linarith

@[simp]
theorem oneAxisPlaneIsometryEquiv_apply {A₁ A₂ : ℝ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (x : oneAxisPlane A₁ A₂) :
    oneAxisPlaneIsometryEquiv hA₁ hA₂ x =
      mkVec2 (x.1 0) (((|A₁| + |A₂|) / |A₂|) * x.1 1) := by rfl

theorem nonempty_isometryEquiv_oneAxisPlane {A₁ A₂ : ℝ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    Nonempty (oneAxisPlane A₁ A₂ ≃ᵢ PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  ⟨oneAxisPlaneIsometryEquiv hA₁ hA₂⟩

private def HasUniqueMetricInterval (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  ∀ z w : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
    dist p z + dist z q = dist p q →
    dist p w + dist w q = dist p q →
    dist p z = dist p w → z = w

private lemma abs_between_eq_of_dist_eq {a b c₁ c₂ : ℝ}
    (h₁ : |a - c₁| + |c₁ - b| = |a - b|) (h₂ : |a - c₂| + |c₂ - b| = |a - b|)
    (hd : |a - c₁| = |a - c₂|) : c₁ = c₂ := by
  rcases le_total 0 (a - b) with hab | hab <;>
    rcases le_total 0 (a - c₁) with h1 | h1 <;> rcases le_total 0 (c₁ - b) with h2 | h2 <;>
    rcases le_total 0 (a - c₂) with h3 | h3 <;> rcases le_total 0 (c₂ - b) with h4 | h4 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hab, h1, h2, h3, h4] at h₁ h₂ hd <;>
    linarith

private lemma coord_between_of_dist_add_eq {p z q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h : dist p z + dist z q = dist p q) (i : Fin 3) :
    |p i - z i| + |z i - q i| = |p i - q i| := by
  rw [dist_taxicab_fin3, dist_taxicab_fin3, dist_taxicab_fin3] at h
  have h0 : |p 0 - q 0| ≤ |p 0 - z 0| + |z 0 - q 0| := abs_sub_le _ _ _
  have h1 : |p 1 - q 1| ≤ |p 1 - z 1| + |z 1 - q 1| := abs_sub_le _ _ _
  have h2 : |p 2 - q 2| ≤ |p 2 - z 2| + |z 2 - q 2| := abs_sub_le _ _ _
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

private lemma hasUniqueMetricInterval_of_atMostOneDiff {p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h : ∃ i : Fin 3, ∀ j ≠ i, p j = q j) : HasUniqueMetricInterval p q := by
  obtain ⟨i, hi⟩ := h
  intro z w hz hw hdist
  have hcoord_eq : ∀ j ≠ i, z j = p j ∧ w j = p j := by
    intro j hj
    have hzj := coord_between_of_dist_add_eq hz j
    have hwj := coord_between_of_dist_add_eq hw j
    rw [hi j hj, sub_self, abs_zero] at hzj hwj
    have hzp : |q j - z j| = 0 := by linarith [abs_nonneg (q j - z j), abs_nonneg (z j - q j)]
    have hwp : |q j - w j| = 0 := by linarith [abs_nonneg (q j - w j), abs_nonneg (w j - q j)]
    exact ⟨(sub_eq_zero.mp (abs_eq_zero.mp hzp)).symm.trans (hi j hj).symm,
      (sub_eq_zero.mp (abs_eq_zero.mp hwp)).symm.trans (hi j hj).symm⟩
  have hzi_wi : z i = w i := by
    refine abs_between_eq_of_dist_eq (coord_between_of_dist_add_eq hz i)
      (coord_between_of_dist_add_eq hw i) ?_
    rw [dist_taxicab_eq_sum, dist_taxicab_eq_sum] at hdist
    have hsz : ∑ j : Fin 3, |p j - z j| = |p i - z i| :=
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [(hcoord_eq j hj).1, sub_self, abs_zero])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi')
    have hsw : ∑ j : Fin 3, |p j - w j| = |p i - w i| :=
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [(hcoord_eq j hj).2, sub_self, abs_zero])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi')
    linarith
  ext k
  by_cases hk : k = i
  · subst hk; exact hzi_wi
  · rw [(hcoord_eq k hk).1, (hcoord_eq k hk).2]

private lemma atMostOneDiff_of_hasUniqueMetricInterval {p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h : HasUniqueMetricInterval p q) : ∃ i : Fin 3, ∀ j ≠ i, p j = q j := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j₁, _, hp1⟩ := hnot 0
  obtain ⟨j₂, hj₂₁, hp2⟩ := hnot j₁
  let t := min |p j₁ - q j₁| |p j₂ - q j₂|
  have ht_pos : 0 < t :=
    lt_min (abs_pos.mpr (sub_ne_zero.mpr hp1)) (abs_pos.mpr (sub_ne_zero.mpr hp2))
  let mkB : Fin 3 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
    fun j ↦ WithLp.toLp 1 (Function.update p j (if p j ≤ q j then p j + t else p j - t))
  have hstep : ∀ j : Fin 3, t ≤ |p j - q j| →
      dist p (mkB j) = t ∧ dist p (mkB j) + dist (mkB j) q = dist p q := by
    intro j htj
    let cj := if p j ≤ q j then p j + t else p j - t
    have hcj1 : |p j - cj| = t := by
      simp only [cj]; split_ifs <;> simp [abs_of_nonneg ht_pos.le]
    have hcj2 : |p j - cj| + |cj - q j| = |p j - q j| := by
      rcases le_total (p j) (q j) with hab | hba
      · rw [abs_of_nonpos (by linarith)] at htj
        simp only [cj, hab, ↓reduceIte]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
      · by_cases hab : p j ≤ q j
        · have : p j = q j := le_antisymm hab hba
          rw [this, sub_self, abs_zero] at htj; linarith
        · rw [abs_of_nonneg (by linarith)] at htj
          simp only [cj, hab, ↓reduceIte]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
    refine ⟨?_, ?_⟩
    · rw [dist_taxicab_eq_sum]
      refine (Finset.sum_eq_single j (fun k _ hk ↦ ?_)
        (fun hk ↦ absurd (Finset.mem_univ j) hk)).trans ?_
      · rw [show mkB j k = p k from Function.update_of_ne hk cj p, sub_self, abs_zero]
      · rw [show mkB j j = cj from Function.update_self j cj p]; exact hcj1
    · rw [dist_taxicab_eq_sum, dist_taxicab_eq_sum, dist_taxicab_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = j
      · subst hk; rw [show mkB k k = cj from Function.update_self k cj p]; exact hcj2
      · rw [show mkB j k = p k from Function.update_of_ne hk cj p, sub_self, abs_zero, zero_add]
  have hz := hstep j₁ (min_le_left _ _)
  have hw := hstep j₂ (min_le_right _ _)
  have hzw : mkB j₁ = mkB j₂ := h (mkB j₁) (mkB j₂) hz.2 hw.2 (hz.1.trans hw.1.symm)
  have hzj₁ : mkB j₁ j₁ = if p j₁ ≤ q j₁ then p j₁ + t else p j₁ - t :=
    Function.update_self j₁ _ p
  have hwj₁ : mkB j₂ j₁ = p j₁ := Function.update_of_ne hj₂₁.symm _ p
  rw [hzw, hwj₁] at hzj₁
  split_ifs at hzj₁ <;> linarith

private lemma hasUniqueMetricInterval_map
    (Φ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ᵢ PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    {p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h : HasUniqueMetricInterval (Φ p) (Φ q)) : HasUniqueMetricInterval p q := by
  intro z w hz hw hdist
  apply Φ.injective
  refine h (Φ z) (Φ w) ?_ ?_ ?_ <;> simpa [Φ.dist_eq]

/-- No ambient isometry of `(ℝ³, d)` maps `oneAxisPlane A₁ A₂` (`A₁, A₂ ≠ 0`) onto any
coordinate plane `{y | y k = h}`. -/
theorem not_exists_isometryEquiv_oneAxisPlane_coordPlane {A₁ A₂ : ℝ}
    (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) (k : Fin 3) (h : ℝ) :
    ¬ ∃ Φ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ᵢ PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      Φ '' oneAxisPlane A₁ A₂ = {y | y k = h} := by
  rintro ⟨Φ, hIm⟩
  let p₀ := Φ 0
  have hp₀ : p₀ k = h := by
    have hmem : p₀ ∈ {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | y k = h} :=
      hIm ▸ ⟨0, by simp [oneAxisPlane_def], rfl⟩
    exact hmem
  let j₀ : Fin 3 := k.succAbove 0
  let j₁ : Fin 3 := k.succAbove 1
  have hj₀k : j₀ ≠ k := Fin.succAbove_ne k 0
  have hj₁k : j₁ ≠ k := Fin.succAbove_ne k 1
  have hj₀₁ : j₀ ≠ j₁ := fun e ↦ absurd (Fin.succAbove_right_injective e) (by decide)
  let mkPt : Fin 3 → ℝ → PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
    fun i s ↦ p₀ + s • PiLp.single 1 i (1 : ℝ)
  have hmkPt_props : ∀ (i : Fin 3), i ≠ k → ∀ s : ℝ, s = 1 ∨ s = -1 →
      mkPt i s ∈ {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | y k = h} ∧
      dist p₀ (mkPt i s) = 1 ∧ HasUniqueMetricInterval p₀ (mkPt i s) := by
    intro i hik s hs
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [mkPt]
      rw [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hik), mul_zero, add_zero, hp₀]
    · rw [dist_comm, dist_eq_norm,
        show mkPt i s - p₀ = s • PiLp.single 1 i (1 : ℝ) by dsimp [mkPt]; abel,
        norm_smul, Real.norm_eq_abs]
      have hsingle : ‖(PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ = 1 := by
        rw [PiLp.norm_eq_of_L1]
        exact Finset.sum_eq_single i (fun r _ hri ↦ by simp [hri])
          (fun hi ↦ absurd (Finset.mem_univ i) hi) |>.trans (by simp)
      rw [hsingle, mul_one]
      rcases hs with rfl | rfl <;> norm_num
    · refine hasUniqueMetricInterval_of_atMostOneDiff ⟨i, fun r hri ↦ ?_⟩
      dsimp only [mkPt]
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hri), mul_zero, add_zero]
  let q : Fin 4 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
    ![mkPt j₀ 1, mkPt j₀ (-1), mkPt j₁ 1, mkPt j₁ (-1)]
  have hq_inj : Function.Injective q := by
    intro a b hab
    have h0 := congrArg (· j₀) hab
    have h1 := congrArg (· j₁) hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      simp only [q, mkPt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
        Matrix.tail_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, hj₀₁, hj₀₁.symm, mul_one, mul_zero, add_zero] at h0 h1
      linarith
  have hpull : ∀ m : Fin 4, ∃ x : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      Φ x = q m ∧ (x = mkVec3 1 0 0 ∨ x = mkVec3 (-1) 0 0) := by
    intro m
    have hqm : q m ∈ {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | y k = h} ∧
        dist p₀ (q m) = 1 ∧ HasUniqueMetricInterval p₀ (q m) := by
      fin_cases m
      · exact hmkPt_props j₀ hj₀k 1 (Or.inl rfl)
      · exact hmkPt_props j₀ hj₀k (-1) (Or.inr rfl)
      · exact hmkPt_props j₁ hj₁k 1 (Or.inl rfl)
      · exact hmkPt_props j₁ hj₁k (-1) (Or.inr rfl)
    obtain ⟨x, hx_plane, hxq⟩ := hIm.symm ▸ hqm.1
    refine ⟨x, hxq, ?_⟩
    have hx_dist : dist (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) x = 1 := by
      rw [← Φ.dist_eq, hxq]
      exact hqm.2.1
    have hx_uniq : HasUniqueMetricInterval 0 x :=
      hasUniqueMetricInterval_map Φ (by simpa [p₀, hxq] using hqm.2.2)
    obtain ⟨i, hi⟩ := atMostOneDiff_of_hasUniqueMetricInterval hx_uniq
    have hx_eq : A₁ * x 1 + A₂ * x 2 = 0 := hx_plane
    fin_cases i
    · have hx1 : x 1 = 0 := (hi 1 (by decide)).symm
      have hx2 : x 2 = 0 := (hi 2 (by decide)).symm
      rw [dist_taxicab_fin3] at hx_dist
      simp only [PiLp.zero_apply, zero_sub, abs_neg, hx1, hx2, abs_zero, add_zero] at hx_dist
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx_dist with hx0 | hx0
      · left; ext r; fin_cases r <;> simp [hx0, hx1, hx2]
      · right; ext r; fin_cases r <;> simp [hx0, hx1, hx2]
    · have hx0 : x 0 = 0 := (hi 0 (by decide)).symm
      have hx2 : x 2 = 0 := (hi 2 (by decide)).symm
      rw [hx2, mul_zero, add_zero] at hx_eq
      have hx1 : x 1 = 0 := (mul_eq_zero.mp hx_eq).resolve_left hA₁
      rw [dist_taxicab_fin3] at hx_dist
      simp [hx0, hx1, hx2] at hx_dist
    · have hx0 : x 0 = 0 := (hi 0 (by decide)).symm
      have hx1 : x 1 = 0 := (hi 1 (by decide)).symm
      rw [hx1, mul_zero, zero_add] at hx_eq
      have hx2 : x 2 = 0 := (mul_eq_zero.mp hx_eq).resolve_left hA₂
      rw [dist_taxicab_fin3] at hx_dist
      simp [hx0, hx1, hx2] at hx_dist
  choose x hxq hx_mem using hpull
  have hx_inj : Function.Injective x := fun a b e ↦ hq_inj (by rw [← hxq a, ← hxq b, e])
  rcases hx_mem 0 with h0 | h0 <;> rcases hx_mem 1 with h1 | h1 <;> rcases hx_mem 2 with h2 | h2
  all_goals first
    | exact absurd (hx_inj (h0.trans h1.symm)) (by decide)
    | exact absurd (hx_inj (h0.trans h2.symm)) (by decide)
    | exact absurd (hx_inj (h1.trans h2.symm)) (by decide)

/-- When `A₁ ≠ 0` and `A₂ ≠ 0`, `oneAxisPlane A₁ A₂` intersects the unit taxicab sphere in a
rhombus: its four vertices `(±1, 0, 0)` and `(0, ±A₂ / (|A₁| + |A₂|), ∓A₁ / (|A₁| + |A₂|))` lie in
`Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂`, and the intersection lies in their convex hull. -/
theorem oneAxisPlane_sphere_four_vertices {A₁ A₂ : ℝ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    let d := |A₁| + |A₂|
    let v₁ := mkVec3 1 0 0
    let v₂ := mkVec3 (-1) 0 0
    let v₃ := mkVec3 0 (A₂ / d) (-A₁ / d)
    let v₄ := mkVec3 0 (-A₂ / d) (A₁ / d)
    v₁ ∈ Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂ ∧
    v₂ ∈ Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂ ∧
    v₃ ∈ Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂ ∧
    v₄ ∈ Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂ ∧
    Metric.sphere (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 1 ∩ oneAxisPlane A₁ A₂ ⊆
      convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := by
  intro d v₁ v₂ v₃ v₄
  have hd_pos : 0 < d := add_pos (abs_pos.mpr hA₁) (abs_pos.mpr hA₂)
  have hv₁ : v₁ ∈ Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L1, Fin.sum_univ_three]
      simp [v₁]
    · simp [v₁, oneAxisPlane_def]
  have hv₂ : v₂ ∈ Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L1, Fin.sum_univ_three]
      simp [v₂]
    · simp [v₂, oneAxisPlane_def]
  have hv₃ : v₃ ∈ Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂ := by
    refine ⟨?_, ?_⟩
    · rw [mem_taxicabSphere_iff, Fin.sum_univ_three]
      simp only [v₃, mkVec3_zero, mkVec3_one, mkVec3_two, PiLp.zero_apply, sub_zero,
        abs_zero, zero_add]
      rw [abs_div, abs_div, abs_neg, abs_of_pos hd_pos, ← add_div, add_comm |A₂| |A₁|,
        div_self hd_pos.ne']
    · simp only [v₃, mem_oneAxisPlane_iff, mkVec3_one, mkVec3_two]
      ring
  have hv₄ : v₄ ∈ Metric.sphere 0 1 ∩ oneAxisPlane A₁ A₂ := by
    refine ⟨?_, ?_⟩
    · rw [mem_taxicabSphere_iff, Fin.sum_univ_three]
      simp only [v₄, mkVec3_zero, mkVec3_one, mkVec3_two, PiLp.zero_apply, sub_zero,
        abs_zero, zero_add]
      rw [abs_div, abs_div, abs_neg, abs_of_pos hd_pos, ← add_div, add_comm |A₂| |A₁|,
        div_self hd_pos.ne']
    · simp only [v₄, mem_oneAxisPlane_iff, mkVec3_one, mkVec3_two]
      ring
  refine ⟨hv₁, hv₂, hv₃, hv₄, ?_⟩
  intro x ⟨hxs, hxp⟩
  rw [mem_taxicabSphere_iff, Fin.sum_univ_three] at hxs
  simp only [PiLp.zero_apply, sub_zero] at hxs
  rw [mem_oneAxisPlane_iff] at hxp
  have hrel : |x 1| + |x 2| = d * |x 1 / A₂| := by
    have hx2 : x 2 = -(A₁ / A₂) * x 1 := by
      have : A₂ * x 2 = -(A₁ * x 1) := by linarith
      field_simp [hA₂]
      linarith
    rw [hx2, abs_mul, abs_neg, abs_div, abs_div]
    have hpow : |x 1| = |A₂| * (|x 1| / |A₂|) := by
      have hA₂pos : |A₂| ≠ 0 := abs_ne_zero.mpr hA₂
      field_simp [hA₂pos]
    conv_lhs => lhs; rw [hpow]
    have hmul : |A₁| / |A₂| * |x 1| = |A₁| * (|x 1| / |A₂|) := by ring
    rw [hmul, ← add_mul, add_comm |A₂| |A₁|]
  let t : ℝ := d * (x 1 / A₂)
  have ht_abs : |t| = |x 1| + |x 2| := by
    dsimp [t]
    rw [abs_mul, abs_of_pos hd_pos, hrel]
  have hx0_abs : |x 0| + |t| = 1 := by
    rw [ht_abs]
    linarith
  let w₁ := max (x 0) 0
  let w₂ := max (-x 0) 0
  let w₃ := max t 0
  let w₄ := max (-t) 0
  have hw_nonneg : 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ 0 ≤ w₄ :=
    ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
  have hw_sum : w₁ + w₂ + w₃ + w₄ = 1 := by
    have h0 : w₁ + w₂ = |x 0| := by
      dsimp [w₁, w₂]
      rcases le_total 0 (x 0) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    have ht : w₃ + w₄ = |t| := by
      dsimp [w₃, w₄]
      rcases le_total 0 t with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    linarith
  have hx_eq : w₁ • v₁ + w₂ • v₂ + w₃ • v₃ + w₄ • v₄ = x := by
    have h0sub : w₁ - w₂ = x 0 := by
      dsimp [w₁, w₂]
      rcases le_total 0 (x 0) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have htsub : w₃ - w₄ = t := by
      dsimp [w₃, w₄]
      rcases le_total 0 t with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hx1_eq : (w₃ - w₄) * (A₂ / d) = x 1 := by
      rw [htsub]
      dsimp [t]
      field_simp [hd_pos.ne', hA₂]
    have hx2_eq : (w₃ - w₄) * (-A₁ / d) = x 2 := by
      rw [htsub]
      dsimp [t]
      have hstep : d * (x 1 / A₂) * (-A₁ / d) = -(A₁ * x 1) / A₂ := by
        field_simp [hd_pos.ne', hA₂]
      rw [hstep]
      have hx2 : A₂ * x 2 = -(A₁ * x 1) := by linarith
      field_simp [hA₂]
      linarith
    ext i
    fin_cases i
    · dsimp only [Fin.zero_eta]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₁, v₂, v₃, v₄, mkVec3_zero]
      linarith
    · dsimp only [Fin.mk_one]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₁, v₂, v₃, v₄, mkVec3_one]
      have hmul1 : w₃ * (A₂ / d) + w₄ * (-A₂ / d) = (w₃ - w₄) * (A₂ / d) := by ring
      linarith
    · dsimp only [Fin.reduceFinMk]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₁, v₂, v₃, v₄, mkVec3_two]
      have hmul2 : w₃ * (-A₁ / d) + w₄ * (A₁ / d) = (w₃ - w₄) * (-A₁ / d) := by ring
      linarith
  let S : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := {v₁, v₂, v₃, v₄}
  have hc := convex_convexHull ℝ S
  let ws : Fin 4 → ℝ := ![w₁, w₂, w₃, w₄]
  let vs : Fin 4 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) := ![v₁, v₂, v₃, v₄]
  have hsum_mem : ∑ i : Fin 4, ws i • vs i ∈ convexHull ℝ S := by
    refine hc.sum_mem (fun i _ ↦ ?_) ?_ (fun i _ ↦ subset_convexHull ℝ S ?_)
    · fin_cases i <;> simp [ws, hw_nonneg.1, hw_nonneg.2.1, hw_nonneg.2.2.1, hw_nonneg.2.2.2]
    · simp [ws, Fin.sum_univ_four]
      linarith
    · fin_cases i <;> simp [vs, S]
  have hcomb : ∑ i : Fin 4, ws i • vs i = x := by
    rw [Fin.sum_univ_four, ← hx_eq]
    rfl
  rwa [hcomb] at hsum_mem

/-- The diagonal plane `{x : ℝ³ | x 0 + x 1 + x 2 = 0}` containing no coordinate lines. -/
@[expose] def diagonalPlane : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | x 0 + x 1 + x 2 = 0}

theorem diagonalPlane_def :
    diagonalPlane = {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | x 0 + x 1 + x 2 = 0} := rfl

@[simp]
theorem mem_diagonalPlane_iff {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ diagonalPlane ↔ x 0 + x 1 + x 2 = 0 := Iff.rfl

/-- The six vertices of the hexagon `Metric.sphere 0 1 ∩ diagonalPlane`. -/
theorem diagonalPlane_sphere_six_vertices :
    let v₁ := mkVec3 (1 / 2) (-1 / 2) 0
    let v₂ := mkVec3 (1 / 2) 0 (-1 / 2)
    let v₃ := mkVec3 0 (1 / 2) (-1 / 2)
    let v₄ := mkVec3 (-1 / 2) (1 / 2) 0
    let v₅ := mkVec3 (-1 / 2) 0 (1 / 2)
    let v₆ := mkVec3 0 (-1 / 2) (1 / 2)
    v₁ ∈ Metric.sphere 0 1 ∩ diagonalPlane ∧
    v₂ ∈ Metric.sphere 0 1 ∩ diagonalPlane ∧
    v₃ ∈ Metric.sphere 0 1 ∩ diagonalPlane ∧
    v₄ ∈ Metric.sphere 0 1 ∩ diagonalPlane ∧
    v₅ ∈ Metric.sphere 0 1 ∩ diagonalPlane ∧
    v₆ ∈ Metric.sphere 0 1 ∩ diagonalPlane := by
  intro v₁ v₂ v₃ v₄ v₅ v₆
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (try rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L1, Fin.sum_univ_three]) <;>
    simp [v₁, v₂, v₃, v₄, v₅, v₆] <;> norm_num

/-- General plane `{x : ℝ³ | A 0 * x 0 + A 1 * x 1 + A 2 * x 2 = c}`. -/
@[expose] def obliquePlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (c : ℝ) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | A 0 * x 0 + A 1 * x 1 + A 2 * x 2 = c}

theorem obliquePlane_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (c : ℝ) :
    obliquePlane A c = {x | A 0 * x 0 + A 1 * x 1 + A 2 * x 2 = c} := rfl

@[simp]
theorem mem_obliquePlane_iff {A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c : ℝ} :
    x ∈ obliquePlane A c ↔ A 0 * x 0 + A 1 * x 1 + A 2 * x 2 = c := Iff.rfl

private lemma abs_add_eq_of_mul_nonneg {a b : ℝ} (h : 0 ≤ a * b) : |a| + |b| = |a + b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
  · have hab0 : a = 0 ∨ b = 0 :=
      mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos ha hb) h)
    rcases hab0 with rfl | rfl <;> simp
  · have hab0 : a = 0 ∨ b = 0 :=
      mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg ha hb) h)
    rcases hab0 with rfl | rfl <;> simp
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]; ring

private lemma mem_convexHull_of_signed_combo {S : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    {p q x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hp : p ∈ S) (hnp : -p ∈ S)
    (hq : q ∈ S) (hnq : -q ∈ S) (α β : ℝ)
    (hsum : |α| + |β| = 1) (hx : α • p + β • q = x) :
    x ∈ convexHull ℝ S := by
  let p' := if 0 ≤ α then p else -p
  let q' := if 0 ≤ β then q else -q
  have hp' : p' ∈ convexHull ℝ S := subset_convexHull ℝ S (by dsimp [p']; split_ifs <;> assumption)
  have hq' : q' ∈ convexHull ℝ S := subset_convexHull ℝ S (by dsimp [q']; split_ifs <;> assumption)
  have hcomb : |α| • p' + |β| • q' = x := by
    rw [← hx]
    congr 1
    · rcases le_total 0 α with h | h
      · simp [p', h, abs_of_nonneg h]
      · simp only [p', abs_of_nonpos h, neg_smul]
        split_ifs with h0
        · simp [le_antisymm h h0]
        · simp [smul_neg]
    · rcases le_total 0 β with h | h
      · simp [q', h, abs_of_nonneg h]
      · simp only [q', abs_of_nonpos h, neg_smul]
        split_ifs with h0
        · simp [le_antisymm h h0]
        · simp [smul_neg]
  rw [← hcomb]
  exact (convex_convexHull ℝ S) hp' hq' (abs_nonneg α) (abs_nonneg β) hsum

/-- For any `A : ℝ³` with all coordinates nonzero, `obliquePlane A 0` intersects the unit
taxicab sphere in a hexagon with six vertices `±v₁, ±v₂, ±v₃`, and the intersection is
contained in their convex hull. -/
theorem obliquePlane_sphere_six_vertices {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : ∀ i : Fin 3, A i ≠ 0) :
    let d₀₁ := |A 0| + |A 1|
    let d₀₂ := |A 0| + |A 2|
    let d₁₂ := |A 1| + |A 2|
    let v₁ := mkVec3 (A 1 / d₀₁) (-A 0 / d₀₁) 0
    let v₂ := mkVec3 (A 2 / d₀₂) 0 (-A 0 / d₀₂)
    let v₃ := mkVec3 0 (A 2 / d₁₂) (-A 1 / d₁₂)
    v₁ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 ∧
    -v₁ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 ∧
    v₂ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 ∧
    -v₂ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 ∧
    v₃ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 ∧
    -v₃ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 ∧
    Metric.sphere (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 1 ∩ obliquePlane A 0 ⊆
      convexHull ℝ ({v₁, -v₁, v₂, -v₂, v₃, -v₃} : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := by
  intro d₀₁ d₀₂ d₁₂ v₁ v₂ v₃
  have hd₀₁ : 0 < d₀₁ := add_pos (abs_pos.mpr (hA 0)) (abs_pos.mpr (hA 1))
  have hd₀₂ : 0 < d₀₂ := add_pos (abs_pos.mpr (hA 0)) (abs_pos.mpr (hA 2))
  have hd₁₂ : 0 < d₁₂ := add_pos (abs_pos.mpr (hA 1)) (abs_pos.mpr (hA 2))
  have hneg_mem : ∀ v : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      v ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 →
      -v ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 := by
    rintro v ⟨hvs, hvp⟩
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using hvs
    · simp only [mem_obliquePlane_iff, PiLp.neg_apply] at hvp ⊢
      linarith
  have hv₁ : v₁ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 := by
    refine ⟨?_, ?_⟩
    · rw [mem_taxicabSphere_iff, Fin.sum_univ_three]
      simp only [v₁, mkVec3_zero, mkVec3_one, mkVec3_two, PiLp.zero_apply, sub_zero, abs_zero,
        add_zero, abs_div, abs_neg, abs_of_pos hd₀₁, ← add_div, add_comm |A 1| |A 0|]
      exact div_self hd₀₁.ne'
    · simp only [v₁, mem_obliquePlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]
      ring
  have hv₂ : v₂ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 := by
    refine ⟨?_, ?_⟩
    · rw [mem_taxicabSphere_iff, Fin.sum_univ_three]
      simp only [v₂, mkVec3_zero, mkVec3_one, mkVec3_two, PiLp.zero_apply, sub_zero, abs_zero,
        add_zero, abs_div, abs_neg, abs_of_pos hd₀₂, ← add_div, add_comm |A 2| |A 0|]
      exact div_self hd₀₂.ne'
    · simp only [v₂, mem_obliquePlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]
      ring
  have hv₃ : v₃ ∈ Metric.sphere 0 1 ∩ obliquePlane A 0 := by
    refine ⟨?_, ?_⟩
    · rw [mem_taxicabSphere_iff, Fin.sum_univ_three]
      simp only [v₃, mkVec3_zero, mkVec3_one, mkVec3_two, PiLp.zero_apply, sub_zero, abs_zero,
        zero_add, abs_div, abs_neg, abs_of_pos hd₁₂, ← add_div, add_comm |A 2| |A 1|]
      exact div_self hd₁₂.ne'
    · simp only [v₃, mem_obliquePlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]
      ring
  refine ⟨hv₁, hneg_mem v₁ hv₁, hv₂, hneg_mem v₂ hv₂, hv₃, hneg_mem v₃ hv₃, ?_⟩
  intro x ⟨hxs, hxp⟩
  rw [mem_taxicabSphere_iff, Fin.sum_univ_three] at hxs
  simp only [PiLp.zero_apply, sub_zero] at hxs
  rw [mem_obliquePlane_iff] at hxp
  let S : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := {v₁, -v₁, v₂, -v₂, v₃, -v₃}
  have hv₁S : v₁ ∈ S := by simp [S]
  have hnv₁S : -v₁ ∈ S := by simp [S]
  have hv₂S : v₂ ∈ S := by simp [S]
  have hnv₂S : -v₂ ∈ S := by simp [S]
  have hv₃S : v₃ ∈ S := by simp [S]
  have hnv₃S : -v₃ ∈ S := by simp [S]
  let u₀ := A 0 * x 0
  let u₁ := A 1 * x 1
  let u₂ := A 2 * x 2
  have case01 : (0 ≤ u₀ ∧ 0 ≤ u₁) ∨ (u₀ ≤ 0 ∧ u₁ ≤ 0) → x ∈ convexHull ℝ S := by
    intro h01
    let α := d₀₂ * (x 0 / A 2)
    let β := d₁₂ * (x 1 / A 2)
    have hx_eq : α • v₂ + β • v₃ = x := by
      ext i
      fin_cases i
      · simp [α, β, v₂, v₃]; field_simp [hd₀₂.ne', hA 2]
      · simp [α, β, v₂, v₃]; field_simp [hd₁₂.ne', hA 2]
      · simp [α, β, v₂, v₃]; field_simp [hd₀₂.ne', hd₁₂.ne', hA 2]; linarith
    have hα : |α| = |x 0| + |u₀ / A 2| := by
      dsimp [α]
      rw [abs_mul, abs_div, abs_of_pos hd₀₂]
      dsimp [d₀₂, u₀]
      rw [abs_div, abs_mul]; field_simp [abs_ne_zero.mpr (hA 2)]; ring
    have hβ : |β| = |x 1| + |u₁ / A 2| := by
      dsimp [β]
      rw [abs_mul, abs_div, abs_of_pos hd₁₂]
      dsimp [d₁₂, u₁]
      rw [abs_div, abs_mul]; field_simp [abs_ne_zero.mpr (hA 2)]; ring
    have hmul : 0 ≤ (u₀ / A 2) * (u₁ / A 2) := by
      rw [div_mul_div_comm, ← sq]
      refine div_nonneg ?_ (sq_nonneg _)
      rcases h01 with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_nonneg a b
      · exact mul_nonneg_of_nonpos_of_nonpos a b
    have hadd := abs_add_eq_of_mul_nonneg hmul
    have hu2 : u₀ / A 2 + u₁ / A 2 = -x 2 := by
      dsimp [u₀, u₁, u₂] at hxp ⊢
      field_simp [hA 2]
      linarith
    rw [hu2, abs_neg] at hadd
    exact mem_convexHull_of_signed_combo hv₂S hnv₂S hv₃S hnv₃S α β (by linarith) hx_eq
  have case02 : (0 ≤ u₀ ∧ 0 ≤ u₂) ∨ (u₀ ≤ 0 ∧ u₂ ≤ 0) → x ∈ convexHull ℝ S := by
    intro h02
    let α := d₀₁ * (x 0 / A 1)
    let β := d₁₂ * (x 2 / A 1)
    have hx_eq : α • v₁ + β • (-v₃) = x := by
      ext i
      fin_cases i
      · simp [α, β, v₁, v₃]; field_simp [hd₀₁.ne', hA 1]
      · simp [α, β, v₁, v₃]; field_simp [hd₀₁.ne', hd₁₂.ne', hA 1]; linarith
      · simp [α, β, v₁, v₃]; field_simp [hd₁₂.ne', hA 1]
    have hα : |α| = |x 0| + |u₀ / A 1| := by
      dsimp [α]
      rw [abs_mul, abs_div, abs_of_pos hd₀₁]
      dsimp [d₀₁, u₀]
      rw [abs_div, abs_mul]; field_simp [abs_ne_zero.mpr (hA 1)]; ring
    have hβ : |β| = |x 2| + |u₂ / A 1| := by
      dsimp [β]
      rw [abs_mul, abs_div, abs_of_pos hd₁₂]
      dsimp [d₁₂, u₂]
      rw [abs_div, abs_mul]; field_simp [abs_ne_zero.mpr (hA 1)]
    have hmul : 0 ≤ (u₀ / A 1) * (u₂ / A 1) := by
      rw [div_mul_div_comm, ← sq]
      refine div_nonneg ?_ (sq_nonneg _)
      rcases h02 with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_nonneg a b
      · exact mul_nonneg_of_nonpos_of_nonpos a b
    have hadd := abs_add_eq_of_mul_nonneg hmul
    have hu1 : u₀ / A 1 + u₂ / A 1 = -x 1 := by
      dsimp [u₀, u₁, u₂] at hxp ⊢
      field_simp [hA 1]
      linarith
    rw [hu1, abs_neg] at hadd
    exact mem_convexHull_of_signed_combo hv₁S hnv₁S hnv₃S (by simpa using hv₃S)
      α β (by linarith) hx_eq
  have case12 : (0 ≤ u₁ ∧ 0 ≤ u₂) ∨ (u₁ ≤ 0 ∧ u₂ ≤ 0) → x ∈ convexHull ℝ S := by
    intro h12
    let α := d₀₁ * (x 1 / A 0)
    let β := d₀₂ * (x 2 / A 0)
    have hx_eq : α • (-v₁) + β • (-v₂) = x := by
      ext i
      fin_cases i
      · simp [α, β, v₁, v₂]; field_simp [hd₀₁.ne', hd₀₂.ne', hA 0]; linarith
      · simp [α, β, v₁, v₂]; field_simp [hd₀₁.ne', hA 0]
      · simp [α, β, v₁, v₂]; field_simp [hd₀₂.ne', hA 0]
    have hα : |α| = |x 1| + |u₁ / A 0| := by
      dsimp [α]
      rw [abs_mul, abs_div, abs_of_pos hd₀₁]
      dsimp [d₀₁, u₁]
      rw [abs_div, abs_mul]; field_simp [abs_ne_zero.mpr (hA 0)]
    have hβ : |β| = |x 2| + |u₂ / A 0| := by
      dsimp [β]
      rw [abs_mul, abs_div, abs_of_pos hd₀₂]
      dsimp [d₀₂, u₂]
      rw [abs_div, abs_mul]; field_simp [abs_ne_zero.mpr (hA 0)]
    have hmul : 0 ≤ (u₁ / A 0) * (u₂ / A 0) := by
      rw [div_mul_div_comm, ← sq]
      refine div_nonneg ?_ (sq_nonneg _)
      rcases h12 with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_nonneg a b
      · exact mul_nonneg_of_nonpos_of_nonpos a b
    have hadd := abs_add_eq_of_mul_nonneg hmul
    have hu0 : u₁ / A 0 + u₂ / A 0 = -x 0 := by
      dsimp [u₀, u₁, u₂] at hxp ⊢
      field_simp [hA 0]
      linarith
    rw [hu0, abs_neg] at hadd
    exact mem_convexHull_of_signed_combo hnv₁S (by simpa using hv₁S) hnv₂S
      (by simpa using hv₂S) α β (by linarith) hx_eq
  rcases le_total 0 u₀ with h0 | h0 <;> rcases le_total 0 u₁ with h1 | h1 <;>
    rcases le_total 0 u₂ with h2 | h2
  · exact case01 (Or.inl ⟨h0, h1⟩)
  · exact case01 (Or.inl ⟨h0, h1⟩)
  · exact case02 (Or.inl ⟨h0, h2⟩)
  · exact case12 (Or.inr ⟨h1, h2⟩)
  · exact case12 (Or.inl ⟨h1, h2⟩)
  · exact case02 (Or.inr ⟨h0, h2⟩)
  · exact case01 (Or.inr ⟨h0, h1⟩)
  · exact case01 (Or.inr ⟨h0, h1⟩)

/-- The unit sphere slice `Metric.sphere 0 1 ∩ diagonalPlane` lies in the convex hull of its six
hexagon vertices. -/
theorem diagonalPlane_sphere_subset_convexHull :
    let v₁ := mkVec3 (1 / 2) (-1 / 2) 0
    let v₂ := mkVec3 (1 / 2) 0 (-1 / 2)
    let v₃ := mkVec3 0 (1 / 2) (-1 / 2)
    let v₄ := mkVec3 (-1 / 2) (1 / 2) 0
    let v₅ := mkVec3 (-1 / 2) 0 (1 / 2)
    let v₆ := mkVec3 0 (-1 / 2) (1 / 2)
    Metric.sphere (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 1 ∩ diagonalPlane ⊆
      convexHull ℝ ({v₁, v₂, v₃, v₄, v₅, v₆} : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := by
  intro v₁ v₂ v₃ v₄ v₅ v₆
  let A : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := mkVec3 1 1 1
  have hA : ∀ i : Fin 3, A i ≠ 0 := by intro i; fin_cases i <;> simp [A]
  have hsub := (obliquePlane_sphere_six_vertices hA).2.2.2.2.2.2
  have hplane : obliquePlane A 0 = diagonalPlane := by
    ext x
    simp [obliquePlane_def, diagonalPlane_def, A]
  have hd : |A 0| + |A 1| = 2 ∧ |A 0| + |A 2| = 2 ∧ |A 1| + |A 2| = 2 := by
    simp [A]; norm_num
  have hv₁ : mkVec3 (A 1 / (|A 0| + |A 1|)) (-A 0 / (|A 0| + |A 1|)) 0 = v₁ := by
    rw [hd.1]; simp [A, v₁]
  have hnv₁ : -mkVec3 (A 1 / (|A 0| + |A 1|)) (-A 0 / (|A 0| + |A 1|)) 0 = v₄ := by
    rw [hv₁]; ext i; fin_cases i <;> simp [v₁, v₄] <;> norm_num
  have hv₂ : mkVec3 (A 2 / (|A 0| + |A 2|)) 0 (-A 0 / (|A 0| + |A 2|)) = v₂ := by
    rw [hd.2.1]; simp [A, v₂]
  have hnv₂ : -mkVec3 (A 2 / (|A 0| + |A 2|)) 0 (-A 0 / (|A 0| + |A 2|)) = v₅ := by
    rw [hv₂]; ext i; fin_cases i <;> simp [v₂, v₅] <;> norm_num
  have hv₃ : mkVec3 0 (A 2 / (|A 1| + |A 2|)) (-A 1 / (|A 1| + |A 2|)) = v₃ := by
    rw [hd.2.2]; simp [A, v₃]
  have hnv₃ : -mkVec3 0 (A 2 / (|A 1| + |A 2|)) (-A 1 / (|A 1| + |A 2|)) = v₆ := by
    rw [hv₃]; ext i; fin_cases i <;> simp [v₃, v₆] <;> norm_num
  rw [hplane, hnv₁, hv₁, hnv₂, hv₂, hnv₃, hv₃] at hsub
  have hset : ({v₁, v₄, v₂, v₅, v₃, v₆} : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) =
      {v₁, v₂, v₃, v₄, v₅, v₆} := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [hset] at hsub

private lemma helly_three_balls_fin2_general {p₁ p₂ p₃ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)}
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃)
    (h₁₂ : dist p₁ p₂ ≤ r₁ + r₂) (h₂₃ : dist p₂ p₃ ≤ r₂ + r₃) (h₁₃ : dist p₁ p₃ ≤ r₁ + r₃) :
    ∃ m : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
      dist m p₁ ≤ r₁ ∧ dist m p₂ ≤ r₂ ∧ dist m p₃ ≤ r₃ := by
  let u₁ := p₁ 0 + p₁ 1
  let u₂ := p₂ 0 + p₂ 1
  let u₃ := p₃ 0 + p₃ 1
  let v₁ := p₁ 0 - p₁ 1
  let v₂ := p₂ 0 - p₂ 1
  let v₃ := p₃ 0 - p₃ 1
  have hu₁₂ : |u₁ - u₂| ≤ r₁ + r₂ :=
    (abs_add_le (p₁ 0 - p₂ 0) (p₁ 1 - p₂ 1)).trans_eq' (by dsimp [u₁, u₂]; ring_nf)
      |>.trans (by simpa [dist_taxicab_fin2] using h₁₂)
  have hu₂₃ : |u₂ - u₃| ≤ r₂ + r₃ :=
    (abs_add_le (p₂ 0 - p₃ 0) (p₂ 1 - p₃ 1)).trans_eq' (by dsimp [u₂, u₃]; ring_nf)
      |>.trans (by simpa [dist_taxicab_fin2] using h₂₃)
  have hu₁₃ : |u₁ - u₃| ≤ r₁ + r₃ :=
    (abs_add_le (p₁ 0 - p₃ 0) (p₁ 1 - p₃ 1)).trans_eq' (by dsimp [u₁, u₃]; ring_nf)
      |>.trans (by simpa [dist_taxicab_fin2] using h₁₃)
  have hv₁₂ : |v₁ - v₂| ≤ r₁ + r₂ :=
    (abs_sub (p₁ 0 - p₂ 0) (p₁ 1 - p₂ 1)).trans_eq' (by dsimp [v₁, v₂]; ring_nf)
      |>.trans (by simpa [dist_taxicab_fin2] using h₁₂)
  have hv₂₃ : |v₂ - v₃| ≤ r₂ + r₃ :=
    (abs_sub (p₂ 0 - p₃ 0) (p₂ 1 - p₃ 1)).trans_eq' (by dsimp [v₂, v₃]; ring_nf)
      |>.trans (by simpa [dist_taxicab_fin2] using h₂₃)
  have hv₁₃ : |v₁ - v₃| ≤ r₁ + r₃ :=
    (abs_sub (p₁ 0 - p₃ 0) (p₁ 1 - p₃ 1)).trans_eq' (by dsimp [v₁, v₃]; ring_nf)
      |>.trans (by simpa [dist_taxicab_fin2] using h₁₃)
  let uMax := max (u₁ - r₁) (max (u₂ - r₂) (u₃ - r₃))
  let uMin := min (u₁ + r₁) (min (u₂ + r₂) (u₃ + r₃))
  let vMax := max (v₁ - r₁) (max (v₂ - r₂) (v₃ - r₃))
  let vMin := min (v₁ + r₁) (min (v₂ + r₂) (v₃ + r₃))
  have hu_le : uMax ≤ uMin := by
    rcases abs_le.mp hu₁₂ with ⟨_, _⟩
    rcases abs_le.mp hu₂₃ with ⟨_, _⟩
    rcases abs_le.mp hu₁₃ with ⟨_, _⟩
    dsimp [uMax, uMin]; grind
  have hv_le : vMax ≤ vMin := by
    rcases abs_le.mp hv₁₂ with ⟨_, _⟩
    rcases abs_le.mp hv₂₃ with ⟨_, _⟩
    rcases abs_le.mp hv₁₃ with ⟨_, _⟩
    dsimp [vMax, vMin]; grind
  let uMid := (uMax + uMin) / 2
  let vMid := (vMax + vMin) / 2
  have hu_bd : ∀ u r, u - r ≤ uMax → uMin ≤ u + r → |uMid - u| ≤ r := by
    intro u r hmin hmax; rw [abs_le]; dsimp [uMid]; constructor <;> linarith
  have hv_bd : ∀ v r, v - r ≤ vMax → vMin ≤ v + r → |vMid - v| ≤ r := by
    intro v r hmin hmax; rw [abs_le]; dsimp [vMid]; constructor <;> linarith
  let m := mkVec2 ((uMid + vMid) / 2) ((uMid - vMid) / 2)
  have hsum_abs : ∀ a b : ℝ, |a| + |b| = max |a + b| |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      rcases le_total 0 (a + b) with hab | hab <;> rcases le_total 0 (a - b) with hsub | hsub <;>
      simp [abs_of_nonneg, abs_of_nonpos, ha, hb, hab, hsub] <;> grind
  have hdist_pt : ∀ (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (r : ℝ),
      |uMid - (p 0 + p 1)| ≤ r → |vMid - (p 0 - p 1)| ≤ r → dist m p ≤ r := by
    intro p r hup hvp
    rw [dist_taxicab_fin2]
    have ha : (m 0 - p 0) + (m 1 - p 1) = uMid - (p 0 + p 1) := by
      simp only [m, mkVec2_zero, mkVec2_one]; ring
    have hb : (m 0 - p 0) - (m 1 - p 1) = vMid - (p 0 - p 1) := by
      simp only [m, mkVec2_zero, mkVec2_one]; ring
    rw [hsum_abs, ha, hb]; exact max_le hup hvp
  refine ⟨m, hdist_pt p₁ r₁ ?_ ?_, hdist_pt p₂ r₂ ?_ ?_, hdist_pt p₃ r₃ ?_ ?_⟩
  · exact hu_bd u₁ r₁ (le_max_left _ _) (min_le_left _ _)
  · exact hv_bd v₁ r₁ (le_max_left _ _) (min_le_left _ _)
  · exact hu_bd u₂ r₂ (le_max_of_le_right (le_max_left _ _))
      (min_le_of_right_le (min_le_left _ _))
  · exact hv_bd v₂ r₂ (le_max_of_le_right (le_max_left _ _))
      (min_le_of_right_le (min_le_left _ _))
  · exact hu_bd u₃ r₃ (le_max_of_le_right (le_max_right _ _))
      (min_le_of_right_le (min_le_right _ _))
  · exact hv_bd v₃ r₃ (le_max_of_le_right (le_max_right _ _))
      (min_le_of_right_le (min_le_right _ _))

private lemma helly_three_balls_fin2 {p₁ p₂ p₃ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)} {r : ℝ}
    (h₁₂ : dist p₁ p₂ ≤ 2 * r) (h₂₃ : dist p₂ p₃ ≤ 2 * r) (h₁₃ : dist p₁ p₃ ≤ 2 * r) :
    ∃ m : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
      dist m p₁ ≤ r ∧ dist m p₂ ≤ r ∧ dist m p₃ ≤ r :=
  helly_three_balls_fin2_general (by linarith [dist_nonneg (x := p₁) (y := p₂)])
    (by linarith [dist_nonneg (x := p₁) (y := p₂)])
    (by linarith [dist_nonneg (x := p₁) (y := p₂)])
    (by linarith) (by linarith) (by linarith)

private lemma abs_coord_triple_lower (t : ℝ) :
    |t - 1| + |t - (-1 / 2)| + |t - (-1 / 2)| ≥ 2 + t := by
  have h : t - (-1 / 2) = t + 1 / 2 := by ring
  rw [h]
  rcases le_total t (-1 / 2) with h1 | h1
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total t 1 with h2 | h2
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- The diagonal plane `{x : ℝ³ | x 0 + x 1 + x 2 = 0}` does not inherit a 2D taxicab metric:
there is no isometric bijection onto `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (via Helly's 3-ball failure).
-/
theorem not_isometryEquiv_diagonalPlane :
    IsEmpty (diagonalPlane ≃ᵢ PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  refine ⟨fun φ ↦ ?_⟩
  let q₁ : diagonalPlane := ⟨mkVec3 1 (-1 / 2) (-1 / 2), by
    simp only [mem_diagonalPlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]; ring⟩
  let q₂ : diagonalPlane := ⟨mkVec3 (-1 / 2) 1 (-1 / 2), by
    simp only [mem_diagonalPlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]; ring⟩
  let q₃ : diagonalPlane := ⟨mkVec3 (-1 / 2) (-1 / 2) 1, by
    simp only [mem_diagonalPlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]; ring⟩
  have hd₁₂ : dist (φ q₁) (φ q₂) ≤ 2 * (3 / 2 : ℝ) := by
    rw [φ.dist_eq, Subtype.dist_eq, dist_taxicab_fin3]
    simp only [q₁, q₂, mkVec3_zero, mkVec3_one, mkVec3_two]
    norm_num
  have hd₂₃ : dist (φ q₂) (φ q₃) ≤ 2 * (3 / 2 : ℝ) := by
    rw [φ.dist_eq, Subtype.dist_eq, dist_taxicab_fin3]
    simp only [q₂, q₃, mkVec3_zero, mkVec3_one, mkVec3_two]
    norm_num
  have hd₁₃ : dist (φ q₁) (φ q₃) ≤ 2 * (3 / 2 : ℝ) := by
    rw [φ.dist_eq, Subtype.dist_eq, dist_taxicab_fin3]
    simp only [q₁, q₃, mkVec3_zero, mkVec3_one, mkVec3_two]
    norm_num
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := helly_three_balls_fin2 hd₁₂ hd₂₃ hd₁₃
  let z : diagonalPlane := φ.symm m
  have hz₁ : dist z.1 q₁.1 ≤ 3 / 2 := by
    simpa [z, ← Subtype.dist_eq, ← φ.dist_eq] using hm₁
  have hz₂ : dist z.1 q₂.1 ≤ 3 / 2 := by
    simpa [z, ← Subtype.dist_eq, ← φ.dist_eq] using hm₂
  have hz₃ : dist z.1 q₃.1 ≤ 3 / 2 := by
    simpa [z, ← Subtype.dist_eq, ← φ.dist_eq] using hm₃
  have hsum_le : dist z.1 q₁.1 + dist z.1 q₂.1 + dist z.1 q₃.1 ≤ 9 / 2 := by linarith
  have hsum_ge : 6 ≤ dist z.1 q₁.1 + dist z.1 q₂.1 + dist z.1 q₃.1 := by
    rw [dist_taxicab_fin3, dist_taxicab_fin3, dist_taxicab_fin3]
    simp only [q₁, q₂, q₃, mkVec3_zero, mkVec3_one, mkVec3_two]
    have h0 := abs_coord_triple_lower (z.1 0)
    have h1 := abs_coord_triple_lower (z.1 1)
    have h2 := abs_coord_triple_lower (z.1 2)
    have hzsum : z.1 0 + z.1 1 + z.1 2 = 0 := z.2
    linarith
  linarith

/-- The plane `{x : ℝ³ | x 0 + x 1 + x 2 = 1}` passing through `(1,0,0)`, `(0,1,0)`, and
`(0,0,1)` also fails to inherit a 2D taxicab metric. -/
theorem not_isometryEquiv_unitSumPlane :
    IsEmpty (unitSumPlane ≃ᵢ PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  refine ⟨fun ψ ↦ ?_⟩
  let s : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := mkVec3 (1 / 3) (1 / 3) (1 / 3)
  let shift : diagonalPlane ≃ᵢ unitSumPlane :=
    { toFun := fun x ↦ ⟨x.1 + s, by
        have hx := x.2
        simp only [mem_diagonalPlane_iff] at hx
        simp only [mem_unitSumPlane_iff, PiLp.add_apply, s, mkVec3_zero, mkVec3_one, mkVec3_two]
        linarith⟩
      invFun := fun y ↦ ⟨y.1 - s, by
        have hy := y.2
        simp only [mem_unitSumPlane_iff] at hy
        simp only [mem_diagonalPlane_iff, PiLp.sub_apply, s, mkVec3_zero, mkVec3_one, mkVec3_two]
        linarith⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.1 s)
      right_inv := fun y ↦ Subtype.ext (sub_add_cancel y.1 s)
      isometry_toFun := fun x y ↦ by
        rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, dist_add_right] }
  exact not_isometryEquiv_diagonalPlane.false (shift.trans ψ)

private lemma not_helly_triple {w₀ w₁ w₂ p₀ p₁ p₂ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : p₀ + p₁ + p₂ = 3)
    (h1 : w₀ * |p₀ - 3| + w₁ * |p₁| + w₂ * |p₂| ≤ 3 * w₀)
    (h2 : w₀ * |p₀| + w₁ * |p₁ - 3| + w₂ * |p₂| ≤ 3 * w₁)
    (h3 : w₀ * |p₀| + w₁ * |p₁| + w₂ * |p₂ - 3| ≤ 3 * w₂) : False := by
  have hb0 : 3 - p₀ ≤ |p₀ - 3| := by rw [abs_sub_comm]; exact le_abs_self _
  have hb1 : 3 - p₁ ≤ |p₁ - 3| := by rw [abs_sub_comm]; exact le_abs_self _
  have hb2 : 3 - p₂ ≤ |p₂ - 3| := by rw [abs_sub_comm]; exact le_abs_self _
  have hm0 : w₀ * (3 - p₀) ≤ w₀ * |p₀ - 3| := mul_le_mul_of_nonneg_left hb0 hw₀.le
  have hm1 : w₁ * (3 - p₁) ≤ w₁ * |p₁ - 3| := mul_le_mul_of_nonneg_left hb1 hw₁.le
  have hm2 : w₂ * (3 - p₂) ≤ w₂ * |p₂ - 3| := mul_le_mul_of_nonneg_left hb2 hw₂.le
  have ha0 : w₀ * p₀ ≤ w₀ * |p₀| := mul_le_mul_of_nonneg_left (le_abs_self p₀) hw₀.le
  have ha1 : w₁ * p₁ ≤ w₁ * |p₁| := mul_le_mul_of_nonneg_left (le_abs_self p₁) hw₁.le
  have ha2 : w₂ * p₂ ≤ w₂ * |p₂| := mul_le_mul_of_nonneg_left (le_abs_self p₂) hw₂.le
  have htot : w₀ * |p₀| + w₁ * |p₁| + w₂ * |p₂| ≤ 0 := by linarith
  have h0' : w₀ * |p₀| ≤ 0 := by
    linarith [mul_nonneg hw₁.le (abs_nonneg p₁), mul_nonneg hw₂.le (abs_nonneg p₂)]
  have h1' : w₁ * |p₁| ≤ 0 := by
    linarith [mul_nonneg hw₀.le (abs_nonneg p₀), mul_nonneg hw₂.le (abs_nonneg p₂)]
  have h2' : w₂ * |p₂| ≤ 0 := by
    linarith [mul_nonneg hw₀.le (abs_nonneg p₀), mul_nonneg hw₁.le (abs_nonneg p₁)]
  have hp0 : p₀ = 0 :=
    abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0' hw₀) (abs_nonneg p₀))
  have hp1 : p₁ = 0 :=
    abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1' hw₁) (abs_nonneg p₁))
  have hp2 : p₂ = 0 :=
    abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h2' hw₂) (abs_nonneg p₂))
  linarith

private lemma not_isometryEquiv_obliquePlane_zero {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : ∀ i : Fin 3, A i ≠ 0) :
    IsEmpty (obliquePlane A 0 ≃ᵢ PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  refine ⟨fun φ ↦ ?_⟩
  let q₁ : obliquePlane A 0 := ⟨mkVec3 (2 / A 0) (-1 / A 1) (-1 / A 2), by
    simp only [mem_obliquePlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]
    field_simp [hA 0, hA 1, hA 2]; ring⟩
  let q₂ : obliquePlane A 0 := ⟨mkVec3 (-1 / A 0) (2 / A 1) (-1 / A 2), by
    simp only [mem_obliquePlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]
    field_simp [hA 0, hA 1, hA 2]; ring⟩
  let q₃ : obliquePlane A 0 := ⟨mkVec3 (-1 / A 0) (-1 / A 1) (2 / A 2), by
    simp only [mem_obliquePlane_iff, mkVec3_zero, mkVec3_one, mkVec3_two]
    field_simp [hA 0, hA 1, hA 2]; ring⟩
  let r₀ := 3 / |A 0|
  let r₁ := 3 / |A 1|
  let r₂ := 3 / |A 2|
  have hd₁₂ : dist (φ q₁) (φ q₂) ≤ r₀ + r₁ := by
    rw [φ.dist_eq, Subtype.dist_eq, dist_taxicab_fin3]
    simp only [q₁, q₂, mkVec3_zero, mkVec3_one, mkVec3_two, sub_self, abs_zero, add_zero, r₀, r₁]
    have h0 : |2 / A 0 - -1 / A 0| = 3 / |A 0| := by
      have : 2 / A 0 - -1 / A 0 = 3 / A 0 := by ring
      rw [this, abs_div]; norm_num
    have h1 : |-1 / A 1 - 2 / A 1| = 3 / |A 1| := by
      have : -1 / A 1 - 2 / A 1 = -(3 / A 1) := by ring
      rw [this, abs_neg, abs_div]; norm_num
    rw [h0, h1]
  have hd₂₃ : dist (φ q₂) (φ q₃) ≤ r₁ + r₂ := by
    rw [φ.dist_eq, Subtype.dist_eq, dist_taxicab_fin3]
    simp only [q₂, q₃, mkVec3_zero, mkVec3_one, mkVec3_two, sub_self, abs_zero, zero_add, r₁, r₂]
    have h1 : |2 / A 1 - -1 / A 1| = 3 / |A 1| := by
      have : 2 / A 1 - -1 / A 1 = 3 / A 1 := by ring
      rw [this, abs_div]; norm_num
    have h2 : |-1 / A 2 - 2 / A 2| = 3 / |A 2| := by
      have : -1 / A 2 - 2 / A 2 = -(3 / A 2) := by ring
      rw [this, abs_neg, abs_div]; norm_num
    rw [h1, h2]
  have hd₁₃ : dist (φ q₁) (φ q₃) ≤ r₀ + r₂ := by
    rw [φ.dist_eq, Subtype.dist_eq, dist_taxicab_fin3]
    simp only [q₁, q₃, mkVec3_zero, mkVec3_one, mkVec3_two, sub_self, abs_zero, add_zero, r₀, r₂]
    have h0 : |2 / A 0 - -1 / A 0| = 3 / |A 0| := by
      have : 2 / A 0 - -1 / A 0 = 3 / A 0 := by ring
      rw [this, abs_div]; norm_num
    have h2 : |-1 / A 2 - 2 / A 2| = 3 / |A 2| := by
      have : -1 / A 2 - 2 / A 2 = -(3 / A 2) := by ring
      rw [this, abs_neg, abs_div]; norm_num
    rw [h0, h2]
  obtain ⟨m, hm₁, hm₂, hm₃⟩ :=
    helly_three_balls_fin2_general (by positivity) (by positivity) (by positivity) hd₁₂ hd₂₃ hd₁₃
  let z : obliquePlane A 0 := φ.symm m
  have hz₁ : dist z.1 q₁.1 ≤ r₀ := by simpa [z, ← Subtype.dist_eq, ← φ.dist_eq] using hm₁
  have hz₂ : dist z.1 q₂.1 ≤ r₁ := by simpa [z, ← Subtype.dist_eq, ← φ.dist_eq] using hm₂
  have hz₃ : dist z.1 q₃.1 ≤ r₂ := by simpa [z, ← Subtype.dist_eq, ← φ.dist_eq] using hm₃
  let p₀ := A 0 * z.1 0 + 1
  let p₁ := A 1 * z.1 1 + 1
  let p₂ := A 2 * z.1 2 + 1
  have hsum : p₀ + p₁ + p₂ = 3 := by
    have hzplane : A 0 * z.1 0 + A 1 * z.1 1 + A 2 * z.1 2 = 0 := z.2
    dsimp [p₀, p₁, p₂]; linarith
  have hterm3 : ∀ (a x : ℝ), a ≠ 0 → |x - 2 / a| = (1 / |a|) * |(a * x + 1) - 3| := by
    intro a x ha
    have : x - 2 / a = ((a * x + 1) - 3) / a := by field_simp [ha]; ring
    rw [this, abs_div, one_div_mul_eq_div]
  have hterm1 : ∀ (a x : ℝ), a ≠ 0 → |x - -1 / a| = (1 / |a|) * |a * x + 1| := by
    intro a x ha
    have : x - -1 / a = (a * x + 1) / a := by field_simp [ha]; ring
    rw [this, abs_div, one_div_mul_eq_div]
  rw [dist_taxicab_fin3] at hz₁ hz₂ hz₃
  simp only [q₁, q₂, q₃, mkVec3_zero, mkVec3_one, mkVec3_two] at hz₁ hz₂ hz₃
  rw [hterm3 (A 0) (z.1 0) (hA 0), hterm1 (A 1) (z.1 1) (hA 1),
    hterm1 (A 2) (z.1 2) (hA 2)] at hz₁
  rw [hterm1 (A 0) (z.1 0) (hA 0), hterm3 (A 1) (z.1 1) (hA 1),
    hterm1 (A 2) (z.1 2) (hA 2)] at hz₂
  rw [hterm1 (A 0) (z.1 0) (hA 0), hterm1 (A 1) (z.1 1) (hA 1),
    hterm3 (A 2) (z.1 2) (hA 2)] at hz₃
  exact not_helly_triple (one_div_pos.mpr (abs_pos.mpr (hA 0)))
    (one_div_pos.mpr (abs_pos.mpr (hA 1))) (one_div_pos.mpr (abs_pos.mpr (hA 2)))
    hsum (by convert hz₁ using 1; dsimp [r₀]; ring)
    (by convert hz₂ using 1; dsimp [r₁]; ring) (by convert hz₃ using 1; dsimp [r₂]; ring)

/-- Any plane `{x : ℝ³ | A 0 * x 0 + A 1 * x 1 + A 2 * x 2 = c}` with `A 0, A 1, A 2 ≠ 0`
contains no coordinate lines and does not inherit a 2D taxicab metric. -/
theorem not_isometryEquiv_obliquePlane {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : ∀ i : Fin 3, A i ≠ 0) (c : ℝ) :
    IsEmpty (obliquePlane A c ≃ᵢ PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  refine ⟨fun ψ ↦ ?_⟩
  let s : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := mkVec3 (c / A 0) 0 0
  let shift : obliquePlane A 0 ≃ᵢ obliquePlane A c :=
    { toFun := fun x ↦ ⟨x.1 + s, by
        have hx := x.2
        simp only [mem_obliquePlane_iff] at hx
        simp only [mem_obliquePlane_iff, PiLp.add_apply, s, mkVec3_zero, mkVec3_one, mkVec3_two]
        have h0 : A 0 * (x.1 0 + c / A 0) = A 0 * x.1 0 + c := by
          field_simp [hA 0]
        linarith⟩
      invFun := fun y ↦ ⟨y.1 - s, by
        have hy := y.2
        simp only [mem_obliquePlane_iff] at hy
        simp only [mem_obliquePlane_iff, PiLp.sub_apply, s, mkVec3_zero, mkVec3_one, mkVec3_two]
        have h0 : A 0 * (y.1 0 - c / A 0) = A 0 * y.1 0 - c := by
          field_simp [hA 0]
        linarith⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.1 s)
      right_inv := fun y ↦ Subtype.ext (sub_add_cancel y.1 s)
      isometry_toFun := fun x y ↦ by
        rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, dist_add_right] }
  exact (not_isometryEquiv_obliquePlane_zero hA).false (shift.trans ψ)

end Subspaces

end Papers.arxiv_2207_07865
