module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.Defs

/-!
# Pointed `C^0`-Gromov–Hausdorff Distance

This module formalizes Section 3 of `arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological
Stability for non-compact metric spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo
Osorio Acevedo) on canonical `Mathlib` metric carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».IsPointedGHApprox.exists_four_mul_symm`,
  `Papers.«arxiv-2204.06649».IsTwoPointedGHApprox.exists_four_mul_symm`: construction of a
  pointed (and two-pointed) `4ε`-approximation inverse from a forward `ε`-approximation when
  `0 < ε < 1 / 2`.
- `Papers.«arxiv-2204.06649».isPointedC0GHAdmissible_two_mul_of_c0GH`,
  `Papers.«arxiv-2204.06649».isPointedC0GHAdmissible_of_c0GH_of_dist_lt`: comparison from
  compact `C^0`-Gromov–Hausdorff approximations to pointed `C^0`-Gromov–Hausdorff admissibility,
  together with the `{0, n + 1}` separation family (`twoPointSpace`,
  `tendsto_pointedC0GHDist_twoPointSpace`, `ghApproxDist_twoPointSpace_ge`).
- `Papers.«arxiv-2204.06649».exists_isPointedC0GHAdmissible_iff`,
  `Papers.«arxiv-2204.06649».pointedC0GHEDist_lt_top_iff`,
  `Papers.«arxiv-2204.06649».pointedC0GHDist_nonneg`,
  `Papers.«arxiv-2204.06649».pointedC0GHDist_le_c0Dist`,
  `Papers.«arxiv-2204.06649».pointedC0GHDist_le_max_localC0Dist`,
  `Papers.«arxiv-2204.06649».exists_pointedC0GHDist_lt_localC0Dist`,
  `Papers.«arxiv-2204.06649».pointedC0GHDist_id_eq`,
  `Papers.«arxiv-2204.06649».pointedGHApproxDist_le_pointedC0GHDist`,
  `Papers.«arxiv-2204.06649».pointedC0GHEDist_eq_zero_iff`,
  `Papers.«arxiv-2204.06649».pointedC0GHDist_comm`,
  `Papers.«arxiv-2204.06649».pointedC0GHDist_triangle_lipschitzWith`,
  `Papers.«arxiv-2204.06649».pointedC0GHDist_triangle_lipschitzWith_one`,
  `Papers.«arxiv-2204.06649».isometry_and_surjective_of_tendsto_pointedC0GHEDist_zero`: all seven
  parts of Theorem 3.1.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 3 (L838–1092).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric
open scoped Topology ENNReal NNReal

universe u v w

/-! ### Private metric helpers -/

private lemma bddBelow_admissible {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) :
    BddBelow {ε : ℝ | IsPointedC0GHAdmissible ε x f y g} := ⟨0, fun _ h ↦ h.1.le⟩

private lemma bddBelow_pointedGHApprox {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) : BddBelow {ε : ℝ | 0 < ε ∧ (∃ i : X → Y, IsPointedGHApprox ε x y i) ∧
      (∃ j : Y → X, IsPointedGHApprox ε y x j)} := ⟨0, fun _ h ↦ h.1.le⟩

/-- Upper bound `pointedC0GHEDist x f y g ≤ ENNReal.ofReal ε` from admissibility at scale `ε`. -/
theorem pointedC0GHEDist_le_of_admissible {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {x : X} {f : X → X} {y : Y} {g : Y → Y}
    (h : IsPointedC0GHAdmissible ε x f y g) : pointedC0GHEDist x f y g ≤ ENNReal.ofReal ε :=
  iInf₂_le (f := fun δ (_ : IsPointedC0GHAdmissible δ x f y g) ↦ ENNReal.ofReal δ) ε h

private lemma exists_admissible_of_pointedC0GHEDist_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x : X} {f : X → X} {y : Y} {g : Y → Y} {c : ℝ≥0∞}
    (h : pointedC0GHEDist x f y g < c) :
    ∃ ε : ℝ, IsPointedC0GHAdmissible ε x f y g ∧ ENNReal.ofReal ε < c := by
  change (⨅ (ε : ℝ) (_ : IsPointedC0GHAdmissible ε x f y g), ENNReal.ofReal ε) < c at h
  simpa [iInf_lt_iff] using h

private lemma ec0Dist_comm {X Y : Type*} [PseudoMetricSpace Y] (u v : X → Y) :
    ec0Dist u v = ec0Dist v u :=
  iSup_congr fun z ↦ edist_comm (u z) (v z)

private lemma elocalC0Dist_comm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (x : X) (u v : X → Y) : elocalC0Dist ε x u v = elocalC0Dist ε x v u :=
  iSup_congr fun z ↦ iSup_congr fun _ ↦ edist_comm (u z) (v z)

private lemma edistortionOn_eq_zero_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {i : X → Y} {U : Set X} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p₁ ∈ U, ∀ p₂ ∈ U, dist (i p₁) (i p₂) = dist p₁ p₂) :
    edistortionOn i U < ENNReal.ofReal ε := by
  have hle := edistortionOn_le_of_forall (c := 0) fun p₁ hp₁ p₂ hp₂ ↦ by
    rw [h p₁ hp₁ p₂ hp₂, sub_self, abs_zero]
  rw [ENNReal.ofReal_zero] at hle; exact hle.trans_lt (ENNReal.ofReal_pos.mpr hε)

private lemma elocalC0Dist_eq_zero_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {x : X} {u v : X → Y} (hε : 0 < ε) (h : ∀ q ∈ Metric.ball x (1 / ε), u q = v q) :
    elocalC0Dist ε x u v < ENNReal.ofReal ε := by
  have hle : elocalC0Dist ε x u v ≤ ENNReal.ofReal 0 :=
    elocalC0Dist_le_of_forall fun q hq ↦ by rw [h q hq, dist_self]
  rw [ENNReal.ofReal_zero] at hle; exact hle.trans_lt (ENNReal.ofReal_pos.mpr hε)

private lemma ec0Dist_eq_zero_lt {X Y : Type*} [PseudoMetricSpace Y] {u v : X → Y} {ε : ℝ}
    (hε : 0 < ε) (h : ∀ p : X, u p = v p) : ec0Dist u v < ENNReal.ofReal ε := by
  have hle : ec0Dist u v ≤ ENNReal.ofReal 0 :=
    ec0Dist_le_of_forall fun p ↦ by rw [h p, dist_self]
  rw [ENNReal.ofReal_zero] at hle; exact hle.trans_lt (ENNReal.ofReal_pos.mpr hε)

private lemma isPointedGHApprox_id {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε)
    (z : X) : IsPointedGHApprox ε z z (id : X → X) := by
  refine isPointedGHApprox_iff.mpr
    ⟨hε, rfl, edistortionOn_eq_zero_lt hε fun _ _ _ _ ↦ rfl, fun p hp ↦ ?_⟩
  rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
  exact ⟨p, ⟨p, Metric.ball_subset_ball (by linarith) hp, rfl⟩, Metric.mem_ball_self hε⟩

private lemma one_div_four_mul_lt_one_div_sub {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    1 / (4 * ε) < 1 / ε - ε := by
  rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_left₀ (by positivity : 0 < 4 * ε)]
  have h1 : (1 / (4 * ε) + ε) * (4 * ε) = 1 + 4 * ε ^ 2 := by field_simp
  have h2 : (1 / ε) * (4 * ε) = 4 := by field_simp
  rw [h1, h2]; nlinarith

private lemma one_div_four_mul_add_two_mul_lt_one_div {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    1 / (4 * ε) + 2 * ε < 1 / ε := by
  rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < 4 * ε)]
  have h1 : (1 / (4 * ε) + 2 * ε) * (4 * ε) = 1 + 8 * ε ^ 2 := by field_simp; ring
  have h2 : (1 / ε) * (4 * ε) = 4 := by field_simp
  rw [h1, h2]; nlinarith

/-! ### Pointed and two-pointed `4ε`-approximation inverses -/

/-- Every two-pointed `ε`-Gromov–Hausdorff approximation `i : (X, x, f x) → (Y, y, g y)` with
`0 < ε < 1 / 2`, `(f x = x ↔ g y = y)`, and `dist x (f x) < 1 / ε ∨ 1 / (2 * ε) ≤ dist y (g y)`
admits a two-pointed `4ε`-Gromov–Hausdorff approximation `i' : (Y, y, g y) → (X, x, f x)`. -/
theorem IsTwoPointedGHApprox.exists_four_mul_symm {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {x : X} {f : X → X} {y : Y} {g : Y → Y} {i : X → Y}
    (hε : ε < 1 / 2) (hfg : f x = x ↔ g y = y)
    (hsep : dist x (f x) < 1 / ε ∨ 1 / (2 * ε) ≤ dist y (g y))
    (hi : IsTwoPointedGHApprox ε x (f x) y (g y) i) :
    ∃ i' : Y → X, IsTwoPointedGHApprox (4 * ε) y (g y) x (f x) i' := by
  classical
  rcases isTwoPointedGHApprox_iff.mp hi with ⟨hi₁, hi₂⟩
  rcases isPointedGHApprox_iff.mp hi₁ with ⟨hε₀, hix, hdis₁, hcov₁⟩
  rcases isPointedGHApprox_iff.mp hi₂ with ⟨-, hifx, hdis₂, hcov₂⟩
  have hrad := one_div_four_mul_lt_one_div_sub hε₀ hε
  have hrad₂ := one_div_four_mul_add_two_mul_lt_one_div hε₀ hε
  have hex : ∀ {zX : X} {zY : Y},
      Metric.ball zY (1 / ε - ε) ⊆ epsTube ε (i '' Metric.ball zX (1 / ε)) →
      ∀ q ∈ Metric.ball zY (1 / (4 * ε)), ∃ p ∈ Metric.ball zX (1 / ε), dist q (i p) < ε := by
    intro zX zY hcov q hq
    have hq' := hcov (Metric.ball_subset_ball hrad.le hq)
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂] at hq'
    rcases hq' with ⟨_, ⟨p, hp, rfl⟩, hpq⟩
    exact ⟨p, hp, Metric.mem_ball.mp hpq⟩
  let i' : Y → X := fun q ↦
    if q = y then x else if q = g y then f x
    else if hq₁ : q ∈ Metric.ball y (1 / (4 * ε)) then (hex hcov₁ q hq₁).choose
    else if hq₂ : q ∈ Metric.ball (g y) (1 / (4 * ε)) then (hex hcov₂ q hq₂).choose else x
  have hi'y : i' y = x := by simp only [i', ↓reduceIte]
  have hi'gy : i' (g y) = f x := by
    by_cases hgy : g y = y
    · simp only [i', hgy, ↓reduceIte, hfg.mpr hgy]
    · simp only [i', hgy, ↓reduceIte]
  have hhalf_gt : 1 / (4 * ε) < 1 / (2 * ε) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hmem₁ : ∀ q ∈ Metric.ball y (1 / (4 * ε)),
      i' q ∈ Metric.ball x (1 / ε) ∧ dist q (i (i' q)) < ε := fun q hq ↦ by
    by_cases hqy : q = y
    · subst hqy; rw [hi'y]
      exact ⟨Metric.mem_ball_self (one_div_pos.mpr hε₀), by rw [hix, dist_self]; exact hε₀⟩
    · by_cases hqgy : q = g y
      · subst hqgy; rw [hi'gy]
        rcases hsep with hfx | hfar
        · exact ⟨by rwa [Metric.mem_ball, dist_comm], by rw [hifx, dist_self]; exact hε₀⟩
        · exact absurd (Metric.mem_ball.mp hq) (by rw [dist_comm]; linarith)
      · have hdef : i' q = (hex hcov₁ q hq).choose := by
          simp only [i', hqy, hqgy, ↓reduceIte, hq, ↓reduceDIte]
        rw [hdef]; exact (hex hcov₁ q hq).choose_spec
  have hmem₂ : ∀ q ∈ Metric.ball (g y) (1 / (4 * ε)),
      i' q ∈ Metric.ball (f x) (1 / ε) ∧ dist q (i (i' q)) < ε := fun q hq ↦ by
    by_cases hqy : q = y
    · subst hqy; rw [hi'y]
      rcases hsep with hfx | hfar
      · exact ⟨Metric.mem_ball.mpr hfx, by rw [hix, dist_self]; exact hε₀⟩
      · exact absurd (Metric.mem_ball.mp hq) (by linarith)
    · by_cases hqgy : q = g y
      · subst hqgy; rw [hi'gy]
        exact ⟨Metric.mem_ball_self (one_div_pos.mpr hε₀), by rw [hifx, dist_self]; exact hε₀⟩
      · by_cases hq₁ : q ∈ Metric.ball y (1 / (4 * ε))
        · rcases hsep with hfx | hfar
          · obtain ⟨hp₁, hd₁⟩ := hmem₁ q hq₁
            have hfx_b : f x ∈ Metric.ball x (1 / ε) := by rwa [Metric.mem_ball, dist_comm]
            have hd_fx := abs_dist_sub_le_of_edistortionOn_le hε₀.le hdis₁.le hp₁ hfx_b
            rw [hifx] at hd_fx
            have htri := dist_triangle (i (i' q)) q (g y)
            rw [dist_comm (i (i' q)) q] at htri
            exact ⟨Metric.mem_ball.mpr (by linarith [(abs_le.mp hd_fx).1, Metric.mem_ball.mp hq]),
              hd₁⟩
          · have htri := dist_triangle y q (g y)
            rw [dist_comm y q] at htri
            exact absurd hfar (by linarith [Metric.mem_ball.mp hq₁, Metric.mem_ball.mp hq,
              show 1 / (4 * ε) + 1 / (4 * ε) = 1 / (2 * ε) by ring])
        · have hdef : i' q = (hex hcov₂ q hq).choose := by
            simp only [i', hqy, hqgy, ↓reduceIte, hq₁, hq, ↓reduceDIte]
          rw [hdef]; exact (hex hcov₂ q hq).choose_spec
  have hbuild : ∀ (zX : X) (zY : Y), i zX = zY →
      edistortionOn i (Metric.ball zX (1 / ε)) < ENNReal.ofReal ε →
      (∀ q ∈ Metric.ball zY (1 / (4 * ε)),
        i' q ∈ Metric.ball zX (1 / ε) ∧ dist q (i (i' q)) < ε) →
      i' zY = zX → IsPointedGHApprox (4 * ε) zY zX i' := fun zX zY hiz hdis hm hi'z ↦ by
    refine isPointedGHApprox_iff.mpr ⟨by positivity, hi'z, ?_, fun p hp ↦ ?_⟩
    · refine (edistortionOn_le_of_forall fun q₁ hq₁ q₂ hq₂ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith : 3 * ε < 4 * ε))
      obtain ⟨hp₁, hd₁⟩ := hm q₁ hq₁; obtain ⟨hp₂, hd₂⟩ := hm q₂ hq₂
      have hdis₁₂ := abs_dist_sub_le_of_edistortionOn_le hε₀.le hdis.le hp₁ hp₂
      have ht₁ := dist_triangle4 (i (i' q₁)) q₁ q₂ (i (i' q₂))
      have ht₂ := dist_triangle4 q₁ (i (i' q₁)) (i (i' q₂)) q₂
      rw [dist_comm (i (i' q₁)) q₁] at ht₁; rw [dist_comm (i (i' q₂)) q₂] at ht₂
      rw [abs_le] at hdis₁₂ ⊢; constructor <;> linarith
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      have hp_lt := Metric.mem_ball.mp hp
      have hp_b : p ∈ Metric.ball zX (1 / ε) := Metric.mem_ball.mpr (by linarith)
      have hip_b : i p ∈ Metric.ball zY (1 / (4 * ε)) := by
        have hd := abs_dist_sub_le_of_edistortionOn_le hε₀.le hdis.le hp_b
          (Metric.mem_ball_self (one_div_pos.mpr hε₀))
        rw [hiz] at hd; exact Metric.mem_ball.mpr (by linarith [(abs_le.mp hd).2])
      obtain ⟨hq_b, hdq⟩ := hm (i p) hip_b
      have hd_b := abs_dist_sub_le_of_edistortionOn_le hε₀.le hdis.le hp_b hq_b
      exact ⟨i' (i p), ⟨i p, hip_b, rfl⟩, Metric.mem_ball.mpr (by linarith [(abs_le.mp hd_b).1])⟩
  exact ⟨i', isTwoPointedGHApprox_iff.mpr
    ⟨hbuild x y hix hdis₁ hmem₁ hi'y, hbuild (f x) (g y) hifx hdis₂ hmem₂ hi'gy⟩⟩

/-- When `edistortionOn i (ball x (1 / ε) ∪ ball (f x) (1 / ε)) < ENNReal.ofReal ε`,
`0 < ε < 1 / 2`, and `(f x = x ↔ g y = y)`, a two-pointed `4ε`-inverse exists unconditionally. -/
theorem IsTwoPointedGHApprox.exists_four_mul_symm_of_union_edistortion {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ} {x : X} {f : X → X} {y : Y} {g : Y → Y}
    {i : X → Y} (hε : ε < 1 / 2) (hfg : f x = x ↔ g y = y)
    (hi : IsTwoPointedGHApprox ε x (f x) y (g y) i)
    (hun : edistortionOn i (Metric.ball x (1 / ε) ∪ Metric.ball (f x) (1 / ε)) <
      ENNReal.ofReal ε) :
    ∃ i' : Y → X, IsTwoPointedGHApprox (4 * ε) y (g y) x (f x) i' := by
  refine hi.exists_four_mul_symm hε hfg ?_
  by_cases hfar : 1 / (2 * ε) ≤ dist y (g y)
  · exact Or.inr hfar
  · push Not at hfar
    rcases isTwoPointedGHApprox_iff.mp hi with ⟨hi₁, hi₂⟩
    have hε₀ := (isPointedGHApprox_iff.mp hi₁).1
    have hd := abs_dist_sub_le_of_edistortionOn_le hε₀.le hun.le
      (Or.inl (Metric.mem_ball_self (one_div_pos.mpr hε₀)))
      (Or.inr (Metric.mem_ball_self (one_div_pos.mpr hε₀)))
    rw [(isPointedGHApprox_iff.mp hi₁).2.1, (isPointedGHApprox_iff.mp hi₂).2.1] at hd
    have hlt_inv : 1 / (2 * ε) + ε < 1 / ε := by
      rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < 2 * ε)]
      have hL : (1 / (2 * ε) + ε) * (2 * ε) = 1 + 2 * ε ^ 2 := by field_simp
      have hR : (1 / ε) * (2 * ε) = 2 := by field_simp
      rw [hL, hR]; nlinarith
    exact Or.inl (by linarith [(abs_le.mp hd).1])

/-- Every pointed `ε`-Gromov–Hausdorff approximation `i : X → Y` with `0 < ε < 1 / 2` admits a
pointed `4ε`-Gromov–Hausdorff approximation `i' : Y → X` in the reverse direction. -/
theorem IsPointedGHApprox.exists_four_mul_symm {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {x : X} {y : Y} {i : X → Y}
    (hε : ε < 1 / 2) (hi : IsPointedGHApprox ε x y i) :
    ∃ i' : Y → X, IsPointedGHApprox (4 * ε) y x i' := by
  have hε₀ : 0 < ε := (isPointedGHApprox_iff.mp hi).1
  obtain ⟨i', hi'⟩ := (isTwoPointedGHApprox_iff.mpr ⟨hi, hi⟩).exists_four_mul_symm
    (f := id) (g := id) hε (by simp) (Or.inl (by rw [id_eq, dist_self]; positivity))
  exact ⟨i', (isTwoPointedGHApprox_iff.mp hi').1⟩

/-! ### Comparison with global `C^0`-Gromov–Hausdorff distance and `{0, n + 1}` separation -/

private lemma isPointedGHApprox_two_mul_of_isGHApprox {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {ε : ℝ} {k : A → B} {a : A} {b : B}
    (hk : IsGHApprox ε k) (hka : k a = b) :
    IsPointedGHApprox (2 * ε) a b k := by
  rcases isGHApprox_iff.mp hk with ⟨hε, hdis, hcov⟩
  have hlt : ENNReal.ofReal ε < ENNReal.ofReal (2 * ε) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  refine isPointedGHApprox_iff.mpr
    ⟨by positivity, hka, (edistortionOn_mono k (subset_univ _)).trans_lt (hdis.trans hlt), ?_⟩
  intro q hq
  have hq_univ : q ∈ epsTube ε (range k) := by rw [hcov]; exact mem_univ q
  rw [epsTube_eq_biUnion_ball, mem_iUnion₂] at hq_univ ⊢
  rcases hq_univ with ⟨_, ⟨p, rfl⟩, hpq⟩
  have hpq_lt : dist q (k p) < ε := Metric.mem_ball.mp hpq
  have hd := abs_dist_sub_le_of_edistortion_le hε.le hdis.le p a
  rw [hka] at hd
  have hp_ball : p ∈ Metric.ball a (1 / (2 * ε)) := by
    have htri := dist_triangle (k p) q b
    rw [dist_comm (k p) q] at htri
    exact Metric.mem_ball.mpr (by linarith [(abs_le.mp hd).1, Metric.mem_ball.mp hq])
  exact ⟨k p, ⟨p, hp_ball, rfl⟩, Metric.mem_ball.mpr (by linarith)⟩

/-- Global `ε`-`C^0`-Gromov–Hausdorff approximations `i, j` preserving `(x, f x)` and `(y, g y)`
yield `IsPointedC0GHAdmissible (2 * ε) x f y g` on arbitrary pseudometric spaces. -/
theorem isPointedC0GHAdmissible_two_mul_of_c0GH {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {x : X} {f : X → X} {y : Y} {g : Y → Y}
    {i : X → Y} {j : Y → X}
    (hi : IsGHApprox ε i) (hj : IsGHApprox ε j)
    (hc0i : ec0Dist (g ∘ i) (i ∘ f) < ENNReal.ofReal ε)
    (hc0j : ec0Dist (j ∘ g) (f ∘ j) < ENNReal.ofReal ε)
    (hix : i x = y) (hifx : i (f x) = g y) (hjy : j y = x) (hjgy : j (g y) = f x) :
    IsPointedC0GHAdmissible (2 * ε) x f y g := by
  have hε : 0 < ε := (isGHApprox_iff.mp hi).1
  have hlt : ENNReal.ofReal ε < ENNReal.ofReal (2 * ε) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  refine isPointedC0GHAdmissible_iff.mpr ⟨by positivity, i, j,
    isTwoPointedGHApprox_iff.mpr ⟨isPointedGHApprox_two_mul_of_isGHApprox hi hix,
      isPointedGHApprox_two_mul_of_isGHApprox hi hifx⟩,
    isTwoPointedGHApprox_iff.mpr ⟨isPointedGHApprox_two_mul_of_isGHApprox hj hjy,
      isPointedGHApprox_two_mul_of_isGHApprox hj hjgy⟩, ?_, ?_⟩
  · exact ((iSup₂_le fun p _ ↦ le_iSup (fun z ↦ edist ((i ∘ f) z) ((g ∘ i) z)) p).trans_eq
      (ec0Dist_comm (i ∘ f) (g ∘ i))).trans_lt (hc0i.trans hlt)
  · exact (iSup₂_le fun q _ ↦ le_iSup (fun z ↦ edist ((j ∘ g) z) ((f ∘ j) z)) q).trans_lt
      (hc0j.trans hlt)

/-- When all points of `X` and `Y` lie within distance `1 / ε` of the basepoints and their images,
global `ε`-`C^0`-Gromov–Hausdorff approximations preserving `(x, f x)` and `(y, g y)` satisfy
`IsPointedC0GHAdmissible ε x f y g` at scale `ε` itself. -/
theorem isPointedC0GHAdmissible_of_c0GH_of_dist_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {x : X} {f : X → X} {y : Y} {g : Y → Y}
    {i : X → Y} {j : Y → X}
    (hi : IsGHApprox ε i) (hj : IsGHApprox ε j)
    (hc0i : ec0Dist (g ∘ i) (i ∘ f) < ENNReal.ofReal ε)
    (hc0j : ec0Dist (j ∘ g) (f ∘ j) < ENNReal.ofReal ε)
    (hix : i x = y) (hifx : i (f x) = g y) (hjy : j y = x) (hjgy : j (g y) = f x)
    (hX : ∀ p : X, dist p x < 1 / ε ∧ dist p (f x) < 1 / ε)
    (hY : ∀ q : Y, dist q y < 1 / ε ∧ dist q (g y) < 1 / ε) :
    IsPointedC0GHAdmissible ε x f y g := by
  rcases isGHApprox_iff.mp hi with ⟨hε, hdis_i, hcov_i⟩
  rcases isGHApprox_iff.mp hj with ⟨-, hdis_j, hcov_j⟩
  have hbx : Metric.ball x (1 / ε) = univ := eq_univ_of_forall fun p ↦ (hX p).1
  have hbfx : Metric.ball (f x) (1 / ε) = univ := eq_univ_of_forall fun p ↦ (hX p).2
  have hby : Metric.ball y (1 / ε) = univ := eq_univ_of_forall fun q ↦ (hY q).1
  have hbgy : Metric.ball (g y) (1 / ε) = univ := eq_univ_of_forall fun q ↦ (hY q).2
  have hdi : ∀ s : Set X, edistortionOn i s < ENNReal.ofReal ε :=
    fun s ↦ (edistortionOn_mono i (subset_univ s)).trans_lt hdis_i
  have hdj : ∀ s : Set Y, edistortionOn j s < ENNReal.ofReal ε :=
    fun s ↦ (edistortionOn_mono j (subset_univ s)).trans_lt hdis_j
  refine isPointedC0GHAdmissible_iff.mpr ⟨hε, i, j,
    isTwoPointedGHApprox_iff.mpr
      ⟨isPointedGHApprox_iff.mpr ⟨hε, hix, hdi _,
         by rw [hbx, image_univ, hcov_i]; exact subset_univ _⟩,
       isPointedGHApprox_iff.mpr ⟨hε, hifx, hdi _,
         by rw [hbfx, image_univ, hcov_i]; exact subset_univ _⟩⟩,
    isTwoPointedGHApprox_iff.mpr
      ⟨isPointedGHApprox_iff.mpr ⟨hε, hjy, hdj _,
         by rw [hby, image_univ, hcov_j]; exact subset_univ _⟩,
       isPointedGHApprox_iff.mpr ⟨hε, hjgy, hdj _,
         by rw [hbgy, image_univ, hcov_j]; exact subset_univ _⟩⟩, ?_, ?_⟩
  · exact ((iSup₂_le fun p _ ↦ le_iSup (fun z ↦ edist ((i ∘ f) z) ((g ∘ i) z)) p).trans_eq
      (ec0Dist_comm (i ∘ f) (g ∘ i))).trans_lt hc0i
  · exact (iSup₂_le fun q _ ↦ le_iSup (fun z ↦ edist ((j ∘ g) z) ((f ∘ j) z)) q).trans_lt hc0j

/-- The two-point subset `{0, n + 1} ⊆ ℝ` used to separate pointed and global `C^0`-GH
convergence. -/
def twoPointSpace (n : ℕ) : Set ℝ := {0, ((n + 1 : ℕ) : ℝ)}
/-- Basepoint `0` of `twoPointSpace n`. -/
def twoPointBase (n : ℕ) : twoPointSpace n := ⟨0, by simp [twoPointSpace]⟩
/-- Far point `n + 1` of `twoPointSpace n`. -/
def twoPointFar (n : ℕ) : twoPointSpace n := ⟨((n + 1 : ℕ) : ℝ), by simp [twoPointSpace]⟩
@[simp] theorem coe_twoPointBase (n : ℕ) : (twoPointBase n : ℝ) = 0 := rfl
@[simp] theorem coe_twoPointFar (n : ℕ) : (twoPointFar n : ℝ) = ((n + 1 : ℕ) : ℝ) := rfl
/-- Constant-zero self-map on `twoPointSpace n`, distinct from `id`. -/
def twoPointConstMap (n : ℕ) : twoPointSpace n → twoPointSpace n := fun _ ↦ twoPointBase n
/-- The singleton subset `{0} ⊆ ℝ`. -/
def zeroSingletonSpace : Set ℝ := {0}
/-- Basepoint `0` of `zeroSingletonSpace`. -/
def zeroSingletonBase : zeroSingletonSpace := ⟨0, by simp [zeroSingletonSpace]⟩

private lemma eq_zeroSingletonBase (q : zeroSingletonSpace) : q = zeroSingletonBase := by
  ext; exact mem_singleton_iff.mp q.2

private lemma twoPointSpace_cases (n : ℕ) (p : twoPointSpace n) :
    p = twoPointBase n ∨ p = twoPointFar n := by
  rcases p with ⟨t, ht⟩
  rcases (by simpa [twoPointSpace] using ht : t = 0 ∨ t = ((n + 1 : ℕ) : ℝ)) with rfl | rfl <;>
    [exact Or.inl rfl; exact Or.inr rfl]

private lemma dist_twoPointFar_base (n : ℕ) :
    dist (twoPointFar n) (twoPointBase n) = ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  simp only [twoPointFar, twoPointBase, Subtype.dist_eq, Real.dist_eq, sub_zero,
    abs_of_pos hn_pos]

private lemma isPointedGHApprox_const_of_ball_eq_singleton {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {ε : ℝ} {a : A} {b : B} (hε : 0 < ε)
    (ha : Metric.ball a (1 / ε) = {a}) (hb : Metric.ball b (1 / ε - ε) ⊆ {b}) :
    IsPointedGHApprox ε a b (fun _ ↦ b) := by
  refine isPointedGHApprox_iff.mpr ⟨hε, rfl,
    ha ▸ edistortionOn_eq_zero_lt hε fun p₁ hp₁ p₂ hp₂ ↦ ?_, fun q hq ↦ ?_⟩
  · rw [mem_singleton_iff.mp hp₁, mem_singleton_iff.mp hp₂, dist_self, dist_self]
  · rw [mem_singleton_iff.mp (hb hq), epsTube_eq_biUnion_ball, mem_iUnion₂]
    exact ⟨b, ⟨a, Metric.mem_ball_self (one_div_pos.mpr hε), rfl⟩, Metric.mem_ball_self hε⟩

private lemma ball_twoPointBase_eq_singleton {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hlt : 1 / ((n + 1 : ℕ) : ℝ) < ε) :
    Metric.ball (twoPointBase n) (1 / ε) = {twoPointBase n} := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hinv_lt : 1 / ε < ((n + 1 : ℕ) : ℝ) := by
    simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hn_pos) hlt
  ext p; simp only [Metric.mem_ball, mem_singleton_iff]
  rcases twoPointSpace_cases n p with rfl | rfl
  · simp [hε]
  · refine ⟨fun hd ↦ ?_, fun h ↦ ?_⟩
    · rw [dist_twoPointFar_base] at hd; linarith
    · have := congr_arg Subtype.val h; simp only [twoPointFar, twoPointBase] at this; linarith

private lemma isPointedC0GHAdmissible_twoPointSpace_of_gt {n : ℕ} {ε : ℝ}
    (hlt : 1 / ((n + 1 : ℕ) : ℝ) < ε) :
    IsPointedC0GHAdmissible ε (twoPointBase n) (twoPointConstMap n) zeroSingletonBase id := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hε : 0 < ε := (one_div_pos.mpr hn_pos).trans hlt
  have hbA := ball_twoPointBase_eq_singleton hε hlt
  have hbB : Metric.ball zeroSingletonBase (1 / ε) = {zeroSingletonBase} := by
    ext q; simp [eq_zeroSingletonBase q, hε]
  have hi := isPointedGHApprox_const_of_ball_eq_singleton hε hbA
    (fun q _ ↦ mem_singleton_iff.mpr (eq_zeroSingletonBase q))
  have hj := isPointedGHApprox_const_of_ball_eq_singleton hε hbB
    (fun (p : twoPointSpace n) hp ↦ hbA ▸ Metric.ball_subset_ball (by linarith) hp)
  exact isPointedC0GHAdmissible_iff.mpr ⟨hε, fun _ ↦ zeroSingletonBase, fun _ ↦ twoPointBase n,
    isTwoPointedGHApprox_iff.mpr ⟨hi, hi⟩, isTwoPointedGHApprox_iff.mpr ⟨hj, hj⟩,
    elocalC0Dist_eq_zero_lt hε fun _ _ ↦ rfl, elocalC0Dist_eq_zero_lt hε fun _ _ ↦ rfl⟩

/-- `twoPointConstMap n` is distinct from `id` for every `n : ℕ`. -/
theorem twoPointConstMap_ne_id (n : ℕ) : twoPointConstMap n ≠ id := fun h ↦ by
  have hval := congr_arg Subtype.val (congr_fun h (twoPointFar n))
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  simp only [twoPointConstMap, twoPointBase, twoPointFar, id_eq] at hval; linarith

/-- Exact value `pointedGHApproxDist (twoPointBase n) zeroSingletonBase = 1 / (n + 1 : ℝ)`. -/
theorem pointedGHApproxDist_twoPointSpace_eq (n : ℕ) :
    pointedGHApproxDist (twoPointBase n) zeroSingletonBase = 1 / ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hdiv_le : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 hn_pos.le
  rw [pointedGHApproxDist_def]; apply le_antisymm
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    set ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ) + δ / 2 with hε_def
    rcases isPointedC0GHAdmissible_iff.mp
        (isPointedC0GHAdmissible_twoPointSpace_of_gt (n := n) (ε := ε) (by linarith)) with
      ⟨hε_pos, i, j, hi, hj, -, -⟩
    linarith [csInf_le (bddBelow_pointedGHApprox (twoPointBase n) zeroSingletonBase)
      ⟨hε_pos, ⟨i, (isTwoPointedGHApprox_iff.mp hi).1⟩, ⟨j, (isTwoPointedGHApprox_iff.mp hj).1⟩⟩]
  · rcases isPointedC0GHAdmissible_iff.mp (isPointedC0GHAdmissible_twoPointSpace_of_gt (n := n)
        (ε := 1 / ((n + 1 : ℕ) : ℝ) + 1) (by linarith)) with ⟨hr_pos, i0, j0, hi0, hj0, -, -⟩
    refine le_csInf ⟨_, hr_pos, ⟨i0, (isTwoPointedGHApprox_iff.mp hi0).1⟩,
        ⟨j0, (isTwoPointedGHApprox_iff.mp hj0).1⟩⟩ fun ε hε ↦ ?_
    rcases hε with ⟨hε_pos, ⟨i, hi⟩, -⟩
    by_contra! hlt
    have hfar : twoPointFar n ∈ Metric.ball (twoPointBase n) (1 / ε) := by
      rw [Metric.mem_ball, dist_twoPointFar_base]
      simpa using one_div_lt_one_div_of_lt hε_pos hlt
    have hd := abs_dist_sub_le_of_edistortionOn_le hε_pos.le
      (isPointedGHApprox_iff.mp hi).2.2.1.le hfar (Metric.mem_ball_self (one_div_pos.mpr hε_pos))
    rw [eq_zeroSingletonBase (i (twoPointFar n)), eq_zeroSingletonBase (i (twoPointBase n)),
      dist_self, dist_twoPointFar_base, zero_sub, abs_neg, abs_of_pos hn_pos] at hd
    linarith

/-- Pointed Gromov–Hausdorff convergence `(twoPointSpace n, 0) → ({0}, 0)`. -/
theorem tendsto_pointedGHApproxDist_twoPointSpace :
    Tendsto (fun n ↦ pointedGHApproxDist (twoPointBase n) zeroSingletonBase) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by
    rw [pointedGHApproxDist_twoPointSpace_eq, Nat.cast_add, Nat.cast_one]

/-- Exact value `pointedC0GHDist (twoPointBase n) (twoPointConstMap n) zeroSingletonBase id =
1 / (n + 1 : ℝ)`. -/
theorem pointedC0GHDist_twoPointSpace_eq (n : ℕ) :
    pointedC0GHDist (twoPointBase n) (twoPointConstMap n) zeroSingletonBase id =
      1 / ((n + 1 : ℕ) : ℝ) := by
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    set ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ) + δ / 2 with hε_def
    have hle := csInf_le
      (bddBelow_admissible (twoPointBase n) (twoPointConstMap n) zeroSingletonBase id)
      (isPointedC0GHAdmissible_twoPointSpace_of_gt (n := n) (ε := ε) (by linarith))
    rw [pointedC0GHDist_def]; linarith
  · rw [← pointedGHApproxDist_twoPointSpace_eq n, pointedGHApproxDist_def, pointedC0GHDist_def]
    refine csInf_le_csInf (bddBelow_pointedGHApprox (twoPointBase n) zeroSingletonBase)
      ⟨1 / ((n + 1 : ℕ) : ℝ) + 1,
        isPointedC0GHAdmissible_twoPointSpace_of_gt (by linarith)⟩ fun ε hε ↦ ?_
    rcases isPointedC0GHAdmissible_iff.mp hε with ⟨hε_pos, i, j, hi, hj, -, -⟩
    exact ⟨hε_pos, ⟨i, (isTwoPointedGHApprox_iff.mp hi).1⟩,
      ⟨j, (isTwoPointedGHApprox_iff.mp hj).1⟩⟩

/-- Pointed `C^0`-GH convergence `(twoPointSpace n, 0, twoPointConstMap n) → ({0}, 0, id)`. -/
theorem tendsto_pointedC0GHDist_twoPointSpace :
    Tendsto (fun n ↦ pointedC0GHDist (twoPointBase n) (twoPointConstMap n) zeroSingletonBase id)
      atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by
    rw [pointedC0GHDist_twoPointSpace_eq, Nat.cast_add, Nat.cast_one]

private lemma exists_c0GH_twoPointSpace (n : ℕ) :
    let r : ℝ := ((n + 1 : ℕ) : ℝ) + 1
    0 < r ∧ IsGHApprox r (fun _ : twoPointSpace n ↦ zeroSingletonBase) ∧
      IsGHApprox r (fun _ : zeroSingletonSpace ↦ twoPointBase n) ∧
      ec0Dist (id ∘ fun _ : twoPointSpace n ↦ zeroSingletonBase)
        ((fun _ ↦ zeroSingletonBase) ∘ twoPointConstMap n) < ENNReal.ofReal r ∧
      ec0Dist ((fun _ ↦ twoPointBase n) ∘ (id : zeroSingletonSpace → zeroSingletonSpace))
        (twoPointConstMap n ∘ fun _ ↦ twoPointBase n) < ENNReal.ofReal r := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  set r : ℝ := ((n + 1 : ℕ) : ℝ) + 1
  have hr_pos : 0 < r := by linarith
  refine ⟨hr_pos, isGHApprox_iff.mpr ⟨hr_pos, ?_, ?_⟩, isGHApprox_iff.mpr ⟨hr_pos, ?_, ?_⟩,
    ec0Dist_eq_zero_lt hr_pos fun _ ↦ rfl, ec0Dist_eq_zero_lt hr_pos fun _ ↦ rfl⟩
  · refine (edistortionOn_le_of_forall (c := ((n + 1 : ℕ) : ℝ)) fun p₁ _ p₂ _ ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr (by linarith))
    rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    rcases twoPointSpace_cases n p₁ with rfl | rfl <;>
      rcases twoPointSpace_cases n p₂ with rfl | rfl
    · rw [dist_self]; exact hn_pos.le
    · rw [dist_comm, dist_twoPointFar_base]
    · rw [dist_twoPointFar_base]
    · rw [dist_self]; exact hn_pos.le
  · ext q; simp only [mem_univ, iff_true, epsTube_eq_biUnion_ball, mem_iUnion₂]
    rw [eq_zeroSingletonBase q]
    exact ⟨zeroSingletonBase, ⟨twoPointBase n, rfl⟩, Metric.mem_ball_self hr_pos⟩
  · exact edistortionOn_eq_zero_lt hr_pos fun q₁ _ q₂ _ ↦ by
      rw [eq_zeroSingletonBase q₁, eq_zeroSingletonBase q₂, dist_self, dist_self]
  · ext p; simp only [mem_univ, iff_true, epsTube_eq_biUnion_ball, mem_iUnion₂]
    refine ⟨twoPointBase n, ⟨zeroSingletonBase, rfl⟩, Metric.mem_ball.mpr ?_⟩
    rcases twoPointSpace_cases n p with rfl | rfl
    · rw [dist_self]; exact hr_pos
    · rw [dist_twoPointFar_base]; linarith

/-- Global `ghApproxDist (twoPointSpace n) zeroSingletonSpace ≥ n + 1` for every `n : ℕ`. -/
theorem ghApproxDist_twoPointSpace_ge (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ≤ ghApproxDist (twoPointSpace n) zeroSingletonSpace := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rcases exists_c0GH_twoPointSpace n with ⟨hr_pos, hi0, hj0, -, -⟩
  rw [ghApproxDist_def]
  refine le_csInf ⟨((n + 1 : ℕ) : ℝ) + 1, hr_pos, ⟨_, hi0⟩, ⟨_, hj0⟩⟩ fun ε hε ↦ ?_
  rcases hε with ⟨hε_pos, ⟨i, hi⟩, -⟩
  have hd := abs_dist_sub_le_of_edistortion_le hε_pos.le (isGHApprox_iff.mp hi).2.1.le
    (twoPointFar n) (twoPointBase n)
  rwa [eq_zeroSingletonBase (i (twoPointFar n)), eq_zeroSingletonBase (i (twoPointBase n)),
    dist_self, dist_twoPointFar_base, zero_sub, abs_neg, abs_of_pos hn_pos] at hd

/-- Global `c0GHDist (twoPointConstMap n) id ≥ n + 1` for every `n : ℕ`. -/
theorem c0GHDist_twoPointSpace_ge (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ≤
      c0GHDist (twoPointConstMap n) (id : zeroSingletonSpace → zeroSingletonSpace) := by
  rcases exists_c0GH_twoPointSpace n with ⟨hr_pos, hi0, hj0, hc0i, hc0j⟩
  refine (ghApproxDist_twoPointSpace_ge n).trans ?_
  rw [ghApproxDist_def, c0GHDist_def]
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩
    ⟨((n + 1 : ℕ) : ℝ) + 1, hr_pos, _, _, hi0, hj0, hc0i, hc0j⟩ fun ε hε ↦ ?_
  rcases hε with ⟨hε_pos, i, j, hi, hj, -, -⟩
  exact ⟨hε_pos, ⟨i, hi⟩, ⟨j, hj⟩⟩

/-! ### Foundational admissibility, finiteness, nonnegativity, symmetry, and local bounds -/

/-- Nonnegativity of `pointedC0GHDist`. -/
theorem pointedC0GHDist_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) : 0 ≤ pointedC0GHDist x f y g := by
  rw [pointedC0GHDist_def]
  by_cases hne : {ε : ℝ | IsPointedC0GHAdmissible ε x f y g}.Nonempty
  · exact le_csInf hne fun ε hε ↦ hε.1.le
  · rw [not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma isPointedGHApprox_large_scale {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {M d : ℝ} {k : A → B} {zA : A} {zB : B}
    (hM : 2 ≤ M) (hd : 0 ≤ d) (hdM : d + 1 < M)
    (hk_dist : ∀ a₁ a₂ : A, dist (k a₁) (k a₂) ≤ d) (hkz : k zA = zB) :
    IsPointedGHApprox M zA zB k := by
  have hM_pos : 0 < M := by linarith
  have hinv_le : 1 / M ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM
  refine isPointedGHApprox_iff.mpr ⟨hM_pos, hkz, ?_, fun q hq ↦ by
    linarith [Metric.mem_ball.mp hq, dist_nonneg (x := q) (y := zB)]⟩
  refine (edistortionOn_le_of_forall (c := d + 1) fun a₁ ha₁ a₂ ha₂ ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr hdM)
  have hd12 : dist a₁ a₂ ≤ dist a₁ zA + dist zA a₂ := dist_triangle a₁ zA a₂
  rw [dist_comm zA a₂] at hd12
  have hlt1 : dist a₁ zA < 1 / 2 := (Metric.mem_ball.mp ha₁).trans_le hinv_le
  have hlt2 : dist a₂ zA < 1 / 2 := (Metric.mem_ball.mp ha₂).trans_le hinv_le
  have hkd := hk_dist a₁ a₂
  rw [abs_le]
  constructor <;> linarith [dist_nonneg (x := k a₁) (y := k a₂), dist_nonneg (x := a₁) (y := a₂)]

/-- Necessary and sufficient condition for existence of an admissible scale `ε > 0` in
`pointedC0GHDist`: `(∃ ε, IsPointedC0GHAdmissible ε x f y g) ↔ (f x = x ↔ g y = y)`. -/
theorem exists_isPointedC0GHAdmissible_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x : X) (f : X → X) (y : Y) (g : Y → Y) :
    (∃ ε : ℝ, IsPointedC0GHAdmissible ε x f y g) ↔ (f x = x ↔ g y = y) := by
  constructor
  · rintro ⟨ε, hε⟩
    rcases isPointedC0GHAdmissible_iff.mp hε with ⟨-, i, j, hi, hj, -, -⟩
    rcases isTwoPointedGHApprox_iff.mp hi with ⟨hi₁, hi₂⟩
    rcases isTwoPointedGHApprox_iff.mp hj with ⟨hj₁, hj₂⟩
    exact ⟨fun hfx ↦ by
        rw [← (isPointedGHApprox_iff.mp hi₂).2.1, hfx, (isPointedGHApprox_iff.mp hi₁).2.1],
      fun hgy ↦ by
        rw [← (isPointedGHApprox_iff.mp hj₂).2.1, hgy, (isPointedGHApprox_iff.mp hj₁).2.1]⟩
  · intro hfg; classical
    by_cases hfx : f x = x
    · have hgy : g y = y := hfg.mp hfx
      have hi := isPointedGHApprox_large_scale (M := 2) (d := 0) (k := fun _ : X ↦ y)
        (zA := x) (zB := y) le_rfl le_rfl (by norm_num) (fun _ _ ↦ by simp) rfl
      have hj := isPointedGHApprox_large_scale (M := 2) (d := 0) (k := fun _ : Y ↦ x)
        (zA := y) (zB := x) le_rfl le_rfl (by norm_num) (fun _ _ ↦ by simp) rfl
      exact ⟨2, isPointedC0GHAdmissible_iff.mpr ⟨by norm_num, fun _ ↦ y, fun _ ↦ x,
        isTwoPointedGHApprox_iff.mpr ⟨hi, by rw [hfx, hgy]; exact hi⟩,
        isTwoPointedGHApprox_iff.mpr ⟨hj, by rw [hgy, hfx]; exact hj⟩,
        elocalC0Dist_eq_zero_lt (by norm_num) fun _ _ ↦ hgy.symm,
        elocalC0Dist_eq_zero_lt (by norm_num) fun _ _ ↦ hfx.symm⟩⟩
    · have hgy : g y ≠ y := fun h ↦ hfx (hfg.mpr h)
      set M : ℝ := 2 * dist x (f x) + dist x (f (f x)) + 2 * dist y (g y) + dist y (g (g y)) + 2
      have hd₁ := dist_nonneg (x := x) (y := f x); have hd₂ := dist_nonneg (x := x) (y := f (f x))
      have hd₃ := dist_nonneg (x := y) (y := g y); have hd₄ := dist_nonneg (x := y) (y := g (g y))
      have hM_ge : 2 ≤ M := by linarith
      have hM_pos : 0 < M := by linarith
      let i : X → Y := fun p ↦ if p = x then y else g y
      let j : Y → X := fun q ↦ if q = y then x else f x
      have hi_dist : ∀ p₁ p₂ : X, dist (i p₁) (i p₂) ≤ dist y (g y) := fun p₁ p₂ ↦ by
        simp only [i]; split_ifs <;> simp [dist_self, dist_comm, hd₃]
      have hj_dist : ∀ q₁ q₂ : Y, dist (j q₁) (j q₂) ≤ dist x (f x) := fun q₁ q₂ ↦ by
        simp only [j]; split_ifs <;> simp [dist_self, dist_comm, hd₁]
      refine ⟨M, isPointedC0GHAdmissible_iff.mpr ⟨hM_pos, i, j,
        isTwoPointedGHApprox_iff.mpr
          ⟨isPointedGHApprox_large_scale hM_ge hd₃ (by linarith) hi_dist (by simp [i]),
           isPointedGHApprox_large_scale hM_ge hd₃ (by linarith) hi_dist (by simp [i, hfx])⟩,
        isTwoPointedGHApprox_iff.mpr
          ⟨isPointedGHApprox_large_scale hM_ge hd₁ (by linarith) hj_dist (by simp [j]),
           isPointedGHApprox_large_scale hM_ge hd₁ (by linarith) hj_dist (by simp [j, hgy])⟩,
        ?_, ?_⟩⟩
      · refine (elocalC0Dist_le_of_forall (c := 2 * dist y (g y) + dist y (g (g y)))
            fun p _ ↦ ?_).trans_lt (ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr (by linarith))
        simp only [Function.comp_apply]
        have h1 : dist (i (f p)) y ≤ dist y (g y) := by
          simp only [i]; split_ifs <;> simp [dist_comm, hd₃]
        have h2 : dist y (g (i p)) ≤ dist y (g y) + dist y (g (g y)) := by
          simp only [i]; split_ifs <;> linarith
        linarith [dist_triangle (i (f p)) y (g (i p))]
      · refine (elocalC0Dist_le_of_forall (c := 2 * dist x (f x) + dist x (f (f x)))
            fun q _ ↦ ?_).trans_lt (ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr (by linarith))
        simp only [Function.comp_apply]
        have h1 : dist (j (g q)) x ≤ dist x (f x) := by
          simp only [j]; split_ifs <;> simp [dist_comm, hd₁]
        have h2 : dist x (f (j q)) ≤ dist x (f x) + dist x (f (f x)) := by
          simp only [j]; split_ifs <;> linarith
        linarith [dist_triangle (j (g q)) x (f (j q))]

/-- Finiteness characterization: `pointedC0GHEDist x f y g < ⊤ ↔ (f x = x ↔ g y = y)`. -/
theorem pointedC0GHEDist_lt_top_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) :
    pointedC0GHEDist x f y g < ⊤ ↔ (f x = x ↔ g y = y) := by
  rw [← exists_isPointedC0GHAdmissible_iff]
  exact ⟨fun h ↦ let ⟨ε, hε, _⟩ := exists_admissible_of_pointedC0GHEDist_lt h; ⟨ε, hε⟩,
    fun ⟨ε, hε⟩ ↦ (pointedC0GHEDist_le_of_admissible hε).trans_lt ENNReal.ofReal_lt_top⟩

/-- Divergence characterization: `pointedC0GHEDist x f y g = ⊤ ↔ ¬ (f x = x ↔ g y = y)`. -/
theorem pointedC0GHEDist_eq_top_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) :
    pointedC0GHEDist x f y g = ⊤ ↔ ¬ (f x = x ↔ g y = y) := by
  rw [← pointedC0GHEDist_lt_top_iff, lt_top_iff_ne_top, not_not]

/-- Agreement between `pointedC0GHDist` and `(pointedC0GHEDist x f y g).toReal` under basepoint
fixed-point compatibility `(f x = x ↔ g y = y)`. -/
theorem pointedC0GHDist_eq_toReal {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x : X} {f : X → X} {y : Y} {g : Y → Y} (hfg : f x = x ↔ g y = y) :
    pointedC0GHDist x f y g = (pointedC0GHEDist x f y g).toReal := by
  obtain ⟨ε₀, hε₀⟩ := (exists_isPointedC0GHAdmissible_iff x f y g).mpr hfg
  have hlt_top := (pointedC0GHEDist_lt_top_iff x f y g).mpr hfg
  refine le_antisymm ?_ (le_csInf ⟨ε₀, hε₀⟩ fun ε hε ↦ ?_)
  · rw [← ENNReal.ofReal_le_iff_le_toReal hlt_top.ne]
    exact le_iInf₂ fun ε hε ↦ ENNReal.ofReal_le_ofReal (csInf_le (bddBelow_admissible x f y g) hε)
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (pointedC0GHEDist_le_of_admissible hε)
    rwa [ENNReal.toReal_ofReal hε.1.le] at h

/-- Symmetry of `IsPointedC0GHAdmissible`. -/
theorem IsPointedC0GHAdmissible.symm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {x : X} {f : X → X} {y : Y} {g : Y → Y}
    (h : IsPointedC0GHAdmissible ε x f y g) : IsPointedC0GHAdmissible ε y g x f := by
  rcases isPointedC0GHAdmissible_iff.mp h with ⟨hε, i, j, hi, hj, hc0i, hc0j⟩
  exact isPointedC0GHAdmissible_iff.mpr ⟨hε, j, i, hj, hi, hc0j, hc0i⟩

/-- Symmetry of `pointedC0GHEDist`. -/
theorem pointedC0GHEDist_comm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) :
    pointedC0GHEDist x f y g = pointedC0GHEDist y g x f :=
  le_antisymm (le_iInf₂ fun _ h ↦ pointedC0GHEDist_le_of_admissible h.symm)
    (le_iInf₂ fun _ h ↦ pointedC0GHEDist_le_of_admissible h.symm)

/-- Symmetry of `pointedC0GHDist`. -/
theorem pointedC0GHDist_comm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) :
    pointedC0GHDist x f y g = pointedC0GHDist y g x f := by
  have heq : {ε : ℝ | IsPointedC0GHAdmissible ε x f y g} =
      {ε : ℝ | IsPointedC0GHAdmissible ε y g x f} :=
    Set.ext fun _ ↦ ⟨IsPointedC0GHAdmissible.symm, IsPointedC0GHAdmissible.symm⟩
  rw [pointedC0GHDist_def, pointedC0GHDist_def, heq]

/-- Identity-map specialization: `pointedC0GHDist x id y id = pointedGHApproxDist x y`. -/
theorem pointedC0GHDist_id_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) :
    pointedC0GHDist x (id : X → X) y (id : Y → Y) = pointedGHApproxDist x y := by
  rw [pointedC0GHDist_def, pointedGHApproxDist_def]; congr 1; ext ε
  simp only [mem_ofPred_eq, isPointedC0GHAdmissible_iff, isTwoPointedGHApprox_iff, id_eq,
    and_self]
  constructor
  · rintro ⟨hε, i, j, hi, hj, -, -⟩; exact ⟨hε, ⟨i, hi⟩, ⟨j, hj⟩⟩
  · rintro ⟨hε, ⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨hε, i, j, hi, hj,
      elocalC0Dist_eq_zero_lt hε fun _ _ ↦ rfl, elocalC0Dist_eq_zero_lt hε fun _ _ ↦ rfl⟩

/-- Unconditional extended-real lower bound `ENNReal.ofReal (pointedGHApproxDist x y) ≤
pointedC0GHEDist x f y g`. -/
theorem ofReal_pointedGHApproxDist_le_pointedC0GHEDist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x : X) (f : X → X) (y : Y) (g : Y → Y) :
    ENNReal.ofReal (pointedGHApproxDist x y) ≤ pointedC0GHEDist x f y g := by
  refine le_iInf₂ fun ε hε ↦ ENNReal.ofReal_le_ofReal ?_
  rcases isPointedC0GHAdmissible_iff.mp hε with ⟨hε_pos, i, j, hi, hj, -, -⟩
  rw [pointedGHApproxDist_def]
  exact csInf_le (bddBelow_pointedGHApprox x y)
    ⟨hε_pos, ⟨i, (isTwoPointedGHApprox_iff.mp hi).1⟩, ⟨j, (isTwoPointedGHApprox_iff.mp hj).1⟩⟩

/-- Real-valued lower bound `pointedGHApproxDist x y ≤ pointedC0GHDist x f y g` under basepoint
fixed-point compatibility `(f x = x ↔ g y = y)`. -/
theorem pointedGHApproxDist_le_pointedC0GHDist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x : X} {f : X → X} {y : Y} {g : Y → Y}
    (hfg : f x = x ↔ g y = y) :
    pointedGHApproxDist x y ≤ pointedC0GHDist x f y g := by
  obtain ⟨ε₀, hε₀⟩ := (exists_isPointedC0GHAdmissible_iff x f y g).mpr hfg
  rw [pointedGHApproxDist_def, pointedC0GHDist_def]
  refine csInf_le_csInf (bddBelow_pointedGHApprox x y) ⟨ε₀, hε₀⟩ fun ε hε ↦ ?_
  rcases isPointedC0GHAdmissible_iff.mp hε with ⟨hε_pos, i, j, hi, hj, -, -⟩
  exact ⟨hε_pos, ⟨i, (isTwoPointedGHApprox_iff.mp hi).1⟩,
    ⟨j, (isTwoPointedGHApprox_iff.mp hj).1⟩⟩

/-- Local `C^0` upper bound on `(X, x)` when `f x = g x`: for every `ε₀ > 0` with
`elocalC0Dist ε₀ x f g < ⊤`, `pointedC0GHDist x f x g ≤ max ε₀ (localC0Dist ε₀ x f g)`. -/
theorem pointedC0GHDist_le_max_localC0Dist {X : Type*} [PseudoMetricSpace X] {x : X}
    {f g : X → X} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hfgx : f x = g x)
    (hfin : elocalC0Dist ε₀ x f g < ⊤) :
    pointedC0GHDist x f x g ≤ max ε₀ (localC0Dist ε₀ x f g) := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set ε : ℝ := max ε₀ (localC0Dist ε₀ x f g) + δ / 2 with hε_def
  have hε_gt : ε₀ < ε := lt_of_le_of_lt (le_max_left _ _) (by linarith)
  have hε_pos : 0 < ε := hε₀.trans hε_gt
  have hloc_le : elocalC0Dist ε x f g ≤ elocalC0Dist ε₀ x f g :=
    iSup₂_le fun q hq ↦ le_biSup (fun z ↦ edist (f z) (g z))
      (Metric.ball_subset_ball (one_div_le_one_div_of_le hε₀ hε_gt.le) hq)
  have hmr : (elocalC0Dist ε₀ x f g).toReal ≤ max ε₀ (localC0Dist ε₀ x f g) :=
    le_max_right ε₀ (localC0Dist ε₀ x f g)
  have hlt : elocalC0Dist ε₀ x f g < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (by linarith)
  have hadm : IsPointedC0GHAdmissible ε x f x g :=
    isPointedC0GHAdmissible_iff.mpr ⟨hε_pos, id, id,
      isTwoPointedGHApprox_iff.mpr
        ⟨isPointedGHApprox_id hε_pos x, by rw [← hfgx]; exact isPointedGHApprox_id hε_pos (f x)⟩,
      isTwoPointedGHApprox_iff.mpr
        ⟨isPointedGHApprox_id hε_pos x, by rw [← hfgx]; exact isPointedGHApprox_id hε_pos (f x)⟩,
      hloc_le.trans_lt hlt, ((elocalC0Dist_comm ε x g f).trans_le hloc_le).trans_lt hlt⟩
  have hle := csInf_le (bddBelow_admissible x f x g) hadm
  rw [pointedC0GHDist_def]; linarith

/-- Specialization of `pointedC0GHDist_le_max_localC0Dist` when `ε₀ ≤ localC0Dist ε₀ x f g`. -/
theorem pointedC0GHDist_le_localC0Dist {X : Type*} [PseudoMetricSpace X] {x : X}
    {f g : X → X} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hfgx : f x = g x)
    (hfin : elocalC0Dist ε₀ x f g < ⊤) (hle : ε₀ ≤ localC0Dist ε₀ x f g) :
    pointedC0GHDist x f x g ≤ localC0Dist ε₀ x f g := by
  simpa [max_eq_right hle] using pointedC0GHDist_le_max_localC0Dist hε₀ hfgx hfin

/-- Global `C^0` upper bound on a common pointed space `(X, x)` when `f x = g x` and
`ec0Dist f g < ⊤`. -/
theorem pointedC0GHDist_le_c0Dist {X : Type*} [PseudoMetricSpace X] {x : X} {f g : X → X}
    (hfgx : f x = g x) (hfin : ec0Dist f g < ⊤) :
    pointedC0GHDist x f x g ≤ c0Dist f g := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hle_ec0 : elocalC0Dist (δ / 2) x f g ≤ ec0Dist f g :=
    iSup₂_le fun q _ ↦ le_iSup (fun z ↦ edist (f z) (g z)) q
  have hloc : localC0Dist (δ / 2) x f g ≤ c0Dist f g := ENNReal.toReal_mono hfin.ne hle_ec0
  have hmax := pointedC0GHDist_le_max_localC0Dist (half_pos hδ) hfgx (hle_ec0.trans_lt hfin)
  have hc0_nn : 0 ≤ c0Dist f g := ENNReal.toReal_nonneg
  exact hmax.trans_lt (max_lt (by linarith) (by linarith))

/-! ### Pointed isometric conjugacy and Arzelà–Ascoli zero-distance characterization -/

private lemma isPointedGHApprox_isometryEquiv {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {ε : ℝ} (hε : 0 < ε) (e : A ≃ᵢ B) {zA : A} {zB : B}
    (hez : e zA = zB) : IsPointedGHApprox ε zA zB e := by
  refine isPointedGHApprox_iff.mpr
    ⟨hε, hez, edistortionOn_eq_zero_lt hε fun p₁ _ p₂ _ ↦ e.isometry.dist_eq p₁ p₂, fun q hq ↦ ?_⟩
  rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
  have hd : dist (e.symm q) zA = dist q zB := by
    rw [← e.isometry.dist_eq, e.apply_symm_apply, hez]
  exact ⟨q, ⟨e.symm q, Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hq]),
    e.apply_symm_apply q⟩, Metric.mem_ball_self hε⟩

/-- Pointed isometric conjugacy implies vanishing `pointedC0GHEDist` and `pointedC0GHDist`, as
well as local isometric conjugacy on every open subset `U ⊆ X`. -/
theorem ArePointedIsometricallyConjugate.pointedC0GHDist_eq_zero {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x : X} {f : X → X} {y : Y} {g : Y → Y}
    (hconj : ArePointedIsometricallyConjugate x f y g) :
    pointedC0GHEDist x f y g = 0 ∧ pointedC0GHDist x f y g = 0 ∧
      (∀ U : Set X, IsOpen U → ∃ V : Set Y, IsOpen V ∧ IsLocallyIsometricOn f g U V) := by
  rcases hconj with ⟨h, hhx, hsemi⟩
  have hhfx : h (f x) = g y := by rw [hsemi x, hhx]
  have hsymm_y : h.symm y = x := by rw [← hhx, h.symm_apply_apply]
  have hsymm_gy : h.symm (g y) = f x := by rw [← hhfx, h.symm_apply_apply]
  have hadm : ∀ ε > 0, IsPointedC0GHAdmissible ε x f y g := fun ε hε ↦
    isPointedC0GHAdmissible_iff.mpr ⟨hε, h, h.symm,
      isTwoPointedGHApprox_iff.mpr
        ⟨isPointedGHApprox_isometryEquiv hε h hhx, isPointedGHApprox_isometryEquiv hε h hhfx⟩,
      isTwoPointedGHApprox_iff.mpr
        ⟨isPointedGHApprox_isometryEquiv hε h.symm hsymm_y,
         isPointedGHApprox_isometryEquiv hε h.symm hsymm_gy⟩,
      elocalC0Dist_eq_zero_lt hε fun p _ ↦ hsemi p,
      elocalC0Dist_eq_zero_lt hε fun q _ ↦ h.symm_apply_eq.mpr
        ((congr_arg g (h.apply_symm_apply q)).symm.trans (hsemi (h.symm q)).symm)⟩
  have hed : pointedC0GHEDist x f y g = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) zero_le
    rw [zero_add]
    by_cases htop : δ = ⊤
    · rw [htop]; exact le_top
    · simpa [ENNReal.ofReal_toReal htop] using
        pointedC0GHEDist_le_of_admissible (hadm δ.toReal (ENNReal.toReal_pos hδ.ne' htop))
  have hfg_iff : f x = x ↔ g y = y := (pointedC0GHEDist_lt_top_iff x f y g).mp
    (by rw [hed]; exact ENNReal.zero_lt_top)
  refine ⟨hed, by rw [pointedC0GHDist_eq_toReal hfg_iff, hed]; simp,
    fun U hU ↦ ⟨h '' U, h.toHomeomorph.isOpenMap U hU, ?_⟩⟩
  have hfwd : ∀ z ∈ U ∪ f '' U, h z ∈ (h '' U) ∪ g '' (h '' U) := by
    rintro z (hz | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨h u, ⟨u, hu, rfl⟩, (hsemi u).symm⟩
  have hbwd : ∀ w ∈ (h '' U) ∪ g '' (h '' U), h.symm w ∈ U ∪ f '' U := by
    rintro w (⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · rw [h.symm_apply_apply]; exact Or.inl hu
    · rw [← hsemi u, h.symm_apply_apply]; exact Or.inr ⟨u, hu, rfl⟩
  let hloc : ↥(U ∪ f '' U) ≃ᵢ ↥((h '' U) ∪ g '' (h '' U)) :=
    { toFun := fun z ↦ ⟨h z.1, hfwd z.1 z.2⟩
      invFun := fun w ↦ ⟨h.symm w.1, hbwd w.1 w.2⟩
      left_inv := fun z ↦ Subtype.ext (h.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (h.apply_symm_apply w.1)
      isometry_toFun := fun z₁ z₂ ↦ h.isometry z₁.1 z₂.1 }
  refine ⟨hloc, Set.ext fun w ↦ ⟨?_, ?_⟩, fun u _ ↦ hsemi u⟩
  · rintro ⟨_, ⟨⟨u, _⟩, huU, rfl⟩, rfl⟩; exact ⟨u, huU, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨h u, hfwd u (Or.inl hu)⟩, ⟨⟨u, Or.inl hu⟩, hu, rfl⟩, rfl⟩

/-- Witness on `(ℝ, 0)` showing strict inequality `pointedC0GHDist < localC0Dist`:
`f t = |t|` and `g t = -|t|` satisfy `pointedC0GHDist 0 f 0 g = 0 < 2 = localC0Dist 1 0 f g`. -/
theorem exists_pointedC0GHDist_lt_localC0Dist :
    ∃ (f g : ℝ → ℝ), f 0 = g 0 ∧ elocalC0Dist 1 (0 : ℝ) f g < ⊤ ∧
      pointedC0GHDist (0 : ℝ) f (0 : ℝ) g = 0 ∧ localC0Dist 1 (0 : ℝ) f g = 2 := by
  let f : ℝ → ℝ := fun t ↦ |t|
  let g : ℝ → ℝ := fun t ↦ -|t|
  have hfin : elocalC0Dist 1 (0 : ℝ) f g ≤ ENNReal.ofReal 2 :=
    elocalC0Dist_le_of_forall fun q hq ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
      simp only [f, g, Real.dist_eq, show |q| - -|q| = 2 * |q| by ring]
      rw [abs_of_nonneg (by positivity)]; linarith
  refine ⟨f, g, by simp [f, g], hfin.trans_lt ENNReal.ofReal_lt_top,
    ArePointedIsometricallyConjugate.pointedC0GHDist_eq_zero
      ⟨IsometryEquiv.neg ℝ, by simp, fun t ↦ by simp [f, g]⟩ |>.2.1, ?_⟩
  change (elocalC0Dist 1 (0 : ℝ) f g).toReal = 2
  apply le_antisymm
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    set η : ℝ := min (1 / 2) (δ / 4)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    have hη_δ : η ≤ δ / 4 := min_le_right _ _
    have hq_mem : (1 - η : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 1) := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have hge : ENNReal.ofReal (2 * (1 - η)) ≤ elocalC0Dist 1 (0 : ℝ) f g := by
      refine (le_biSup (fun z ↦ edist (f z) (g z)) hq_mem).trans_eq' ?_
      simp only [f, g, edist_dist, Real.dist_eq, abs_of_pos (by linarith : 0 < 1 - η)]
      rw [show (1 - η) - -(1 - η) = 2 * (1 - η) by ring, abs_of_pos (by linarith)]
    have hge' := ENNReal.toReal_mono (hfin.trans_lt ENNReal.ofReal_lt_top).ne hge
    rw [ENNReal.toReal_ofReal (by linarith)] at hge'
    linarith

/-- Arzelà–Ascoli subsequence extraction for `IsPointedGHApprox`: from pointed
`ε k`-approximations between proper metric spaces with `ε k → 0`, extract a subsequence
converging pointwise on all of `X` to a pointed surjective isometry `h : X ≃ᵢ Y`. -/
theorem exists_subseq_isometryEquiv_of_isPointedGHApprox_tendsto_zero
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {x : X} {y : Y} {ε : ℕ → ℝ} {iSeq : ℕ → X → Y}
    (hlim : Tendsto ε atTop (𝓝 0)) (hi : ∀ k, IsPointedGHApprox (ε k) x y (iSeq k)) :
    ∃ (φ : ℕ → ℕ) (h : X ≃ᵢ Y), StrictMono φ ∧ h x = y ∧
      ∀ p : X, Tendsto (fun k ↦ iSeq (φ k) p) atTop (𝓝 (h p)) := by
  have : Nonempty X := ⟨x⟩
  let a : ℕ → X := fun n ↦ Nat.casesOn n x fun m ↦ TopologicalSpace.denseSeq X m
  have ha0 : a 0 = x := rfl
  have ha_dense : Dense (range a) := (TopologicalSpace.denseRange_denseSeq X).mono fun w ↦ by
    rintro ⟨m, rfl⟩; exact ⟨m + 1, rfl⟩
  have hε0 : ∀ k, 0 < ε k := fun k ↦ (isPointedGHApprox_iff.mp (hi k)).1
  let K : ℕ → Set Y := fun n ↦ closedBall y (dist (a n) x + 1)
  have _ : ∀ n, CompactSpace (K n) := fun n ↦
    isCompact_iff_compactSpace.mp (isCompact_closedBall y _)
  have hyK : ∀ n, y ∈ K n := fun n ↦ mem_closedBall_self (by positivity)
  have hev_mem : ∀ n, ∀ᶠ k in atTop, iSeq k (a n) ∈ K n := fun n ↦ by
    refine ((tendsto_order.mp hlim).2 _ (lt_min zero_lt_one
      (by positivity : 0 < 1 / (dist (a n) x + 1)))).mono fun k hk ↦ mem_closedBall.mpr ?_
    rcases isPointedGHApprox_iff.mp (hi k) with ⟨-, hix, hdis, -⟩
    have hdiv := one_div_lt_one_div_of_lt (hε0 k) (lt_min_iff.mp hk).2
    rw [one_div_one_div] at hdiv
    have hd := abs_dist_sub_le_of_edistortionOn_le (hε0 k).le hdis.le
      (Metric.mem_ball.mpr (lt_of_lt_of_le (by linarith) hdiv.le))
      (Metric.mem_ball_self (one_div_pos.mpr (hε0 k)))
    rw [hix] at hd
    linarith [(abs_le.mp hd).2, (lt_min_iff.mp hk).1]
  classical
  let P := ∀ n : ℕ, K n
  let seqP : ℕ → P := fun k n ↦
    if h : iSeq k (a n) ∈ K n then ⟨iSeq k (a n), h⟩ else ⟨y, hyK n⟩
  obtain ⟨limP, -, φ, hφ_mono, hφ_lim⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ : IsCompact (univ : Set P)) fun k ↦ mem_univ (seqP k)
  let b : ℕ → Y := fun n ↦ (limP n).1
  have hb_lim : ∀ n, Tendsto (fun k ↦ iSeq (φ k) (a n)) atTop (𝓝 (b n)) := fun n ↦
    (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) n)).congr'
      ((hφ_mono.tendsto_atTop.eventually (hev_mem n)).mono fun k hk ↦ by
        change (seqP (φ k) n).1 = _; dsimp only [seqP]; split_ifs; rfl)
  have hb0 : b 0 = y := tendsto_nhds_unique (hb_lim 0)
    (Tendsto.congr (fun k ↦ (isPointedGHApprox_iff.mp (hi (φ k))).2.1.symm) tendsto_const_nhds)
  have hb_dist : ∀ m n, dist (b m) (b n) = dist (a m) (a n) := fun m n ↦ by
    refine tendsto_nhds_unique ((hb_lim m).dist (hb_lim n))
      (Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_)
    have hev : ∀ᶠ k in atTop,
        ε (φ k) < min (δ / 2) (1 / (max (dist (a m) x) (dist (a n) x) + 1)) :=
      (tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 _
        (lt_min (half_pos hδ) (by positivity))
    refine hev.mono fun k hk ↦ ?_
    have hdiv := one_div_lt_one_div_of_lt (hε0 (φ k)) (lt_min_iff.mp hk).2
    rw [one_div_one_div] at hdiv
    have hrad : max (dist (a m) x) (dist (a n) x) < 1 / ε (φ k) :=
      lt_of_lt_of_le (by linarith) hdiv.le
    have hd := abs_dist_sub_le_of_edistortionOn_le (hε0 (φ k)).le
      (isPointedGHApprox_iff.mp (hi (φ k))).2.2.1.le
      (Metric.mem_ball.mpr ((le_max_left _ _).trans_lt hrad))
      (Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hrad))
    rw [Real.dist_eq]
    exact hd.trans_lt ((lt_min_iff.mp hk).1.trans (by linarith))
  let g_sub : range a → Y := fun w ↦ b w.2.choose
  have hg_isom : Isometry g_sub := Isometry.of_dist_eq fun u v ↦ by
    change dist (b u.2.choose) (b v.2.choose) = dist u.1 v.1
    rw [hb_dist, u.2.choose_spec, v.2.choose_spec]
  have hg_eq : ∀ n, g_sub ⟨a n, ⟨n, rfl⟩⟩ = b n := fun n ↦
    eq_of_dist_eq_zero (by
      change dist (b _) (b n) = 0
      rw [hb_dist, (⟨n, rfl⟩ : a n ∈ range a).choose_spec, dist_self])
  let ι : X → Y := ha_dense.extend g_sub
  have hι_cont : Continuous ι :=
    (ha_dense.uniformContinuous_extend hg_isom.uniformContinuous).continuous
  have hι_on : ∀ n, ι (a n) = b n := fun n ↦
    (ha_dense.extend_of_ind hg_isom.uniformContinuous ⟨a n, ⟨n, rfl⟩⟩).trans (hg_eq n)
  have hι_x : ι x = y := by rw [← ha0, hι_on 0, hb0]
  have hι_isom : Isometry ι := Isometry.of_dist_eq fun u₁ u₂ ↦
    closure_minimal
      (by
        rintro ⟨_, _⟩ ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
        change dist (ι (a m)) (ι (a n)) = dist (a m) (a n)
        rw [hι_on, hι_on, hb_dist])
      (isClosed_eq ((hι_cont.comp continuous_fst).dist (hι_cont.comp continuous_snd))
        (continuous_fst.dist continuous_snd))
      ((ha_dense.prod ha_dense) (u₁, u₂))
  have hptwise : ∀ p : X, Tendsto (fun k ↦ iSeq (φ k) p) atTop (𝓝 (ι p)) := fun p ↦ by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    obtain ⟨_, ⟨n, rfl⟩, hpn⟩ := Metric.mem_closure_iff.mp (ha_dense p) (δ / 4) (by positivity)
    have hev_ε : ∀ᶠ k in atTop,
        ε (φ k) < min (δ / 4) (1 / (max (dist p x) (dist (a n) x) + 1)) :=
      (tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 _
        (lt_min (by positivity) (by positivity))
    have hev_n : ∀ᶠ k in atTop, dist (iSeq (φ k) (a n)) (ι (a n)) < δ / 4 := by
      rw [hι_on n]; exact Metric.tendsto_nhds.mp (hb_lim n) (δ / 4) (by positivity)
    refine (hev_ε.and hev_n).mono fun k ⟨hkε, hkn⟩ ↦ ?_
    have hdiv := one_div_lt_one_div_of_lt (hε0 (φ k)) (lt_min_iff.mp hkε).2
    rw [one_div_one_div] at hdiv
    have hrad : max (dist p x) (dist (a n) x) < 1 / ε (φ k) :=
      lt_of_lt_of_le (by linarith) hdiv.le
    have hd_i := abs_dist_sub_le_of_edistortionOn_le (hε0 (φ k)).le
      (isPointedGHApprox_iff.mp (hi (φ k))).2.2.1.le
      (Metric.mem_ball.mpr ((le_max_left _ _).trans_lt hrad))
      (Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hrad))
    have htri := dist_triangle4 (iSeq (φ k) p) (iSeq (φ k) (a n)) (ι (a n)) (ι p)
    rw [hι_isom.dist_eq (a n) p, dist_comm (a n) p] at htri
    linarith [(abs_le.mp hd_i).2, (lt_min_iff.mp hkε).1]
  have hι_surj : Surjective ι := fun v ↦ by
    have hclosed_range : IsClosed (range ι) :=
      hι_isom.isUniformInducing.isComplete_range.isClosed
    suffices hv_cl : v ∈ closure (range ι) by
      obtain ⟨u, hu⟩ := hclosed_range.closure_eq ▸ hv_cl; exact ⟨u, hu⟩
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    set r : ℝ := dist v y + 2
    obtain ⟨F, hFcov⟩ := (isCompact_closedBall x r).elim_finite_subcover
      (fun n : ℕ ↦ Metric.ball (a n) (δ / 5)) (fun _ ↦ isOpen_ball) fun w _ ↦ by
        obtain ⟨_, ⟨n, rfl⟩, hwn⟩ :=
          Metric.mem_closure_iff.mp (ha_dense w) (δ / 5) (by positivity)
        exact mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr hwn⟩
    obtain ⟨R_max, _, hR⟩ : ∃ R_max : ℝ, 0 ≤ R_max ∧ ∀ n ∈ F, dist (a n) x ≤ R_max := by
      by_cases hFne : F.Nonempty
      · exact ⟨F.sup' hFne fun n ↦ dist (a n) x,
          dist_nonneg.trans (Finset.le_sup' (fun n ↦ dist (a n) x) hFne.choose_spec),
          fun n hn ↦ Finset.le_sup' (fun n ↦ dist (a n) x) hn⟩
      · exact ⟨0, le_rfl, fun n hn ↦ (hFne ⟨n, hn⟩).elim⟩
    have hev_ε : ∀ᶠ k in atTop, ε (φ k) < min (min (δ / 5) 1) (1 / (max r R_max + 1)) :=
      (tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 _
        (lt_min (lt_min (by positivity) zero_lt_one) (by positivity))
    have hev_F : ∀ᶠ k in atTop, ∀ n ∈ F, dist (iSeq (φ k) (a n)) (ι (a n)) < δ / 5 := by
      rw [Filter.eventually_all_finset]; intro n _; rw [hι_on n]
      exact Metric.tendsto_nhds.mp (hb_lim n) (δ / 5) (by positivity)
    obtain ⟨k, hkε, hkF⟩ := (hev_ε.and hev_F).exists
    have hdiv := one_div_lt_one_div_of_lt (hε0 (φ k)) (lt_min_iff.mp hkε).2
    rw [one_div_one_div] at hdiv
    have hε_1 : ε (φ k) < 1 := (lt_min_iff.mp (lt_min_iff.mp hkε).1).2
    have hε_δ : ε (φ k) < δ / 5 := (lt_min_iff.mp (lt_min_iff.mp hkε).1).1
    have hr_le : r ≤ max r R_max := le_max_left _ _
    rcases isPointedGHApprox_iff.mp (hi (φ k)) with ⟨-, hix, hdis, hcov⟩
    have hv_tube := hcov (Metric.mem_ball.mpr (lt_sub_iff_add_lt.mpr
      ((show dist v y + ε (φ k) < max r R_max + 1 by linarith).trans hdiv)))
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂] at hv_tube
    rcases hv_tube with ⟨_, ⟨w, hwB, rfl⟩, hvw⟩
    have hw_r : w ∈ closedBall x r := mem_closedBall.mpr <| by
      have hd := abs_dist_sub_le_of_edistortionOn_le (hε0 (φ k)).le hdis.le hwB
        (Metric.mem_ball_self (one_div_pos.mpr (hε0 (φ k))))
      rw [hix] at hd
      have htri := dist_triangle (iSeq (φ k) w) v y
      rw [dist_comm (iSeq (φ k) w) v] at htri
      linarith [(abs_le.mp hd).1, Metric.mem_ball.mp hvw]
    obtain ⟨n, hnF, hwn⟩ := mem_iUnion₂.mp (hFcov hw_r)
    have hanB : a n ∈ Metric.ball x (1 / ε (φ k)) := Metric.mem_ball.mpr
      (((hR n hnF).trans (le_max_right _ _)).trans_lt ((lt_add_one _).trans hdiv))
    have hd_w := abs_dist_sub_le_of_edistortionOn_le (hε0 (φ k)).le hdis.le hwB hanB
    have htri := dist_triangle4 v (iSeq (φ k) w) (iSeq (φ k) (a n)) (ι (a n))
    have htri' := dist_triangle v (ι (a n)) (ι w)
    rw [hι_isom.dist_eq (a n) w, dist_comm (a n) w] at htri'
    exact ⟨ι w, ⟨w, rfl⟩,
      by linarith [Metric.mem_ball.mp hvw, Metric.mem_ball.mp hwn, hkF n hnF, (abs_le.mp hd_w).2]⟩
  exact ⟨φ, ⟨Equiv.ofBijective ι ⟨hι_isom.injective, hι_surj⟩, hι_isom⟩, hφ_mono, hι_x, hptwise⟩

/-- Zero-distance characterization on proper pointed metric spaces when `g` is continuous:
`pointedC0GHEDist x f y g = 0 ↔ ArePointedIsometricallyConjugate x f y g`. -/
theorem pointedC0GHEDist_eq_zero_iff {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {x : X} {f : X → X} {y : Y} {g : Y → Y} (hg : Continuous g) :
    pointedC0GHEDist x f y g = 0 ↔ ArePointedIsometricallyConjugate x f y g := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h.pointedC0GHDist_eq_zero.1⟩
  have hex : ∀ n : ℕ, ∃ (ε : ℝ) (i : X → Y),
      0 < ε ∧ ε < 1 / ((n + 1 : ℕ) : ℝ) ∧ IsPointedGHApprox ε x y i ∧
        elocalC0Dist ε x (i ∘ f) (g ∘ i) < ENNReal.ofReal ε := fun n ↦ by
    have hpos : pointedC0GHEDist x f y g < ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [h0]; exact ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨ε, hadm, hlt⟩ := exists_admissible_of_pointedC0GHEDist_lt hpos
    rcases isPointedC0GHAdmissible_iff.mp hadm with ⟨hε_pos, i, _, hi, -, hc0, -⟩
    exact ⟨ε, i, hε_pos, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt,
      (isTwoPointedGHApprox_iff.mp hi).1, hc0⟩
  choose ε iSeq hε_pos hε_lt hi hc0 using hex
  have hlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
        fun n ↦ by rw [Nat.cast_add, Nat.cast_one])
      (fun n ↦ (hε_pos n).le) (fun n ↦ (hε_lt n).le)
  obtain ⟨φ, h, hφ_mono, hhx, hpt⟩ :=
    exists_subseq_isometryEquiv_of_isPointedGHApprox_tendsto_zero hlim hi
  refine ⟨h, hhx, fun p ↦ ?_⟩
  have hlim1 : Tendsto (fun k ↦ dist (iSeq (φ k) (f p)) (g (iSeq (φ k) p))) atTop
      (𝓝 (dist (h (f p)) (g (h p)))) :=
    (hpt (f p)).dist (hg.continuousAt.tendsto.comp (hpt p))
  have hlim0 : Tendsto (fun k ↦ dist (iSeq (φ k) (f p)) (g (iSeq (φ k) p))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    have hev : ∀ᶠ k in atTop, ε (φ k) < min δ (1 / (dist p x + 1)) :=
      (tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 _ (lt_min hδ (by positivity))
    refine hev.mono fun k hk ↦ ?_
    have hpB : p ∈ Metric.ball x (1 / ε (φ k)) := by
      have hdiv := one_div_lt_one_div_of_lt (hε_pos (φ k)) (lt_min_iff.mp hk).2
      rw [one_div_one_div] at hdiv
      exact Metric.mem_ball.mpr (by linarith)
    have hd := dist_le_of_elocalC0Dist_le (hε_pos (φ k)).le (hc0 (φ k)).le hpB
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hd.trans_lt (lt_min_iff.mp hk).1
  exact eq_of_dist_eq_zero (tendsto_nhds_unique hlim1 hlim0)

/-- Real-valued zero-distance characterization on proper pointed metric spaces when `g` is
continuous. -/
theorem pointedC0GHDist_eq_zero_and_compat_iff {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {x : X} {f : X → X} {y : Y} {g : Y → Y} (hg : Continuous g) :
    (pointedC0GHDist x f y g = 0 ∧ (f x = x ↔ g y = y)) ↔
      ArePointedIsometricallyConjugate x f y g := by
  rw [← pointedC0GHEDist_eq_zero_iff hg]
  constructor
  · rintro ⟨hrd, hfg⟩
    have hlt : pointedC0GHEDist x f y g < ⊤ := (pointedC0GHEDist_lt_top_iff x f y g).mpr hfg
    rw [pointedC0GHDist_eq_toReal hfg] at hrd
    exact (ENNReal.toReal_eq_zero_iff _).mp hrd |>.resolve_right hlt.ne
  · intro hed
    have hfg : f x = x ↔ g y = y := (pointedC0GHEDist_lt_top_iff x f y g).mp
      (by rw [hed]; exact ENNReal.zero_lt_top)
    exact ⟨by rw [pointedC0GHDist_eq_toReal hfg, hed]; simp, hfg⟩

/-! ### Relaxed triangle inequalities for Lipschitz self-maps -/

private lemma isPointedGHApprox_comp_scale {X₁ X₂ X₃ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] [PseudoMetricSpace X₃] {ε₁₂ ε₂₃ ε₁₃ : ℝ}
    {z₁ : X₁} {z₂ : X₂} {z₃ : X₃} {i₁₂ : X₁ → X₂} {i₂₃ : X₂ → X₃}
    (hsum : 2 * (ε₁₂ + ε₂₃) ≤ ε₁₃) (hball : 1 / ε₁₃ + ε₁₂ ≤ 1 / ε₂₃)
    (hi₁₂ : IsPointedGHApprox ε₁₂ z₁ z₂ i₁₂) (hi₂₃ : IsPointedGHApprox ε₂₃ z₂ z₃ i₂₃) :
    IsPointedGHApprox ε₁₃ z₁ z₃ (i₂₃ ∘ i₁₂) := by
  rcases isPointedGHApprox_iff.mp hi₁₂ with ⟨hε₁₂, hiz₁₂, hdis₁₂, hcov₁₂⟩
  rcases isPointedGHApprox_iff.mp hi₂₃ with ⟨hε₂₃, hiz₂₃, hdis₂₃, hcov₂₃⟩
  have hε₁₃ : 0 < ε₁₃ := by linarith
  have hsub₁₂ : 1 / ε₁₃ ≤ 1 / ε₁₂ := one_div_le_one_div_of_le hε₁₂ (by linarith)
  refine isPointedGHApprox_iff.mpr ⟨hε₁₃, by simp [hiz₁₂, hiz₂₃], ?_, ?_⟩
  · refine (edistortionOn_le_of_forall (c := ε₁₂ + ε₂₃) fun p₁ hp₁ p₂ hp₂ ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hε₁₃ |>.mpr (by linarith))
    have hp₁' : p₁ ∈ Metric.ball z₁ (1 / ε₁₂) := Metric.ball_subset_ball hsub₁₂ hp₁
    have hp₂' : p₂ ∈ Metric.ball z₁ (1 / ε₁₂) := Metric.ball_subset_ball hsub₁₂ hp₂
    have hq₁ : i₁₂ p₁ ∈ Metric.ball z₂ (1 / ε₂₃) :=
      Metric.ball_subset_ball hball (hi₁₂.image_ball_subset hsub₁₂ ⟨p₁, hp₁, rfl⟩)
    have hq₂ : i₁₂ p₂ ∈ Metric.ball z₂ (1 / ε₂₃) :=
      Metric.ball_subset_ball hball (hi₁₂.image_ball_subset hsub₁₂ ⟨p₂, hp₂, rfl⟩)
    have hd₁ := abs_dist_sub_le_of_edistortionOn_le hε₁₂.le hdis₁₂.le hp₁' hp₂'
    have hd₂ := abs_dist_sub_le_of_edistortionOn_le hε₂₃.le hdis₂₃.le hq₁ hq₂
    simp only [Function.comp_apply]
    rw [abs_le] at hd₁ hd₂ ⊢; constructor <;> linarith
  · intro p₃ hp₃
    have hsub₂₃ : 1 / ε₁₃ ≤ 1 / ε₂₃ := one_div_le_one_div_of_le hε₂₃ (by linarith)
    have ht₂₃ := hcov₂₃ (Metric.ball_subset_ball (by linarith) hp₃)
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂] at ht₂₃ ⊢
    rcases ht₂₃ with ⟨_, ⟨p₂, hp₂, rfl⟩, hd_p₃⟩
    have hd₂_z₂ : dist p₂ z₂ < 1 / ε₁₃ - ε₁₃ + 2 * ε₂₃ := by
      have hd := abs_dist_sub_le_of_edistortionOn_le hε₂₃.le hdis₂₃.le hp₂
        (Metric.mem_ball_self (one_div_pos.mpr hε₂₃))
      rw [hiz₂₃] at hd
      have htri := dist_triangle (i₂₃ p₂) p₃ z₃
      rw [dist_comm (i₂₃ p₂) p₃] at htri
      linarith [(abs_le.mp hd).1, Metric.mem_ball.mp hd_p₃, Metric.mem_ball.mp hp₃]
    have ht₁₂ := hcov₁₂ (Metric.mem_ball.mpr (by linarith))
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂] at ht₁₂
    rcases ht₁₂ with ⟨_, ⟨p₁, hp₁, rfl⟩, hd_p₂⟩
    have hp₁_ball : p₁ ∈ Metric.ball z₁ (1 / ε₁₃) := by
      have hd := abs_dist_sub_le_of_edistortionOn_le hε₁₂.le hdis₁₂.le hp₁
        (Metric.mem_ball_self (one_div_pos.mpr hε₁₂))
      rw [hiz₁₂] at hd
      have htri := dist_triangle (i₁₂ p₁) p₂ z₂
      rw [dist_comm (i₁₂ p₁) p₂] at htri
      exact Metric.mem_ball.mpr (by linarith [(abs_le.mp hd).1, Metric.mem_ball.mp hd_p₂])
    have hi₁₂_ball : i₁₂ p₁ ∈ Metric.ball z₂ (1 / ε₂₃) :=
      Metric.ball_subset_ball hball (hi₁₂.image_ball_subset hsub₁₂ ⟨p₁, hp₁_ball, rfl⟩)
    have hd_23 := abs_dist_sub_le_of_edistortionOn_le hε₂₃.le hdis₂₃.le hi₁₂_ball hp₂
    refine ⟨(i₂₃ ∘ i₁₂) p₁, ⟨p₁, hp₁_ball, rfl⟩, Metric.mem_ball.mpr ?_⟩
    simp only [Function.comp_apply]
    have htri := dist_triangle p₃ (i₂₃ p₂) (i₂₃ (i₁₂ p₁))
    rw [dist_comm (i₂₃ p₂) (i₂₃ (i₁₂ p₁))] at htri
    rw [dist_comm (i₁₂ p₁) p₂] at hd_23
    linarith [(abs_le.mp hd_23).2, Metric.mem_ball.mp hd_p₃, Metric.mem_ball.mp hd_p₂]

private lemma isPointedC0GHAdmissible_comp_lipschitz {X₁ X₂ X₃ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace X₃]
    {C : ℝ≥0} (hC : 1 ≤ (C : ℝ))
    {x₁ : X₁} {f₁ : X₁ → X₁} {x₂ : X₂} {f₂ : X₂ → X₂} {x₃ : X₃} {f₃ : X₃ → X₃}
    (hf₁ : LipschitzWith C f₁) (hf₂ : LipschitzWith C f₂)
    {ε₁₂ ε₂₃ : ℝ}
    (hadm₁₂ : IsPointedC0GHAdmissible ε₁₂ x₁ f₁ x₂ f₂)
    (hadm₂₃ : IsPointedC0GHAdmissible ε₂₃ x₂ f₂ x₃ f₃)
    (hfwd_rad : (C : ℝ) * (1 / (2 * (C : ℝ) * (ε₁₂ + ε₂₃)) + ε₁₂) ≤ 1 / ε₂₃)
    (hbwd_rad : ε₂₃ + (C : ℝ) * (1 / (2 * (C : ℝ) * (ε₁₂ + ε₂₃)) + ε₂₃) ≤ 1 / ε₁₂) :
    IsPointedC0GHAdmissible (2 * (C : ℝ) * (ε₁₂ + ε₂₃)) x₁ f₁ x₃ f₃ := by
  rcases isPointedC0GHAdmissible_iff.mp hadm₁₂ with ⟨hε₁₂, i₁₂, j₁₂, hi₁₂, hj₁₂, hc0_i₁₂, hc0_j₁₂⟩
  rcases isPointedC0GHAdmissible_iff.mp hadm₂₃ with ⟨hε₂₃, i₂₃, j₂₃, hi₂₃, hj₂₃, hc0_i₂₃, hc0_j₂₃⟩
  rcases isTwoPointedGHApprox_iff.mp hi₁₂ with ⟨hi₁₂_x, hi₁₂_fx⟩
  rcases isTwoPointedGHApprox_iff.mp hj₁₂ with ⟨hj₁₂_x, hj₁₂_fx⟩
  rcases isTwoPointedGHApprox_iff.mp hi₂₃ with ⟨hi₂₃_x, hi₂₃_fx⟩
  rcases isTwoPointedGHApprox_iff.mp hj₂₃ with ⟨hj₂₃_x, hj₂₃_fx⟩
  set ε₁₃ : ℝ := 2 * (C : ℝ) * (ε₁₂ + ε₂₃) with hε₁₃_def
  have hε₁₃ : 0 < ε₁₃ := by positivity
  have hsum : 2 * (ε₁₂ + ε₂₃) ≤ ε₁₃ := by nlinarith
  have hball_fwd : 1 / ε₁₃ + ε₁₂ ≤ 1 / ε₂₃ :=
    (le_mul_of_one_le_left (by positivity) hC).trans hfwd_rad
  have hball_bwd : 1 / ε₁₃ + ε₂₃ ≤ 1 / ε₁₂ := by
    have := le_mul_of_one_le_left (by positivity : 0 ≤ 1 / ε₁₃ + ε₂₃) hC; linarith
  refine isPointedC0GHAdmissible_iff.mpr ⟨hε₁₃, i₂₃ ∘ i₁₂, j₁₂ ∘ j₂₃,
    isTwoPointedGHApprox_iff.mpr
      ⟨isPointedGHApprox_comp_scale hsum hball_fwd hi₁₂_x hi₂₃_x,
       isPointedGHApprox_comp_scale hsum hball_fwd hi₁₂_fx hi₂₃_fx⟩,
    isTwoPointedGHApprox_iff.mpr
      ⟨isPointedGHApprox_comp_scale (by linarith) hball_bwd hj₂₃_x hj₁₂_x,
       isPointedGHApprox_comp_scale (by linarith) hball_bwd hj₂₃_fx hj₁₂_fx⟩, ?_, ?_⟩
  · refine (elocalC0Dist_le_of_forall (c := ε₁₂ + 2 * ε₂₃) fun p₁ hp₁ ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hε₁₃ |>.mpr (by nlinarith))
    have hsub₁₂ : 1 / ε₁₃ ≤ 1 / ε₁₂ := one_div_le_one_div_of_le hε₁₂ (by nlinarith)
    have hp₁_12 : p₁ ∈ Metric.ball x₁ (1 / ε₁₂) := Metric.ball_subset_ball hsub₁₂ hp₁
    have hfp₁_rad : dist (f₁ p₁) (f₁ x₁) < (C : ℝ) * (1 / ε₁₃) :=
      ((lipschitzWith_iff_dist_le_mul.mp hf₁) p₁ x₁).trans_lt
        (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hp₁) (by positivity))
    have hfp₁_le : (C : ℝ) * (1 / ε₁₃) ≤ 1 / ε₁₂ := by
      have : (C : ℝ) * (1 / ε₁₃) = 1 / (2 * (ε₁₂ + ε₂₃)) := by rw [hε₁₃_def]; field_simp
      rw [this]; exact one_div_le_one_div_of_le hε₁₂ (by linarith)
    have hifp₁_23 : i₁₂ (f₁ p₁) ∈ Metric.ball (f₂ x₂) (1 / ε₂₃) :=
      Metric.ball_subset_ball (by nlinarith)
        (hi₁₂_fx.image_ball_subset hfp₁_le ⟨f₁ p₁, Metric.mem_ball.mpr hfp₁_rad, rfl⟩)
    have hip₁_x₂ : i₁₂ p₁ ∈ Metric.ball x₂ (1 / ε₁₃ + ε₁₂) :=
      hi₁₂_x.image_ball_subset hsub₁₂ ⟨p₁, hp₁, rfl⟩
    have hf₂ip₁_23 : f₂ (i₁₂ p₁) ∈ Metric.ball (f₂ x₂) (1 / ε₂₃) :=
      Metric.mem_ball.mpr ((((lipschitzWith_iff_dist_le_mul.mp hf₂) (i₁₂ p₁) x₂).trans_lt
        (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hip₁_x₂) (by positivity))).trans_le hfwd_rad)
    have hip₁_23 : i₁₂ p₁ ∈ Metric.ball x₂ (1 / ε₂₃) :=
      Metric.ball_subset_ball hball_fwd hip₁_x₂
    have hd_dis := abs_dist_sub_le_of_edistortionOn_le hε₂₃.le
      (isPointedGHApprox_iff.mp hi₂₃_fx).2.2.1.le hifp₁_23 hf₂ip₁_23
    have hd_c12 := dist_le_of_elocalC0Dist_le hε₁₂.le hc0_i₁₂.le hp₁_12
    have hd_c23 := dist_le_of_elocalC0Dist_le hε₂₃.le hc0_i₂₃.le hip₁_23
    simp only [Function.comp_apply] at hd_c12 hd_c23 ⊢
    linarith [(abs_le.mp hd_dis).2,
      dist_triangle (i₂₃ (i₁₂ (f₁ p₁))) (i₂₃ (f₂ (i₁₂ p₁))) (f₃ (i₂₃ (i₁₂ p₁)))]
  · refine (elocalC0Dist_le_of_forall (c := 2 * ε₁₂ + ε₂₃) fun p₃ hp₃ ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hε₁₃ |>.mpr (by nlinarith))
    have hsub₂₃ : 1 / ε₁₃ ≤ 1 / ε₂₃ := one_div_le_one_div_of_le hε₂₃ (by nlinarith)
    have hp₃_23 : p₃ ∈ Metric.ball x₃ (1 / ε₂₃) := Metric.ball_subset_ball hsub₂₃ hp₃
    have hjp₃_x₂ : j₂₃ p₃ ∈ Metric.ball x₂ (1 / ε₁₃ + ε₂₃) :=
      hj₂₃_x.image_ball_subset hsub₂₃ ⟨p₃, hp₃, rfl⟩
    have hjp₃_12 : j₂₃ p₃ ∈ Metric.ball x₂ (1 / ε₁₂) :=
      Metric.ball_subset_ball hball_bwd hjp₃_x₂
    have hfj_lt : dist (f₂ (j₂₃ p₃)) (f₂ x₂) < (C : ℝ) * (1 / ε₁₃ + ε₂₃) :=
      ((lipschitzWith_iff_dist_le_mul.mp hf₂) (j₂₃ p₃) x₂).trans_lt
        (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hjp₃_x₂) (by positivity))
    have hfj_12 : f₂ (j₂₃ p₃) ∈ Metric.ball (f₂ x₂) (1 / ε₁₂) :=
      Metric.mem_ball.mpr ((lt_add_of_pos_left _ hε₂₃).trans (lt_of_lt_of_le
        (add_lt_add_of_le_of_lt le_rfl hfj_lt) hbwd_rad))
    have hd_c23 := dist_le_of_elocalC0Dist_le hε₂₃.le hc0_j₂₃.le hp₃_23
    simp only [Function.comp_apply] at hd_c23
    have hjf₃_12 : j₂₃ (f₃ p₃) ∈ Metric.ball (f₂ x₂) (1 / ε₁₂) :=
      Metric.mem_ball.mpr ((dist_triangle (j₂₃ (f₃ p₃)) (f₂ (j₂₃ p₃)) (f₂ x₂)).trans_lt
        ((add_lt_add_of_le_of_lt hd_c23 hfj_lt).trans_le hbwd_rad))
    have hd_dis := abs_dist_sub_le_of_edistortionOn_le hε₁₂.le
      (isPointedGHApprox_iff.mp hj₁₂_fx).2.2.1.le hjf₃_12 hfj_12
    have hd_c12 := dist_le_of_elocalC0Dist_le hε₁₂.le hc0_j₁₂.le hjp₃_12
    simp only [Function.comp_apply] at hd_c12 ⊢
    have htri_end := dist_triangle (j₁₂ (j₂₃ (f₃ p₃))) (j₁₂ (f₂ (j₂₃ p₃))) (f₁ (j₁₂ (j₂₃ p₃)))
    linarith [(abs_le.mp hd_dis).2]

/-- General `C`-Lipschitz relaxed triangle inequality for `pointedC0GHDist` (`1 ≤ C`) when
`pointedC0GHDist x₁ f₁ x₂ f₂ < 1 / (2 * C)` and `pointedC0GHDist x₂ f₂ x₃ f₃ < 1 / (2 * C)`. -/
theorem pointedC0GHDist_triangle_lipschitzWith {X₁ X₂ X₃ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace X₃]
    {C : ℝ≥0} (hC : 1 ≤ (C : ℝ))
    {x₁ : X₁} {f₁ : X₁ → X₁} {x₂ : X₂} {f₂ : X₂ → X₂} {x₃ : X₃} {f₃ : X₃ → X₃}
    (hf₁ : LipschitzWith C f₁) (hf₂ : LipschitzWith C f₂)
    (hfg₁₂ : f₁ x₁ = x₁ ↔ f₂ x₂ = x₂) (hfg₂₃ : f₂ x₂ = x₂ ↔ f₃ x₃ = x₃)
    (hd₁₂ : pointedC0GHDist x₁ f₁ x₂ f₂ < 1 / (2 * (C : ℝ)))
    (hd₂₃ : pointedC0GHDist x₂ f₂ x₃ f₃ < 1 / (2 * (C : ℝ))) :
    pointedC0GHDist x₁ f₁ x₃ f₃ ≤
      2 * (C : ℝ) * (pointedC0GHDist x₁ f₁ x₂ f₂ + pointedC0GHDist x₂ f₂ x₃ f₃) := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hC_pos : 0 < (C : ℝ) := by linarith
  set m : ℝ := min (δ / (6 * (C : ℝ)))
    (min (1 / (2 * (C : ℝ)) - pointedC0GHDist x₁ f₁ x₂ f₂)
         (1 / (2 * (C : ℝ)) - pointedC0GHDist x₂ f₂ x₃ f₃))
  have hm_pos : 0 < m := lt_min (by positivity) (lt_min (sub_pos.mpr hd₁₂) (sub_pos.mpr hd₂₃))
  set η : ℝ := m / 2 with hη_def
  have hη_pos : 0 < η := half_pos hm_pos
  obtain ⟨ε₁₂, hadm₁₂, hlt₁₂⟩ := (csInf_lt_iff (bddBelow_admissible x₁ f₁ x₂ f₂)
    ⟨_, (exists_isPointedC0GHAdmissible_iff x₁ f₁ x₂ f₂).mpr hfg₁₂ |>.choose_spec⟩).mp
    (lt_add_of_pos_right (pointedC0GHDist x₁ f₁ x₂ f₂) hη_pos)
  obtain ⟨ε₂₃, hadm₂₃, hlt₂₃⟩ := (csInf_lt_iff (bddBelow_admissible x₂ f₂ x₃ f₃)
    ⟨_, (exists_isPointedC0GHAdmissible_iff x₂ f₂ x₃ f₃).mpr hfg₂₃ |>.choose_spec⟩).mp
    (lt_add_of_pos_right (pointedC0GHDist x₂ f₂ x₃ f₃) hη_pos)
  have hε₁₂_pos : 0 < ε₁₂ := hadm₁₂.1
  have hε₂₃_pos : 0 < ε₂₃ := hadm₂₃.1
  have hm₁ : m ≤ δ / (6 * (C : ℝ)) := min_le_left _ _
  have hm₂ : m ≤ 1 / (2 * (C : ℝ)) - pointedC0GHDist x₁ f₁ x₂ f₂ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ 1 / (2 * (C : ℝ)) - pointedC0GHDist x₂ f₂ x₃ f₃ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hb₁₂ : 2 * (C : ℝ) * ε₁₂ < 1 :=
    (lt_div_iff₀' (by positivity)).mp (show ε₁₂ < 1 / (2 * (C : ℝ)) by linarith)
  have hb₂₃ : 2 * (C : ℝ) * ε₂₃ < 1 :=
    (lt_div_iff₀' (by positivity)).mp (show ε₂₃ < 1 / (2 * (C : ℝ)) by linarith)
  have hsum_le1 : (C : ℝ) * (ε₁₂ + ε₂₃) ≤ 1 := by linarith
  have hfwd_rad : (C : ℝ) * (1 / (2 * (C : ℝ) * (ε₁₂ + ε₂₃)) + ε₁₂) ≤ 1 / ε₂₃ := by
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 2 * (C : ℝ) * (ε₁₂ + ε₂₃) * ε₂₃)]
    have hL : (C : ℝ) * (1 / (2 * (C : ℝ) * (ε₁₂ + ε₂₃)) + ε₁₂) *
        (2 * (C : ℝ) * (ε₁₂ + ε₂₃) * ε₂₃) =
        (C : ℝ) * ε₂₃ + 2 * (C : ℝ) ^ 2 * ε₁₂ * ε₂₃ * (ε₁₂ + ε₂₃) := by field_simp
    have hR : 1 / ε₂₃ * (2 * (C : ℝ) * (ε₁₂ + ε₂₃) * ε₂₃) =
        2 * (C : ℝ) * (ε₁₂ + ε₂₃) := by field_simp
    rw [hL, hR]
    have hprod : (2 * (C : ℝ) * ε₂₃) * ((C : ℝ) * (ε₁₂ + ε₂₃)) ≤ 1 := by
      simpa using mul_le_mul hb₂₃.le hsum_le1 (by positivity) zero_le_one
    linarith [mul_le_mul_of_nonneg_left hprod hε₁₂_pos.le,
      show 2 * (C : ℝ) ^ 2 * ε₁₂ * ε₂₃ * (ε₁₂ + ε₂₃) =
        ε₁₂ * ((2 * (C : ℝ) * ε₂₃) * ((C : ℝ) * (ε₁₂ + ε₂₃))) by ring,
      le_mul_of_one_le_left hε₁₂_pos.le hC, mul_nonneg hC_pos.le hε₂₃_pos.le]
  have hbwd_rad : ε₂₃ + (C : ℝ) * (1 / (2 * (C : ℝ) * (ε₁₂ + ε₂₃)) + ε₂₃) ≤ 1 / ε₁₂ := by
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 2 * (C : ℝ) * (ε₁₂ + ε₂₃) * ε₁₂)]
    have hL : (ε₂₃ + (C : ℝ) * (1 / (2 * (C : ℝ) * (ε₁₂ + ε₂₃)) + ε₂₃)) *
        (2 * (C : ℝ) * (ε₁₂ + ε₂₃) * ε₁₂) =
        (C : ℝ) * ε₁₂ + 2 * (C : ℝ) * ((C : ℝ) + 1) * ε₁₂ * ε₂₃ * (ε₁₂ + ε₂₃) := by
      field_simp; ring
    have hR : 1 / ε₁₂ * (2 * (C : ℝ) * (ε₁₂ + ε₂₃) * ε₁₂) =
        2 * (C : ℝ) * (ε₁₂ + ε₂₃) := by field_simp
    rw [hL, hR]
    have hc1 : ((C : ℝ) + 1) * ε₁₂ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith : (C : ℝ) + 1 ≤ 2 * (C : ℝ)) hε₁₂_pos.le).trans
        hb₁₂.le
    have h4 : (((C : ℝ) + 1) * ε₁₂) * ((C : ℝ) * (ε₁₂ + ε₂₃)) ≤ 1 := by
      simpa using mul_le_mul hc1 hsum_le1 (by positivity) zero_le_one
    linarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 2 * ε₂₃),
      show 2 * (C : ℝ) * ((C : ℝ) + 1) * ε₁₂ * ε₂₃ * (ε₁₂ + ε₂₃) =
        ((((C : ℝ) + 1) * ε₁₂) * ((C : ℝ) * (ε₁₂ + ε₂₃))) * (2 * ε₂₃) by ring,
      mul_nonneg hC_pos.le hε₁₂_pos.le,
      mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 2 * ε₂₃)]
  have hle₁₃ : pointedC0GHDist x₁ f₁ x₃ f₃ ≤ 2 * (C : ℝ) * (ε₁₂ + ε₂₃) :=
    csInf_le (bddBelow_admissible x₁ f₁ x₃ f₃)
      (isPointedC0GHAdmissible_comp_lipschitz hC hf₁ hf₂ hadm₁₂ hadm₂₃ hfwd_rad hbwd_rad)
  have hδ_bound : 4 * (C : ℝ) * η < δ := by
    have := mul_le_mul_of_nonneg_left hm₁ (by positivity : 0 ≤ 6 * (C : ℝ))
    have hrw : 6 * (C : ℝ) * (δ / (6 * (C : ℝ))) = δ := by field_simp
    nlinarith
  nlinarith

/-- Exact-constant-`2` relaxed triangle inequality for `1`-Lipschitz self-maps `f₁, f₂` when
`pointedC0GHDist x₁ f₁ x₂ f₂ ≤ 1 / 2` and `pointedC0GHDist x₂ f₂ x₃ f₃ ≤ 1 / 2`. -/
theorem pointedC0GHDist_triangle_lipschitzWith_one {X₁ X₂ X₃ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace X₃]
    {x₁ : X₁} {f₁ : X₁ → X₁} {x₂ : X₂} {f₂ : X₂ → X₂} {x₃ : X₃} {f₃ : X₃ → X₃}
    (hf₁ : LipschitzWith 1 f₁) (hf₂ : LipschitzWith 1 f₂)
    (hfg₁₂ : f₁ x₁ = x₁ ↔ f₂ x₂ = x₂) (hfg₂₃ : f₂ x₂ = x₂ ↔ f₃ x₃ = x₃)
    (hd₁₂ : pointedC0GHDist x₁ f₁ x₂ f₂ ≤ 1 / 2)
    (hd₂₃ : pointedC0GHDist x₂ f₂ x₃ f₃ ≤ 1 / 2) :
    pointedC0GHDist x₁ f₁ x₃ f₃ ≤
      2 * (pointedC0GHDist x₁ f₁ x₂ f₂ + pointedC0GHDist x₂ f₂ x₃ f₃) := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set η : ℝ := min (δ / 6) (1 / 40)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨ε₁₂, hadm₁₂, hlt₁₂⟩ := (csInf_lt_iff (bddBelow_admissible x₁ f₁ x₂ f₂)
    ⟨_, (exists_isPointedC0GHAdmissible_iff x₁ f₁ x₂ f₂).mpr hfg₁₂ |>.choose_spec⟩).mp
    (lt_add_of_pos_right (pointedC0GHDist x₁ f₁ x₂ f₂) hη_pos)
  obtain ⟨ε₂₃, hadm₂₃, hlt₂₃⟩ := (csInf_lt_iff (bddBelow_admissible x₂ f₂ x₃ f₃)
    ⟨_, (exists_isPointedC0GHAdmissible_iff x₂ f₂ x₃ f₃).mpr hfg₂₃ |>.choose_spec⟩).mp
    (lt_add_of_pos_right (pointedC0GHDist x₂ f₂ x₃ f₃) hη_pos)
  have hε₁₂_pos : 0 < ε₁₂ := hadm₁₂.1
  have hε₂₃_pos : 0 < ε₂₃ := hadm₂₃.1
  have hη_40 : η ≤ 1 / 40 := min_le_right _ _
  have hη_δ : η ≤ δ / 6 := min_le_left _ _
  have hb₁₂ : ε₁₂ ≤ 11 / 20 := by linarith
  have hb₂₃ : ε₂₃ ≤ 11 / 20 := by linarith
  have hfwd_rad :
      ((1 : ℝ≥0) : ℝ) * (1 / (2 * ((1 : ℝ≥0) : ℝ) * (ε₁₂ + ε₂₃)) + ε₁₂) ≤ 1 / ε₂₃ := by
    simp only [NNReal.coe_one, one_mul, mul_one]
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 2 * (ε₁₂ + ε₂₃) * ε₂₃)]
    have hL : (1 / (2 * (ε₁₂ + ε₂₃)) + ε₁₂) * (2 * (ε₁₂ + ε₂₃) * ε₂₃) =
        ε₂₃ + 2 * ε₁₂ * ε₂₃ * (ε₁₂ + ε₂₃) := by field_simp
    have hR : 1 / ε₂₃ * (2 * (ε₁₂ + ε₂₃) * ε₂₃) = 2 * (ε₁₂ + ε₂₃) := by field_simp
    rw [hL, hR]
    have hprod : 2 * ε₂₃ * (ε₁₂ + ε₂₃) ≤ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hprod hε₁₂_pos.le]
  have hbwd_rad :
      ε₂₃ + ((1 : ℝ≥0) : ℝ) * (1 / (2 * ((1 : ℝ≥0) : ℝ) * (ε₁₂ + ε₂₃)) + ε₂₃) ≤ 1 / ε₁₂ := by
    simp only [NNReal.coe_one, one_mul, mul_one]
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 2 * (ε₁₂ + ε₂₃) * ε₁₂)]
    have hL : (ε₂₃ + (1 / (2 * (ε₁₂ + ε₂₃)) + ε₂₃)) * (2 * (ε₁₂ + ε₂₃) * ε₁₂) =
        ε₁₂ + 4 * ε₁₂ * ε₂₃ * (ε₁₂ + ε₂₃) := by field_simp; ring
    have hR : 1 / ε₁₂ * (2 * (ε₁₂ + ε₂₃) * ε₁₂) = 2 * (ε₁₂ + ε₂₃) := by field_simp
    rw [hL, hR]
    have hconv : ε₁₂ * ε₂₃ ≤ (4 / 11) * ε₁₂ + (41 / 220) * ε₂₃ := by
      linarith [mul_nonneg hε₁₂_pos.le (show 0 ≤ 11 / 20 - ε₂₃ by linarith),
        mul_nonneg hε₂₃_pos.le (show 0 ≤ 11 / 20 - ε₁₂ by linarith)]
    have hterm1 : 4 * ε₁₂ ^ 2 * ε₂₃ ≤ (121 / 100) * ε₂₃ := by
      have hsq : ε₁₂ ^ 2 ≤ (11 / 20) ^ 2 := by nlinarith
      nlinarith
    have hterm2 : 4 * ε₁₂ * ε₂₃ ^ 2 ≤ (4 / 5) * ε₁₂ + (41 / 100) * ε₂₃ := by
      linarith [mul_le_mul hconv (show 4 * ε₂₃ ≤ 11 / 5 by linarith)
        (by positivity) (by positivity)]
    linarith
  have hadm₁₃ := isPointedC0GHAdmissible_comp_lipschitz (C := 1) (by norm_num) hf₁ hf₂
    hadm₁₂ hadm₂₃ hfwd_rad hbwd_rad
  simp only [NNReal.coe_one, mul_one] at hadm₁₃
  have hle₁₃ : pointedC0GHDist x₁ f₁ x₃ f₃ ≤ 2 * (ε₁₂ + ε₂₃) :=
    csInf_le (bddBelow_admissible x₁ f₁ x₃ f₃) hadm₁₃
  linarith

/-! ### Closure of surjective isometries under `pointedC0GHEDist` convergence -/

/-- If `pointedC0GHEDist x f (yn n) (gn n) → 0` for a sequence of isometries `gn n`, then `f`
is an isometry. -/
theorem isometry_of_tendsto_pointedC0GHEDist_zero {X : Type*} {Yn : ℕ → Type*}
    [MetricSpace X] [∀ n, MetricSpace (Yn n)]
    {x : X} {f : X → X} {yn : ∀ n, Yn n} {gn : ∀ n, Yn n → Yn n}
    (hgn : ∀ n, Isometry (gn n))
    (hlim : Tendsto (fun n ↦ pointedC0GHEDist x f (yn n) (gn n)) atTop (𝓝 0)) :
    Isometry f := by
  refine Isometry.of_dist_eq fun p q ↦ eq_of_forall_dist_le fun δ hδ ↦ ?_
  set M : ℝ := max (max (dist p x) (dist q x)) (max (dist (f p) x) (dist (f q) x))
  set ε₀ : ℝ := min (δ / 4) (1 / (M + 1))
  have hM_nn : 0 ≤ M := dist_nonneg.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 _ (ENNReal.ofReal_pos.mpr hε₀_pos)).exists
  obtain ⟨ε, hadm, hlt⟩ := exists_admissible_of_pointedC0GHEDist_lt hn
  rcases isPointedC0GHAdmissible_iff.mp hadm with ⟨hε_pos, i, _, hi, -, hc0, -⟩
  have hε_lt : ε < ε₀ := (ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mp hlt
  have hdiv := one_div_lt_one_div_of_lt hε_pos (hε_lt.trans_le (min_le_right _ _))
  rw [one_div_one_div] at hdiv
  have hltM : M < 1 / ε := (lt_add_one M).trans hdiv
  have hpB : p ∈ Metric.ball x (1 / ε) :=
    Metric.mem_ball.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hltM)
  have hqB : q ∈ Metric.ball x (1 / ε) :=
    Metric.mem_ball.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hltM)
  have hfpB : f p ∈ Metric.ball x (1 / ε) :=
    Metric.mem_ball.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hltM)
  have hfqB : f q ∈ Metric.ball x (1 / ε) :=
    Metric.mem_ball.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hltM)
  have hdis := (isPointedGHApprox_iff.mp (isTwoPointedGHApprox_iff.mp hi).1).2.2.1
  have hd_fpq := abs_dist_sub_le_of_edistortionOn_le hε_pos.le hdis.le hfpB hfqB
  have hd_pq := abs_dist_sub_le_of_edistortionOn_le hε_pos.le hdis.le hpB hqB
  have hc_p := dist_le_of_elocalC0Dist_le hε_pos.le hc0.le hpB
  have hc_q := dist_le_of_elocalC0Dist_le hε_pos.le hc0.le hqB
  simp only [Function.comp_apply] at hc_p hc_q
  have hisom := (hgn n).dist_eq (i p) (i q)
  have htri₁ := dist_triangle4 (i (f p)) (gn n (i p)) (gn n (i q)) (i (f q))
  have htri₂ := dist_triangle4 (gn n (i p)) (i (f p)) (i (f q)) (gn n (i q))
  rw [dist_comm (gn n (i q)) (i (f q))] at htri₁; rw [dist_comm (gn n (i p)) (i (f p))] at htri₂
  have hε_δ : ε < δ / 4 := hε_lt.trans_le (min_le_left _ _)
  rw [abs_le] at hd_fpq hd_pq; rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- On a proper pointed metric space `(X, x)`, if `pointedC0GHEDist x f (yn n) (gn n) → 0` for a
sequence of surjective isometries `gn n : Yn n → Yn n`, then `f` is a surjective isometry. -/
theorem isometry_and_surjective_of_tendsto_pointedC0GHEDist_zero {X : Type*} {Yn : ℕ → Type*}
    [MetricSpace X] [ProperSpace X] [∀ n, MetricSpace (Yn n)]
    {x : X} {f : X → X} {yn : ∀ n, Yn n} {gn : ∀ n, Yn n → Yn n}
    (hgn : ∀ n, Isometry (gn n) ∧ Surjective (gn n))
    (hlim : Tendsto (fun n ↦ pointedC0GHEDist x f (yn n) (gn n)) atTop (𝓝 0)) :
    Isometry f ∧ Surjective f := by
  have hf_isom := isometry_of_tendsto_pointedC0GHEDist_zero (fun n ↦ (hgn n).1) hlim
  refine ⟨hf_isom, fun z ↦ ?_⟩
  have hclosed : IsClosed (range f) := hf_isom.isUniformInducing.isComplete_range.isClosed
  suffices hz : z ∈ closure (range f) by obtain ⟨u, hu⟩ := hclosed.closure_eq ▸ hz; exact ⟨u, hu⟩
  refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
  set R : ℝ := dist z x + dist (f x) x + 4 with hR_def
  set ε₀ : ℝ := min (min (δ / 2) 1) (1 / R)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min (half_pos hδ) zero_lt_one) (by positivity)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 _ (ENNReal.ofReal_pos.mpr hε₀_pos)).exists
  obtain ⟨ε, hadm, hlt⟩ := exists_admissible_of_pointedC0GHEDist_lt hn
  rcases isPointedC0GHAdmissible_iff.mp hadm with ⟨hε_pos, i, j, hi, hj, -, hc0_j⟩
  have hε_lt : ε < ε₀ := (ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mp hlt
  have hε_δ : ε < δ / 2 := hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_1 : ε < 1 := hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdiv := one_div_lt_one_div_of_lt hε_pos (hε_lt.trans_le (min_le_right _ _))
  rw [one_div_one_div, hR_def] at hdiv
  rcases isTwoPointedGHApprox_iff.mp hi with ⟨hi₁, hi₂⟩
  rcases isPointedGHApprox_iff.mp hi₁ with ⟨-, hix, hdis_i, -⟩
  have hifx : i (f x) = gn n (yn n) := (isPointedGHApprox_iff.mp hi₂).2.1
  rcases isPointedGHApprox_iff.mp (isTwoPointedGHApprox_iff.mp hj).1 with ⟨-, hjy, hdis_j, hcov_j⟩
  have hz_tube := hcov_j (Metric.mem_ball.mpr (lt_sub_iff_add_lt.mpr
    ((show dist z x + ε < dist z x + dist (f x) x + 4 by
      linarith [dist_nonneg (x := f x) (y := x)]).trans hdiv)))
  rw [epsTube_eq_biUnion_ball, mem_iUnion₂] at hz_tube
  rcases hz_tube with ⟨_, ⟨w, hwB, rfl⟩, hzw⟩
  have hd_wy : dist w (yn n) < dist z x + 2 * ε := by
    have hd := abs_dist_sub_le_of_edistortionOn_le hε_pos.le hdis_j.le hwB
      (Metric.mem_ball_self (one_div_pos.mpr hε_pos))
    rw [hjy] at hd; have htri := dist_triangle (j w) z x; rw [dist_comm (j w) z] at htri
    linarith [(abs_le.mp hd).1, Metric.mem_ball.mp hzw]
  have hd_gy : dist (yn n) (gn n (yn n)) ≤ dist (f x) x + ε := by
    have hfxB : f x ∈ Metric.ball x (1 / ε) := Metric.mem_ball.mpr
      ((show dist (f x) x < dist z x + dist (f x) x + 4 by
        linarith [dist_nonneg (x := z) (y := x)]).trans hdiv)
    have hd := abs_dist_sub_le_of_edistortionOn_le hε_pos.le hdis_i.le
      (Metric.mem_ball_self (one_div_pos.mpr hε_pos)) hfxB
    rw [hix, hifx, dist_comm x (f x)] at hd; linarith [(abs_le.mp hd).2]
  obtain ⟨v, hv⟩ := (hgn n).2 w
  have hvB : v ∈ Metric.ball (yn n) (1 / ε) := by
    rw [Metric.mem_ball, ← (hgn n).1.dist_eq v (yn n), hv]
    exact (dist_triangle w (yn n) (gn n (yn n))).trans_lt
      ((show dist w (yn n) + dist (yn n) (gn n (yn n)) < dist z x + dist (f x) x + 4 by
        linarith).trans hdiv)
  have hc_v := dist_le_of_elocalC0Dist_le hε_pos.le hc0_j.le hvB
  simp only [Function.comp_apply, hv] at hc_v
  exact ⟨f (j v), ⟨j v, rfl⟩,
    (dist_triangle z (j w) (f (j v))).trans_lt (by linarith [Metric.mem_ball.mp hzw])⟩

end Papers.arxiv_2204_06649
