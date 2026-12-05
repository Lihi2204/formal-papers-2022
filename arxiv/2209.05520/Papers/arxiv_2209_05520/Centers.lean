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

public import Papers.arxiv_2209_05520.PolarGrid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Voronoi Centers and Fact 7 (`def:center`, `fact:centers`, `main.tex:307-318`)

Formalization of Definition 6 (`def:center`) and Fact 7 (`fact:centers`): polar centers `Z`,
Voronoi cells `c(z)`, arc-length boundary parametrizations `bd(z)`, the Case-1 cardinality
counterexample (`fact_centers_card_counterexample`) and sharp bound (`fact_centers_card_le`),
distance bound (`fact_centers_dist_le`), and exact boundary length bound (`fact_centers_bd_le`).
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Definition 6 (`def:center`, `main.tex:307-314`) and Center Cardinality (`fact:centers`) -/

/-- Radial grid parameter `K₁ = 4C / ε²` (`main.tex:309`). -/
noncomputable def K1 (ε C : ℝ) : ℝ := 4 * C / ε ^ 2

/-- Angular grid parameter `K₂ = 8πC / ε²` (`main.tex:310`). -/
noncomputable def K2 (ε C : ℝ) : ℝ := 8 * Real.pi * C / ε ^ 2

/-- Center count parameter `K = 32πC² / ε⁴` (`main.tex:316`). -/
noncomputable def KConst (ε C : ℝ) : ℝ := 32 * Real.pi * C ^ 2 / ε ^ 4

theorem K1_pos {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) : 0 < K1 ε C := by
  unfold K1; positivity

theorem K2_pos {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) : 0 < K2 ε C := by
  unfold K2; positivity

theorem K1_mul_K2 (ε C : ℝ) : K1 ε C * K2 ε C = KConst ε C := by
  unfold K1 K2 KConst; ring

/-- Index type for the polar center grid `Z` (`0 ≤ i < K₁`, `0 ≤ j < K₂`). -/
abbrev CenterIdx (ε C : ℝ) : Type := Fin ⌈K1 ε C⌉₊ × Fin ⌈K2 ε C⌉₊

/-- Radius `r_i = (1 + (ε²/4) * i) * D_min` of ring `i` (`main.tex:309`). -/
noncomputable def centerRadius (Dmin ε : ℝ) (i : ℕ) : ℝ :=
  (1 + ε ^ 2 / 4 * (i : ℝ)) * Dmin

/-- Angle `Θ_j = (2π / K₂) * j` of ray `j` (`main.tex:310`). -/
noncomputable def centerAngle (ε C : ℝ) (j : ℕ) : ℝ :=
  (2 * Real.pi / K2 ε C) * (j : ℝ)

theorem centerAngle_eq {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (j : ℕ) :
    centerAngle ε C j = (ε ^ 2 / (4 * C)) * (j : ℝ) := by
  unfold centerAngle K2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The polar center indexed by `(i, j) : CenterIdx ε C` (`main.tex:309-310`). -/
noncomputable def polarCenter (depot : Plane) (Dmin ε C : ℝ) (idx : CenterIdx ε C) : Plane :=
  polarPoint depot (centerRadius Dmin ε idx.1.1) (centerAngle ε C idx.2.1)

/-- The finite set `Z` of polar centers (`def:center`, `main.tex:307-314`). -/
noncomputable def polarCenters (depot : Plane) (Dmin ε C : ℝ) : Finset Plane :=
  @Finset.image _ _ (Classical.decEq Plane) (polarCenter depot Dmin ε C) Finset.univ

theorem polarCenter_injective (depot : Plane) {Dmin ε C : ℝ}
    (hD : 0 < Dmin) (hε : 0 < ε) (hC : 0 < C) :
    Function.Injective (polarCenter depot Dmin ε C) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hr₁ : 0 < centerRadius Dmin ε i₁.1 := by unfold centerRadius; positivity
  have hr₂ : 0 < centerRadius Dmin ε i₂.1 := by unfold centerRadius; positivity
  have hK2 : 0 < K2 ε C := K2_pos hε hC
  have hj₁ : (j₁.1 : ℝ) < K2 ε C := Nat.lt_ceil.mp j₁.2
  have hj₂ : (j₂.1 : ℝ) < K2 ε C := Nat.lt_ceil.mp j₂.2
  have hθ₁0 : 0 ≤ centerAngle ε C j₁.1 := by unfold centerAngle; positivity
  have hθ₂0 : 0 ≤ centerAngle ε C j₂.1 := by unfold centerAngle; positivity
  have hθ₁2 : centerAngle ε C j₁.1 < 2 * Real.pi := by
    unfold centerAngle
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK2]
    nlinarith [Real.pi_pos]
  have hθ₂2 : centerAngle ε C j₂.1 < 2 * Real.pi := by
    unfold centerAngle
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK2]
    nlinarith [Real.pi_pos]
  have ⟨hr, hθ⟩ := (polarPoint_eq_iff depot hr₁ hr₂ hθ₁0 hθ₁2 hθ₂0 hθ₂2).mp heq
  have hi_eq : i₁ = i₂ := by
    unfold centerRadius at hr
    have h1 : (i₁.1 : ℝ) = (i₂.1 : ℝ) := by
      have hmul := mul_right_cancel₀ hD.ne' hr
      have hsub : ε ^ 2 / 4 * (i₁.1 : ℝ) = ε ^ 2 / 4 * (i₂.1 : ℝ) := by linarith
      exact mul_left_cancel₀ (by positivity) hsub
    exact Fin.ext (Nat.cast_injective h1)
  have hj_eq : j₁ = j₂ := by
    unfold centerAngle at hθ
    have h1 : (j₁.1 : ℝ) = (j₂.1 : ℝ) :=
      mul_left_cancel₀ (by positivity) hθ
    exact Fin.ext (Nat.cast_injective h1)
  exact Prod.ext hi_eq hj_eq

theorem polarCenters_card (depot : Plane) {Dmin ε C : ℝ}
    (hD : 0 < Dmin) (hε : 0 < ε) (hC : 0 < C) :
    (polarCenters depot Dmin ε C).card = ⌈K1 ε C⌉₊ * ⌈K2 ε C⌉₊ := by
  unfold polarCenters
  rw [@Finset.card_image_of_injective _ _ _ (Classical.decEq Plane) _
    (polarCenter_injective depot hD hε hC)]
  simp [Fintype.card_prod]

/-- **Case-1 Formalization Note (`fact:centers`, `main.tex:316`)**:
For `ε = 1/2` and `C = 1`, `K₁ = 16` is an integer while `K₂ = 32π` is irrational, so
`⌈K₁⌉₊ * ⌈K₂⌉₊ > K₁ * K₂ = K = 32πC²/ε⁴`. Hence the literal bound `|Z| ≤ K` fails for `ε = 1/2`. -/
theorem fact_centers_card_counterexample :
    KConst (1 / 2) 1 < ((polarCenters 0 1 (1 / 2) 1).card : ℝ) := by
  rw [polarCenters_card 0 (by norm_num) (by norm_num) (by norm_num)]
  have hK1 : K1 (1 / 2) 1 = 16 := by unfold K1; norm_num
  have hK2 : K2 (1 / 2) 1 = 32 * Real.pi := by unfold K2; ring
  have hceil1 : (⌈K1 (1 / 2) 1⌉₊ : ℝ) = 16 := by
    rw [hK1]; norm_num
  have hne : K2 (1 / 2) 1 ≠ (⌈K2 (1 / 2) 1⌉₊ : ℝ) := by
    intro heq
    rw [hK2] at heq
    have hrat : ((((⌈K2 (1 / 2) 1⌉₊ : ℚ) / 32 : ℚ) : ℝ)) = Real.pi := by
      rw [hK2]; push_cast; linarith
    exact irrational_pi ⟨(⌈K2 (1 / 2) 1⌉₊ : ℚ) / 32, hrat⟩
  have hlt2 : K2 (1 / 2) 1 < (⌈K2 (1 / 2) 1⌉₊ : ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil _) hne
  have hprod : K1 (1 / 2) 1 * K2 (1 / 2) 1 = KConst (1 / 2) 1 := K1_mul_K2 (1 / 2) 1
  rw [← hprod, Nat.cast_mul, hceil1, hK1]
  nlinarith

/-- Sharp center-count bound (`fact:centers`, `main.tex:316`):
`|Z| = ⌈K₁⌉₊ * ⌈K₂⌉₊ ≤ (K₁ + 1) * (K₂ + 1) ≤ (9/8) * K` for `0 < ε ≤ 1/2` and `1 ≤ C`. -/
theorem fact_centers_card_le (depot : Plane) {Dmin ε C : ℝ}
    (hD : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C) :
    ((polarCenters depot Dmin ε C).card : ℝ) ≤ (9 / 8) * KConst ε C := by
  have hCpos : 0 < C := by linarith
  rw [polarCenters_card depot hD hε0 hCpos, Nat.cast_mul]
  have hc1 : (⌈K1 ε C⌉₊ : ℝ) ≤ K1 ε C + 1 := (Nat.ceil_lt_add_one (K1_pos hε0 hCpos).le).le
  have hc2 : (⌈K2 ε C⌉₊ : ℝ) ≤ K2 ε C + 1 := (Nat.ceil_lt_add_one (K2_pos hε0 hCpos).le).le
  have hεsq : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hK1_ge : 16 ≤ K1 ε C := by
    unfold K1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hK2_ge : 96 ≤ K2 ε C := by
    unfold K2
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h1 : (⌈K1 ε C⌉₊ : ℝ) ≤ (17 / 16) * K1 ε C := by linarith
  have h2 : (⌈K2 ε C⌉₊ : ℝ) ≤ (97 / 96) * K2 ε C := by linarith
  have hK1_nn : 0 ≤ K1 ε C := (K1_pos hε0 hCpos).le
  have hK2_nn : 0 ≤ K2 ε C := (K2_pos hε0 hCpos).le
  calc
    (⌈K1 ε C⌉₊ : ℝ) * (⌈K2 ε C⌉₊ : ℝ)
      ≤ ((17 / 16) * K1 ε C) * ((97 / 96) * K2 ε C) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1649 / 1536) * (K1 ε C * K2 ε C) := by ring
    _ = (1649 / 1536) * KConst ε C := by rw [K1_mul_K2]
    _ ≤ (9 / 8) * KConst ε C := by
        have hKnn : 0 ≤ KConst ε C := by unfold KConst; positivity
        nlinarith


namespace PolarGrid

/-! ### 4-Vertex Arc-Length Boundary Parametrization and Perimeter Bound -/

/-- Arc-length parametrization of a single segment `[P, Q]` on `[0, dist P Q]`. -/
private noncomputable def segParam (P Q : Plane) (t : ℝ) : Plane :=
  if dist P Q = 0 then P else (1 - t / dist P Q) • P + (t / dist P Q) • Q

private theorem segParam_zero (P Q : Plane) : segParam P Q 0 = P := by
  unfold segParam; split_ifs <;> simp

private theorem segParam_end (P Q : Plane) : segParam P Q (dist P Q) = Q := by
  unfold segParam
  split_ifs with h
  · exact dist_eq_zero.mp h
  · rw [div_self h]; simp

private theorem segParam_convex (P Q : Plane) (t : ℝ) :
    segParam P Q (t * dist P Q) = (1 - t) • P + t • Q := by
  unfold segParam
  split_ifs with h
  · have hPQ : P = Q := dist_eq_zero.mp h
    rw [hPQ]; ext i; simp; ring
  · rw [mul_div_cancel_right₀ _ h]

private theorem segParam_lip (P Q : Plane) (s t : ℝ) :
    dist (segParam P Q s) (segParam P Q t) ≤ |s - t| := by
  unfold segParam
  split_ifs with h
  · rw [dist_self]; exact abs_nonneg _
  · have hL : 0 < dist P Q := lt_of_le_of_ne dist_nonneg (Ne.symm h)
    have hdiff :
        ((1 - s / dist P Q) • P + (s / dist P Q) • Q) -
          ((1 - t / dist P Q) • P + (t / dist P Q) • Q) =
        ((s - t) / dist P Q) • (Q - P) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL,
      ← dist_eq_norm, dist_comm Q P, div_mul_cancel₀ _ hL.ne']

/-- Piecewise-linear 1-Lipschitz closed arc-length parametrization of the 4-cycle
`A → B → C → D → A`. -/
noncomputable def poly4Param (A B C D : Plane) (s : ℝ) : Plane :=
  if s ≤ dist A B then segParam A B s
  else if s ≤ dist A B + dist B C then segParam B C (s - dist A B)
  else if s ≤ dist A B + dist B C + dist C D then segParam C D (s - dist A B - dist B C)
  else segParam D A (s - dist A B - dist B C - dist C D)

/-- Helper: gluing 1-Lipschitz curves that agree at the join point is 1-Lipschitz. -/
private theorem lip_glue {f g : ℝ → Plane} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hfg : f b = g b)
    (hf : ∀ s t, a ≤ s → s ≤ b → a ≤ t → t ≤ b → dist (f s) (f t) ≤ |s - t|)
    (hg : ∀ s t, b ≤ s → s ≤ c → b ≤ t → t ≤ c → dist (g s) (g t) ≤ |s - t|) :
    ∀ s t, a ≤ s → s ≤ c → a ≤ t → t ≤ c →
      dist (if s ≤ b then f s else g s) (if t ≤ b then f t else g t) ≤ |s - t| := by
  intro s t hsa hsc hta htc
  by_cases hsb : s ≤ b <;> by_cases htb : t ≤ b <;> simp only [hsb, htb, ↓reduceIte]
  · exact hf s t hsa hsb hta htb
  · have ht_gt : b < t := not_le.mp htb
    have h1 := hf s b hsa hsb hab le_rfl
    have h2 := hg b t le_rfl hbc ht_gt.le htc
    have htri := dist_triangle (f s) (f b) (g t)
    rw [hfg] at htri h1
    have ha1 : |s - b| = b - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have ha2 : |b - t| = t - b := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have ha3 : |s - t| = t - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [h1, h2, htri, ha1, ha2, ha3]
  · have hs_gt : b < s := not_le.mp hsb
    have h1 := hg s b hs_gt.le hsc le_rfl hbc
    have h2 := hf b t hab le_rfl hta htb
    have htri := dist_triangle (g s) (g b) (f t)
    rw [← hfg] at htri h1
    have ha1 : |s - b| = s - b := abs_of_nonneg (by linarith)
    have ha2 : |b - t| = b - t := abs_of_nonneg (by linarith)
    have ha3 : |s - t| = s - t := abs_of_nonneg (by linarith)
    linarith [h1, h2, htri, ha1, ha2, ha3]
  · exact hg s t (not_le.mp hsb).le hsc (not_le.mp htb).le htc

theorem poly4Param_zero (A B C D : Plane) : poly4Param A B C D 0 = A := by
  unfold poly4Param
  simp only [dist_nonneg, ↓reduceIte, segParam_zero]

private theorem poly4Param_seg1 (A B C D : Plane) {s : ℝ} (hs : s ≤ dist A B) :
    poly4Param A B C D s = segParam A B s := by
  unfold poly4Param; simp only [hs, ↓reduceIte]

private theorem poly4Param_seg2 (A B C D : Plane) {s : ℝ}
    (hs1 : dist A B ≤ s) (hs2 : s ≤ dist A B + dist B C) :
    poly4Param A B C D s = segParam B C (s - dist A B) := by
  unfold poly4Param
  by_cases h : s ≤ dist A B
  · have heq : s = dist A B := le_antisymm h hs1
    subst heq; simp only [le_refl, ↓reduceIte, sub_self, segParam_end, segParam_zero]
  · simp only [h, hs2, ↓reduceIte]

private theorem poly4Param_seg3 (A B C D : Plane) {s : ℝ}
    (hs1 : dist A B + dist B C ≤ s) (hs2 : s ≤ dist A B + dist B C + dist C D) :
    poly4Param A B C D s = segParam C D (s - dist A B - dist B C) := by
  by_cases h2 : s ≤ dist A B + dist B C
  · have heq : s = dist A B + dist B C := le_antisymm h2 hs1
    subst heq
    rw [poly4Param_seg2 A B C D (by linarith [dist_nonneg (x := B) (y := C)]) le_rfl]
    have hsub1 : dist A B + dist B C - dist A B = dist B C := by ring
    rw [hsub1, sub_self, segParam_end, segParam_zero]
  · unfold poly4Param
    have h1 : ¬ s ≤ dist A B := by linarith [dist_nonneg (x := B) (y := C)]
    simp only [h1, h2, hs2, ↓reduceIte]

private theorem poly4Param_seg4 (A B C D : Plane) {s : ℝ}
    (hs1 : dist A B + dist B C + dist C D ≤ s) :
    poly4Param A B C D s = segParam D A (s - dist A B - dist B C - dist C D) := by
  by_cases h3 : s ≤ dist A B + dist B C + dist C D
  · have heq : s = dist A B + dist B C + dist C D := le_antisymm h3 hs1
    subst heq
    rw [poly4Param_seg3 A B C D (by linarith [dist_nonneg (x := C) (y := D)]) le_rfl]
    have hsub1 : dist A B + dist B C + dist C D - dist A B - dist B C = dist C D := by ring
    rw [hsub1, sub_self, segParam_end, segParam_zero]
  · unfold poly4Param
    have h2 : ¬ s ≤ dist A B + dist B C := by linarith [dist_nonneg (x := C) (y := D)]
    have h1 : ¬ s ≤ dist A B := by
      linarith [dist_nonneg (x := B) (y := C), dist_nonneg (x := C) (y := D)]
    simp only [h1, h2, h3, ↓reduceIte]

theorem poly4Param_closed (A B C D : Plane) :
    poly4Param A B C D 0 = poly4Param A B C D (dist A B + dist B C + dist C D + dist D A) := by
  rw [poly4Param_zero, poly4Param_seg4 A B C D (by linarith [dist_nonneg (x := D) (y := A)])]
  have hsub : dist A B + dist B C + dist C D + dist D A - dist A B - dist B C - dist C D =
      dist D A := by ring
  rw [hsub, segParam_end]

theorem poly4Param_lip (A B C D : Plane) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ dist A B + dist B C + dist C D + dist D A →
      0 ≤ t → t ≤ dist A B + dist B C + dist C D + dist D A →
      dist (poly4Param A B C D s) (poly4Param A B C D t) ≤ |s - t| := by
  set l1 := dist A B; set l2 := dist B C; set l3 := dist C D; set l4 := dist D A
  have h1 : 0 ≤ l1 := dist_nonneg; have h2 : 0 ≤ l2 := dist_nonneg
  have h3 : 0 ≤ l3 := dist_nonneg; have h4 : 0 ≤ l4 := dist_nonneg
  let f1 : ℝ → Plane := fun s => segParam A B s
  let f2 : ℝ → Plane := fun s => segParam B C (s - l1)
  let f3 : ℝ → Plane := fun s => segParam C D (s - l1 - l2)
  let f4 : ℝ → Plane := fun s => segParam D A (s - l1 - l2 - l3)
  let g34 : ℝ → Plane := fun s => if s ≤ l1 + l2 + l3 then f3 s else f4 s
  let g234 : ℝ → Plane := fun s => if s ≤ l1 + l2 then f2 s else g34 s
  let g1234 : ℝ → Plane := fun s => if s ≤ l1 then f1 s else g234 s
  have hf1 : ∀ s t, 0 ≤ s → s ≤ l1 → 0 ≤ t → t ≤ l1 → dist (f1 s) (f1 t) ≤ |s - t| :=
    fun s t _ _ _ _ => segParam_lip A B s t
  have hf2 : ∀ s t, l1 ≤ s → s ≤ l1 + l2 → l1 ≤ t → t ≤ l1 + l2 →
      dist (f2 s) (f2 t) ≤ |s - t| := fun s t _ _ _ _ => by
    simpa [f2, sub_sub_sub_cancel_right] using segParam_lip B C (s - l1) (t - l1)
  have hf3 : ∀ s t, l1 + l2 ≤ s → s ≤ l1 + l2 + l3 → l1 + l2 ≤ t → t ≤ l1 + l2 + l3 →
      dist (f3 s) (f3 t) ≤ |s - t| := fun s t _ _ _ _ => by
    have hsub : (s - l1 - l2) - (t - l1 - l2) = s - t := by ring
    simpa [f3, hsub] using segParam_lip C D (s - l1 - l2) (t - l1 - l2)
  have hf4 : ∀ s t, l1 + l2 + l3 ≤ s → s ≤ l1 + l2 + l3 + l4 →
      l1 + l2 + l3 ≤ t → t ≤ l1 + l2 + l3 + l4 →
      dist (f4 s) (f4 t) ≤ |s - t| := fun s t _ _ _ _ => by
    have hsub : (s - l1 - l2 - l3) - (t - l1 - l2 - l3) = s - t := by ring
    simpa [f4, hsub] using segParam_lip D A (s - l1 - l2 - l3) (t - l1 - l2 - l3)
  have hg34 : ∀ s t, l1 + l2 ≤ s → s ≤ l1 + l2 + l3 + l4 →
      l1 + l2 ≤ t → t ≤ l1 + l2 + l3 + l4 → dist (g34 s) (g34 t) ≤ |s - t| := by
    refine lip_glue (by linarith) (by linarith) ?_ hf3 hf4
    dsimp only [f3, f4]
    have hsub1 : l1 + l2 + l3 - l1 - l2 = l3 := by ring
    rw [hsub1, sub_self, segParam_end, segParam_zero]
  have hg234 : ∀ s t, l1 ≤ s → s ≤ l1 + l2 + l3 + l4 →
      l1 ≤ t → t ≤ l1 + l2 + l3 + l4 → dist (g234 s) (g234 t) ≤ |s - t| := by
    refine lip_glue (by linarith) (by linarith) ?_ hf2 hg34
    dsimp only [f2, g34, f3]
    have hle : l1 + l2 ≤ l1 + l2 + l3 := by linarith
    simp only [hle, ↓reduceIte]
    have hsub1 : l1 + l2 - l1 = l2 := by ring
    rw [hsub1, sub_self, segParam_end, segParam_zero]
  have hg1234 : ∀ s t, 0 ≤ s → s ≤ l1 + l2 + l3 + l4 →
      0 ≤ t → t ≤ l1 + l2 + l3 + l4 → dist (g1234 s) (g1234 t) ≤ |s - t| := by
    refine lip_glue h1 (by linarith) ?_ hf1 hg234
    have hle : l1 ≤ l1 + l2 := by linarith
    change segParam A B l1 = if l1 ≤ l1 + l2 then segParam B C (l1 - l1) else g34 l1
    simp only [hle, ↓reduceIte, sub_self, segParam_zero]
    exact segParam_end A B
  intro s t hs0 hs4 ht0 ht4
  exact hg1234 s t hs0 hs4 ht0 ht4

/-- Any convex combination `(1 - λ) • P + λ • Q` on one of the 4 edges of `(A, B, C, D)` lies on
`poly4Param A B C D '' [0, L]`. -/
theorem mem_poly4Param_edges (A B C D : Plane) (p : Plane)
    (hp : (∃ t ∈ Set.Icc (0 : ℝ) 1, p = (1 - t) • A + t • B) ∨
          (∃ t ∈ Set.Icc (0 : ℝ) 1, p = (1 - t) • B + t • C) ∨
          (∃ t ∈ Set.Icc (0 : ℝ) 1, p = (1 - t) • C + t • D) ∨
          (∃ t ∈ Set.Icc (0 : ℝ) 1, p = (1 - t) • D + t • A)) :
    ∃ s ∈ Set.Icc (0 : ℝ) (dist A B + dist B C + dist C D + dist D A),
      poly4Param A B C D s = p := by
  set l1 := dist A B; set l2 := dist B C; set l3 := dist C D; set l4 := dist D A
  have h1 : 0 ≤ l1 := dist_nonneg; have h2 : 0 ≤ l2 := dist_nonneg
  have h3 : 0 ≤ l3 := dist_nonneg; have h4 : 0 ≤ l4 := dist_nonneg
  rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩ |
      ⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · refine ⟨t * l1, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [poly4Param_seg1 A B C D (by nlinarith), segParam_convex]
  · refine ⟨l1 + t * l2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [poly4Param_seg2 A B C D (by nlinarith) (by nlinarith)]
    have hsub : l1 + t * l2 - l1 = t * l2 := by ring
    rw [hsub, segParam_convex]
  · refine ⟨l1 + l2 + t * l3, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [poly4Param_seg3 A B C D (by nlinarith) (by nlinarith)]
    have hsub : l1 + l2 + t * l3 - l1 - l2 = t * l3 := by ring
    rw [hsub, segParam_convex]
  · refine ⟨l1 + l2 + l3 + t * l4, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [poly4Param_seg4 A B C D (by nlinarith)]
    have hsub : l1 + l2 + l3 + t * l4 - l1 - l2 - l3 = t * l4 := by ring
    rw [hsub, segParam_convex]

/-- The 4 corners `(A, B, C, D)` of the Voronoi trapezoid `idx` (degenerate at `depot` when
`xHi < xLo`). -/
noncomputable def trapCorners (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    Plane × Plane × Plane × Plane :=
  let xl := G.xLo Dmin idx
  let xh := G.xHi Dmax idx
  let tm := Real.tan (G.angMinus idx.2 / 2)
  let tp := Real.tan (G.angPlus idx.2 / 2)
  if xl ≤ xh then
    (G.fromLocal idx.2 xl (-xl * tm),
     G.fromLocal idx.2 xh (-xh * tm),
     G.fromLocal idx.2 xh (xh * tp),
     G.fromLocal idx.2 xl (xl * tp))
  else
    (G.depot, G.depot, G.depot, G.depot)

/-- Exact perimeter `bd(z)` of the Voronoi trapezoid `idx`. -/
noncomputable def trapPerim (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) : ℝ :=
  let (A, B, C, D) := G.trapCorners Dmin Dmax idx
  dist A B + dist B C + dist C D + dist D A

/-- Arc-length boundary parametrization `γ_z : [0, trapPerim] → Plane` of cell `idx`. -/
noncomputable def trapBoundaryParam (G : PolarGrid) (Dmin Dmax : ℝ)
    (idx : Fin G.N1 × Fin G.N2) : ℝ → Plane :=
  let (A, B, C, D) := G.trapCorners Dmin Dmax idx
  poly4Param A B C D

theorem trapCorners_eq (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    G.trapCorners Dmin Dmax idx =
      if G.xLo Dmin idx ≤ G.xHi Dmax idx then
        (G.fromLocal idx.2 (G.xLo Dmin idx) (-G.xLo Dmin idx * Real.tan (G.angMinus idx.2 / 2)),
         G.fromLocal idx.2 (G.xHi Dmax idx) (-G.xHi Dmax idx * Real.tan (G.angMinus idx.2 / 2)),
         G.fromLocal idx.2 (G.xHi Dmax idx) (G.xHi Dmax idx * Real.tan (G.angPlus idx.2 / 2)),
         G.fromLocal idx.2 (G.xLo Dmin idx) (G.xLo Dmin idx * Real.tan (G.angPlus idx.2 / 2)))
      else
        (G.depot, G.depot, G.depot, G.depot) := by
  unfold trapCorners; rfl

theorem trapPerim_eq (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    G.trapPerim Dmin Dmax idx =
      let (A, B, C, D) := G.trapCorners Dmin Dmax idx
      dist A B + dist B C + dist C D + dist D A := by
  unfold trapPerim; rfl

theorem trapBoundaryParam_eq (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    G.trapBoundaryParam Dmin Dmax idx =
      let (A, B, C, D) := G.trapCorners Dmin Dmax idx
      poly4Param A B C D := by
  unfold trapBoundaryParam; rfl

theorem trapPerim_nonneg (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    0 ≤ G.trapPerim Dmin Dmax idx := by
  unfold trapPerim
  positivity

theorem trapBoundaryParam_closed (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    G.trapBoundaryParam Dmin Dmax idx 0 =
      G.trapBoundaryParam Dmin Dmax idx (G.trapPerim Dmin Dmax idx) := by
  unfold trapBoundaryParam trapPerim
  exact poly4Param_closed _ _ _ _

theorem trapBoundaryParam_lip (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ G.trapPerim Dmin Dmax idx →
      0 ≤ t → t ≤ G.trapPerim Dmin Dmax idx →
      dist (G.trapBoundaryParam Dmin Dmax idx s) (G.trapBoundaryParam Dmin Dmax idx t) ≤
        |s - t| := by
  unfold trapBoundaryParam trapPerim
  exact poly4Param_lip _ _ _ _

/-- Radial width bound `G.xHi Dmax idx - G.xLo Dmin idx ≤ (ε²/4) * Dmin` for any fine polar grid. -/
private theorem trap_width_le (G : PolarGrid) {Dmin Dmax ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (hrad0 : G.rad ⟨0, G.hN1⟩ ≤ Dmin)
    (hrad_last : Dmax ≤ G.rad ⟨G.N1 - 1, by have := G.hN1; omega⟩)
    (hrad_step : ∀ (i : Fin G.N1) (hi : i.1 + 1 < G.N1),
      G.rad ⟨i.1 + 1, hi⟩ - G.rad i ≤ ε ^ 2 / 4 * Dmin)
    (hang_step : ∀ j : Fin G.N2, G.angPlus j ≤ ε ^ 2 / (4 * C))
    (idx : Fin G.N1 × Fin G.N2) :
    G.xHi Dmax idx - G.xLo Dmin idx ≤ ε ^ 2 / 4 * Dmin := by
  have hxh_le : G.xHi Dmax idx ≤ if h : idx.1.1 + 1 < G.N1 then
      (G.rad idx.1 + G.rad ⟨idx.1.1 + 1, h⟩) / 2 else Dmax := by
    rw [G.xHi_eq]; exact min_le_right _ _
  by_cases hi0 : 0 < idx.1.1
  · have hxl_eq : G.xLo Dmin idx = (G.rad ⟨idx.1.1 - 1, by omega⟩ + G.rad idx.1) / 2 := by
      rw [G.xLo_eq]; simp only [hi0, ↓reduceDIte]
    by_cases hi1 : idx.1.1 + 1 < G.N1
    · simp only [hi1, ↓reduceDIte] at hxh_le
      have hs1 := hrad_step ⟨idx.1.1 - 1, by omega⟩ (by dsimp; omega)
      have hfin : (⟨idx.1.1 - 1 + 1, by omega⟩ : Fin G.N1) = idx.1 := by ext; dsimp; omega
      rw [hfin] at hs1
      have hs2 := hrad_step idx.1 hi1
      linarith
    · simp only [hi1, ↓reduceDIte] at hxh_le
      have hi_last : idx.1 = ⟨G.N1 - 1, by omega⟩ := Fin.ext (by dsimp; have := idx.1.2; omega)
      have hlast_ge : Dmax ≤ G.rad idx.1 := hi_last ▸ hrad_last
      have hs1 := hrad_step ⟨idx.1.1 - 1, by omega⟩ (by dsimp; omega)
      have hfin : (⟨idx.1.1 - 1 + 1, by omega⟩ : Fin G.N1) = idx.1 := by ext; dsimp; omega
      rw [hfin] at hs1
      have hεD : 0 ≤ ε ^ 2 / 4 * Dmin := by positivity
      linarith
  · have hi_eq : idx.1 = ⟨0, G.hN1⟩ := Fin.ext (by dsimp; omega)
    have hxl_eq : G.xLo Dmin idx =
        Dmin * Real.cos (max (G.angPlus idx.2) (G.angMinus idx.2) / 2) := by
      rw [G.xLo_eq]; simp only [hi0, ↓reduceDIte]
    set φ : ℝ := ε ^ 2 / (8 * C)
    have hφ0 : 0 < φ := by positivity
    have h2φ : ε ^ 2 / (4 * C) = 2 * φ := by dsimp only [φ]; ring
    have hαp_le : G.angPlus idx.2 ≤ 2 * φ := by
      have := hang_step idx.2; linarith
    have hαm_le : G.angMinus idx.2 ≤ 2 * φ := by
      have h := hang_step (G.prevRay idx.2)
      rw [← G.angMinus_eq_angPlus_prev idx.2] at h
      linarith
    have hcos_ge : 1 - φ ^ 2 / 2 ≤
        Real.cos (max (G.angPlus idx.2) (G.angMinus idx.2) / 2) := by
      have hmax_le : max (G.angPlus idx.2) (G.angMinus idx.2) / 2 ≤ φ := by
        have := max_le hαp_le hαm_le; linarith
      have hmax_nn : 0 ≤ max (G.angPlus idx.2) (G.angMinus idx.2) / 2 := by
        have := G.angPlus_pos idx.2
        exact div_nonneg (le_trans this.le (le_max_left _ _)) (by norm_num)
      have hmax_pi : max (G.angPlus idx.2) (G.angMinus idx.2) / 2 ≤ Real.pi := by
        have := max_lt (G.angPlus_lt_pi idx.2) (G.angMinus_lt_pi idx.2); linarith
      have hφ_le_half : φ ≤ 1 / 2 := by
        dsimp only [φ]; rw [div_le_iff₀ (by linarith)]; nlinarith
      have hanti := Real.strictAntiOn_cos.antitoneOn ⟨hmax_nn, hmax_pi⟩
        ⟨hφ0.le, by linarith [Real.pi_gt_three]⟩ hmax_le
      linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]
    have hφ_sq : φ ^ 2 / 2 ≤ ε ^ 2 / 8 := by
      have hφ_le_e : φ ≤ ε / 2 := by
        dsimp only [φ]; rw [div_le_iff₀ (by linarith)]; nlinarith
      have hsq : φ ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
      linarith
    have hxl_ge : (1 - ε ^ 2 / 8) * Dmin ≤ G.xLo Dmin idx := by
      rw [hxl_eq]
      have h1 : 1 - ε ^ 2 / 8 ≤
          Real.cos (max (G.angPlus idx.2) (G.angMinus idx.2) / 2) := by linarith
      nlinarith
    by_cases hi1 : idx.1.1 + 1 < G.N1
    · simp only [hi1, ↓reduceDIte] at hxh_le
      have hs := hrad_step idx.1 hi1
      have h0 : G.rad idx.1 ≤ Dmin := hi_eq ▸ hrad0
      linarith
    · simp only [hi1, ↓reduceDIte] at hxh_le
      have hi_last : idx.1 = ⟨G.N1 - 1, by omega⟩ := Fin.ext (by dsimp; have := idx.1.2; omega)
      have h0 : G.rad idx.1 ≤ Dmin := hi_eq ▸ hrad0
      have hlast_ge : Dmax ≤ G.rad idx.1 := hi_last ▸ hrad_last
      have hεD : 0 ≤ ε ^ 2 * Dmin := by positivity
      linarith

/-- Exact perimeter bound (`fact:centers`, `main.tex:317`):
If the radial step is at most `(ε²/4) * Dmin`, every angular gap is at most `ε² / (4C)`,
`Dmax ≤ C * Dmin`, `0 < ε ≤ 1/2`, and `1 ≤ C`, then `trapPerim ≤ ε² * Dmin`. -/
theorem trapPerim_le (G : PolarGrid) {Dmin Dmax ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (hDmax : Dmax ≤ C * Dmin)
    (hrad0 : G.rad ⟨0, G.hN1⟩ ≤ Dmin)
    (hrad_last : Dmax ≤ G.rad ⟨G.N1 - 1, by have := G.hN1; omega⟩)
    (hrad_step : ∀ (i : Fin G.N1) (hi : i.1 + 1 < G.N1),
      G.rad ⟨i.1 + 1, hi⟩ - G.rad i ≤ ε ^ 2 / 4 * Dmin)
    (hang_step : ∀ j : Fin G.N2, G.angPlus j ≤ ε ^ 2 / (4 * C))
    (idx : Fin G.N1 × Fin G.N2) :
    G.trapPerim Dmin Dmax idx ≤ ε ^ 2 * Dmin := by
  have hN1 := G.hN1
  have hN2 := G.hN2
  unfold trapPerim trapCorners
  set xl := G.xLo Dmin idx
  set xh := G.xHi Dmax idx
  set αp := G.angPlus idx.2
  set αm := G.angMinus idx.2
  by_cases hle : xl ≤ xh
  · simp only [hle, ↓reduceIte]
    rw [G.dist_fromLocal_eq, G.dist_fromLocal_eq, G.dist_fromLocal_eq, G.dist_fromLocal_eq]
    have hαp0 : 0 < αp / 2 := by have := G.angPlus_pos idx.2; linarith
    have hαp1 : αp / 2 < Real.pi / 2 := by have := G.angPlus_lt_pi idx.2; linarith
    have hαm0 : 0 < αm / 2 := by have := G.angMinus_pos idx.2; linarith
    have hαm1 : αm / 2 < Real.pi / 2 := by have := G.angMinus_lt_pi idx.2; linarith
    have hcp : 0 < Real.cos (αp / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαp1⟩
    have hcm : 0 < Real.cos (αm / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαm1⟩
    have htp_nn : 0 ≤ Real.tan (αp / 2) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hαp0.le hαp1.le
    have htm_nn : 0 ≤ Real.tan (αm / 2) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hαm0.le hαm1.le
    have hxl_nn : 0 ≤ xl := by
      rw [show xl = G.xLo Dmin idx from rfl, G.xLo_eq]
      split_ifs with hi
      · linarith [G.rad_pos ⟨idx.1.1 - 1, by omega⟩, G.rad_pos idx.1]
      · have h1 := G.angPlus_pos idx.2; have h2 := G.angPlus_lt_pi idx.2
        have h3 := G.angMinus_lt_pi idx.2
        have hmax_lt : max αp αm / 2 < Real.pi / 2 := by
          have : max αp αm < Real.pi := max_lt h2 h3; linarith
        have hmax_pos : 0 < max αp αm / 2 := by
          have : 0 < max αp αm := lt_of_lt_of_le h1 (le_max_left _ _); linarith
        exact mul_nonneg hDmin.le
          (Real.cos_pos_of_mem_Ioo ⟨by linarith, hmax_lt⟩).le
    have hxh_nn : 0 ≤ xh := le_trans hxl_nn hle
    have hdAB :
        Real.sqrt ((xl - xh) ^ 2 + (-xl * Real.tan (αm / 2) - -xh * Real.tan (αm / 2)) ^ 2) =
        (xh - xl) / Real.cos (αm / 2) := by
      have hsq : (xl - xh) ^ 2 + (-xl * Real.tan (αm / 2) - -xh * Real.tan (αm / 2)) ^ 2 =
          ((xh - xl) / Real.cos (αm / 2)) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        have hsc := Real.sin_sq_add_cos_sq (αm / 2)
        field_simp [hcm.ne']
        nlinarith
      rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hcm.le)]
    have hdCD : Real.sqrt ((xh - xl) ^ 2 + (xh * Real.tan (αp / 2) - xl * Real.tan (αp / 2)) ^ 2) =
        (xh - xl) / Real.cos (αp / 2) := by
      have hsq : (xh - xl) ^ 2 + (xh * Real.tan (αp / 2) - xl * Real.tan (αp / 2)) ^ 2 =
          ((xh - xl) / Real.cos (αp / 2)) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        have hsc := Real.sin_sq_add_cos_sq (αp / 2)
        field_simp [hcp.ne']
        nlinarith
      rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hcp.le)]
    have hdBC : Real.sqrt ((xh - xh) ^ 2 + (-xh * Real.tan (αm / 2) - xh * Real.tan (αp / 2)) ^ 2) =
        xh * (Real.tan (αp / 2) + Real.tan (αm / 2)) := by
      have hsq : (xh - xh) ^ 2 + (-xh * Real.tan (αm / 2) - xh * Real.tan (αp / 2)) ^ 2 =
          (xh * (Real.tan (αp / 2) + Real.tan (αm / 2))) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_nonneg hxh_nn (by linarith))]
    have hdDA : Real.sqrt ((xl - xl) ^ 2 + (xl * Real.tan (αp / 2) - -xl * Real.tan (αm / 2)) ^ 2) =
        xl * (Real.tan (αp / 2) + Real.tan (αm / 2)) := by
      have hsq : (xl - xl) ^ 2 + (xl * Real.tan (αp / 2) - -xl * Real.tan (αm / 2)) ^ 2 =
          (xl * (Real.tan (αp / 2) + Real.tan (αm / 2))) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_nonneg hxl_nn (by linarith))]
    rw [hdAB, hdBC, hdCD, hdDA]
    -- Bound by the uniform angle `φ := ε² / (8C)`!
    set φ : ℝ := ε ^ 2 / (8 * C)
    have hφ0 : 0 < φ := by positivity
    have hφ_le_half : φ ≤ 1 / 2 := by
      dsimp only [φ]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hφ_lt_pi2 : φ < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have h2φ : ε ^ 2 / (4 * C) = 2 * φ := by dsimp only [φ]; ring
    have hαp_le : αp / 2 ≤ φ := by
      have := hang_step idx.2; dsimp only [αp] at *; linarith
    have hαm_le : αm / 2 ≤ φ := by
      have h := hang_step (G.prevRay idx.2)
      rw [← G.angMinus_eq_angPlus_prev idx.2] at h
      dsimp only [αm] at *; linarith
    have hcos_φ_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt_pi2⟩
    have htan_p : Real.tan (αp / 2) ≤ Real.tan φ :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith, hαp1⟩ ⟨by linarith, hφ_lt_pi2⟩ hαp_le
    have htan_m : Real.tan (αm / 2) ≤ Real.tan φ :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith, hαm1⟩ ⟨by linarith, hφ_lt_pi2⟩ hαm_le
    have hsec_p : 1 / Real.cos (αp / 2) ≤ 1 / Real.cos φ := by
      rw [one_div_le_one_div hcp hcos_φ_pos]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hαp0.le, hαp1.le.trans (by linarith [Real.pi_pos])⟩
        ⟨hφ0.le, hφ_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩ hαp_le
    have hsec_m : 1 / Real.cos (αm / 2) ≤ 1 / Real.cos φ := by
      rw [one_div_le_one_div hcm hcos_φ_pos]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hαm0.le, hαm1.le.trans (by linarith [Real.pi_pos])⟩
        ⟨hφ0.le, hφ_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩ hαm_le
    -- Radial width `xh - xl ≤ (ε²/4) * Dmin`!
    have hwidth : xh - xl ≤ ε ^ 2 / 4 * Dmin :=
      trap_width_le G hDmin hε0 hε1 hC hrad0 hrad_last hrad_step hang_step idx
    have hxh_le_C : xh ≤ C * Dmin := by
      rw [show xh = G.xHi Dmax idx from rfl, G.xHi_eq]
      exact (min_le_left _ _).trans hDmax
    -- Compare `(xh - xl) * (1/cos αm/2 + 1/cos αp/2) + (xh + xl) * (tan αp/2 + tan αm/2)`
    -- against `2 * (xh - xl) * (1/cos φ - tan φ) + 4 * xh * tan φ`!
    have hkey := trig_perim_key hφ0 hφ_le_half
    have hslope_pos : 0 ≤ 1 / Real.cos φ - Real.tan φ := by
      rw [Real.tan_eq_sin_div_cos, ← sub_div]
      exact div_nonneg (by linarith [Real.sin_le_one φ]) hcos_φ_pos.le
    have hstep1 :
        (xh - xl) / Real.cos (αm / 2) + xh * (Real.tan (αp / 2) + Real.tan (αm / 2)) +
          (xh - xl) / Real.cos (αp / 2) + xl * (Real.tan (αp / 2) + Real.tan (αm / 2)) ≤
        (xh - xl) * (2 / Real.cos φ) + (xh + xl) * (2 * Real.tan φ) := by
      have h1 : (xh - xl) / Real.cos (αm / 2) ≤ (xh - xl) * (1 / Real.cos φ) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hsec_m (by linarith)
      have h2 : (xh - xl) / Real.cos (αp / 2) ≤ (xh - xl) * (1 / Real.cos φ) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hsec_p (by linarith)
      have h3 : (xh + xl) * (Real.tan (αp / 2) + Real.tan (αm / 2)) ≤
          (xh + xl) * (2 * Real.tan φ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hlhs :
          (xh - xl) / Real.cos (αm / 2) + xh * (Real.tan (αp / 2) + Real.tan (αm / 2)) +
            (xh - xl) / Real.cos (αp / 2) + xl * (Real.tan (αp / 2) + Real.tan (αm / 2)) =
          (xh - xl) / Real.cos (αm / 2) + (xh - xl) / Real.cos (αp / 2) +
            (xh + xl) * (Real.tan (αp / 2) + Real.tan (αm / 2)) := by ring
      have hrhs :
          (xh - xl) * (1 / Real.cos φ) + (xh - xl) * (1 / Real.cos φ) +
            (xh + xl) * (2 * Real.tan φ) =
          (xh - xl) * (2 / Real.cos φ) + (xh + xl) * (2 * Real.tan φ) := by ring
      linarith
    have hstep2 :
        (xh - xl) * (2 / Real.cos φ) + (xh + xl) * (2 * Real.tan φ) =
          2 * (xh - xl) * (1 / Real.cos φ - Real.tan φ) + 4 * xh * Real.tan φ := by
      ring
    have hstep3 :
        2 * (xh - xl) * (1 / Real.cos φ - Real.tan φ) + 4 * xh * Real.tan φ ≤
          2 * (ε ^ 2 / 4 * Dmin) * (1 / Real.cos φ - Real.tan φ) +
            4 * (C * Dmin) * Real.tan φ := by
      have hA : 2 * (xh - xl) * (1 / Real.cos φ - Real.tan φ) ≤
          2 * (ε ^ 2 / 4 * Dmin) * (1 / Real.cos φ - Real.tan φ) :=
        mul_le_mul_of_nonneg_right (by linarith) hslope_pos
      have hB : 4 * xh * Real.tan φ ≤ 4 * (C * Dmin) * Real.tan φ := by
        have htan_nn : 0 ≤ Real.tan φ :=
          Real.tan_nonneg_of_nonneg_of_le_pi_div_two hφ0.le hφ_lt_pi2.le
        exact mul_le_mul_of_nonneg_right (by linarith) htan_nn
      linarith
    have hstep4 :
        2 * (ε ^ 2 / 4 * Dmin) * (1 / Real.cos φ - Real.tan φ) +
            4 * (C * Dmin) * Real.tan φ =
          (ε ^ 2 * Dmin / 2) *
            ((1 - Real.sin φ) / Real.cos φ + Real.sin φ / (φ * Real.cos φ)) := by
      rw [Real.tan_eq_sin_div_cos]
      dsimp only [φ]
      have hCpos : 0 < C := by linarith
      field_simp [hcos_φ_pos.ne', hε0.ne', hCpos.ne']
      ring
    have hstep5 :
        (ε ^ 2 * Dmin / 2) *
            ((1 - Real.sin φ) / Real.cos φ + Real.sin φ / (φ * Real.cos φ)) ≤
          ε ^ 2 * Dmin := by
      calc (ε ^ 2 * Dmin / 2) *
            ((1 - Real.sin φ) / Real.cos φ + Real.sin φ / (φ * Real.cos φ))
          ≤ (ε ^ 2 * Dmin / 2) * 2 :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = ε ^ 2 * Dmin := by ring
    linarith
  · simp only [hle, ↓reduceIte, dist_self, add_zero]
    positivity

end PolarGrid

/-! ### Exact Polar Grid from `def:center` (`main.tex:307-318`) and Proof of `fact:centers` -/

/-- The exact `PolarGrid` corresponding to Definition 6 (`def:center`, `main.tex:307-314`). -/
noncomputable def exactPolarGrid (depot : Plane) {Dmin ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C) : PolarGrid where
  depot := depot
  N1 := ⌈K1 ε C⌉₊
  N2 := ⌈K2 ε C⌉₊
  hN1 := Nat.ceil_pos.mpr (K1_pos hε0 (by linarith))
  hN2 := by
    have hK2 : (2 : ℝ) < K2 ε C := by
      unfold K2
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hceil : (2 : ℝ) < (⌈K2 ε C⌉₊ : ℝ) := lt_of_lt_of_le hK2 (Nat.le_ceil _)
    exact_mod_cast hceil.le
  rad := fun i => centerRadius Dmin ε i.1
  ang := fun j => centerAngle ε C j.1
  rad_pos := fun i => by unfold centerRadius; positivity
  rad_strictMono := fun i₁ i₂ hlt => by
    unfold centerRadius
    have hlt' : (i₁.1 : ℝ) < (i₂.1 : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith [mul_pos (sq_pos_of_pos hε0) hDmin]
  ang_nonneg := fun j => by
    have hK2 : 0 < K2 ε C := K2_pos hε0 (by linarith)
    unfold centerAngle; positivity
  ang_lt_two_pi := fun j => by
    unfold centerAngle
    have hK2 := K2_pos hε0 (by linarith)
    have hj : (j.1 : ℝ) < K2 ε C := Nat.lt_ceil.mp j.2
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK2]
    nlinarith [Real.pi_pos]
  ang_strictMono := fun j₁ j₂ hlt => by
    unfold centerAngle
    have hK2 := K2_pos hε0 (by linarith)
    have hlt' : (j₁.1 : ℝ) < (j₂.1 : ℝ) := Nat.cast_lt.mpr hlt
    exact mul_lt_mul_of_pos_left hlt' (div_pos (by positivity) hK2)
  ang_gap_lt_pi := fun j => by
    have hCpos : 0 < C := by linarith
    have hstep : ε ^ 2 / (4 * C) < Real.pi := by
      have h1 : ε ^ 2 / (4 * C) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      linarith [Real.pi_gt_three]
    split_ifs with h
    · rw [centerAngle_eq hε0 hCpos, centerAngle_eq hε0 hCpos]
      push_cast; linarith
    · have hj1 : K2 ε C ≤ (j.1 : ℝ) + 1 := by
        have hge : ⌈K2 ε C⌉₊ ≤ j.1 + 1 := by omega
        have hge' : (⌈K2 ε C⌉₊ : ℝ) ≤ (j.1 : ℝ) + 1 := by exact_mod_cast hge
        exact (Nat.le_ceil _).trans hge'
      have h0 : centerAngle ε C 0 = 0 := by unfold centerAngle; simp
      rw [h0, add_zero, centerAngle_eq hε0 hCpos]
      have h2pi : 2 * Real.pi = (ε ^ 2 / (4 * C)) * K2 ε C := by
        unfold K2; field_simp [hε0.ne', hCpos.ne']; ring
      nlinarith [show (0 : ℝ) < ε ^ 2 / (4 * C) by positivity]

/-- Voronoi cell `c(z)` of center `idx : CenterIdx ε C` (`def:center`, `main.tex:311`). -/
def voronoiCell (depot : Plane) {Dmin ε C : ℝ} (Dmax : ℝ)
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (idx : CenterIdx ε C) : Set Plane :=
  { p | Dmin ≤ dist p depot ∧ dist p depot ≤ Dmax ∧
        (exactPolarGrid depot hDmin hε0 hε1 hC).closestIdx p = idx }

/-- Exact boundary length `bd(z)` of cell `c(z)` (`def:center`, `main.tex:312`). -/
noncomputable def cellBoundaryLen (depot : Plane) {Dmin ε C : ℝ} (Dmax : ℝ)
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (idx : CenterIdx ε C) : ℝ :=
  (exactPolarGrid depot hDmin hε0 hε1 hC).trapPerim Dmin Dmax idx

private theorem exactPolarGrid_rad0 (depot : Plane) {Dmin ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C) :
    (exactPolarGrid depot hDmin hε0 hε1 hC).rad ⟨0, (exactPolarGrid depot hDmin hε0 hε1 hC).hN1⟩ ≤
      Dmin := by
  change centerRadius Dmin ε 0 ≤ Dmin
  unfold centerRadius; simp

private theorem exactPolarGrid_rad_last (depot : Plane) {Dmin Dmax ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (hDmax : Dmax ≤ C * Dmin) :
    Dmax ≤ (exactPolarGrid depot hDmin hε0 hε1 hC).rad
      ⟨(exactPolarGrid depot hDmin hε0 hε1 hC).N1 - 1, by
        have := (exactPolarGrid depot hDmin hε0 hε1 hC).hN1; omega⟩ := by
  change Dmax ≤ centerRadius Dmin ε (⌈K1 ε C⌉₊ - 1)
  unfold centerRadius
  have hN1 : 1 ≤ ⌈K1 ε C⌉₊ := Nat.ceil_pos.mpr (K1_pos hε0 (by linarith))
  have hcast : ((⌈K1 ε C⌉₊ - 1 : ℕ) : ℝ) = (⌈K1 ε C⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  rw [hcast]
  have hge : K1 ε C ≤ (⌈K1 ε C⌉₊ : ℝ) := Nat.le_ceil _
  have hmul : ε ^ 2 / 4 * K1 ε C = C := by unfold K1; field_simp [hε0.ne']
  have h1 : ε ^ 2 / 4 * K1 ε C ≤ ε ^ 2 / 4 * (⌈K1 ε C⌉₊ : ℝ) :=
    mul_le_mul_of_nonneg_left hge (by positivity)
  have hεsq : ε ^ 2 / 4 ≤ 1 := by nlinarith
  have hcoeff : C ≤ 1 + ε ^ 2 / 4 * ((⌈K1 ε C⌉₊ : ℝ) - 1) := by linarith
  nlinarith

private theorem exactPolarGrid_rad_step (depot : Plane) {Dmin ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C) :
    ∀ (i : Fin (exactPolarGrid depot hDmin hε0 hε1 hC).N1)
      (hi : i.1 + 1 < (exactPolarGrid depot hDmin hε0 hε1 hC).N1),
      (exactPolarGrid depot hDmin hε0 hε1 hC).rad ⟨i.1 + 1, hi⟩ -
        (exactPolarGrid depot hDmin hε0 hε1 hC).rad i ≤ ε ^ 2 / 4 * Dmin := by
  intro i hi
  change centerRadius Dmin ε (i.1 + 1) - centerRadius Dmin ε i.1 ≤ ε ^ 2 / 4 * Dmin
  unfold centerRadius
  push_cast
  linarith

private theorem exactPolarGrid_ang_step (depot : Plane) {Dmin ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C) :
    ∀ j : Fin (exactPolarGrid depot hDmin hε0 hε1 hC).N2,
      (exactPolarGrid depot hDmin hε0 hε1 hC).angPlus j ≤ ε ^ 2 / (4 * C) := by
  intro j
  have hCpos : 0 < C := by linarith
  rw [(exactPolarGrid depot hDmin hε0 hε1 hC).angPlus_eq j]
  change (if h : j.1 + 1 < ⌈K2 ε C⌉₊ then centerAngle ε C (j.1 + 1) - centerAngle ε C j.1
    else 2 * Real.pi - centerAngle ε C j.1 + centerAngle ε C 0) ≤ ε ^ 2 / (4 * C)
  split_ifs with h
  · rw [centerAngle_eq hε0 hCpos, centerAngle_eq hε0 hCpos]
    push_cast; linarith
  · have hj1 : K2 ε C ≤ (j.1 : ℝ) + 1 := by
      have hge : ⌈K2 ε C⌉₊ ≤ j.1 + 1 := by omega
      have hge' : (⌈K2 ε C⌉₊ : ℝ) ≤ (j.1 : ℝ) + 1 := by exact_mod_cast hge
      exact (Nat.le_ceil _).trans hge'
    have h0 : centerAngle ε C 0 = 0 := by unfold centerAngle; simp
    rw [h0, add_zero, centerAngle_eq hε0 hCpos]
    have h2pi : 2 * Real.pi = (ε ^ 2 / (4 * C)) * K2 ε C := by
      unfold K2; field_simp [hε0.ne', hCpos.ne']; ring
    nlinarith [show (0 : ℝ) < ε ^ 2 / (4 * C) by positivity]

/-- **Fact 7 (`fact:centers`, distance bound, `main.tex:317`)**:
For any center `z ∈ Z` and any point `v ∈ c(z)`, `dist v z ≤ ε² * D_min / 2`
(in fact `≤ ε² * D_min / 4`). -/
theorem fact_centers_dist_le (depot : Plane) {Dmin Dmax ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (hDmax : Dmax ≤ C * Dmin)
    (idx : CenterIdx ε C) {v : Plane}
    (hv : v ∈ voronoiCell depot Dmax hDmin hε0 hε1 hC idx) :
    dist v (polarCenter depot Dmin ε C idx) ≤ ε ^ 2 * Dmin / 2 := by
  let G := exactPolarGrid depot hDmin hε0 hε1 hC
  obtain ⟨idx', hclose⟩ := G.exists_close_pt hDmin hε0 hε1 hC hDmax
    (exactPolarGrid_rad0 depot hDmin hε0 hε1 hC)
    (exactPolarGrid_rad_last depot hDmin hε0 hε1 hC hDmax)
    (exactPolarGrid_rad_step depot hDmin hε0 hε1 hC)
    (exactPolarGrid_ang_step depot hDmin hε0 hε1 hC)
    hv.1 hv.2.1
  have hmin := (exactPolarGrid depot hDmin hε0 hε1 hC).dist_closestIdx_le v idx'
  rw [hv.2.2] at hmin
  have hpt :
      (exactPolarGrid depot hDmin hε0 hε1 hC).pt idx = polarCenter depot Dmin ε C idx := by
    exact PolarGrid.pt_eq (exactPolarGrid depot hDmin hε0 hε1 hC) idx
  rw [hpt] at hmin
  linarith [mul_pos (sq_pos_of_pos hε0) hDmin]

/-- **Fact 7 (`fact:centers`, boundary length bound, `main.tex:317`)**:
For every center `z ∈ Z`, the boundary perimeter of cell `c(z)` satisfies
`bd(z) ≤ ε² * D_min`. -/
theorem fact_centers_bd_le (depot : Plane) {Dmin Dmax ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (hDmax : Dmax ≤ C * Dmin)
    (idx : CenterIdx ε C) :
    cellBoundaryLen depot Dmax hDmin hε0 hε1 hC idx ≤ ε ^ 2 * Dmin := by
  unfold cellBoundaryLen
  exact (exactPolarGrid depot hDmin hε0 hε1 hC).trapPerim_le hDmin hε0 hε1 hC hDmax
    (exactPolarGrid_rad0 depot hDmin hε0 hε1 hC)
    (exactPolarGrid_rad_last depot hDmin hε0 hε1 hC hDmax)
    (exactPolarGrid_rad_step depot hDmin hε0 hε1 hC)
    (exactPolarGrid_ang_step depot hDmin hε0 hε1 hC)
    idx

end Papers.arxiv_2209_05520

