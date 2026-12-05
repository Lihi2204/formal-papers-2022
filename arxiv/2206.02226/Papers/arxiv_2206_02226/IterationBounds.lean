module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurentiu Leustean, Pedro Pinto, "Rates of
   asymptotic regularity for the alternating Halpern-Mann iteration", arXiv:2206.02226,
   https://arxiv.org/abs/2206.02226. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.XuRecurrence
public import PaperLib.Analysis.QuantitativeRates.SabachShtern
public import PaperLib.Analysis.QuantitativeRates.XuLemma
public import Papers.arxiv_2206_02226.Defs

/-!
# Preliminary Geometric Bounds and Quantitative Recurrence Lemmas

This module formalizes Section 2 of Leuștean--Pinto (`arXiv:2206.02226`):

- **Lemma 2.1** (`ucw_dist_combo_le`): general-parameter convex combination estimate in
  $UCW$-hyperbolic spaces.
- **Remark 2.2** (`altHM_x_succ_eq_y_of_U_eq_id`, `altHM_y_halpern_of_U_eq_id`,
  `altHM_x_tikhonovMann_of_T_eq_id`, `altHM_y_modifiedHalpern_of_T_eq_id`,
  `altHM_y_eq_x_of_T_eq_id_alpha_zero`, `altHM_x_mann_of_T_eq_id_alpha_zero`): specializations to
  the Halpern, Tikhonov--Mann, modified Halpern, and Mann iterations.
- **Lemma 2.3** (`dist_y_succ_le`, `dist_x_succ_succ_le`): one-step distance estimates `(3)` and
  `(4)`.
- **Lemma 2.4** (`dist_x_fixed_le`, `dist_y_fixed_le`, `dist_x_succ_le_two_mul_boundMp`,
  `dist_y_succ_le_two_mul_boundMp`, `dist_T_x_u_le_two_mul_boundMp`,
  `dist_U_y_y_le_two_mul_boundMp`): uniform $M_p$-bounds.
- **Lemma 2.5** (`dist_y_succ_le_boundMp`, `dist_x_succ_succ_le_boundMp`): $M_p$-bounded
  asymptotic regularity inequalities `(6)` and `(7)`.
- **Lemma 2.6** (`xu_lemma_qualitative`): Xu's qualitative convergence lemma.
- **Proposition 2.7** (`xu_lemma_quantitative`): quantitative Xu lemma (additive form).
- **Lemma 2.8** (`sabachShtern_lemma`): Sabach--Shtern recurrence bound.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_02226

open Set Filter Topology

/-! ### 1. Uniformly Convex $W$-Hyperbolic Spaces (Lemma 2.1) -/

section UCWGeometry

variable {X : Type*} [PseudoMetricSpace X]

private lemma ucw_dist_eq_zero_of_geodesic_pos {W : Metric.WHyperbolicSpace X} {η : ℝ → ℝ → ℝ}
    (hη : IsUCWModulus W η) {x y z₁ z₂ : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1x : dist x z₁ = t * dist x y) (h1y : dist z₁ y = (1 - t) * dist x y)
    (h2x : dist x z₂ = t * dist x y) (h2y : dist z₂ y = (1 - t) * dist x y) :
    dist z₁ z₂ = 0 := by
  by_contra hne
  have hpos : 0 < dist z₁ z₂ := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  have ht0 : 0 < t := by
    by_contra hle
    have ht_eq : t = 0 := le_antisymm (not_lt.mp hle) ht.1
    rw [ht_eq, zero_mul] at h1x h2x
    have htri : dist z₁ z₂ ≤ dist z₁ x + dist x z₂ := dist_triangle z₁ x z₂
    rw [dist_comm z₁ x, h1x, h2x, add_zero] at htri
    linarith
  have ht1 : t < 1 := by
    by_contra hle
    have ht_eq : t = 1 := le_antisymm ht.2 (not_lt.mp hle)
    rw [ht_eq, sub_self, zero_mul] at h1y h2y
    have htri : dist z₁ z₂ ≤ dist z₁ y + dist y z₂ := dist_triangle z₁ y z₂
    rw [dist_comm y z₂, h1y, h2y, add_zero] at htri
    linarith
  have hxy_pos : 0 < dist x y := by
    by_contra hle
    have hxy0 : dist x y = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    rw [hxy0, mul_zero] at h1x h2x
    have htri : dist z₁ z₂ ≤ dist z₁ x + dist x z₂ := dist_triangle z₁ x z₂
    rw [dist_comm z₁ x, h1x, h2x, add_zero] at htri
    linarith
  set r₁ : ℝ := t * dist x y
  have hr₁ : 0 < r₁ := mul_pos ht0 hxy_pos
  have h1x' : dist z₁ x ≤ r₁ := by rw [dist_comm, h1x]
  have h2x' : dist z₂ x ≤ r₁ := by rw [dist_comm, h2x]
  have hle2 : dist z₁ z₂ ≤ 2 * r₁ := by
    calc dist z₁ z₂ ≤ dist z₁ x + dist x z₂ := dist_triangle z₁ x z₂
      _ = r₁ + r₁ := by rw [dist_comm z₁ x, h1x, h2x]
      _ = 2 * r₁ := by ring
  set ε₁ : ℝ := dist z₁ z₂ / r₁
  have hε₁ : ε₁ ∈ Ioc (0 : ℝ) 2 :=
    ⟨div_pos hpos hr₁, (div_le_iff₀ hr₁).mpr hle2⟩
  have hε₁r₁ : ε₁ * r₁ ≤ dist z₁ z₂ := by
    rw [div_mul_cancel₀ _ hr₁.ne']
  obtain ⟨hmod, _⟩ := isUCWModulus_iff.mp hη
  obtain ⟨hηpos, _, hmid⟩ := Metric.ConicalBicombing.isModulusOfUniformConvexity_iff.mp hmod hr₁ hε₁
  have hm_x : dist (W z₁ z₂ (1 / 2)) x ≤ (1 - η r₁ ε₁) * r₁ :=
    hmid h1x' h2x' hε₁r₁
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm_y : dist y (W z₁ z₂ (1 / 2)) ≤ (1 - t) * dist x y := by
    have h := W.dist_le_convex_comb (z := y) (x := z₁) (y := z₂) hhalf
    rw [dist_comm y z₁, dist_comm y z₂, h1y, h2y] at h
    linarith
  have htri : dist x y ≤ dist x (W z₁ z₂ (1 / 2)) + dist (W z₁ z₂ (1 / 2)) y :=
    dist_triangle x (W z₁ z₂ (1 / 2)) y
  rw [dist_comm x (W z₁ z₂ (1 / 2)), dist_comm (W z₁ z₂ (1 / 2)) y] at htri
  have hlt : (1 - η r₁ ε₁) * r₁ < r₁ := by nlinarith
  have : dist x y < r₁ + (1 - t) * dist x y := by linarith
  dsimp only [r₁] at this
  linarith

private lemma ucw_dist_subsegment_half {W : Metric.WHyperbolicSpace X} {η : ℝ → ℝ → ℝ}
    (hη : IsUCWModulus W η) (x y : X) {t : ℝ} (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    dist (W x y t) (W x (W x y (1 / 2)) (2 * t)) = 0 := by
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, by linarith⟩
  have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set m := W x y (1 / 2)
  have hxm : dist x m = (1 / 2 : ℝ) * dist x y := W.dist_source_apply x y hhalf
  have hmy : dist m y = (1 / 2 : ℝ) * dist x y := by
    have h := W.dist_apply_target x y hhalf
    linarith
  have hz2_x : dist x (W x m (2 * t)) = t * dist x y := by
    rw [W.dist_source_apply x m h2t, hxm]; ring
  have hz2_y_le : dist (W x m (2 * t)) y ≤ (1 - t) * dist x y := by
    rw [dist_comm]
    have h := W.dist_le_convex_comb (z := y) (x := x) (y := m) h2t
    rw [dist_comm y x, dist_comm y m, hmy] at h
    linarith
  have hz2_y_ge : (1 - t) * dist x y ≤ dist (W x m (2 * t)) y := by
    have htri := dist_triangle x (W x m (2 * t)) y
    rw [hz2_x] at htri
    linarith
  exact ucw_dist_eq_zero_of_geodesic_pos hη ht (W.dist_source_apply x y ht)
    (W.dist_apply_target x y ht) hz2_x (le_antisymm hz2_y_le hz2_y_ge)

private lemma ucw_dist_combo_le_of_le_half {W : Metric.WHyperbolicSpace X} {η : ℝ → ℝ → ℝ}
    (hη : IsUCWModulus W η) {r s ε t : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hε : ε ∈ Ioc (0 : ℝ) 2)
    (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) {x y a : X}
    (hx : dist x a ≤ r) (hy : dist y a ≤ r) (hxy : ε * r ≤ dist x y) :
    dist (W x y t) a ≤ (1 - 2 * t * (1 - t) * η s ε) * r := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  obtain ⟨hmod, hmono_mod⟩ := isUCWModulus_iff.mp hη
  obtain ⟨_, _, hmid⟩ := Metric.ConicalBicombing.isModulusOfUniformConvexity_iff.mp hmod hr hε
  obtain ⟨hηs_pos, _, _⟩ := Metric.ConicalBicombing.isModulusOfUniformConvexity_iff.mp hmod hs hε
  have hmono : η s ε ≤ η r ε :=
    Metric.ConicalBicombing.isMonotoneModulus_iff.mp hmono_mod hε hr hrs
  set m := W x y (1 / 2)
  have hm_a : dist m a ≤ (1 - η r ε) * r := hmid hx hy hxy
  have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hzero := ucw_dist_subsegment_half hη x y ht0 ht_half
  have hconv : dist (W x m (2 * t)) a ≤ (1 - 2 * t) * dist x a + (2 * t) * dist m a := by
    rw [dist_comm (W x m (2 * t)) a, dist_comm x a, dist_comm m a]
    exact W.dist_le_convex_comb h2t
  have hdist_le : dist (W x y t) a ≤ (1 - 2 * t) * r + (2 * t) * ((1 - η r ε) * r) := by
    have htri := dist_triangle (W x y t) (W x m (2 * t)) a
    rw [hzero, zero_add] at htri
    have h1 : (1 - 2 * t) * dist x a ≤ (1 - 2 * t) * r :=
      mul_le_mul_of_nonneg_left hx (by linarith)
    have h2 : (2 * t) * dist m a ≤ (2 * t) * ((1 - η r ε) * r) :=
      mul_le_mul_of_nonneg_left hm_a (by linarith)
    linarith
  have hcoeff : 2 * t * (1 - t) * η s ε ≤ 2 * t * η r ε := by
    have h1 : 2 * t * (1 - t) ≤ 2 * t := by nlinarith
    calc 2 * t * (1 - t) * η s ε ≤ 2 * t * η s ε :=
          mul_le_mul_of_nonneg_right h1 hηs_pos.le
      _ ≤ 2 * t * η r ε := mul_le_mul_of_nonneg_left hmono (by linarith)
  nlinarith

/-- **Lemma 2.1** (`prop_eta-s-r`): in a $UCW$-hyperbolic space $(X, W, \eta)$, if $r > 0$,
$\varepsilon \in (0, 2]$, $d(x, a) \le r$, $d(y, a) \le r$, and $d(x, y) \ge \varepsilon r$, then
for all $\lambda \in [0, 1]$ and $s \ge r$,
$d((1 - \lambda) x + \lambda y, a) \le (1 - 2 \lambda (1 - \lambda) \eta(s, \varepsilon)) r$. -/
theorem ucw_dist_combo_le {W : Metric.WHyperbolicSpace X} {η : ℝ → ℝ → ℝ}
    (hη : IsUCWModulus W η) {r s ε t : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hε : ε ∈ Ioc (0 : ℝ) 2)
    (ht : t ∈ Icc (0 : ℝ) 1) {x y a : X}
    (hx : dist x a ≤ r) (hy : dist y a ≤ r) (hxy : ε * r ≤ dist x y) :
    dist (W x y t) a ≤ (1 - 2 * t * (1 - t) * η s ε) * r := by
  rcases le_total t (1 / 2) with hle | hge
  · exact ucw_dist_combo_le_of_le_half hη hr hrs hε ht.1 hle hx hy hxy
  · rw [W.apply_symm ht]
    have h := ucw_dist_combo_le_of_le_half hη hr hrs hε (sub_nonneg.mpr ht.2) (by linarith) hy hx
      (by rwa [dist_comm])
    have hring : 2 * (1 - t) * (1 - (1 - t)) = 2 * t * (1 - t) := by ring
    rwa [hring] at h

end UCWGeometry

/-! ### 2. Special Cases of the Alternating Halpern--Mann Iteration (Remark 2.2) -/

section SpecialCases

/-- **Remark 2.2(i)** (`remark-HM-TM-mH`): when $U = \mathrm{id}_C$, $x_{n+1} = y_n$ for all $n$. -/
theorem altHM_x_succ_eq_y_of_U_eq_id {X : Type*} [MetricSpace X]
    (W : Metric.WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (T : C → C) {α β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1) (x₀ u : C) (n : ℕ) :
    altHM_x W hC T id α β x₀ u (n + 1) = altHM_y W hC T id α β x₀ u n := by
  rw [altHM_x_succ, id_eq]
  exact (W.subtype hC).apply_self _ (hβ n)

/-- **Remark 2.2(i)** (`remark-HM-TM-mH`): when $U = \mathrm{id}_C$, $(y_n)$ satisfies the Halpern
iteration recurrence $y_{n+1} = (1 - \alpha_{n+1}) T y_n + \alpha_{n+1} u$. -/
theorem altHM_y_halpern_of_U_eq_id {X : Type*} [MetricSpace X]
    (W : Metric.WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (T : C → C) {α β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1) (x₀ u : C) (n : ℕ) :
    altHM_y W hC T id α β x₀ u (n + 1) =
      (W.subtype hC) (T (altHM_y W hC T id α β x₀ u n)) u (α (n + 1)) := by
  rw [altHM_y_apply, altHM_x_succ_eq_y_of_U_eq_id W hC T hβ x₀ u n]

/-- **Remark 2.2(ii)** (`remark-HM-TM-mH`): when $T = \mathrm{id}_C$, $(x_n)$ satisfies the
Tikhonov--Mann recurrence
$x_{n+1} = (1 - \beta_n) U((1 - \alpha_n) x_n + \alpha_n u) +
  \beta_n((1 - \alpha_n) x_n + \alpha_n u)$. -/
theorem altHM_x_tikhonovMann_of_T_eq_id {X : Type*} [PseudoMetricSpace X]
    (W : Metric.WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_x W hC id U α β x₀ u (n + 1) =
      (W.subtype hC)
        (U ((W.subtype hC) (altHM_x W hC id U α β x₀ u n) u (α n)))
        ((W.subtype hC) (altHM_x W hC id U α β x₀ u n) u (α n)) (β n) := by
  rw [altHM_x_succ, altHM_y_apply, id_eq]

/-- **Remark 2.2(ii)** (`remark-HM-TM-mH`): when $T = \mathrm{id}_C$, $(y_n)$ satisfies the
modified Halpern recurrence
$y_{n+1} = (1 - \alpha_{n+1}) ((1 - \beta_n) U y_n + \beta_n y_n) + \alpha_{n+1} u$. -/
theorem altHM_y_modifiedHalpern_of_T_eq_id {X : Type*} [PseudoMetricSpace X]
    (W : Metric.WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (U : C → C) (α β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_y W hC id U α β x₀ u (n + 1) =
      (W.subtype hC)
        ((W.subtype hC) (U (altHM_y W hC id U α β x₀ u n))
          (altHM_y W hC id U α β x₀ u n) (β n))
        u (α (n + 1)) := by
  rw [altHM_y_apply, id_eq, altHM_x_succ]

/-- **Remark 2.2(iii)** (`remark-HM-TM-mH`): when $T = \mathrm{id}_C$ and $\alpha_n = 0$,
$y_n = x_n$ for all $n$. -/
theorem altHM_y_eq_x_of_T_eq_id_alpha_zero {X : Type*} [PseudoMetricSpace X]
    (W : Metric.WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (U : C → C) {α : ℕ → ℝ} (hα : ∀ n, α n = 0) (β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_y W hC id U α β x₀ u n = altHM_x W hC id U α β x₀ u n := by
  rw [altHM_y_apply, id_eq, hα n, (W.subtype hC).apply_zero]

/-- **Remark 2.2(iii)** (`remark-HM-TM-mH`): when $T = \mathrm{id}_C$ and $\alpha_n = 0$,
$(x_n)$ satisfies the Mann iteration recurrence $x_{n+1} = (1 - \beta_n) U x_n + \beta_n x_n$. -/
theorem altHM_x_mann_of_T_eq_id_alpha_zero {X : Type*} [PseudoMetricSpace X]
    (W : Metric.WHyperbolicSpace X) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    (U : C → C) {α : ℕ → ℝ} (hα : ∀ n, α n = 0) (β : ℕ → ℝ) (x₀ u : C) (n : ℕ) :
    altHM_x W hC id U α β x₀ u (n + 1) =
      (W.subtype hC) (U (altHM_x W hC id U α β x₀ u n))
        (altHM_x W hC id U α β x₀ u n) (β n) := by
  rw [altHM_x_succ, altHM_y_eq_x_of_T_eq_id_alpha_zero W hC U hα β x₀ u n]

end SpecialCases

/-! ### 3. Stepwise and $M_p$-Bounds (Lemmas 2.3, 2.4, and 2.5) -/

section IterationEstimates

variable {X : Type*} [PseudoMetricSpace X]

/-- **Lemma 2.3, equation `(3)`** (`dynp1-yn`):
$d(y_{n+1}, y_n) \le (1 - \alpha_{n+1}) d(x_{n+1}, x_n) + |\alpha_{n+1} - \alpha_n| d(T x_n, u)$. -/
theorem dist_y_succ_le (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T : C → C} (U : C → C) (hT : LipschitzWith 1 T)
    {α : ℕ → ℝ} (β : ℕ → ℝ) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (x₀ u : C) (n : ℕ) :
    dist (altHM_y W hC T U α β x₀ u (n + 1)) (altHM_y W hC T U α β x₀ u n) ≤
      (1 - α (n + 1)) * dist (altHM_x W hC T U α β x₀ u (n + 1)) (altHM_x W hC T U α β x₀ u n) +
        |α (n + 1) - α n| * dist (T (altHM_x W hC T U α β x₀ u n)) u := by
  set WC := W.subtype hC
  set x := altHM_x W hC T U α β x₀ u
  have h1 : dist (WC (T (x (n + 1))) u (α (n + 1))) (WC (T (x n)) u (α (n + 1))) ≤
      (1 - α (n + 1)) * dist (T (x (n + 1))) (T (x n)) := by
    have h := WC.dist_conical (x := T (x (n + 1))) (y := u) (x' := T (x n)) (y' := u) (hα (n + 1))
    simpa only [dist_self, mul_zero, add_zero] using h
  have h2 : dist (WC (T (x n)) u (α (n + 1))) (WC (T (x n)) u (α n)) =
      |α (n + 1) - α n| * dist (T (x n)) u :=
    WC.dist_apply_eq (hα (n + 1)) (hα n)
  have hTdist : dist (T (x (n + 1))) (T (x n)) ≤ dist (x (n + 1)) (x n) := by
    simpa using hT.dist_le_mul (x (n + 1)) (x n)
  have h1_nn : 0 ≤ 1 - α (n + 1) := sub_nonneg.mpr (hα (n + 1)).2
  rw [altHM_y_apply, altHM_y_apply]
  calc dist (WC (T (x (n + 1))) u (α (n + 1))) (WC (T (x n)) u (α n))
      ≤ dist (WC (T (x (n + 1))) u (α (n + 1))) (WC (T (x n)) u (α (n + 1))) +
          dist (WC (T (x n)) u (α (n + 1))) (WC (T (x n)) u (α n)) :=
        dist_triangle _ _ _
    _ ≤ (1 - α (n + 1)) * dist (T (x (n + 1))) (T (x n)) +
          |α (n + 1) - α n| * dist (T (x n)) u := by linarith
    _ ≤ (1 - α (n + 1)) * dist (x (n + 1)) (x n) +
          |α (n + 1) - α n| * dist (T (x n)) u := by gcongr

/-- **Lemma 2.3, equation `(4)`** (`dxnp1-xn`):
$d(x_{n+2}, x_{n+1}) \le d(y_{n+1}, y_n) + |\beta_{n+1} - \beta_n| d(U y_n, y_n)$. -/
theorem dist_x_succ_succ_le (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T : C → C) {U : C → C} (hU : LipschitzWith 1 U)
    (α : ℕ → ℝ) {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1) (x₀ u : C) (n : ℕ) :
    dist (altHM_x W hC T U α β x₀ u (n + 2)) (altHM_x W hC T U α β x₀ u (n + 1)) ≤
      dist (altHM_y W hC T U α β x₀ u (n + 1)) (altHM_y W hC T U α β x₀ u n) +
        |β (n + 1) - β n| *
          dist (U (altHM_y W hC T U α β x₀ u n)) (altHM_y W hC T U α β x₀ u n) := by
  set WC := W.subtype hC
  set y := altHM_y W hC T U α β x₀ u
  have h1 : dist (WC (U (y (n + 1))) (y (n + 1)) (β (n + 1)))
      (WC (U (y n)) (y n) (β (n + 1))) ≤
      (1 - β (n + 1)) * dist (U (y (n + 1))) (U (y n)) + β (n + 1) * dist (y (n + 1)) (y n) :=
    WC.dist_conical (hβ (n + 1))
  have h2 : dist (WC (U (y n)) (y n) (β (n + 1))) (WC (U (y n)) (y n) (β n)) =
      |β (n + 1) - β n| * dist (U (y n)) (y n) :=
    WC.dist_apply_eq (hβ (n + 1)) (hβ n)
  have hUdist : dist (U (y (n + 1))) (U (y n)) ≤ dist (y (n + 1)) (y n) := by
    simpa using hU.dist_le_mul (y (n + 1)) (y n)
  have h1_nn : 0 ≤ 1 - β (n + 1) := sub_nonneg.mpr (hβ (n + 1)).2
  have hcomb : (1 - β (n + 1)) * dist (U (y (n + 1))) (U (y n)) +
      β (n + 1) * dist (y (n + 1)) (y n) ≤ dist (y (n + 1)) (y n) := by
    nlinarith
  rw [show n + 2 = (n + 1) + 1 from rfl, altHM_x_succ, altHM_x_succ]
  calc dist (WC (U (y (n + 1))) (y (n + 1)) (β (n + 1))) (WC (U (y n)) (y n) (β n))
      ≤ dist (WC (U (y (n + 1))) (y (n + 1)) (β (n + 1))) (WC (U (y n)) (y n) (β (n + 1))) +
          dist (WC (U (y n)) (y n) (β (n + 1))) (WC (U (y n)) (y n) (β n)) :=
        dist_triangle _ _ _
    _ ≤ dist (y (n + 1)) (y n) + |β (n + 1) - β n| * dist (U (y n)) (y n) := by linarith

/-- **Lemma 2.4(i)** (`lemma-Mp-i`): for any common fixed point $p$ of $T$ and $U$,
$d(x_n, p) \le M_p$ for all $n \in \mathbb{N}$. -/
theorem dist_x_fixed_le (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p) (n : ℕ) :
    dist (altHM_x W hC T U α β x₀ u n) p ≤ boundMp x₀ u p := by
  induction n with
  | zero =>
    rw [altHM_x_zero, boundMp_def]
    exact le_max_left _ _
  | succ n ih =>
    set WC := W.subtype hC
    have hTx : dist (T (altHM_x W hC T U α β x₀ u n)) p ≤
        dist (altHM_x W hC T U α β x₀ u n) p := by
      simpa [hpT] using hT.dist_le_mul (altHM_x W hC T U α β x₀ u n) p
    have hy_le : dist (altHM_y W hC T U α β x₀ u n) p ≤ boundMp x₀ u p := by
      rw [altHM_y_apply, dist_comm]
      have hconv := WC.dist_le_convex_comb (z := p)
        (x := T (altHM_x W hC T U α β x₀ u n)) (y := u) (hα n)
      rw [dist_comm p (T (altHM_x W hC T U α β x₀ u n)), dist_comm p u] at hconv
      have hu_le : dist u p ≤ boundMp x₀ u p := by rw [boundMp_def]; exact le_max_right _ _
      have h1 : 0 ≤ 1 - α n := sub_nonneg.mpr (hα n).2
      have h2 : 0 ≤ α n := (hα n).1
      nlinarith
    have hUy : dist (U (altHM_y W hC T U α β x₀ u n)) p ≤
        dist (altHM_y W hC T U α β x₀ u n) p := by
      simpa [hpU] using hU.dist_le_mul (altHM_y W hC T U α β x₀ u n) p
    rw [altHM_x_succ, dist_comm]
    have hconv := WC.dist_le_convex_comb (z := p)
      (x := U (altHM_y W hC T U α β x₀ u n)) (y := altHM_y W hC T U α β x₀ u n) (hβ n)
    rw [dist_comm p (U (altHM_y W hC T U α β x₀ u n)),
      dist_comm p (altHM_y W hC T U α β x₀ u n)] at hconv
    have h1 : 0 ≤ 1 - β n := sub_nonneg.mpr (hβ n).2
    have h2 : 0 ≤ β n := (hβ n).1
    nlinarith

/-- **Lemma 2.4(i)** (`lemma-Mp-i`): for any common fixed point $p$ of $T$ and $U$,
$d(y_n, p) \le M_p$ for all $n \in \mathbb{N}$. -/
theorem dist_y_fixed_le (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p) (n : ℕ) :
    dist (altHM_y W hC T U α β x₀ u n) p ≤ boundMp x₀ u p := by
  set WC := W.subtype hC
  have hx_le := dist_x_fixed_le W hC hT hU hα hβ x₀ u hpT hpU n
  have hTx : dist (T (altHM_x W hC T U α β x₀ u n)) p ≤
      dist (altHM_x W hC T U α β x₀ u n) p := by
    simpa [hpT] using hT.dist_le_mul (altHM_x W hC T U α β x₀ u n) p
  rw [altHM_y_apply, dist_comm]
  have hconv := WC.dist_le_convex_comb (z := p)
    (x := T (altHM_x W hC T U α β x₀ u n)) (y := u) (hα n)
  rw [dist_comm p (T (altHM_x W hC T U α β x₀ u n)), dist_comm p u] at hconv
  have hu_le : dist u p ≤ boundMp x₀ u p := by rw [boundMp_def]; exact le_max_right _ _
  have h1 : 0 ≤ 1 - α n := sub_nonneg.mpr (hα n).2
  have h2 : 0 ≤ α n := (hα n).1
  nlinarith

/-- **Lemma 2.4(ii)** (`lemma-Mp-ii`): $d(x_{n+1}, x_n) \le 2 M_p$ for all $n \in \mathbb{N}$. -/
theorem dist_x_succ_le_two_mul_boundMp (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p) (n : ℕ) :
    dist (altHM_x W hC T U α β x₀ u (n + 1)) (altHM_x W hC T U α β x₀ u n) ≤
      2 * boundMp x₀ u p := by
  have h1 := dist_x_fixed_le W hC hT hU hα hβ x₀ u hpT hpU (n + 1)
  have h2 := dist_x_fixed_le W hC hT hU hα hβ x₀ u hpT hpU n
  have htri := dist_triangle (altHM_x W hC T U α β x₀ u (n + 1)) p (altHM_x W hC T U α β x₀ u n)
  rw [dist_comm p] at htri
  linarith

/-- **Lemma 2.4(ii)** (`lemma-Mp-ii`): $d(y_{n+1}, y_n) \le 2 M_p$ for all $n \in \mathbb{N}$. -/
theorem dist_y_succ_le_two_mul_boundMp (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p) (n : ℕ) :
    dist (altHM_y W hC T U α β x₀ u (n + 1)) (altHM_y W hC T U α β x₀ u n) ≤
      2 * boundMp x₀ u p := by
  have h1 := dist_y_fixed_le W hC hT hU hα hβ x₀ u hpT hpU (n + 1)
  have h2 := dist_y_fixed_le W hC hT hU hα hβ x₀ u hpT hpU n
  have htri := dist_triangle (altHM_y W hC T U α β x₀ u (n + 1)) p (altHM_y W hC T U α β x₀ u n)
  rw [dist_comm p] at htri
  linarith

/-- **Lemma 2.4(iii)** (`lemma-Mp-iii`): $d(T x_n, u) \le 2 M_p$ for all $n \in \mathbb{N}$. -/
theorem dist_T_x_u_le_two_mul_boundMp (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p) (n : ℕ) :
    dist (T (altHM_x W hC T U α β x₀ u n)) u ≤ 2 * boundMp x₀ u p := by
  have hx := dist_x_fixed_le W hC hT hU hα hβ x₀ u hpT hpU n
  have hTx : dist (T (altHM_x W hC T U α β x₀ u n)) p ≤ dist (altHM_x W hC T U α β x₀ u n) p := by
    simpa [hpT] using hT.dist_le_mul (altHM_x W hC T U α β x₀ u n) p
  have hu : dist u p ≤ boundMp x₀ u p := by rw [boundMp_def]; exact le_max_right _ _
  have htri := dist_triangle (T (altHM_x W hC T U α β x₀ u n)) p u
  rw [dist_comm p u] at htri
  linarith

/-- **Lemma 2.4(iii)** (`lemma-Mp-iii`): $d(U y_n, y_n) \le 2 M_p$ for all $n \in \mathbb{N}$. -/
theorem dist_U_y_y_le_two_mul_boundMp (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p) (n : ℕ) :
    dist (U (altHM_y W hC T U α β x₀ u n)) (altHM_y W hC T U α β x₀ u n) ≤
      2 * boundMp x₀ u p := by
  have hy := dist_y_fixed_le W hC hT hU hα hβ x₀ u hpT hpU n
  have hUy : dist (U (altHM_y W hC T U α β x₀ u n)) p ≤ dist (altHM_y W hC T U α β x₀ u n) p := by
    simpa [hpU] using hU.dist_le_mul (altHM_y W hC T U α β x₀ u n) p
  have htri := dist_triangle (U (altHM_y W hC T U α β x₀ u n)) p (altHM_y W hC T U α β x₀ u n)
  rw [dist_comm p] at htri
  linarith

/-- **Lemma 2.5, equation `(6)`** (`as-reg-dy`):
$d(y_{n+1}, y_n) \le (1 - \alpha_{n+1}) d(x_{n+1}, x_n) + 2 M_p |\alpha_{n+1} - \alpha_n|$. -/
theorem dist_y_succ_le_boundMp (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p) (n : ℕ) :
    dist (altHM_y W hC T U α β x₀ u (n + 1)) (altHM_y W hC T U α β x₀ u n) ≤
      (1 - α (n + 1)) * dist (altHM_x W hC T U α β x₀ u (n + 1)) (altHM_x W hC T U α β x₀ u n) +
        2 * boundMp x₀ u p * |α (n + 1) - α n| := by
  have h1 := dist_y_succ_le W hC U hT β hα x₀ u n
  have h2 := dist_T_x_u_le_two_mul_boundMp W hC hT hU hα hβ x₀ u hpT hpU n
  have h3 : |α (n + 1) - α n| * dist (T (altHM_x W hC T U α β x₀ u n)) u ≤
      2 * boundMp x₀ u p * |α (n + 1) - α n| := by
    rw [mul_comm (2 * boundMp x₀ u p)]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  linarith

/-- **Lemma 2.5, equation `(7)`** (`as-reg-dx`):
$d(x_{n+2}, x_{n+1}) \le (1 - \alpha_{n+1}) d(x_{n+1}, x_n) +
  2 M_p (|\alpha_{n+1} - \alpha_n| + |\beta_{n+1} - \beta_n|)$. -/
theorem dist_x_succ_succ_le_boundMp (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p) (n : ℕ) :
    dist (altHM_x W hC T U α β x₀ u (n + 2)) (altHM_x W hC T U α β x₀ u (n + 1)) ≤
      (1 - α (n + 1)) * dist (altHM_x W hC T U α β x₀ u (n + 1)) (altHM_x W hC T U α β x₀ u n) +
        2 * boundMp x₀ u p * (|α (n + 1) - α n| + |β (n + 1) - β n|) := by
  have h1 := dist_x_succ_succ_le W hC T hU α hβ x₀ u n
  have h2 := dist_y_succ_le_boundMp W hC hT hU hα hβ x₀ u hpT hpU n
  have h3 := dist_U_y_y_le_two_mul_boundMp W hC hT hU hα hβ x₀ u hpT hpU n
  have h4 : |β (n + 1) - β n| *
      dist (U (altHM_y W hC T U α β x₀ u n)) (altHM_y W hC T U α β x₀ u n) ≤
      2 * boundMp x₀ u p * |β (n + 1) - β n| := by
    rw [mul_comm (2 * boundMp x₀ u p)]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  linarith

end IterationEstimates

/-! ### 4. Quantitative Recurrence Lemmas (Lemma 2.6, Proposition 2.7, Lemma 2.8) -/

section QuantitativeLemmas

/-- **Lemma 2.6** (`lemma-Xu02`, Xu's qualitative lemma): if $(s_n)$ is a nonnegative real sequence
satisfying $s_{n+1} \le (1 - a_n) s_n + a_n b_n + c_n$ with $a_n \in [0, 1]$,
$\sum a_n = \infty$, $\limsup b_n \le 0$, $c_n \ge 0$, and $\sum c_n < \infty$, then
$s_n \to 0$. -/
theorem xu_lemma_qualitative {s a b c : ℕ → ℝ}
    (hs : ∀ n, 0 ≤ s n) (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (ha_div : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i) atTop atTop)
    (hb : Filter.limsup (fun n ↦ (b n : EReal)) atTop ≤ 0)
    (hc : ∀ n, 0 ≤ c n) (hc_sum : Summable c)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n + c n) :
    Tendsto s atTop (𝓝 0) := by
  refine xu_tendsto_zero_of_summable_add
    (Eventually.of_forall hs)
    (Eventually.of_forall fun n ↦ (ha n).1)
    (Eventually.of_forall fun n ↦ (ha n).2)
    (Eventually.of_forall hrec)
    ha_div ?_ (Eventually.of_forall hc) hc_sum
  intro δ hδ
  have hlt : Filter.limsup (fun n ↦ (b n : EReal)) atTop < (δ : EReal) :=
    lt_of_le_of_lt hb (EReal.coe_pos.mpr hδ)
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  filter_upwards [hev] with n hn
  exact le_of_lt (EReal.coe_lt_coe_iff.mp hn)

/-- **Proposition 2.7** (`qXu`, quantitative Xu lemma, additive form): if
$s_{n+1} \le (1 - a_n) s_n + c_n$ with $0 \le s_n \le L$ ($L \ge 1$), $a_n \in [0, 1]$ with rate
of divergence $\theta$, and $c_n \ge 0$ with series Cauchy modulus $\chi$, then $s_n \to 0$ with
rate $\Sigma(k) = \theta(\chi(2k + 1) + 1 + \lceil \ln(2 L (k + 1)) \rceil) + 1$. -/
theorem xu_lemma_quantitative {s a c : ℕ → ℝ} {θ χ : ℕ → ℕ} {L : ℕ}
    (hL : 1 ≤ L) (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hc : ∀ n, 0 ≤ c n)
    (hs₀ : ∀ n, 0 ≤ s n) (hsL : ∀ n, s n ≤ L)
    (hθ : IsRateOfDivergence a θ) (hχ : IsSeriesCauchyModulus c χ)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + c n) :
    IsRateOfConvergence s 0
      (fun k ↦ θ (χ (2 * k + 1) + 1 + Nat.ceil (Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)))) + 1) :=
  isRateOfConvergence_xu_add hL ha hc hs₀ hsL hθ hχ hrec

/-- **Lemma 2.8** (`lemma-SabSht-version`, Sabach--Shtern recurrence lemma): if $L > 0$,
$J \ge N \ge 2$, $\gamma \in (0, 1]$, $a_n = N / (\gamma (n + J))$, $c_n \le L$, $s_0 \le L$, and
$s_{n+1} \le (1 - \gamma a_{n+1}) s_n + (a_n - a_{n+1}) c_n$, then
$s_n \le J L / (\gamma (n + J))$ for all $n \in \mathbb{N}$. -/
theorem sabachShtern_lemma {s c : ℕ → ℝ} {L γ : ℝ} {J N : ℕ}
    (hL : 0 < L) (hN : 2 ≤ N) (hJN : N ≤ J) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hc : ∀ n, c n ≤ L) (hs₀ : s 0 ≤ L)
    (hrec : ∀ n, s (n + 1) ≤
      (1 - γ * ((N : ℝ) / (γ * (((n + 1 : ℕ) : ℝ) + (J : ℝ))))) * s n +
        ((N : ℝ) / (γ * ((n : ℝ) + (J : ℝ))) -
          (N : ℝ) / (γ * (((n + 1 : ℕ) : ℝ) + (J : ℝ)))) * c n)
    (n : ℕ) :
    s n ≤ (J : ℝ) * L / (γ * ((n : ℝ) + (J : ℝ))) :=
  sabachShtern_le hL hN hJN hγ₀ hγ₁ hc hs₀ hrec n

end QuantitativeLemmas

end Papers.arxiv_2206_02226
