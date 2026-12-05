module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.QuasiIsometryGroup

import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise-Linear Representatives for Quasi-Isometries of the Real Line

This module formalizes Sankaran's piecewise-linear homeomorphism approximation theorem for
self-quasi-isometries of $\mathbb{R}$ and $\mathbb{R}_+ = [0, \infty)$, under standard Lean axioms.

## Main declarations

- `coarse_sign_constant_real`, `coarse_strictMono_of_lt_real`, `coarse_strictAnti_of_gt_real`,
  `coarse_strictMono_pos`, `coarse_zero_lt_step_pos`: coarse monotonicity on $\mathbb{R}$ and
  $[0, \infty)$.
- `SelfQuasiIsometry.ofBiLipschitzHomeomorph`, `restrictIciHomeomorph_spec`,
  `restrictIicHomeomorph_spec`, `exists_biLipschitz_homeomorph_boundedDist_real`,
  `exists_strictMono_biLipschitz_homeomorph_boundedDist_pos`,
  `exists_biLipschitz_homeomorph_rep_real`,
  `exists_strictMono_biLipschitz_homeomorph_rep_pos`: Sankaran's bi-Lipschitz piecewise-linear
  homeomorphism approximation theorems on $\mathbb{R}$ and $[0, \infty)$.

## Source correspondence

- `main.tex`, Section 2:
  - Sankaran's piecewise-linear homeomorphism approximation theorem (cited in proof of
    `\label{lem1}`): `exists_biLipschitz_homeomorph_boundedDist_real`,
    `exists_strictMono_biLipschitz_homeomorph_boundedDist_pos`,
    `exists_biLipschitz_homeomorph_rep_real`,
    `exists_strictMono_biLipschitz_homeomorph_rep_pos`.

-/

@[expose] public section

open Set Function
open scoped NNReal

namespace Papers.arxiv_2202_04911

/-! ### Discrete IVT and Coarse Monotonicity -/

section CoarseMonotonicity

private lemma discrete_ivt_unit_step {L C : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    {a b y : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1)
    (hdist : |f a - f b| ≤ L * |a - b| + C) (hya : f a ≤ y) (hyb : y ≤ f b) :
    |f a - y| ≤ L + C := by
  rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm (f a) (f b),
    abs_of_nonneg (sub_nonneg.mpr (hya.trans hyb))] at hdist
  have : L * (b - a) ≤ L := by nlinarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hya)]; linarith

private lemma discrete_ivt_of_dist_le_aux {s : Set ℝ} (hs : s.OrdConnected)
    {L C : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * |x - y| + C) :
    ∀ (n : ℕ) {a b y : ℝ}, a ∈ s → b ∈ s → a ≤ b → ⌊b - a⌋.toNat ≤ n →
      f a ≤ y → y ≤ f b → ∃ z ∈ Set.Icc a b, |f z - y| ≤ L + C := by
  intro n; induction n with
  | zero =>
    intro a b y ha hb hab _ hya hyb
    have h0 : (⌊b - a⌋ : ℝ) ≤ 0 := by
      exact_mod_cast (by have := Int.floor_nonneg.mpr (sub_nonneg.mpr hab); omega : ⌊b - a⌋ ≤ 0)
    have hlt : b - a < 1 := by linarith [Int.lt_floor_add_one (b - a)]
    exact ⟨a, ⟨le_rfl, hab⟩, discrete_ivt_unit_step hL hab hlt.le (hf a ha b hb) hya hyb⟩
  | succ k ih =>
    intro a b y ha hb hab _ hya hyb
    by_cases hle : b - a ≤ 1
    · exact ⟨a, ⟨le_rfl, hab⟩, discrete_ivt_unit_step hL hab hle (hf a ha b hb) hya hyb⟩
    · push Not at hle; have ha1 : a + 1 ∈ s := hs.out ha hb ⟨by linarith, by linarith⟩
      by_cases hy1 : y ≤ f (a + 1)
      · exact ⟨a, ⟨le_rfl, hab⟩,
          discrete_ivt_unit_step hL (by linarith) (by linarith) (hf a ha (a + 1) ha1) hya hy1⟩
      · push Not at hy1
        have hsub : ⌊b - (a + 1)⌋.toNat ≤ k := by
          rw [show b - (a + 1) = (b - a) + (-1 : ℤ) by push_cast; ring, Int.floor_add_intCast]
          have : 1 ≤ ⌊b - a⌋ := Int.le_floor.mpr (by push_cast; linarith); omega
        obtain ⟨z, hz, hfz⟩ := ih ha1 hb (by linarith) hsub hy1.le hyb
        exact ⟨z, ⟨by linarith [hz.1], hz.2⟩, hfz⟩

private lemma discrete_ivt_of_dist_le {s : Set ℝ} (hs : s.OrdConnected)
    {L C : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * |x - y| + C)
    {a b y : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b)
    (hmin : min (f a) (f b) ≤ y) (hmax : y ≤ max (f a) (f b)) :
    ∃ z ∈ Set.Icc a b, |f z - y| ≤ L + C := by
  rcases le_total (f a) (f b) with h | h
  · rw [min_eq_left h] at hmin; rw [max_eq_right h] at hmax
    exact discrete_ivt_of_dist_le_aux hs hL hf ⌊b - a⌋.toNat ha hb hab le_rfl hmin hmax
  · rw [min_eq_right h] at hmin; rw [max_eq_left h] at hmax
    have hfneg : ∀ x ∈ s, ∀ x' ∈ s, |(-f) x - (-f) x'| ≤ L * |x - x'| + C := fun x hx x' hx' ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hf x hx x' hx'
    obtain ⟨z, hz, hfz⟩ := discrete_ivt_of_dist_le_aux hs hL hfneg ⌊b - a⌋.toNat ha hb hab le_rfl
      (neg_le_neg hmax) (neg_le_neg hmin)
    exact ⟨z, hz, by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hfz⟩

/-- Discrete intermediate value theorem on $\mathbb{R}$ for $(L, C)$-quasi-isometric embeddings:
if $a \le b$ and $y$ lies between $f(a)$ and $f(b)$, there exists $z \in [a, b]$ with
$|f(z) - y| \le L + C$. -/
private lemma discrete_ivt_real {L C : ℝ} {f : ℝ → ℝ} (hf : Metric.IsQuasiIsometricEmbedding L C f)
    {a b y : ℝ} (hab : a ≤ b) (hmin : min (f a) (f b) ≤ y) (hmax : y ≤ max (f a) (f b)) :
    ∃ z ∈ Set.Icc a b, |f z - y| ≤ L + C :=
  discrete_ivt_of_dist_le Set.ordConnected_univ hf.pos.le
    (fun x _ x' _ ↦ by simpa only [Real.dist_eq] using hf.dist_le x x')
    (Set.mem_univ a) (Set.mem_univ b) hab hmin hmax

private lemma isQIE_real_bounds {L C : ℝ} {f : ℝ → ℝ}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    ∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ (Set.univ : Set ℝ),
      L⁻¹ * |x - y| - C ≤ |f x - f y| ∧ |f x - f y| ≤ L * |x - y| + C := fun x _ y _ ↦ by
  simpa only [Real.dist_eq] using ⟨hf.le_dist x y, hf.dist_le x y⟩

private lemma coarse_step_gap_lt {L C : ℝ} (hL : 1 ≤ L) {x y : ℝ}
    (hxy : L * (L + 2 * C) + 1 ≤ |x - y|) {fx fy : ℝ}
    (hlow : L⁻¹ * |x - y| - C ≤ |fx - fy|) : L + C < |fx - fy| := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have h1 := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hLpos.le)
  have h2 : L⁻¹ * (L * (L + 2 * C) + 1) - C = L + C + L⁻¹ := by field_simp; ring
  linarith [inv_pos.mpr hLpos]

private lemma coarse_ray_gt_of_step {s : Set ℝ} (hs : s.OrdConnected)
    (hs_add : ∀ x ∈ s, ∀ r : ℝ, 0 ≤ r → x + r ∈ s)
    {L C : ℝ} {f : ℝ → ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hf : ∀ x ∈ s, ∀ y ∈ s, L⁻¹ * |x - y| - C ≤ |f x - f y| ∧ |f x - f y| ≤ L * |x - y| + C)
    {x : ℝ} (hx : x ∈ s) (hfx : f x < f (x + (L * (L + 2 * C) + 1)))
    {y : ℝ} (hy_ge : x + (L * (L + 2 * C) + 1) ≤ y) : f x + (L + C) < f y := by
  set R : ℝ := L * (L + 2 * C) + 1; have hR_pos : 0 < R := by positivity
  have hxR : x + R ∈ s := hs_add x hx R hR_pos.le
  have hy_mem : y ∈ s := by simpa only [add_sub_cancel] using hs_add x hx (y - x) (by linarith)
  have hgt : f x < f y := by
    by_contra hle; push Not at hle
    obtain ⟨z, hz, _⟩ := discrete_ivt_of_dist_le hs (zero_le_one.trans hL)
      (fun u hu v hv ↦ (hf u hu v hv).2) hxR hy_mem hy_ge (y := f x)
      (by simp [hle]) (by simp [hfx.le])
    have hz_x : R ≤ |z - x| := by rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.1]
    linarith [coarse_step_gap_lt hL hz_x (hf z (hs.out hxR hy_mem hz) x hx).1]
  have hy_x : R ≤ |y - x| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hgap := coarse_step_gap_lt hL hy_x (hf y hy_mem x hx).1
  rw [abs_of_pos (sub_pos.mpr hgt)] at hgap; linarith

private lemma coarse_ray_lt_of_step {s : Set ℝ} (hs : s.OrdConnected)
    (hs_add : ∀ x ∈ s, ∀ r : ℝ, 0 ≤ r → x + r ∈ s)
    {L C : ℝ} {f : ℝ → ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hf : ∀ x ∈ s, ∀ y ∈ s, L⁻¹ * |x - y| - C ≤ |f x - f y| ∧ |f x - f y| ≤ L * |x - y| + C)
    {x : ℝ} (hx : x ∈ s) (hfx : f (x + (L * (L + 2 * C) + 1)) < f x)
    {y : ℝ} (hy_ge : x + (L * (L + 2 * C) + 1) ≤ y) : f y < f x - (L + C) := by
  have hfneg : ∀ u ∈ s, ∀ v ∈ s,
      L⁻¹ * |u - v| - C ≤ |(-f) u - (-f) v| ∧ |(-f) u - (-f) v| ≤ L * |u - v| + C :=
    fun u hu v hv ↦ by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hf u hu v hv
  have h := coarse_ray_gt_of_step hs hs_add hL hC hfneg hx (neg_lt_neg hfx) hy_ge
  dsimp only [Pi.neg_apply] at h; linarith

private lemma coarse_no_sign_flip {s : Set ℝ} (hs : s.OrdConnected)
    (hs_add : ∀ x ∈ s, ∀ r : ℝ, 0 ≤ r → x + r ∈ s)
    {L C : ℝ} {f : ℝ → ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hf : ∀ x ∈ s, ∀ y ∈ s, L⁻¹ * |x - y| - C ≤ |f x - f y| ∧ |f x - f y| ≤ L * |x - y| + C)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (h1 : f x₁ < f (x₁ + (L * (L + 2 * C) + 1)))
    (h2 : f (x₂ + (L * (L + 2 * C) + 1)) < f x₂) : False := by
  set R : ℝ := L * (L + 2 * C) + 1
  set y : ℝ := max (x₁ + R) (x₂ + R) + L * (|f x₂ - f x₁| + C + 1)
  have hnonneg : 0 ≤ L * (|f x₂ - f x₁| + C + 1) := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hy_ge1 : x₁ + R ≤ y := by linarith [le_max_left (x₁ + R) (x₂ + R)]
  have hy_ge2 : x₂ + R ≤ y := by linarith [le_max_right (x₁ + R) (x₂ + R)]
  have hy_mem : y ∈ s := by simpa only [add_sub_cancel] using hs_add x₁ hx₁ (y - x₁) (by linarith)
  have hfy1 := coarse_ray_gt_of_step hs hs_add hL hC hf hx₁ h1 hy_ge1
  have hfy2 := coarse_ray_lt_of_step hs hs_add hL hC hf hx₂ h2 hy_ge2
  have hdiff_lt : |f y - f x₁| ≤ |f x₂ - f x₁| := by
    rw [abs_of_pos (by linarith)]; linarith [le_abs_self (f x₂ - f x₁)]
  have hlow := (hf y hy_mem x₁ hx₁).1; have hLpos : 0 < L := zero_lt_one.trans_le hL
  rw [abs_of_nonneg (by linarith)] at hlow
  have hmul := mul_le_mul_of_nonneg_left
    (show L * (|f x₂ - f x₁| + C + 1) ≤ y - x₁ by linarith [le_max_left (x₁ + R) (x₂ + R)])
    (inv_nonneg.mpr hLpos.le)
  have heq : L⁻¹ * (L * (|f x₂ - f x₁| + C + 1)) - C = |f x₂ - f x₁| + 1 := by field_simp; ring
  linarith

/-- For any $(L, C)$-quasi-isometric embedding $f : \mathbb{R} \to \mathbb{R}$, setting
$R = L(L + 2C) + 1 > 0$, either $f(x) < f(x + R)$ for all $x \in \mathbb{R}$ or
$f(x + R) < f(x)$ for all $x \in \mathbb{R}$. -/
theorem coarse_sign_constant_real {L C : ℝ} {f : ℝ → ℝ}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    (∀ x : ℝ, f x < f (x + (L * (L + 2 * C) + 1))) ∨
      (∀ x : ℝ, f (x + (L * (L + 2 * C) + 1)) < f x) := by
  set R : ℝ := L * (L + 2 * C) + 1
  have hstep : ∀ x : ℝ, f x ≠ f (x + R) := fun x h ↦ by
    have hR : 0 ≤ R := by have := hf.one_le; have := hf.nonneg; positivity
    have hx : R ≤ |x - (x + R)| := by rw [show x - (x + R) = -R by ring, abs_neg, abs_of_nonneg hR]
    have hgap := coarse_step_gap_lt hf.one_le hx (by simpa only [Real.dist_eq] using hf.le_dist _ _)
    rw [h, sub_self, abs_zero] at hgap; linarith [hf.pos, hf.nonneg]
  rcases lt_or_gt_of_ne (hstep 0) with h0 | h0
  · refine Or.inl fun x ↦ (lt_or_gt_of_ne (hstep x)).elim id fun hx ↦ False.elim ?_
    exact coarse_no_sign_flip Set.ordConnected_univ (fun _ _ _ _ ↦ trivial) hf.one_le hf.nonneg
      (isQIE_real_bounds hf) (Set.mem_univ 0) (Set.mem_univ x) h0 hx
  · refine Or.inr fun x ↦ (lt_or_gt_of_ne (hstep x)).elim (fun hx ↦ False.elim ?_) id
    exact coarse_no_sign_flip Set.ordConnected_univ (fun _ _ _ _ ↦ trivial) hf.one_le hf.nonneg
      (isQIE_real_bounds hf) (Set.mem_univ x) (Set.mem_univ 0) hx h0

private lemma coarse_gap_of_lt_real {L C : ℝ} {f : ℝ → ℝ}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) (h0 : f 0 < f (L * (L + 2 * C) + 1))
    {x y : ℝ} (hxy : L * (L + 2 * C) + 1 ≤ y - x) : f x + (L + C) < f y := by
  have hstep : f x < f (x + (L * (L + 2 * C) + 1)) :=
    (coarse_sign_constant_real hf).elim (fun hp ↦ hp x)
      (fun hn ↦ False.elim (lt_asymm h0 (by simpa only [zero_add] using hn 0)))
  exact coarse_ray_gt_of_step Set.ordConnected_univ (fun _ _ _ _ ↦ trivial)
    hf.one_le hf.nonneg (isQIE_real_bounds hf) (Set.mem_univ x) hstep (y := y) (by linarith)

/-- If $f : \mathbb{R} \to \mathbb{R}$ is an $(L, C)$-quasi-isometric embedding satisfying
$f(0) < f(R)$ for $R = L(L + 2C) + 1$, then $f(x) < f(y)$ whenever $y - x \ge R$. -/
theorem coarse_strictMono_of_lt_real {L C : ℝ} {f : ℝ → ℝ}
    (hf : Metric.IsQuasiIsometricEmbedding L C f)
    (h0 : f 0 < f (L * (L + 2 * C) + 1)) {x y : ℝ}
    (hxy : L * (L + 2 * C) + 1 ≤ y - x) : f x < f y := by
  linarith [coarse_gap_of_lt_real hf h0 hxy, hf.pos, hf.nonneg]

/-- If $f : \mathbb{R} \to \mathbb{R}$ is an $(L, C)$-quasi-isometric embedding satisfying
$f(R) < f(0)$ for $R = L(L + 2C) + 1$, then $f(y) < f(x)$ whenever $y - x \ge R$. -/
theorem coarse_strictAnti_of_gt_real {L C : ℝ} {f : ℝ → ℝ}
    (hf : Metric.IsQuasiIsometricEmbedding L C f)
    (h0 : f (L * (L + 2 * C) + 1) < f 0) {x y : ℝ}
    (hxy : L * (L + 2 * C) + 1 ≤ y - x) : f y < f x := by
  have hstep : f (x + (L * (L + 2 * C) + 1)) < f x :=
    (coarse_sign_constant_real hf).elim
      (fun hp ↦ False.elim (lt_asymm h0 (by simpa only [zero_add] using hp 0))) (fun hn ↦ hn x)
  linarith [coarse_ray_lt_of_step Set.ordConnected_univ (fun _ _ _ _ ↦ trivial)
    hf.one_le hf.nonneg (isQIE_real_bounds hf) (Set.mem_univ x) hstep (y := y) (by linarith),
    hf.pos, hf.nonneg]

/-- For any $(L, C)$-quasi-isometric embedding $f : [0, \infty) \to [0, \infty)$ with
$R = L(L + 2C) + 1$, $f$ is always coarsely increasing: whenever $0 \le x$ and $y - x \ge R$,
$f(x) + (L + C) < f(y)$ (in particular $f(x) < f(y)$). -/
theorem coarse_strictMono_pos {L C : ℝ} {f : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    ∀ {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y), L * (L + 2 * C) + 1 ≤ y - x →
      (f ⟨x, hx⟩ : ℝ) + (L + C) < (f ⟨y, hy⟩ : ℝ) := by
  set R : ℝ := L * (L + 2 * C) + 1
  have hR_pos : 0 < R := by have := hf.one_le; have := hf.nonneg; positivity
  let fext : ℝ → ℝ := fun x ↦ (f ⟨max x 0, le_max_right x 0⟩ : ℝ)
  have hfext_eq : ∀ {u : ℝ} (hu : 0 ≤ u), fext u = (f ⟨u, hu⟩ : ℝ) := fun {u} hu ↦
    congrArg (fun z : Set.Ici (0 : ℝ) ↦ (f z : ℝ)) (Subtype.ext (max_eq_left hu))
  have hfext_bounds : ∀ u ∈ Set.Ici (0 : ℝ), ∀ v ∈ Set.Ici (0 : ℝ),
      L⁻¹ * |u - v| - C ≤ |fext u - fext v| ∧ |fext u - fext v| ≤ L * |u - v| + C := by
    intro u hu v hv; rw [hfext_eq (Set.mem_Ici.mp hu), hfext_eq (Set.mem_Ici.mp hv)]
    have hlo := hf.le_dist ⟨u, hu⟩ ⟨v, hv⟩; have hhi := hf.dist_le ⟨u, hu⟩ ⟨v, hv⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hlo hhi; exact ⟨hlo, hhi⟩
  have hIci_add : ∀ x ∈ Set.Ici (0 : ℝ), ∀ r : ℝ, 0 ≤ r → x + r ∈ Set.Ici (0 : ℝ) :=
    fun _ hx _ hr ↦ Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp hx) hr)
  have hne : ∀ {u : ℝ} (hu : 0 ≤ u), fext u ≠ fext (u + R) := fun {u} hu h ↦ by
    have hRu : R ≤ |u - (u + R)| := by
      rw [show u - (u + R) = -R by ring, abs_neg, abs_of_nonneg hR_pos.le]
    have hgap := coarse_step_gap_lt hf.one_le hRu
      (hfext_bounds u hu (u + R) (add_nonneg hu hR_pos.le)).1
    rw [h, sub_self, abs_zero] at hgap; linarith [hf.pos, hf.nonneg]
  have h0_lt : fext 0 < fext (0 + R) := by
    rcases lt_or_gt_of_ne (hne le_rfl) with hlt | hgt
    · exact hlt
    · exfalso; set y : ℝ := max R (L * (fext 0 + C + 1))
      have hy_ge : 0 + R ≤ y := by rw [zero_add]; exact le_max_left _ _
      have hy_mem : 0 ≤ y := hR_pos.le.trans (by linarith)
      have hfy_lt := coarse_ray_lt_of_step Set.ordConnected_Ici hIci_add hf.one_le hf.nonneg
        hfext_bounds (Set.mem_Ici.mpr le_rfl) hgt hy_ge
      have hfy_nn : 0 ≤ fext y := (f ⟨max y 0, le_max_right y 0⟩).2
      have hdiff : |fext y - fext 0| ≤ fext 0 := by
        rw [abs_sub_comm, abs_of_pos (by linarith [hf.pos, hf.nonneg])]; linarith
      have hlow := (hfext_bounds y hy_mem 0 le_rfl).1
      rw [sub_zero, abs_of_nonneg hy_mem] at hlow
      have hmul := mul_le_mul_of_nonneg_left (le_max_right R (L * (fext 0 + C + 1)))
        (inv_nonneg.mpr hf.pos.le)
      have heq : L⁻¹ * (L * (fext 0 + C + 1)) - C = fext 0 + 1 := by
        have := hf.pos; field_simp; ring
      linarith
  intro x y hx hy hxy
  have hx_lt : fext x < fext (x + R) := (lt_or_gt_of_ne (hne hx)).elim id fun hgt ↦ False.elim
    (coarse_no_sign_flip Set.ordConnected_Ici hIci_add hf.one_le hf.nonneg hfext_bounds
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) h0_lt hgt)
  have hgt := coarse_ray_gt_of_step Set.ordConnected_Ici hIci_add hf.one_le hf.nonneg hfext_bounds
    (Set.mem_Ici.mpr hx) hx_lt (y := y) (by linarith)
  rwa [hfext_eq hx, hfext_eq hy] at hgt

/-- For any $(L, C)$-quasi-isometric embedding $f : [0, \infty) \to [0, \infty)$ with
$R = L(L + 2C) + 1$, $f(0) < f(R)$ always holds. -/
theorem coarse_zero_lt_step_pos {L C : ℝ} {f : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    f ⟨0, le_rfl⟩ < f ⟨L * (L + 2 * C) + 1, Set.mem_Ici.mpr (by
      have := hf.one_le; have := hf.nonneg; positivity)⟩ := by
  have h := coarse_strictMono_pos hf (x := 0) (y := L * (L + 2 * C) + 1)
    le_rfl (by have := hf.one_le; have := hf.nonneg; positivity) (by linarith)
  exact Subtype.coe_lt_coe.mp (lt_trans (lt_add_of_pos_right _ (by linarith [hf.pos, hf.nonneg])) h)

end CoarseMonotonicity

/-! ### Sankaran's Bi-Lipschitz / PL Homeomorphism Approximation -/

section SankaranPL

/-- Views a bi-Lipschitz self-homeomorphism $g : X \simeqₜ X$ as a `Metric.SelfQuasiIsometry X`. -/
def SelfQuasiIsometry.ofBiLipschitzHomeomorph {X : Type*} [PseudoMetricSpace X]
    {K₁ K₂ : ℝ≥0} (g : X ≃ₜ X) (hg : BiLipschitzWith K₁ K₂ g) : Metric.SelfQuasiIsometry X :=
  Metric.SelfQuasiIsometry.ofBiLipschitzEquiv g.toEquiv hg

/-- Definitional unfolding of `SelfQuasiIsometry.ofBiLipschitzHomeomorph`. -/
theorem SelfQuasiIsometry.ofBiLipschitzHomeomorph_def {X : Type*} [PseudoMetricSpace X]
    {K₁ K₂ : ℝ≥0} (g : X ≃ₜ X) (hg : BiLipschitzWith K₁ K₂ g) :
    SelfQuasiIsometry.ofBiLipschitzHomeomorph g hg =
      Metric.SelfQuasiIsometry.ofBiLipschitzEquiv g.toEquiv hg := rfl

/-- Pointwise evaluation of `SelfQuasiIsometry.ofBiLipschitzHomeomorph`. -/
@[simp, grind =]
theorem SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply {X : Type*} [PseudoMetricSpace X]
    {K₁ K₂ : ℝ≥0} (g : X ≃ₜ X) (hg : BiLipschitzWith K₁ K₂ g) (x : X) :
    SelfQuasiIsometry.ofBiLipschitzHomeomorph g hg x = g x := rfl

private noncomputable def plInterp (R : ℝ) (v : ℤ → ℝ) (x : ℝ) : ℝ :=
  let k : ℤ := ⌊x / R⌋; v k + (x / R - (k : ℝ)) * (v (k + 1) - v k)

private lemma plInterp_mul_int {R : ℝ} (hR : 0 < R) (v : ℤ → ℝ) (k : ℤ) :
    plInterp R v ((k : ℝ) * R) = v k := by
  simp only [plInterp, mul_div_cancel_right₀ _ hR.ne', Int.floor_intCast, sub_self, zero_mul,
    add_zero]

private lemma plInterp_sub_bounds_aux {R m M : ℝ} (hR : 0 < R) {v : ℤ → ℝ}
    (hv : ∀ k : ℤ, m * R ≤ v (k + 1) - v k ∧ v (k + 1) - v k ≤ M * R) :
    ∀ (d : ℕ) {x y : ℝ}, x ≤ y → ⌊y / R⌋ - ⌊x / R⌋ = (d : ℤ) →
      m * (y - x) ≤ plInterp R v y - plInterp R v x ∧
        plInterp R v y - plInterp R v x ≤ M * (y - x) := by
  intro d; induction d with
  | zero =>
    intro x y hxy hdiff; have hfl : ⌊y / R⌋ = ⌊x / R⌋ := by omega
    rw [show plInterp R v y - plInterp R v x = ((y - x) / R) * (v (⌊x / R⌋ + 1) - v ⌊x / R⌋) by
      dsimp only [plInterp]; rw [hfl]; ring,
      show m * (y - x) = ((y - x) / R) * (m * R) by field_simp,
      show M * (y - x) = ((y - x) / R) * (M * R) by field_simp]
    have hxy0 : 0 ≤ (y - x) / R := div_nonneg (sub_nonneg.mpr hxy) hR.le
    exact ⟨mul_le_mul_of_nonneg_left (hv ⌊x / R⌋).1 hxy0,
      mul_le_mul_of_nonneg_left (hv ⌊x / R⌋).2 hxy0⟩
  | succ k ih =>
    intro x y hxy hdiff; set a : ℤ := ⌊x / R⌋; let z : ℝ := ((a + 1 : ℤ) : ℝ) * R
    have hxz : x ≤ z := (div_le_iff₀ hR).mp
      (by have := Int.lt_floor_add_one (x / R); push_cast; linarith)
    have hzy : z ≤ y := (le_div_iff₀ hR).mp
      (le_trans (by exact_mod_cast (by omega : a + 1 ≤ ⌊y / R⌋)) (Int.floor_le (y / R)))
    have hz_fl : ⌊z / R⌋ = a + 1 := by
      simp only [z, mul_div_cancel_right₀ _ hR.ne', Int.floor_intCast]
    have ih_zy := ih hzy (by rw [hz_fl]; omega)
    have hxz_sub : plInterp R v z - plInterp R v x = ((z - x) / R) * (v (a + 1) - v a) := by
      rw [plInterp_mul_int hR v (a + 1)]; dsimp only [plInterp, z]; field_simp; push_cast; ring
    have hxz0 : 0 ≤ (z - x) / R := div_nonneg (sub_nonneg.mpr hxz) hR.le
    have hlo : m * (z - x) ≤ plInterp R v z - plInterp R v x := by
      rw [hxz_sub, show m * (z - x) = ((z - x) / R) * (m * R) by field_simp]
      exact mul_le_mul_of_nonneg_left (hv a).1 hxz0
    have hhi : plInterp R v z - plInterp R v x ≤ M * (z - x) := by
      rw [hxz_sub, show M * (z - x) = ((z - x) / R) * (M * R) by field_simp]
      exact mul_le_mul_of_nonneg_left (hv a).2 hxz0
    exact ⟨by linarith [ih_zy.1], by linarith [ih_zy.2]⟩

private lemma plInterp_sub_bounds {R m M : ℝ} (hR : 0 < R) {v : ℤ → ℝ}
    (hv : ∀ k : ℤ, m * R ≤ v (k + 1) - v k ∧ v (k + 1) - v k ≤ M * R)
    {x y : ℝ} (hxy : x ≤ y) :
    m * (y - x) ≤ plInterp R v y - plInterp R v x ∧
      plInterp R v y - plInterp R v x ≤ M * (y - x) :=
  plInterp_sub_bounds_aux hR hv (⌊y / R⌋ - ⌊x / R⌋).toNat hxy (by
    have := Int.floor_mono (div_le_div_of_nonneg_right hxy hR.le); omega)

private lemma plInterp_homeomorph {R m M : ℝ} (hR : 0 < R) (hm : 0 < m)
    {v : ℤ → ℝ} (hv : ∀ k : ℤ, m * R ≤ v (k + 1) - v k ∧ v (k + 1) - v k ≤ M * R) :
    ∃ g : ℝ ≃ₜ ℝ, (∀ x, g x = plInterp R v x) ∧ StrictMono g ∧
      BiLipschitzWith (Real.toNNReal m⁻¹) (Real.toNNReal M) g := by
  have hmono : StrictMono (plInterp R v) := fun x y hxy ↦ by
    linarith [(plInterp_sub_bounds hR hv hxy.le).1, mul_pos hm (sub_pos.mpr hxy)]
  have hM0 : 0 ≤ M := hm.le.trans (le_of_mul_le_mul_right ((hv 0).1.trans (hv 0).2) hR)
  have hbilip : BiLipschitzWith (Real.toNNReal m⁻¹) (Real.toNNReal M) (plInterp R v) := by
    have hstep : ∀ ⦃x y : ℝ⦄, x ≤ y →
        dist x y ≤ (Real.toNNReal m⁻¹ : ℝ) * dist (plInterp R v x) (plInterp R v y) ∧
          dist (plInterp R v x) (plInterp R v y) ≤ (Real.toNNReal M : ℝ) * dist x y := by
      intro x y hxy; obtain ⟨hlo, hhi⟩ := plInterp_sub_bounds hR hv hxy
      have hfg : 0 ≤ plInterp R v y - plInterp R v x :=
        (mul_nonneg hm.le (sub_nonneg.mpr hxy)).trans hlo
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy),
        dist_comm (plInterp R v x), Real.dist_eq, abs_of_nonneg hfg,
        Real.coe_toNNReal _ (inv_nonneg.mpr hm.le), Real.coe_toNNReal _ hM0]
      exact ⟨(le_inv_mul_iff₀ hm).mpr hlo, hhi⟩
    refine biLipschitzWith_iff_dist.mpr fun x y ↦ (le_total x y).elim (fun h ↦ hstep h) fun h ↦ by
      obtain ⟨h₁, h₂⟩ := hstep h
      rw [dist_comm y x, dist_comm (plInterp R v y) (plInterp R v x)] at h₁ h₂; exact ⟨h₁, h₂⟩
  have hsurj : Surjective (plInterp R v) := fun y ↦ by
    have h0_val : plInterp R v 0 = v 0 := by
      simpa only [Int.cast_zero, zero_mul] using plInterp_mul_int hR v 0
    have ha_le : plInterp R v (min 0 ((y - v 0) / m - 1)) ≤ y := by
      have h := (plInterp_sub_bounds hR hv (min_le_left (0 : ℝ) ((y - v 0) / m - 1))).1
      rw [h0_val] at h
      have hmul := mul_le_mul_of_nonneg_left (min_le_right (0 : ℝ) ((y - v 0) / m - 1)) hm.le
      rw [show m * ((y - v 0) / m - 1) = y - v 0 - m by field_simp] at hmul; linarith
    have hb_ge : y ≤ plInterp R v (max 0 ((y - v 0) / m + 1)) := by
      have h := (plInterp_sub_bounds hR hv (le_max_left (0 : ℝ) ((y - v 0) / m + 1))).1
      rw [h0_val] at h
      have hmul := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) ((y - v 0) / m + 1)) hm.le
      rw [show m * ((y - v 0) / m + 1) = y - v 0 + m by field_simp] at hmul; linarith
    obtain ⟨x, _, hfx⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
      hbilip.continuous.continuousOn ⟨ha_le, hb_ge⟩
    exact ⟨x, hfx⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective (plInterp R v) ⟨hmono.injective, hsurj⟩
  have he_bilip : BiLipschitzWith (Real.toNNReal m⁻¹) (Real.toNNReal M) e := hbilip
  let g : ℝ ≃ₜ ℝ := {
    e with
    continuous_toFun := hbilip.continuous
    continuous_invFun := (Equiv.biLipschitzWith_symm he_bilip).continuous }
  exact ⟨g, fun _ ↦ rfl, hmono, hbilip⟩

private lemma plInterp_dist_node {R m M : ℝ} (hR : 0 < R)
    {v : ℤ → ℝ} (hv : ∀ k : ℤ, m * R ≤ v (k + 1) - v k ∧ v (k + 1) - v k ≤ M * R)
    (hm : 0 ≤ m) (x : ℝ) :
    |plInterp R v x - v ⌊x / R⌋| ≤ v (⌊x / R⌋ + 1) - v ⌊x / R⌋ := by
  set k : ℤ := ⌊x / R⌋
  have ht0 : 0 ≤ x / R - (k : ℝ) := sub_nonneg.mpr (Int.floor_le (x / R))
  have ht1 : x / R - (k : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (x / R)]
  have hdv : 0 ≤ v (k + 1) - v k := (mul_nonneg hm hR.le).trans (hv k).1
  rw [show plInterp R v x - v k = (x / R - (k : ℝ)) * (v (k + 1) - v k) by
    dsimp only [plInterp]; ring, abs_of_nonneg (mul_nonneg ht0 hdv)]
  nlinarith

private lemma restrictSetHomeomorph_spec {s : Set ℝ} {K₁ K₂ : ℝ≥0} {g : ℝ ≃ₜ ℝ}
    (hg : BiLipschitzWith K₁ K₂ g) (hmono : StrictMono g)
    (hs_fwd : ∀ x ∈ s, g x ∈ s) (hs_bwd : ∀ y ∈ s, g.symm y ∈ s) :
    ∃ g' : s ≃ₜ s, (∀ x : s, (g' x : ℝ) = g x.1) ∧ StrictMono g' ∧ BiLipschitzWith K₁ K₂ g' := by
  let g' : s ≃ₜ s :=
    { toFun := fun x ↦ ⟨g x.1, hs_fwd x.1 x.2⟩
      invFun := fun y ↦ ⟨g.symm y.1, hs_bwd y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (g.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (g.right_inv y.1)
      continuous_toFun := (hg.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (g.continuous_symm.comp continuous_subtype_val).subtype_mk _ }
  have hcoe : ∀ z : s, (g' z : ℝ) = g z.1 := fun _ ↦ rfl
  refine ⟨g', hcoe, fun _ _ h ↦ hmono h, biLipschitzWith_iff_dist.mpr fun x y ↦ ?_⟩
  rw [biLipschitzWith_iff_dist] at hg; simp only [Subtype.dist_eq, hcoe]; exact hg x.1 y.1

/-- Restriction of a strictly monotone bi-Lipschitz homeomorphism of `ℝ` fixing `0` to `[0, ∞)`. -/
theorem restrictIciHomeomorph_spec {K₁ K₂ : ℝ≥0} {g : ℝ ≃ₜ ℝ}
    (hg : BiLipschitzWith K₁ K₂ g) (hmono : StrictMono g) (hg0 : g 0 = 0) :
    ∃ g' : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ),
      (∀ x : Set.Ici (0 : ℝ), (g' x : ℝ) = g x.1) ∧
      StrictMono g' ∧ BiLipschitzWith K₁ K₂ g' ∧ g' ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  obtain ⟨g', h1, h2, h3⟩ := restrictSetHomeomorph_spec (s := Set.Ici (0 : ℝ)) hg hmono
    (fun x hx ↦ Set.mem_Ici.mpr (le_trans (le_of_eq hg0.symm) (hmono.monotone hx)))
    (fun y hy ↦ Set.mem_Ici.mpr (hmono.le_iff_le.mp (by
      simpa only [hg0, Homeomorph.apply_symm_apply] using Set.mem_Ici.mp hy)))
  exact ⟨g', h1, h2, h3, Subtype.ext (by rw [h1, hg0])⟩

/-- Restriction of a strictly monotone bi-Lipschitz homeomorphism of `ℝ` fixing `0` to `(-∞, 0]`. -/
theorem restrictIicHomeomorph_spec {K₁ K₂ : ℝ≥0} {g : ℝ ≃ₜ ℝ}
    (hg : BiLipschitzWith K₁ K₂ g) (hmono : StrictMono g) (hg0 : g 0 = 0) :
    ∃ g' : Set.Iic (0 : ℝ) ≃ₜ Set.Iic (0 : ℝ),
      (∀ x : Set.Iic (0 : ℝ), (g' x : ℝ) = g x.1) ∧
      StrictMono g' ∧ BiLipschitzWith K₁ K₂ g' ∧ g' ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  obtain ⟨g', h1, h2, h3⟩ := restrictSetHomeomorph_spec (s := Set.Iic (0 : ℝ)) hg hmono
    (fun x hx ↦ Set.mem_Iic.mpr (le_trans (hmono.monotone hx) (le_of_eq hg0)))
    (fun y hy ↦ Set.mem_Iic.mpr (hmono.le_iff_le.mp (by
      simpa only [hg0, Homeomorph.apply_symm_apply] using Set.mem_Iic.mp hy)))
  exact ⟨g', h1, h2, h3, Subtype.ext (by rw [h1, hg0])⟩

private lemma selfQI_lt_step_of_lt {f : ℝ → ℝ} {L₀ C₀ L C : ℝ}
    (hf₀ : Metric.IsQuasiIsometricEmbedding L₀ C₀ f)
    (hf : Metric.IsQuasiIsometricEmbedding L C f)
    (h0 : f 0 < f (L₀ * (L₀ + 2 * C₀) + 1)) : f 0 < f (L * (L + 2 * C) + 1) := by
  rcases coarse_sign_constant_real hf with hp | hn
  · simpa only [zero_add] using hp 0
  · set R₀ := L₀ * (L₀ + 2 * C₀) + 1; set R := L * (L + 2 * C) + 1
    exact False.elim (lt_asymm
      (coarse_strictMono_of_lt_real hf₀ h0 (x := 0) (y := max R₀ R)
        (by linarith [le_max_left R₀ R]))
      (coarse_strictAnti_of_gt_real hf (by simpa only [zero_add] using hn 0)
        (x := 0) (y := max R₀ R) (by linarith [le_max_right R₀ R])))

private lemma exists_biLipschitz_homeomorph_boundedDist_real_of_lt
    (f : Metric.SelfQuasiIsometry ℝ)
    (hf_lt : ∀ {L C : ℝ}, Metric.IsQuasiIsometry L C f → f 0 < f (L * (L + 2 * C) + 1)) :
    ∃ (K₁ K₂ : ℝ≥0) (g : ℝ ≃ₜ ℝ),
      StrictMono g ∧ BiLipschitzWith K₁ K₂ g ∧ g 0 = 0 ∧ Metric.BoundedDist (g : ℝ → ℝ) f := by
  obtain ⟨L, C, hf⟩ := f.isQuasiIsometry; have h0 := hf_lt hf
  set R : ℝ := L * (L + 2 * C) + 1
  have hR_pos : 0 < R := by have := hf.1.one_le; have := hf.1.nonneg; positivity
  let v : ℤ → ℝ := fun k ↦ f ((k : ℝ) * R) - f 0
  let m : ℝ := (L + C) / R; let M : ℝ := (L * R + C) / R
  have hm_pos : 0 < m := div_pos (by linarith [hf.1.pos, hf.1.nonneg]) hR_pos
  have hv : ∀ k : ℤ, m * R ≤ v (k + 1) - v k ∧ v (k + 1) - v k ≤ M * R := fun k ↦ by
    have hdiff : v (k + 1) - v k = f (((k + 1 : ℤ) : ℝ) * R) - f ((k : ℝ) * R) := by
      simp only [v]; ring
    have hgap : f ((k : ℝ) * R) + (L + C) < f (((k + 1 : ℤ) : ℝ) * R) :=
      coarse_gap_of_lt_real hf.1 h0 (x := (k : ℝ) * R)
        (y := ((k + 1 : ℤ) : ℝ) * R) (by push_cast; linarith)
    have hhi : |f (((k + 1 : ℤ) : ℝ) * R) - f ((k : ℝ) * R)| ≤ L * R + C := by
      have hd := hf.1.dist_le (((k + 1 : ℤ) : ℝ) * R) ((k : ℝ) * R)
      rw [Real.dist_eq, Real.dist_eq,
        show ((k + 1 : ℤ) : ℝ) * R - (k : ℝ) * R = R by push_cast; ring, abs_of_pos hR_pos] at hd
      exact hd
    rw [abs_of_pos (by linarith [hf.1.pos, hf.1.nonneg])] at hhi
    rw [hdiff, div_mul_cancel₀ _ hR_pos.ne', div_mul_cancel₀ _ hR_pos.ne']; exact ⟨by linarith, hhi⟩
  obtain ⟨g, hg_eq, hg_mono, hg_bilip⟩ := plInterp_homeomorph hR_pos hm_pos hv
  have hg0 : g 0 = 0 := by
    rw [hg_eq]; simpa only [Int.cast_zero, zero_mul, v, sub_self] using plInterp_mul_int hR_pos v 0
  refine ⟨Real.toNNReal m⁻¹, Real.toNNReal M, g, hg_mono, hg_bilip, hg0,
    ⟨2 * (L * R + C) + |f 0|, fun x ↦ ?_⟩⟩
  set k : ℤ := ⌊x / R⌋
  have h1 : |g x - v k| ≤ L * R + C := by
    have ha : |g x - v k| ≤ v (k + 1) - v k := by
      rw [hg_eq]; exact plInterp_dist_node hR_pos hv hm_pos.le x
    have hb := (hv k).2; rw [div_mul_cancel₀ _ hR_pos.ne'] at hb; linarith
  have h2 : |v k - f ((k : ℝ) * R)| = |f 0| := by simp only [v, sub_sub_cancel_left, abs_neg]
  have h3 : |f ((k : ℝ) * R) - f x| ≤ L * R + C := by
    have hlo : (k : ℝ) * R ≤ x := (le_div_iff₀ hR_pos).mp (Int.floor_le (x / R))
    have hhi : x < ((k : ℝ) + 1) * R := (div_lt_iff₀ hR_pos).mp (Int.lt_floor_add_one (x / R))
    have hkx : |(k : ℝ) * R - x| ≤ R := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
    have hd := hf.1.dist_le ((k : ℝ) * R) x
    rw [Real.dist_eq, Real.dist_eq] at hd
    exact hd.trans (by nlinarith [hf.1.pos])
  rw [Real.dist_eq]
  have h12 := abs_add_le (g x - v k) (v k - f ((k : ℝ) * R))
  have h123 := abs_add_le ((g x - v k) + (v k - f ((k : ℝ) * R))) (f ((k : ℝ) * R) - f x)
  rw [show (g x - v k) + (v k - f ((k : ℝ) * R)) + (f ((k : ℝ) * R) - f x) = g x - f x by ring]
    at h123
  linarith

/-- **Sankaran's PL homeomorphism approximation theorem on $\mathbb{R}$**: every self-quasi-isometry
$f$ of $\mathbb{R}$ is at bounded distance from a bi-Lipschitz self-homeomorphism $g : \mathbb{R}
\simeqₜ \mathbb{R}$ satisfying $g(0) = 0$. -/
theorem exists_biLipschitz_homeomorph_boundedDist_real (f : Metric.SelfQuasiIsometry ℝ) :
    ∃ (K₁ K₂ : ℝ≥0) (g : ℝ ≃ₜ ℝ),
      BiLipschitzWith K₁ K₂ g ∧ g 0 = 0 ∧ Metric.BoundedDist (g : ℝ → ℝ) f := by
  obtain ⟨L₀, C₀, hf₀⟩ := f.isQuasiIsometry
  have hf₀' : Metric.IsQuasiIsometricEmbedding L₀ C₀ (f : ℝ → ℝ) := hf₀.1
  rcases coarse_sign_constant_real hf₀' with hpos | hneg
  · obtain ⟨K₁, K₂, g, _, hg_bilip, hg0, hbd⟩ :=
      exists_biLipschitz_homeomorph_boundedDist_real_of_lt f fun hf ↦
        selfQI_lt_step_of_lt hf₀' hf.1 (by simpa only [zero_add] using hpos 0)
    exact ⟨K₁, K₂, g, hg_bilip, hg0, hbd⟩
  · let fneg : Metric.SelfQuasiIsometry ℝ :=
      (Metric.SelfQuasiIsometry.ofIsometryEquiv
        Metric.QuasiIsometryGroup.realNegIsometryEquiv).comp f
    have hfneg0 : Metric.IsQuasiIsometricEmbedding L₀ C₀ (fneg : ℝ → ℝ) :=
      ⟨hf₀.1.one_le, hf₀.1.nonneg, fun x x' ↦ by
        simpa only [fneg, Metric.SelfQuasiIsometry.comp_apply,
          Metric.SelfQuasiIsometry.ofIsometryEquiv_apply,
          Metric.QuasiIsometryGroup.realNegIsometryEquiv_apply, dist_neg_neg] using
          ⟨hf₀.1.le_dist x x', hf₀.1.dist_le x x'⟩⟩
    obtain ⟨K₁, K₂, gneg, _, hg_bilip, hg0, B, hB⟩ :=
      exists_biLipschitz_homeomorph_boundedDist_real_of_lt fneg fun hf ↦
        selfQI_lt_step_of_lt hfneg0 hf.1 (neg_lt_neg (by simpa only [zero_add] using hneg 0))
    let g : ℝ ≃ₜ ℝ := gneg.trans (Homeomorph.neg ℝ)
    have hg_bilip' : BiLipschitzWith K₁ K₂ g := by
      change BiLipschitzWith K₁ K₂ (Neg.neg ∘ ⇑gneg)
      simpa only [one_mul, mul_one] using (isometry_neg (G := ℝ)).biLipschitzWith.comp hg_bilip
    refine ⟨K₁, K₂, g, hg_bilip', by simp [g, hg0], ⟨B, fun x ↦ ?_⟩⟩
    change dist (-(gneg x)) (f x) ≤ B; rw [← neg_neg (f x), dist_neg_neg]; exact hB x

/-- **Sankaran's PL homeomorphism approximation theorem on $[0, \infty)$**: every
self-quasi-isometry $f$ of $[0, \infty)$ is at bounded distance from a strictly monotone
bi-Lipschitz self-homeomorphism $g : [0, \infty) \simeqₜ [0, \infty)$ fixing $0$. -/
theorem exists_strictMono_biLipschitz_homeomorph_boundedDist_pos
    (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) :
    ∃ (K₁ K₂ : ℝ≥0) (g : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)),
      StrictMono g ∧ BiLipschitzWith K₁ K₂ g ∧ g ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ ∧
      Metric.BoundedDist (g : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) f := by
  obtain ⟨L, C, hf⟩ := f.exists_isQuasiIsometry; set R : ℝ := L * (L + 2 * C) + 1
  have hR_pos : 0 < R := by have := hf.1.one_le; have := hf.1.nonneg; positivity
  let f0 : ℝ := (f ⟨0, le_rfl⟩ : ℝ); have hf0_nn : 0 ≤ f0 := (f ⟨0, le_rfl⟩).2
  have hf_dist : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b),
      |(f ⟨a, Set.mem_Ici.mpr ha⟩ : ℝ) - (f ⟨b, Set.mem_Ici.mpr hb⟩ : ℝ)| ≤ L * |a - b| + C :=
    fun {a b} ha hb ↦ by
      simpa only [Subtype.dist_eq, Real.dist_eq] using
        hf.1.dist_le ⟨a, Set.mem_Ici.mpr ha⟩ ⟨b, Set.mem_Ici.mpr hb⟩
  let v : ℤ → ℝ := fun k ↦
    if 0 < k then (f ⟨max ((k : ℝ) * R) 0, le_max_right _ _⟩ : ℝ) else (k : ℝ) * R
  have hv_pos : ∀ {j : ℤ}, 0 < j → ∀ (hx : 0 ≤ (j : ℝ) * R),
      v j = (f ⟨(j : ℝ) * R, Set.mem_Ici.mpr hx⟩ : ℝ) := fun _ hx ↦ by
    dsimp only [v]; split_ifs
    exact congrArg (fun z : Set.Ici (0 : ℝ) ↦ (f z : ℝ)) (Subtype.ext (max_eq_left hx))
  have hv_nonpos : ∀ {j : ℤ}, j ≤ 0 → v j = (j : ℝ) * R := fun hj ↦ by
    dsimp only [v]; split_ifs <;> first | exact False.elim (not_lt.mpr hj ‹_›) | rfl
  let m : ℝ := (L + C) / R; let M : ℝ := (f0 + L * R + C) / R
  have hm_pos : 0 < m := div_pos (by linarith [hf.1.pos, hf.1.nonneg]) hR_pos
  have hv : ∀ k : ℤ, m * R ≤ v (k + 1) - v k ∧ v (k + 1) - v k ≤ M * R := fun k ↦ by
    rw [div_mul_cancel₀ _ hR_pos.ne', div_mul_cancel₀ _ hR_pos.ne']
    by_cases hk : 0 < k
    · have hk1 : 0 < k + 1 := by omega
      have hkx : 0 ≤ (k : ℝ) * R := mul_nonneg (by exact_mod_cast hk.le) hR_pos.le
      have hk1x : 0 ≤ ((k + 1 : ℤ) : ℝ) * R := mul_nonneg (by exact_mod_cast hk1.le) hR_pos.le
      rw [hv_pos hk hkx, hv_pos hk1 hk1x]
      have hlo : (f ⟨(k : ℝ) * R, hkx⟩ : ℝ) + (L + C) <
          (f ⟨((k + 1 : ℤ) : ℝ) * R, hk1x⟩ : ℝ) :=
        coarse_strictMono_pos hf.1 hkx hk1x (by push_cast; linarith)
      have hhi := hf_dist hk1x hkx
      rw [show ((k + 1 : ℤ) : ℝ) * R - (k : ℝ) * R = R by push_cast; ring, abs_of_pos hR_pos,
        abs_of_pos (by linarith [hf.1.pos, hf.1.nonneg])] at hhi
      exact ⟨by linarith, by linarith⟩
    · by_cases hk0 : k = 0
      · have h1x : 0 ≤ ((0 + 1 : ℤ) : ℝ) * R := by simp [hR_pos.le]
        have h1eq : (⟨((0 + 1 : ℤ) : ℝ) * R, Set.mem_Ici.mpr h1x⟩ : Set.Ici (0 : ℝ)) =
            ⟨R, hR_pos.le⟩ := Subtype.ext (by norm_num)
        rw [hk0, hv_nonpos (le_refl 0), hv_pos (by omega : (0 : ℤ) < 0 + 1) h1x, Int.cast_zero,
          zero_mul, sub_zero, h1eq]
        have hlo : f0 + (L + C) < (f ⟨R, hR_pos.le⟩ : ℝ) :=
          coarse_strictMono_pos hf.1 le_rfl hR_pos.le (by linarith)
        have hhi := hf_dist hR_pos.le le_rfl
        rw [sub_zero, abs_of_pos hR_pos, abs_of_pos (by linarith [hf.1.pos, hf.1.nonneg])] at hhi
        exact ⟨by linarith, by linarith⟩
      · have hk_le : k ≤ 0 := by omega
        have hk1_le : k + 1 ≤ 0 := by omega
        rw [hv_nonpos hk_le, hv_nonpos hk1_le,
          show ((k + 1 : ℤ) : ℝ) * R - (k : ℝ) * R = R by push_cast; ring]
        have := mul_le_mul_of_nonneg_left (by linarith [hf.1.one_le, hf.1.nonneg] :
          1 ≤ L + 2 * C) hf.1.pos.le
        exact ⟨by nlinarith [hf.1.one_le, hf.1.nonneg],
          by linarith [le_mul_of_one_le_left hR_pos.le hf.1.one_le, hf0_nn, hf.1.nonneg]⟩
  obtain ⟨gfull, hg_eq, hg_mono, hg_bilip⟩ := plInterp_homeomorph hR_pos hm_pos hv
  have hg0 : gfull 0 = 0 := by
    rw [hg_eq]; simpa only [Int.cast_zero, zero_mul, hv_nonpos (le_refl 0)] using
      plInterp_mul_int hR_pos v 0
  obtain ⟨g, hg_val, hg_mono', hg_bilip', hg_zero⟩ :=
    restrictIciHomeomorph_spec hg_bilip hg_mono hg0
  refine ⟨Real.toNNReal m⁻¹, Real.toNNReal M, g, hg_mono', hg_bilip', hg_zero,
    ⟨2 * (f0 + L * R + C), fun x ↦ ?_⟩⟩
  set k : ℤ := ⌊x.1 / R⌋
  have hk_nn : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg (Set.mem_Ici.mp x.2) hR_pos.le)
  have h1 : |gfull x.1 - v k| ≤ f0 + L * R + C := by
    have ha : |gfull x.1 - v k| ≤ v (k + 1) - v k := by
      rw [hg_eq x.1]; exact plInterp_dist_node hR_pos hv hm_pos.le x.1
    have hb := (hv k).2; rw [div_mul_cancel₀ _ hR_pos.ne'] at hb; linarith
  have hkx : |(k : ℝ) * R - x.1| ≤ R := by
    have hlo : (k : ℝ) * R ≤ x.1 := (le_div_iff₀ hR_pos).mp (Int.floor_le (x.1 / R))
    have hhi : x.1 < ((k : ℝ) + 1) * R := (div_lt_iff₀ hR_pos).mp (Int.lt_floor_add_one (x.1 / R))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
  have hk_x : 0 ≤ (k : ℝ) * R := mul_nonneg (by exact_mod_cast hk_nn) hR_pos.le
  have hvk_fx : |v k - (f x : ℝ)| ≤ f0 + L * R + C := by
    by_cases hkpos : 0 < k
    · rw [hv_pos hkpos hk_x]
      have := mul_le_mul_of_nonneg_left hkx hf.1.pos.le; linarith [hf_dist hk_x x.2]
    · have hk0 : k = 0 := by omega
      rw [hv_nonpos hk0.le, hk0, Int.cast_zero, zero_mul, zero_sub, abs_neg]
      have hdist := hf_dist le_rfl x.2
      have hkx0 : |(0 : ℝ) - x.1| ≤ R := by simpa only [hk0, Int.cast_zero, zero_mul] using hkx
      have htri : |(f x : ℝ)| ≤ |f0 - (f x : ℝ)| + f0 := by
        simpa only [sub_add_cancel, abs_of_nonneg hf0_nn, abs_sub_comm f0] using
          abs_add_le ((f x : ℝ) - f0) f0
      nlinarith [hf.1.pos]
  rw [Subtype.dist_eq, Real.dist_eq, hg_val x]
  have htri := abs_add_le (gfull x.1 - v k) (v k - (f x : ℝ))
  rw [sub_add_sub_cancel] at htri; linarith

/-- Every element of $\mathrm{QI}(\mathbb{R})$ is represented by a bi-Lipschitz self-homeomorphism
$g : \mathbb{R} \simeqₜ \mathbb{R}$ satisfying $g(0) = 0$. -/
theorem exists_biLipschitz_homeomorph_rep_real (q : Metric.QuasiIsometryGroup ℝ) :
    ∃ (K₁ K₂ : ℝ≥0) (g : ℝ ≃ₜ ℝ) (hg : BiLipschitzWith K₁ K₂ g), g 0 = 0 ∧
      q = Metric.QuasiIsometryGroup.mk (SelfQuasiIsometry.ofBiLipschitzHomeomorph g hg) := by
  obtain ⟨f, rfl⟩ := Metric.QuasiIsometryGroup.exists_rep q
  obtain ⟨K₁, K₂, g, hg, hg0, hbd⟩ := exists_biLipschitz_homeomorph_boundedDist_real f
  exact ⟨K₁, K₂, g, hg, hg0, (Metric.QuasiIsometryGroup.mk_eq_iff.mpr hbd).symm⟩

/-- Every element of $\mathrm{QI}([0, \infty))$ is represented by a strictly monotone bi-Lipschitz
self-homeomorphism $g : [0, \infty) \simeqₜ [0, \infty)$ fixing $0$. -/
theorem exists_strictMono_biLipschitz_homeomorph_rep_pos
    (q : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) :
    ∃ (K₁ K₂ : ℝ≥0) (g : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) (hg : BiLipschitzWith K₁ K₂ g),
      StrictMono g ∧ g ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ ∧
      q = Metric.QuasiIsometryGroup.mk (SelfQuasiIsometry.ofBiLipschitzHomeomorph g hg) := by
  obtain ⟨f, rfl⟩ := Metric.QuasiIsometryGroup.exists_rep q
  obtain ⟨K₁, K₂, g, hg_mono, hg, hg0, hbd⟩ :=
    exists_strictMono_biLipschitz_homeomorph_boundedDist_pos f
  exact ⟨K₁, K₂, g, hg, hg_mono, hg0, (Metric.QuasiIsometryGroup.mk_eq_iff.mpr hbd).symm⟩

end SankaranPL

end Papers.arxiv_2202_04911

end
