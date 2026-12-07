module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Rao, Mamta Rani, Adem Kiliçman,
   Pradeep Malik, Mohammad Ayman-Mursaleen, "Blending type Approximations by Kantorovich variant
   of $\alpha$-Schurer operators", arXiv:2208.12740 (v1), https://arxiv.org/abs/2208.12740.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2208_12740.Moments

import Mathlib.Analysis.MeanInequalities

/-!
# Univariate Convergence, Quantitative Bounds, Pointwise and Weighted Estimates

Univariate approximation theory for the blending-type Kantorovich $\alpha$-Schurer operators
$K_{n,q,\lambda}^\rho$, proved under standard Lean axioms: quadratic modulus-of-continuity
bounds, Shisha–Mond quantitative estimates (including subset-target operators), $2\omega$
rates, uniform Korovkin convergence on $[0, 1]$, pointwise approximation in Özarslan–Aktuğlu
Lipschitz-type spaces via Cauchy–Schwarz and Hölder inequalities, global weighted-norm
convergence in Gadjiev's $B_{1+u^2}$ framework on $[0, 1]$, and exact certification of the
cubic numerical example.

## Main declarations
- `modulus_quad_ineq`, `shishaMond_positiveLinearMap`, `shishaMond_positiveLinearMap_subset`,
  `schurerKantorovichPosMap_error_le_two_modulus`: modulus and Shisha–Mond estimates.
- `tendsto_schurerKantorovichOp_e0`, `e1`, `e2`, `tendsto_sup_centralMoment_two_zero`,
  `tendsto_schurerKantorovichPosMap`, `tendstoUniformlyOn_schurerKantorovichOp`: uniform
  convergence on $[0, 1]$.
- `IsOzarslanLip`, `isOzarslanLip_id_witness`, `positiveLinearMap_rpow_le`,
  `schurerKantorovichPosMap_ozarslanLip_bound`: Lipschitz-type pointwise convergence.
- `weightedNorm`, `InWeightedBoundedSpace`, `tendsto_weightedNorm_e0`, `e1`, `e2`,
  `tendsto_weightedNorm_schurerKantorovichPosMap`: weighted-norm convergence on $[0, 1]$.
- `exampleUnivariatePoly`, `tendsto_exampleUnivariatePoly`,
  `exampleUnivariatePoly_error_at_one_n20`, `exampleUnivariatePoly_table1_x1_n20`:
  cubic example convergence and exact rational endpoint certification.

## Source correspondence
- `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`):
  Section 3 (Definition 3.1 and Eq. (3.1) at L266–276, Theorem 3.1 at L278–288,
  unnumbered cubic example with Figures 1–2 and Table 1 at L289–321,
  Theorem 3.2 at L323–334, Theorem 3.3 at L336–351),
  Section 4 (`Lip_M^{k_1,k_2}(\gamma)` at L357–360, Theorem 4.1 at L361–391), and
  Section 5 ($B_{1+u^2}$ at L396–402, Theorem 5.1 at L403–428).

## Formalization Notes
- The evaluation domain on which $K_{n,q,\lambda}^\rho$ is positive and converges uniformly
  (in sup-norm and $1 + u^2$ weighted norm) is $[0, 1]$ rather than $[0, 1 + q]$ (see
  `README.md#formalization-notes`). Theorems 3.1 and 5.1 are formalized on $[0, 1]$.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2208_12740

/-! ### Auxiliary Analytical Helpers -/

private lemma extend_Icc_modulus_eq {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hab : a ≤ b) (δ : ℝ) :
    Metric.modulusOfContinuity f δ =
      Metric.modulusOfContinuityOn (fun u ↦ f (Set.projIcc a b hab u)) (Set.Icc a b) δ := by
  rw [← Metric.modulusOfContinuity_comp_subtype (Set.Icc a b) δ]
  congr 1; ext y; simp [Set.projIcc_of_mem hab y.2]

private lemma isBounded_extend_Icc {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (hab : a ≤ b) :
    Bornology.IsBounded ((fun u ↦ f (Set.projIcc a b hab u)) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn
    (f.continuous.comp continuous_projIcc).continuousOn).isBounded

private lemma posMap_fun_abs_le {X Y : Type*} [TopologicalSpace X]
    (L : C(X, ℝ) →ₚ[ℝ] (Y → ℝ)) (g : C(X, ℝ)) (y : Y) : |L g y| ≤ L |g| y := by
  have hle : L g ≤ L |g| := L.monotone (ContinuousMap.le_def.mpr fun t ↦ le_abs_self (g t))
  have hneg : L (-|g|) ≤ L g := L.monotone (ContinuousMap.le_def.mpr fun t ↦ neg_abs_le (g t))
  rw [map_neg] at hneg
  exact abs_le.mpr ⟨hneg y, hle y⟩

private lemma posMap_fun_cauchySchwarz {X Y : Type*} [TopologicalSpace X]
    (L : C(X, ℝ) →ₚ[ℝ] (Y → ℝ)) (u v : C(X, ℝ)) (y : Y) :
    (L (u * v) y) ^ 2 ≤ L (u ^ 2) y * L (v ^ 2) y := by
  have hquad : ∀ α : ℝ,
      0 ≤ L (v ^ 2) y * (α * α) + (2 * L (u * v) y) * α + L (u ^ 2) y := fun α ↦ by
    have hLy : 0 ≤ L ((u + α • v) ^ 2) y :=
      L.map_nonneg (ContinuousMap.le_def.mpr fun t ↦ sq_nonneg (u t + α * v t)) y
    rw [show (u + α • v) ^ 2 = α ^ 2 • v ^ 2 + (2 * α) • (u * v) + u ^ 2 by
      ext t; simp [smul_eq_mul]; ring, map_add, map_add, map_smul, map_smul] at hLy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hLy; linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd; nlinarith

private lemma shishaMond_general {a b : ℝ} {Y : Type*}
    (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] (Y → ℝ))
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) (y : Y) {δ : ℝ} (hδ : 0 < δ) :
    |L f y - f x| ≤ |f x| * |L 1 y - 1| +
      (L 1 y + δ⁻¹ * Real.sqrt (L 1 y *
        L ((ContinuousMap.restrict (Set.Icc a b) (.id ℝ) - .const _ (x : ℝ)) ^ 2) y)) *
      Metric.modulusOfContinuity f δ := by
  have hab : a ≤ b := x.2.1.trans x.2.2
  let ω : ℝ := Metric.modulusOfContinuity f δ
  let d : C(Set.Icc a b, ℝ) :=
    ContinuousMap.restrict (Set.Icc a b) (.id ℝ) - .const _ (x : ℝ)
  have hpt : |f - f x • (1 : C(Set.Icc a b, ℝ))| ≤ ω • 1 + (ω / δ) • |d| :=
    ContinuousMap.le_def.mpr fun t ↦ by
      have hb := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
        (convex_Icc a b) (isBounded_extend_Icc f hab) t.2 x.2 hδ
      have hb' : |f t - f x| ≤ (1 + |(t : ℝ) - x| / δ) * ω := by
        simpa [ω, Real.norm_eq_abs, Set.projIcc_of_mem hab t.2, Set.projIcc_of_mem hab x.2,
          ← extend_Icc_modulus_eq f hab δ] using hb
      change |f t - f x * 1| ≤ ω * 1 + (ω / δ) * |(t : ℝ) - x|
      rw [mul_one]
      linarith [show (1 + |(t : ℝ) - x| / δ) * ω = ω * 1 + (ω / δ) * |(t : ℝ) - x| by ring]
  have hLsub : |L (f - f x • 1) y| ≤ ω * L 1 y + (ω / δ) * L |d| y := by
    calc
      |L (f - f x • 1) y| ≤ L |f - f x • 1| y := posMap_fun_abs_le L _ y
      _ ≤ L (ω • 1 + (ω / δ) • |d|) y := L.monotone hpt y
      _ = ω * L 1 y + (ω / δ) * L |d| y := by rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
  have hcs : L |d| y ≤ Real.sqrt (L 1 y * L (d ^ 2) y) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq := posMap_fun_cauchySchwarz L |d| 1 y
    rw [mul_one, show |d| ^ 2 = d ^ 2 by ext t; simp [sq_abs], one_pow] at hsq
    simpa [mul_comm] using hsq
  have hrem : |L (f - f x • 1) y| ≤
      (L 1 y + δ⁻¹ * Real.sqrt (L 1 y * L (d ^ 2) y)) * ω := by
    have hmul := mul_le_mul_of_nonneg_left hcs
      (div_nonneg (Metric.modulusOfContinuity_nonneg f δ) hδ.le)
    linarith [show ω * L 1 y + (ω / δ) * Real.sqrt (L 1 y * L (d ^ 2) y) =
      (L 1 y + δ⁻¹ * Real.sqrt (L 1 y * L (d ^ 2) y)) * ω by ring]
  rw [show L f y - f x = f x * (L 1 y - 1) + L (f - f x • 1) y by
    rw [map_sub, map_smul]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add le_rfl hrem)

private lemma schurerKantorovichPosMap_apply_centralSq (n q : ℕ) {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) (u : Set.Icc (0 : ℝ) 1) :
    schurerKantorovichPosMap n q lam rho hlam hrho
        ((ContinuousMap.restrict (Set.Icc (0 : ℝ) (1 + (q : ℝ))) (.id ℝ) - .const _ (u : ℝ)) ^ 2)
        u =
      schurerKantorovichOp n q lam rho (fun s ↦ (s - (u : ℝ)) ^ 2) (u : ℝ) := by
  let g : C(ℝ, ℝ) := ⟨fun s ↦ (s - (u : ℝ)) ^ 2, by fun_prop⟩
  rw [show (ContinuousMap.restrict (Set.Icc (0 : ℝ) (1 + (q : ℝ))) (.id ℝ) - .const _ (u : ℝ)) ^ 2
    = g.restrict (Set.Icc (0 : ℝ) (1 + (q : ℝ))) by ext t; simp [g],
    schurerKantorovichPosMap_restrict]
  rfl

private lemma tendsto_const_div_nat_add_one (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

private lemma abs_linear_div_sq_le (a b : ℝ) (n : ℕ) :
    |a * (n : ℝ) + b| / ((n : ℝ) + 1) ^ 2 ≤ (|a| + |b|) / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : |a * (n : ℝ) + b| ≤ |a| * (n : ℝ) + |b| := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using abs_add_le (a * (n : ℝ)) b
  have hnum : |a * (n : ℝ) + b| ≤ (|a| + |b|) * ((n : ℝ) + 1) := by
    nlinarith [abs_nonneg a, abs_nonneg b, Nat.cast_nonneg (α := ℝ) n]
  exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq
    (by rw [sq, mul_div_mul_right _ _ hn1.ne'])

private lemma tendstoUniformlyOn_of_le_div {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ n ≥ 2, ∀ u ∈ Set.Icc (0 : ℝ) 1, |F n u - g u| ≤ C / ((n : ℝ) + 1)) :
    TendstoUniformlyOn F g atTop (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_const_div_nat_add_one C)) ε hε
  refine Filter.eventually_atTop.mpr ⟨max 2 N, fun n hn u hu ↦ ?_⟩
  have hlt := hN n ((le_max_right 2 N).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC (by positivity))] at hlt
  rw [Real.dist_eq, abs_sub_comm]
  exact (hF n ((le_max_left 2 N).trans hn) u hu).trans_lt hlt

private lemma abs_schurerKantorovichOp_e1_sub_le {n q : ℕ} (hN : 2 ≤ n + q) {rho : ℝ}
    (hrho : 0 < rho) (lam : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |schurerKantorovichOp n q lam rho (fun s ↦ s) u - u| ≤
      (|(q : ℝ) - 1| + 1 / (rho + 1)) / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr1 : 0 < rho + 1 := by linarith
  rw [schurerKantorovichOp_e1 hN hrho lam u,
    show (((n : ℝ) + q) / ((n : ℝ) + 1)) * u + 1 / ((rho + 1) * ((n : ℝ) + 1)) - u =
      (((q : ℝ) - 1) * u + 1 / (rho + 1)) / ((n : ℝ) + 1) by field_simp [hn1.ne', hr1.ne']; ring,
    abs_div, abs_of_pos hn1]
  refine div_le_div_of_nonneg_right ?_ hn1.le
  have h1 : |((q : ℝ) - 1) * u| ≤ |(q : ℝ) - 1| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)).trans_eq (mul_one _)
  have h2 : |1 / (rho + 1)| = 1 / (rho + 1) := abs_of_pos (by positivity)
  linarith [abs_add_le (((q : ℝ) - 1) * u) (1 / (rho + 1))]

private lemma abs_schurerKantorovichOp_e2_sub_le {n q : ℕ} (hN : 2 ≤ n + q) {rho : ℝ}
    (hrho : 0 < rho) (lam : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |schurerKantorovichOp n q lam rho (fun s ↦ s ^ 2) u - u ^ 2| ≤
      (|2 * (q : ℝ) - 3| + |(q : ℝ) ^ 2 - (q : ℝ) - 1 - 2 * (1 - lam)| +
        |1 + 2 / (rho + 1)| + |(q : ℝ) + 2 * (1 - lam) + 2 * (q : ℝ) / (rho + 1)| +
        1 / (2 * rho + 1)) / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr1 : 0 < rho + 1 := by linarith
  have hr2 : 0 < 2 * rho + 1 := by linarith
  rw [schurerKantorovichOp_e2 hN hrho lam u]
  set a₂ : ℝ := 2 * (q : ℝ) - 3
  set b₂ : ℝ := (q : ℝ) ^ 2 - (q : ℝ) - 1 - 2 * (1 - lam)
  set a₁ : ℝ := 1 + 2 / (rho + 1)
  set b₁ : ℝ := (q : ℝ) + 2 * (1 - lam) + 2 * (q : ℝ) / (rho + 1)
  rw [show (((n : ℝ) + q) ^ 2 - ((n : ℝ) + q) - 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 * u ^ 2 +
      ((((n : ℝ) + q) + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 +
        2 * ((n : ℝ) + q) / ((rho + 1) * ((n : ℝ) + 1) ^ 2)) * u +
      1 / ((2 * rho + 1) * ((n : ℝ) + 1) ^ 2) - u ^ 2 =
    (a₂ * (n : ℝ) + b₂) / ((n : ℝ) + 1) ^ 2 * u ^ 2 +
      (a₁ * (n : ℝ) + b₁) / ((n : ℝ) + 1) ^ 2 * u +
      1 / ((2 * rho + 1) * ((n : ℝ) + 1) ^ 2) by
    dsimp only [a₂, b₂, a₁, b₁]; field_simp [hn1.ne', hr1.ne', hr2.ne']; ring]
  have ht1 : |(a₂ * (n : ℝ) + b₂) / ((n : ℝ) + 1) ^ 2 * u ^ 2| ≤
      (|a₂| + |b₂|) / ((n : ℝ) + 1) := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1)), abs_of_nonneg (sq_nonneg u)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [hu.1, hu.2])
      (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans
      ((mul_one _).trans_le (abs_linear_div_sq_le a₂ b₂ n))
  have ht2 : |(a₁ * (n : ℝ) + b₁) / ((n : ℝ) + 1) ^ 2 * u| ≤
      (|a₁| + |b₁|) / ((n : ℝ) + 1) := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1)), abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_left hu.2 (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans
      ((mul_one _).trans_le (abs_linear_div_sq_le a₁ b₁ n))
  have ht3 : |1 / ((2 * rho + 1) * ((n : ℝ) + 1) ^ 2)| ≤ (1 / (2 * rho + 1)) / ((n : ℝ) + 1) := by
    rw [abs_of_pos (by positivity), div_div]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hr2.le)
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by linarith [show (|a₂| + |b₂| + |a₁| + |b₁| + 1 / (2 * rho + 1)) / ((n : ℝ) + 1) =
      (|a₂| + |b₂|) / ((n : ℝ) + 1) + (|a₁| + |b₁|) / ((n : ℝ) + 1) +
        (1 / (2 * rho + 1)) / ((n : ℝ) + 1) by ring])

private lemma tendsto_centralMoment_two_bound (q : ℕ) :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ) + q + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) / ((n : ℝ) + 1) ^ 2)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
    (tendsto_const_div_nat_add_one ((1 / 4 : ℝ) + (((q : ℝ) + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1)))
  have h1 := abs_linear_div_sq_le (1 / 4 : ℝ) (((q : ℝ) + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) n
  have hp1 : 0 ≤ (1 / 4 : ℝ) * (n : ℝ) + (((q : ℝ) + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) := by
    positivity
  rw [abs_of_nonneg hp1, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
    abs_of_nonneg (by positivity : 0 ≤ ((q : ℝ) + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1)] at h1
  rwa [show (((n : ℝ) + q + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) =
    (1 / 4 : ℝ) * (n : ℝ) + (((q : ℝ) + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) by ring]

/-! ### Modulus of Continuity, Shisha–Mond Bounds, and Uniform Convergence -/

/-- Quadratic modulus-of-continuity inequality for continuous functions on $[0, 1 + q]$:
$|g(r_1) - g(r_2)| \le (1 + (r_1 - r_2)^2 / \delta^2)\, \omega(g; \delta)$ for $\delta > 0$. -/
theorem modulus_quad_ineq (q : ℕ) (g : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ))
    (r₁ r₂ : Set.Icc (0 : ℝ) (1 + (q : ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    |g r₁ - g r₂| ≤
      (1 + ((r₁ : ℝ) - r₂) ^ 2 / δ ^ 2) * Metric.modulusOfContinuity g δ := by
  have hq : (0 : ℝ) ≤ 1 + (q : ℝ) := by positivity
  simpa [Real.norm_eq_abs, sq_abs, Set.projIcc_of_mem hq r₁.2, Set.projIcc_of_mem hq r₂.2,
    ← extend_Icc_modulus_eq g hq δ] using
    Metric.norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn
      (convex_Icc (0 : ℝ) (1 + (q : ℝ))) (isBounded_extend_Icc g hq) r₁.2 r₂.2 hδ

/-- General Shisha–Mond quantitative estimate for a positive linear operator
$L : C([a, b], \mathbb{R}) \to_{\mathrm{p}} ([a, b] \to \mathbb{R})$. -/
theorem shishaMond_positiveLinearMap {a b : ℝ}
    (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] (Set.Icc a b → ℝ))
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    |L f x - f x| ≤ |f x| * |L 1 x - 1| +
      (L 1 x + δ⁻¹ * Real.sqrt (L 1 x *
        L ((ContinuousMap.restrict (Set.Icc a b) (.id ℝ) - .const _ (x : ℝ)) ^ 2) x)) *
      Metric.modulusOfContinuity f δ :=
  shishaMond_general L f x x hδ

/-- Subset-target Shisha–Mond quantitative estimate for a positive linear operator
$L : C([a, b], \mathbb{R}) \to_{\mathrm{p}} C([c, d], \mathbb{R})$ with
$[c, d] \subseteq [a, b]$. -/
theorem shishaMond_positiveLinearMap_subset {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc c d, ℝ))
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc c d) {δ : ℝ} (hδ : 0 < δ) :
    |L f x - f ⟨x.1, hac.trans x.2.1, x.2.2.trans hdb⟩| ≤
      |f ⟨x.1, hac.trans x.2.1, x.2.2.trans hdb⟩| * |L 1 x - 1| +
        (L 1 x + δ⁻¹ * Real.sqrt (L 1 x *
          L ((ContinuousMap.restrict (Set.Icc a b) (.id ℝ) - .const _ (x : ℝ)) ^ 2) x)) *
        Metric.modulusOfContinuity f δ :=
  shishaMond_general
    { toFun := fun g ↦ L g
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      monotone' := fun _ _ h y ↦ L.monotone h y }
    f ⟨x.1, hac.trans x.2.1, x.2.2.trans hdb⟩ x hδ

/-- Quantitative $2\omega$-rate for $K_{n,q,\lambda}^\rho$ on $[0, 1]$ with step
$\delta = \sqrt{K_{n,q,\lambda}^\rho((s - u)^2; u)}$. -/
theorem schurerKantorovichPosMap_error_le_two_modulus {n q : ℕ} (hN : 2 ≤ n + q)
    {lam rho : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) (u : Set.Icc (0 : ℝ) 1) :
    |schurerKantorovichPosMap n q lam rho hlam hrho f u -
        f ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) q]⟩| ≤
      2 * Metric.modulusOfContinuity f
        (Real.sqrt (schurerKantorovichOp n q lam rho (fun s ↦ (s - (u : ℝ)) ^ 2) (u : ℝ))) := by
  have hδ : 0 < Real.sqrt
      (schurerKantorovichOp n q lam rho (fun s ↦ (s - (u : ℝ)) ^ 2) (u : ℝ)) :=
    Real.sqrt_pos.mpr (schurerKantorovichOp_centralMoment_two_pos hN hlam hrho u.2)
  have hsm := shishaMond_positiveLinearMap_subset (le_refl (0 : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) q])
    (schurerKantorovichPosMap n q lam rho hlam hrho) f u hδ
  rw [schurerKantorovichPosMap_one hN hlam hrho,
    schurerKantorovichPosMap_apply_centralSq n q hlam hrho u] at hsm
  simp only [ContinuousMap.one_apply, sub_self, abs_zero, mul_zero, zero_add, one_mul] at hsm
  exact hsm.trans_eq (by rw [inv_mul_cancel₀ hδ.ne']; norm_num)

/-- Uniform convergence of the zeroth Korovkin monomial $K_{n,q,\lambda}^\rho(e_0) \to 1$
on $[0, 1]$. -/
theorem tendsto_schurerKantorovichOp_e0 (q : ℕ) (lam rho : ℝ) :
    TendstoUniformlyOn (fun n u ↦ schurerKantorovichOp n q lam rho (fun _ ↦ 1) u)
      (fun _ ↦ 1) atTop (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε ↦ Filter.eventually_atTop.mpr ⟨2, fun n hn u _ ↦ by
    rw [schurerKantorovichOp_e0 (by omega : 2 ≤ n + q) lam rho u, dist_self]; exact hε⟩

/-- Uniform convergence of the first Korovkin monomial $K_{n,q,\lambda}^\rho(e_1) \to e_1$
on $[0, 1]$. -/
theorem tendsto_schurerKantorovichOp_e1 (q : ℕ) {rho : ℝ} (hrho : 0 < rho) (lam : ℝ) :
    TendstoUniformlyOn (fun n u ↦ schurerKantorovichOp n q lam rho (fun s ↦ s) u)
      (fun u ↦ u) atTop (Set.Icc (0 : ℝ) 1) :=
  tendstoUniformlyOn_of_le_div (by positivity) fun n hn _ hu ↦
    abs_schurerKantorovichOp_e1_sub_le (n := n) (by omega) hrho lam hu

/-- Uniform convergence of the second Korovkin monomial $K_{n,q,\lambda}^\rho(e_2) \to e_2$
on $[0, 1]$. -/
theorem tendsto_schurerKantorovichOp_e2 (q : ℕ) {rho : ℝ} (hrho : 0 < rho) (lam : ℝ) :
    TendstoUniformlyOn (fun n u ↦ schurerKantorovichOp n q lam rho (fun s ↦ s ^ 2) u)
      (fun u ↦ u ^ 2) atTop (Set.Icc (0 : ℝ) 1) :=
  tendstoUniformlyOn_of_le_div (by positivity) fun n hn _ hu ↦
    abs_schurerKantorovichOp_e2_sub_le (n := n) (by omega) hrho lam hu

/-- Uniform vanishing of the supremum of the second central moment over $u \in [0, 1]$ as
$n \to \infty$. -/
theorem tendsto_sup_centralMoment_two_zero (q : ℕ) {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) :
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun u : Set.Icc (0 : ℝ) 1 ↦
        schurerKantorovichOp n q lam rho (fun s ↦ (s - (u : ℝ)) ^ 2) (u : ℝ)))
      atTop (𝓝 0) :=
  squeeze_zero'
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ Real.sSup_nonneg fun _ ⟨u, hu⟩ ↦
      hu ▸ (schurerKantorovichOp_centralMoment_two_pos (n := n) (by omega) hlam hrho u.2).le⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ Real.sSup_le (fun _ ⟨u, hu⟩ ↦
      hu ▸ schurerKantorovichOp_centralMoment_two_le (n := n) (by omega) hlam hrho u.2)
      (by positivity)⟩)
    (tendsto_centralMoment_two_bound q)

/-- Uniform convergence of the bundled positive linear operators
$K_{n,q,\lambda}^\rho(f) \to f|_{[0, 1]}$ in $C([0, 1], \mathbb{R})$ for every
$f \in C([0, 1 + q], \mathbb{R})$, $\lambda \in [0, 1]$, and $\rho > 0$. -/
theorem tendsto_schurerKantorovichPosMap (q : ℕ) {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) :
    Tendsto (fun n : ℕ ↦ schurerKantorovichPosMap n q lam rho hlam hrho f) atTop
      (𝓝 (f.comp ⟨fun u ↦ ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) q]⟩,
        by fun_prop⟩)) := by
  let M : ℕ → ℝ := fun n ↦
    (((n : ℝ) + q + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) / ((n : ℝ) + 1) ^ 2
  let δ : ℕ → ℝ := fun n ↦ Real.sqrt (M n)
  have hδ_lim : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ
      (by simpa [δ, M, Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_centralMoment_two_bound q))
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_pos.mpr (by dsimp [M]; positivity))
  have hω_lim : Tendsto (fun n ↦ 2 * Metric.modulusOfContinuity f (δ n)) atTop (𝓝 0) := by
    simpa using ((Metric.tendsto_modulusOfContinuity_of_compactSpace f).comp hδ_lim).const_mul 2
  have hbdd : Bornology.IsBounded (f '' Set.univ) :=
    (isCompact_univ.image f.continuous).isBounded
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (ContinuousMap.norm_le _ (mul_nonneg zero_le_two
      (Metric.modulusOfContinuity_nonneg f (δ n)))).mpr fun u ↦ ?_⟩) hω_lim
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have hstep := schurerKantorovichPosMap_error_le_two_modulus (n := n) (by omega) hlam hrho f u
  have hμ_le : Real.sqrt
      (schurerKantorovichOp n q lam rho (fun s ↦ (s - (u : ℝ)) ^ 2) (u : ℝ)) ≤ δ n :=
    Real.sqrt_le_sqrt
      (schurerKantorovichOp_centralMoment_two_le (n := n) (by omega) hlam hrho u.2)
  exact hstep.trans (mul_le_mul_of_nonneg_left
    (by rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuity_apply]
        exact Metric.modulusOfContinuityOn_mono hbdd hμ_le) zero_le_two)

/-- Uniform convergence of the raw operator $K_{n,q,\lambda}^\rho(f; u) \to f(u)$ on $[0, 1]$
for every function continuous on $[0, 1 + q]$. -/
theorem tendstoUniformlyOn_schurerKantorovichOp (q : ℕ) {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) (1 + (q : ℝ)))) :
    TendstoUniformlyOn (fun n u ↦ schurerKantorovichOp n q lam rho f u) f
      atTop (Set.Icc (0 : ℝ) 1) := by
  let fC : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ) :=
    ⟨fun x ↦ f x, hf.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fC.comp ⟨fun u ↦ ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) q]⟩, by fun_prop⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_schurerKantorovichPosMap q hlam hrho fC))) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn u hu ↦ ?_⟩
  have hnorm : ‖schurerKantorovichPosMap n q lam rho hlam hrho fC - g‖ < ε := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hcongr : schurerKantorovichPosMap n q lam rho hlam hrho fC ⟨u, hu⟩ =
      schurerKantorovichOp n q lam rho f u := by
    rw [schurerKantorovichPosMap_apply]
    refine schurerKantorovichOp_congr_on hrho (fun x hx ↦ ?_) u
    simp [fC, Set.projIcc_of_mem (by positivity : (0 : ℝ) ≤ 1 + (q : ℝ)) hx]
  have hpt : |schurerKantorovichOp n q lam rho f u - f u| ≤
      ‖schurerKantorovichPosMap n q lam rho hlam hrho fC - g‖ := by
    simpa [hcongr, g, fC, Real.norm_eq_abs] using
      (schurerKantorovichPosMap n q lam rho hlam hrho fC - g).norm_coe_le_norm ⟨u, hu⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact hpt.trans_lt hnorm

/-! ### Özarslan–Aktuğlu Lipschitz-Type Space and Pointwise Convergence -/

/-- Özarslan–Aktuğlu Lipschitz-type space $\mathrm{Lip}_M^{k_1, k_2}(\gamma)$ on
$C([0, 1 + q], \mathbb{R})$. -/
def IsOzarslanLip (q : ℕ) (M k₁ k₂ γ : ℝ)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) : Prop :=
  ∀ (t u : Set.Icc (0 : ℝ) (1 + (q : ℝ))), 0 < (t : ℝ) → 0 < (u : ℝ) →
    |f t - f u| ≤
      M * |(t : ℝ) - u| ^ γ / ((t : ℝ) + k₁ * (u : ℝ) + k₂ * (u : ℝ) ^ 2) ^ (γ / 2)

/-- Characterization of membership in the Özarslan–Aktuğlu Lipschitz-type space. -/
@[simp]
lemma isOzarslanLip_iff (q : ℕ) (M k₁ k₂ γ : ℝ)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) :
    IsOzarslanLip q M k₁ k₂ γ f ↔
      ∀ (t u : Set.Icc (0 : ℝ) (1 + (q : ℝ))), 0 < (t : ℝ) → 0 < (u : ℝ) →
        |f t - f u| ≤
          M * |(t : ℝ) - u| ^ γ / ((t : ℝ) + k₁ * (u : ℝ) + k₂ * (u : ℝ) ^ 2) ^ (γ / 2) := by
  unfold IsOzarslanLip; rfl

/-- Non-vacuity witness: the identity function on $[0, 1 + q]$ belongs to
$\mathrm{Lip}_M^{1, 1}(1)$ with $M = \sqrt{3 + 4q + q^2}$. -/
theorem isOzarslanLip_id_witness (q : ℕ) :
    IsOzarslanLip q (Real.sqrt (3 + 4 * (q : ℝ) + (q : ℝ) ^ 2)) 1 1 1
      (ContinuousMap.restrict (Set.Icc (0 : ℝ) (1 + (q : ℝ))) (.id ℝ)) := by
  rw [isOzarslanLip_iff]
  intro t u ht hu
  simp only [ContinuousMap.restrict_apply, ContinuousMap.id_apply, one_mul, Real.rpow_one]
  have hden_pos : 0 < (t : ℝ) + (u : ℝ) + (u : ℝ) ^ 2 := by positivity
  have hu2 : (u : ℝ) ^ 2 ≤ 1 + 2 * (q : ℝ) + (q : ℝ) ^ 2 := by nlinarith [hu.le, u.2.2]
  have hden_le : (t : ℝ) + (u : ℝ) + (u : ℝ) ^ 2 ≤ 3 + 4 * (q : ℝ) + (q : ℝ) ^ 2 := by
    linarith [t.2.2, u.2.2]
  rw [← Real.sqrt_eq_rpow, le_div_iff₀ (Real.sqrt_pos.mpr hden_pos), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hden_le) (abs_nonneg _)

/-- General Hölder / power-mean inequality for a normalized positive linear operator
$L : C(X, \mathbb{R}) \to_{\mathrm{p}} C(Y, \mathbb{R})$ with $L(1)(y) = 1$ and $p > 1$:
$L(g)(y) \le (L(g^p)(y))^{1/p}$ for nonnegative $g \in C(X, \mathbb{R})$. -/
theorem positiveLinearMap_rpow_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) (y : Y) (h1 : L 1 y = 1)
    (g : C(X, ℝ)) (hg : ∀ x, 0 ≤ g x) {p : ℝ} (hp : 1 < p) :
    L g y ≤ (L ⟨fun x ↦ (g x) ^ p,
      (continuous_iff_continuousAt.mpr fun r ↦
        Real.continuousAt_rpow_const r p (Or.inr (by linarith))).comp g.continuous⟩ y) ^
      (1 / p) := by
  have hp0 : 0 < p := by linarith
  let gp : C(X, ℝ) := ⟨fun x ↦ (g x) ^ p,
    (continuous_iff_continuousAt.mpr fun r ↦
      Real.continuousAt_rpow_const r p (Or.inr hp0.le)).comp g.continuous⟩
  have hA_nonneg : 0 ≤ L gp y :=
    L.map_nonneg (ContinuousMap.le_def.mpr fun x ↦ Real.rpow_nonneg (hg x) p) y
  have hyoung : ∀ t : ℝ, 0 < t →
      L g y ≤ (t / (p * t ^ p)) * L gp y + (1 - 1 / p) * t := fun t ht ↦ by
    have hpt : g ≤ (t / (p * t ^ p)) • gp + ((1 - 1 / p) * t) • (1 : C(X, ℝ)) :=
      ContinuousMap.le_def.mpr fun x ↦ by
        have hw₁ : 0 ≤ 1 / p := by positivity
        have hw₂ : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
        have ha : 0 ≤ (g x / t) ^ p := Real.rpow_nonneg (div_nonneg (hg x) ht.le) p
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ ha zero_le_one (by ring)
        rw [Real.one_rpow, mul_one, ← Real.rpow_mul (div_nonneg (hg x) ht.le),
          mul_one_div_cancel hp0.ne', Real.rpow_one, Real.div_rpow (hg x) ht.le p] at hgm
        have hmul := mul_le_mul_of_nonneg_right hgm ht.le
        rw [div_mul_cancel₀ _ ht.ne'] at hmul
        change g x ≤ (t / (p * t ^ p)) * (g x) ^ p + ((1 - 1 / p) * t) * 1
        linarith [show (1 / p * ((g x) ^ p / t ^ p) + (1 - 1 / p) * 1) * t =
          (t / (p * t ^ p)) * (g x) ^ p + ((1 - 1 / p) * t) * 1 by ring]
    have hmon : L g y ≤ L ((t / (p * t ^ p)) • gp + ((1 - 1 / p) * t) • (1 : C(X, ℝ))) y :=
      L.monotone hpt y
    rw [map_add, map_smul, map_smul] at hmon
    simpa [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, h1] using hmon
  rcases hA_nonneg.eq_or_lt with hA0 | hApos
  · rw [← hA0, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)]
    by_contra hlt; push Not at hlt
    have h1p : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
    have hb := hyoung (L g y / (2 * (1 - 1 / p))) (by positivity)
    rw [← hA0, mul_zero, zero_add] at hb
    linarith [show (1 - 1 / p) * (L g y / (2 * (1 - 1 / p))) = L g y / 2 by field_simp [h1p.ne']]
  · let t : ℝ := (L gp y) ^ (1 / p)
    have htp : t ^ p = L gp y := by
      dsimp [t]; rw [← Real.rpow_mul hApos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hb := hyoung t (Real.rpow_pos_of_pos hApos _)
    rw [htp] at hb
    exact hb.trans_eq (by field_simp [hp0.ne', hApos.ne']; ring)

private lemma ozarslanLip_extend_zero {q : ℕ} {M k₁ k₂ γ : ℝ} (hM : 0 ≤ M) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hγ0 : 0 < γ) {f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)}
    (hf : IsOzarslanLip q M k₁ k₂ γ f) (u : Set.Icc (0 : ℝ) 1) (hu : 0 < (u : ℝ))
    (t : Set.Icc (0 : ℝ) (1 + (q : ℝ))) :
    |f t - f ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) q]⟩| ≤
      M * |(t : ℝ) - u| ^ γ / (k₁ * (u : ℝ) + k₂ * (u : ℝ) ^ 2) ^ (γ / 2) := by
  let u' : Set.Icc (0 : ℝ) (1 + (q : ℝ)) :=
    ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) q]⟩
  let D : ℝ := k₁ * (u : ℝ) + k₂ * (u : ℝ) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hpos : ∀ s : Set.Icc (0 : ℝ) (1 + (q : ℝ)), 0 < (s : ℝ) →
      |f s - f u'| ≤ M * |(s : ℝ) - u| ^ γ / D ^ (γ / 2) := fun s hs ↦ by
    have h1 : |f s - f u'| ≤ M * |(s : ℝ) - u| ^ γ / ((s : ℝ) + D) ^ (γ / 2) := by
      simpa [u', D, add_assoc] using hf s u' hs hu
    exact h1.trans (div_le_div_of_nonneg_left
      (mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) γ)) (Real.rpow_pos_of_pos hD _)
      (Real.rpow_le_rpow hD.le (by linarith) (by positivity)))
  rcases t.2.1.eq_or_lt with ht0 | htpos
  · let seq : ℕ → Set.Icc (0 : ℝ) (1 + (q : ℝ)) := fun k ↦
      ⟨1 / ((k : ℝ) + 1), by positivity, by
        have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith [Nat.cast_nonneg (α := ℝ) q]⟩
    have hseq : Tendsto seq atTop (𝓝 t) := by
      rw [tendsto_subtype_rng]; simpa [seq, ← ht0] using tendsto_const_div_nat_add_one 1
    have hc : Continuous (fun r : ℝ ↦ r ^ γ) :=
      continuous_iff_continuousAt.mpr fun r ↦ Real.continuousAt_rpow_const r γ (Or.inr hγ0.le)
    have hrhs_c : Continuous (fun x : Set.Icc (0 : ℝ) (1 + (q : ℝ)) ↦
        M * |(x : ℝ) - u| ^ γ / D ^ (γ / 2)) :=
      (continuous_const.mul
        (hc.comp (continuous_abs.comp (continuous_subtype_val.sub continuous_const)))).div_const _
    exact le_of_tendsto_of_tendsto
      (((continuous_abs.comp (f.continuous.sub continuous_const)).tendsto t).comp hseq)
      ((hrhs_c.tendsto t).comp hseq)
      (Filter.Eventually.of_forall fun k ↦ hpos (seq k) (by dsimp [seq]; positivity))
  · exact hpos t htpos

/-- Pointwise approximation bound for $K_{n,q,\lambda}^\rho$ in the Özarslan–Aktuğlu
Lipschitz-type space $\mathrm{Lip}_M^{k_1, k_2}(\gamma)$ with $\gamma \in (0, 1]$. -/
theorem schurerKantorovichPosMap_ozarslanLip_bound {n q : ℕ} (hN : 2 ≤ n + q)
    {lam rho M k₁ k₂ γ : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (hM : 0 ≤ M) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) (hf : IsOzarslanLip q M k₁ k₂ γ f)
    (u : Set.Icc (0 : ℝ) 1) (hu : 0 < (u : ℝ)) :
    |schurerKantorovichPosMap n q lam rho hlam hrho f u -
        f ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) q]⟩| ≤
      M * (schurerKantorovichOp n q lam rho (fun s ↦ (s - (u : ℝ)) ^ 2) (u : ℝ) /
        (k₁ * (u : ℝ) + k₂ * (u : ℝ) ^ 2)) ^ (γ / 2) := by
  let u' : Set.Icc (0 : ℝ) (1 + (q : ℝ)) :=
    ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) q]⟩
  let D : ℝ := k₁ * (u : ℝ) + k₂ * (u : ℝ) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hγ0 : 0 < γ := hγ.1
  have hlip_all := ozarslanLip_extend_zero hM hk₁ hk₂ hγ0 hf u hu
  let L := schurerKantorovichPosMap n q lam rho hlam hrho
  have hL1 : L 1 u = 1 := by
    rw [show L 1 = 1 from schurerKantorovichPosMap_one hN hlam hrho]; rfl
  let d : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ) :=
    ContinuousMap.restrict (Set.Icc (0 : ℝ) (1 + (q : ℝ))) (.id ℝ) - .const _ (u : ℝ)
  have hLd2 : L (d ^ 2) u =
      schurerKantorovichOp n q lam rho (fun s ↦ (s - (u : ℝ)) ^ 2) (u : ℝ) :=
    schurerKantorovichPosMap_apply_centralSq n q hlam hrho u
  have hLd2_nn : 0 ≤ L (d ^ 2) u := by
    rw [hLd2]; exact (schurerKantorovichOp_centralMoment_two_pos hN hlam hrho u.2).le
  have habs_le : |L f u - f u'| ≤ L |f - f u' • 1| u := by
    rw [show L f u - f u' = L (f - f u' • 1) u by
      rw [map_sub, map_smul]; simp [ContinuousMap.sub_apply, ContinuousMap.smul_apply, hL1]]
    exact L.abs_apply_le_apply_abs _ u
  rcases hγ.2.eq_or_lt with hγ1 | hγlt
  · subst hγ1
    have hpt : |f - f u' • (1 : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ))| ≤
        (M / D ^ (1 / 2 : ℝ)) • |d| := ContinuousMap.le_def.mpr fun t ↦ by
      have ht := hlip_all t; rw [Real.rpow_one] at ht
      change |f t - f u' * 1| ≤ M / D ^ (1 / 2 : ℝ) * |(t : ℝ) - u|
      simpa [mul_div_right_comm] using ht
    have hmon : L |f - f u' • 1| u ≤ (M / D ^ (1 / 2 : ℝ)) * L |d| u := by
      have h : L |f - f u' • 1| u ≤ L ((M / D ^ (1 / 2 : ℝ)) • |d|) u := L.monotone hpt u
      rw [map_smul] at h; simpa [ContinuousMap.smul_apply, smul_eq_mul] using h
    have hcs : L |d| u ≤ (L (d ^ 2) u) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have hsq := L.apply_mul_sq_le |d| 1 u
      rwa [mul_one, show |d| ^ 2 = d ^ 2 by ext t; simp [sq_abs], one_pow, hL1, mul_one] at hsq
    refine (habs_le.trans (hmon.trans
      (mul_le_mul_of_nonneg_left hcs (by positivity)))).trans_eq ?_
    rw [← hLd2, Real.div_rpow hLd2_nn hD.le]; ring
  · have hp : 1 < 2 / γ := (one_lt_div hγ0).mpr (by linarith)
    have hp0 : 0 < 2 / γ := by positivity
    have hhold := positiveLinearMap_rpow_le L u hL1 |f - f u' • 1| (fun _ ↦ abs_nonneg _) hp
    rw [show 1 / (2 / γ) = γ / 2 by field_simp [hγ0.ne']] at hhold
    let gp : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ) :=
      ⟨fun x ↦ (|f - f u' • 1| x) ^ (2 / γ),
        (continuous_iff_continuousAt.mpr fun r ↦
          Real.continuousAt_rpow_const r (2 / γ) (Or.inr hp0.le)).comp
          (|f - f u' • 1|).continuous⟩
    have hgp_le : gp ≤ (M ^ (2 / γ) / D) • (d ^ 2) := ContinuousMap.le_def.mpr fun t ↦ by
      have hpow := Real.rpow_le_rpow (abs_nonneg _) (hlip_all t) hp0.le
      have hrhs : (M * |(t : ℝ) - u| ^ γ / D ^ (γ / 2)) ^ (2 / γ) =
          (M ^ (2 / γ) / D) * ((t : ℝ) - u) ^ 2 := by
        rw [Real.div_rpow (mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) γ))
            (Real.rpow_nonneg hD.le _) _,
          Real.mul_rpow hM (Real.rpow_nonneg (abs_nonneg _) γ),
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hD.le,
          show γ * (2 / γ) = (2 : ℝ) by field_simp [hγ0.ne'],
          show (γ / 2) * (2 / γ) = (1 : ℝ) by field_simp [hγ0.ne'],
          Real.rpow_one, Real.rpow_two, sq_abs]
        ring
      change |f t - f u' * 1| ^ (2 / γ) ≤ (M ^ (2 / γ) / D) * ((t : ℝ) - u) ^ 2
      rw [mul_one, ← hrhs]
      exact hpow
    have hLgp_nn : 0 ≤ L gp u :=
      L.map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) u
    have hLgp_le : L gp u ≤ M ^ (2 / γ) * (L (d ^ 2) u / D) := by
      have hmon : L gp u ≤ L ((M ^ (2 / γ) / D) • (d ^ 2)) u := L.monotone hgp_le u
      rw [map_smul] at hmon
      simpa [ContinuousMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc] using hmon
    have hrpow_le : (L gp u) ^ (γ / 2) ≤ M * (L (d ^ 2) u / D) ^ (γ / 2) := by
      refine (Real.rpow_le_rpow hLgp_nn hLgp_le (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hM _) (div_nonneg hLd2_nn hD.le),
        ← Real.rpow_mul hM, show (2 / γ) * (γ / 2) = 1 by field_simp [hγ0.ne'], Real.rpow_one]
    exact habs_le.trans (hhold.trans (hrpow_le.trans_eq (by rw [hLd2])))

/-! ### Weighted Spaces and Global Weighted-Norm Approximation -/

/-- Weighted supremum norm $\|f\|_{1 + u^2} = \sup_{u \in S} |f(u)| / (1 + u^2)$ on a set
$S \subseteq \mathbb{R}$. -/
noncomputable def weightedNorm (S : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun u ↦ |f u| / (1 + u ^ 2)) '' S)

/-- Definitional equation for `weightedNorm`. -/
lemma weightedNorm_def (S : Set ℝ) (f : ℝ → ℝ) :
    weightedNorm S f = sSup ((fun u ↦ |f u| / (1 + u ^ 2)) '' S) := by
  unfold weightedNorm; rfl

/-- Nonnegativity of `weightedNorm`. -/
theorem weightedNorm_nonneg (S : Set ℝ) (f : ℝ → ℝ) : 0 ≤ weightedNorm S f := by
  rw [weightedNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity

/-- Upper-bound principle for `weightedNorm`: if $|f(u)| / (1 + u^2) \le C$ on $S$ for $C \ge 0$,
then $\|f\|_{1 + u^2} \le C$. -/
theorem weightedNorm_le_of_forall_le {S : Set ℝ} {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ u ∈ S, |f u| / (1 + u ^ 2) ≤ C) : weightedNorm S f ≤ C := by
  rw [weightedNorm_def]
  exact Real.sSup_le (fun _ ⟨u, hu, h⟩ ↦ h ▸ hf u hu) hC

private lemma weightedNorm_le_of_abs_le {S : Set ℝ} {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ u ∈ S, |f u| ≤ C) : weightedNorm S f ≤ C :=
  weightedNorm_le_of_forall_le hC fun u hu ↦
    (div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg u])).trans (hf u hu)

private lemma tendsto_weightedNorm_of_le_div {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ n ≥ 2, ∀ u ∈ Set.Icc (0 : ℝ) 1, |F n u - g u| ≤ C / ((n : ℝ) + 1)) :
    Tendsto (fun n ↦ weightedNorm (Set.Icc (0 : ℝ) 1) (fun u ↦ F n u - g u)) atTop (𝓝 0) :=
  squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ weightedNorm_nonneg _ _)
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦
      weightedNorm_le_of_abs_le (div_nonneg hC (by positivity)) (hF n hn)⟩)
    (tendsto_const_div_nat_add_one C)

/-- Gadjiev weighted bounded space $B_{1 + u^2}(S)$ consisting of functions $f$ satisfying
$|f(u)| \le M (1 + u^2)$ on $S$ for some $M \ge 0$. -/
def InWeightedBoundedSpace (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ S, |f u| ≤ M * (1 + u ^ 2)

/-- Characterization of membership in `InWeightedBoundedSpace`. -/
@[simp]
lemma inWeightedBoundedSpace_iff (S : Set ℝ) (f : ℝ → ℝ) :
    InWeightedBoundedSpace S f ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ S, |f u| ≤ M * (1 + u ^ 2) := by
  unfold InWeightedBoundedSpace; rfl

/-- The operator $K_{n,q,\lambda}^\rho$ maps $C([0, 1 + q], \mathbb{R})$ into the weighted
bounded space $B_{1 + u^2}([0, 1])$. -/
theorem schurerKantorovichOp_mem_weightedBoundedSpace (n q : ℕ) {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) :
    InWeightedBoundedSpace (Set.Icc (0 : ℝ) 1) (fun u ↦
      schurerKantorovichOp n q lam rho
        (fun t ↦ f (Set.projIcc (0 : ℝ) (1 + (q : ℝ)) (by positivity) t)) u) :=
  ⟨‖schurerKantorovichPosMap n q lam rho hlam hrho f‖, norm_nonneg _, fun u hu ↦ by
    have h := (schurerKantorovichPosMap n q lam rho hlam hrho f).norm_coe_le_norm ⟨u, hu⟩
    rw [schurerKantorovichPosMap_apply, Real.norm_eq_abs] at h
    exact h.trans (le_mul_of_one_le_right (norm_nonneg _) (by nlinarith [sq_nonneg u]))⟩

/-- Weighted-norm convergence of the zeroth monomial on $[0, 1]$:
$\|K_{n,q,\lambda}^\rho(e_0) - 1\|_{1 + u^2} \to 0$. -/
theorem tendsto_weightedNorm_e0 (q : ℕ) (lam rho : ℝ) :
    Tendsto (fun n : ℕ ↦
      weightedNorm (Set.Icc (0 : ℝ) 1)
        (fun u ↦ schurerKantorovichOp n q lam rho (fun _ ↦ 1) u - 1))
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  symm
  refine le_antisymm (weightedNorm_le_of_abs_le le_rfl fun u _ ↦ ?_) (weightedNorm_nonneg _ _)
  rw [schurerKantorovichOp_e0 (by omega : 2 ≤ n + q) lam rho u, sub_self, abs_zero]

/-- Weighted-norm convergence of the first monomial on $[0, 1]$:
$\|K_{n,q,\lambda}^\rho(e_1) - e_1\|_{1 + u^2} \to 0$. -/
theorem tendsto_weightedNorm_e1 (q : ℕ) {rho : ℝ} (hrho : 0 < rho) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦
      weightedNorm (Set.Icc (0 : ℝ) 1)
        (fun u ↦ schurerKantorovichOp n q lam rho (fun s ↦ s) u - u))
      atTop (𝓝 0) :=
  tendsto_weightedNorm_of_le_div (by positivity) fun n hn _ hu ↦
    abs_schurerKantorovichOp_e1_sub_le (n := n) (by omega) hrho lam hu

/-- Weighted-norm convergence of the second monomial on $[0, 1]$:
$\|K_{n,q,\lambda}^\rho(e_2) - e_2\|_{1 + u^2} \to 0$. -/
theorem tendsto_weightedNorm_e2 (q : ℕ) {rho : ℝ} (hrho : 0 < rho) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦
      weightedNorm (Set.Icc (0 : ℝ) 1)
        (fun u ↦ schurerKantorovichOp n q lam rho (fun s ↦ s ^ 2) u - u ^ 2))
      atTop (𝓝 0) :=
  tendsto_weightedNorm_of_le_div (by positivity) fun n hn _ hu ↦
    abs_schurerKantorovichOp_e2_sub_le (n := n) (by omega) hrho lam hu

/-- Global weighted-norm convergence on $[0, 1]$ for $K_{n,q,\lambda}^\rho$ applied to any
$f \in C([0, 1 + q], \mathbb{R})$ with $\lambda \in [0, 1]$ and $\rho > 0$. -/
theorem tendsto_weightedNorm_schurerKantorovichPosMap (q : ℕ) {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) :
    Tendsto (fun n : ℕ ↦
      weightedNorm (Set.Icc (0 : ℝ) 1) (fun u ↦
        schurerKantorovichOp n q lam rho
          (fun t ↦ f (Set.projIcc (0 : ℝ) (1 + (q : ℝ)) (by positivity) t)) u -
          f (Set.projIcc (0 : ℝ) (1 + (q : ℝ)) (by positivity) u)))
      atTop (𝓝 0) := by
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    f.comp ⟨fun u ↦ ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) q]⟩, by fun_prop⟩
  refine squeeze_zero (fun _ ↦ weightedNorm_nonneg _ _) (fun n ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_schurerKantorovichPosMap q hlam hrho f))
  refine weightedNorm_le_of_abs_le (norm_nonneg _) fun u hu ↦ ?_
  have hmem : u ∈ Set.Icc (0 : ℝ) (1 + (q : ℝ)) :=
    ⟨hu.1, by linarith [hu.2, Nat.cast_nonneg (α := ℝ) q]⟩
  simpa [schurerKantorovichPosMap_apply, g,
    Set.projIcc_of_mem (by positivity : (0 : ℝ) ≤ 1 + (q : ℝ)) hmem, Real.norm_eq_abs] using
    (schurerKantorovichPosMap n q lam rho hlam hrho f - g).norm_coe_le_norm ⟨u, hu⟩

/-! ### Numerical Example: Cubic Polynomial Convergence and Exact Endpoint Certification -/

/-- Test cubic polynomial $f(y) = y^3 - 5y^2 + 6y + 2$ on $[0, 6]$. -/
def exampleUnivariatePoly : C(Set.Icc (0 : ℝ) (1 + (5 : ℕ)), ℝ) :=
  ⟨fun y ↦ (y : ℝ) ^ 3 - 5 * (y : ℝ) ^ 2 + 6 * (y : ℝ) + 2, by fun_prop⟩

/-- Pointwise evaluation of `exampleUnivariatePoly`. -/
theorem exampleUnivariatePoly_apply (y : Set.Icc (0 : ℝ) (1 + (5 : ℕ))) :
    exampleUnivariatePoly y = (y : ℝ) ^ 3 - 5 * (y : ℝ) ^ 2 + 6 * (y : ℝ) + 2 := by
  unfold exampleUnivariatePoly; rfl

/-- Uniform convergence of $K_{n, 5, 1/2}^{1/10}$ on $[0, 1]$ for the test cubic polynomial. -/
theorem tendsto_exampleUnivariatePoly :
    Tendsto (fun n : ℕ ↦ schurerKantorovichPosMap n 5 (1 / 2) (1 / 10) (by norm_num) (by norm_num)
      exampleUnivariatePoly) atTop (𝓝 (exampleUnivariatePoly.comp
        ⟨fun u ↦ ⟨u.1, u.2.1, by linarith [u.2.2, Nat.cast_nonneg (α := ℝ) 5]⟩, by fun_prop⟩)) :=
  tendsto_schurerKantorovichPosMap 5 (by norm_num) (by norm_num) exampleUnivariatePoly

/-- Exact rational error value of $K_{20, 5, 1/2}^{1/10}(f; 1) - f(1) = -437431 / 1324323$ for
$f(y) = y^3 - 5y^2 + 6y + 2$. -/
theorem exampleUnivariatePoly_error_at_one_n20 :
    schurerKantorovichOp 20 5 (1 / 2) (1 / 10) (fun y ↦ y ^ 3 - 5 * y ^ 2 + 6 * y + 2) 1 -
      ((1 : ℝ) ^ 3 - 5 * (1 : ℝ) ^ 2 + 6 * (1 : ℝ) + 2) = -437431 / 1324323 := by
  rw [schurerKantorovichOp_at_one (by omega : 2 ≤ 20 + 5)]
  let a : ℝ := 25 / 21; let b : ℝ := 1 / 21
  let c₀ : ℝ := a ^ 3 - 5 * a ^ 2 + 6 * a + 2; let c₁ : ℝ := (3 * a ^ 2 - 10 * a + 6) * b
  let c₂ : ℝ := (3 * a - 5) * b ^ 2; let c₃ : ℝ := b ^ 3
  have hI : ∀ r : ℝ, 0 ≤ r → IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume 0 1 := fun r hr ↦ by
    have hc : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc 0 1) := fun t _ ↦
      (Real.continuousAt_rpow_const t r (Or.inr hr)).continuousWithinAt
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have h1 := hI (1 / 10) (by norm_num); have h2 := hI (2 / 10) (by norm_num)
  have h3 := hI (3 / 10) (by norm_num)
  have hexpand : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ((((20 + 5 : ℕ) : ℝ) + t ^ (1 / 10 : ℝ)) / (((20 : ℕ) : ℝ) + 1)) ^ 3 -
        5 * ((((20 + 5 : ℕ) : ℝ) + t ^ (1 / 10 : ℝ)) / (((20 : ℕ) : ℝ) + 1)) ^ 2 +
        6 * ((((20 + 5 : ℕ) : ℝ) + t ^ (1 / 10 : ℝ)) / (((20 : ℕ) : ℝ) + 1)) + 2 =
      c₀ + c₁ * t ^ (1 / 10 : ℝ) + c₂ * t ^ (2 / 10 : ℝ) + c₃ * t ^ (3 / 10 : ℝ) := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have hsq : (t ^ (1 / 10 : ℝ)) ^ 2 = t ^ (2 / 10 : ℝ) := by
      rw [← Real.rpow_natCast (t ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul ht.1]; norm_num
    have hcu : (t ^ (1 / 10 : ℝ)) ^ 3 = t ^ (3 / 10 : ℝ) := by
      rw [← Real.rpow_natCast (t ^ (1 / 10 : ℝ)) 3, ← Real.rpow_mul ht.1]; norm_num
    rw [show (((20 + 5 : ℕ) : ℝ) + t ^ (1 / 10 : ℝ)) / (((20 : ℕ) : ℝ) + 1) =
      a + b * t ^ (1 / 10 : ℝ) by dsimp only [a, b]; push_cast; ring]
    dsimp only [c₀, c₁, c₂, c₃]; linear_combination b ^ 3 * hcu + (3 * a - 5) * b ^ 2 * hsq
  rw [intervalIntegral.integral_congr hexpand,
    intervalIntegral.integral_add
      ((intervalIntegrable_const.add (h1.const_mul c₁)).add (h2.const_mul c₂)) (h3.const_mul c₃),
    intervalIntegral.integral_add
      (intervalIntegrable_const.add (h1.const_mul c₁)) (h2.const_mul c₂),
    intervalIntegral.integral_add intervalIntegrable_const (h1.const_mul c₁),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_unit (by norm_num),
    integral_rpow_unit (by norm_num), integral_rpow_unit (by norm_num)]
  dsimp only [c₀, c₁, c₂, c₃, a, b]; norm_num

/-- Certification of the numerical error entry $E_{20, 1/2}^{1/10}(f; 1) \approx 0.3303053711$
within $10^{-9}$ for $f(y) = y^3 - 5y^2 + 6y + 2$. -/
theorem exampleUnivariatePoly_table1_x1_n20 :
    |(|schurerKantorovichOp 20 5 (1 / 2) (1 / 10) (fun y ↦ y ^ 3 - 5 * y ^ 2 + 6 * y + 2) 1 -
      ((1 : ℝ) ^ 3 - 5 * (1 : ℝ) ^ 2 + 6 * (1 : ℝ) + 2)|) - 0.3303053711| < 1e-9 := by
  rw [exampleUnivariatePoly_error_at_one_n20]; norm_num

end Papers.arxiv_2208_12740
