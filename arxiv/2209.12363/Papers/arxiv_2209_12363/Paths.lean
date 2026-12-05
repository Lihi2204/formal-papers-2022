module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Equilibria in
   Electrochemistry and Maximal Rates of Reaction", arXiv:2209.12363,
   https://arxiv.org/abs/2209.12363. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2209_12363.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Reaction Paths, Dynamic Equilibrium, and Path Existence

Lemmas `\label{implies}`,
fixed-solvent non-vanishing, and `\label{rates}` helpers
(`inner_unit_abs_le_norm`, `inner_unit_abs_eq_norm_iff`, `inner_unit_eq_norm_iff`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2209_12363

variable {ι : Type*}

private lemma derivWithin_eq_zero_of_const {g : ℝ → ℝ} {c : ℝ}
    (hconst : ∀ s ∈ Icc (0 : ℝ) 1, g s = c) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin g (Icc 0 1) t = 0 := by rw [derivWithin_congr hconst (hconst t ht)]; exact
      (hasDerivWithinAt_const t (Icc 0 1) c).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

-- ## Section 1: Cauchy--Schwarz Log-Derivative Inequality

private lemma isOpen_linear_pos [Finite ι] (a ν : ι → ℝ) :
    IsOpen {x : ℝ | ∀ i, 0 < a i + x * ν i} := by
  rw [show {x : ℝ | ∀ i, 0 < a i + x * ν i} = ⋂ i : ι, {x : ℝ | 0 < a i + x * ν i} by ext; simp]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)

private lemma convex_linear_pos (a ν : ι → ℝ) :
    Convex ℝ {x : ℝ | ∀ i, 0 < a i + x * ν i} := fun x hx y hy u v hu hv huv i ↦ by
  rw [show a i + (u • x + v • y) * ν i = u * (a i + x * ν i) + v * (a i + y * ν i) by
    simp only [smul_eq_mul]; linear_combination -(a i) * huv]
  exact (eq_or_lt_of_le hu).elim (fun h ↦ by subst h; simp_all [hy i])
    fun hu0 ↦ add_pos_of_pos_of_nonneg (mul_pos hu0 (hx i)) (mul_nonneg hv (hy i).le)

private lemma log_activityQuotient_moleFraction [Fintype ι] [Nonempty ι] {n : ι → ℝ}
    (hn : ∀ i, 0 < n i) (ν : ι → ℝ) : Real.log (activityQuotient (moleFraction n) ν) =
      (∑ i : ι, ν i * Real.log (n i)) - (∑ i : ι, ν i) * Real.log (∑ i : ι, n i) := by
  rw [log_activityQuotient (moleFraction_pos hn) ν]
  have hN := (Finset.sum_pos (fun j _ ↦ hn j) Finset.univ_nonempty).ne'
  have ht (i) := Real.log_div (hn i).ne' hN
  simp_rw [moleFraction_def, moleCount_def, ht, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma hasDerivAt_sum_mul_log [Fintype ι] (a ν : ι → ℝ) {x : ℝ}
    (hpos : ∀ i, 0 < a i + x * ν i) : HasDerivAt (fun t ↦ ∑ i : ι, ν i * Real.log (a i + t * ν i))
      (∑ i : ι, ν i ^ 2 / (a i + x * ν i)) x :=
  HasDerivAt.fun_sum fun i _ ↦ by simpa [sq, mul_div_assoc] using
    ((((hasDerivAt_id x).mul_const (ν i)).const_add (a i)).log (hpos i).ne').const_mul (ν i)

/-- Cauchy--Schwarz inequality for reaction log-derivatives:
$\sum_i \nu_i^2 / n_i \ge (\sum_i \nu_i)^2 / \sum_i n_i$ when every $n_i > 0$. -/
theorem sum_sq_div_sub_sq_sum_div_nonneg [Fintype ι] {n : ι → ℝ} (hn : ∀ i, 0 < n i)
    (ν : ι → ℝ) : 0 ≤ (∑ i : ι, ν i ^ 2 / n i) - (∑ i : ι, ν i) ^ 2 / (∑ i : ι, n i) := by
  by_cases hne : Nonempty ι
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ν i / √(n i)) (fun i ↦ √(n i))
    simp only [div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hn _)), div_pow,
      Real.sq_sqrt (hn _).le] at hcs; exact sub_nonneg.mpr
      ((div_le_iff₀ (Finset.sum_pos (fun i _ ↦ hn i) Finset.univ_nonempty)).mpr hcs)
  · simp [not_nonempty_iff.mp hne]

/-- Equality holds in `sum_sq_div_sub_sq_sum_div_nonneg` iff `ν` and `n` are proportional. -/
theorem sum_sq_div_sub_sq_sum_div_eq_zero_iff [Fintype ι] {n : ι → ℝ} (hn : ∀ i, 0 < n i)
    (ν : ι → ℝ) : (∑ i : ι, ν i ^ 2 / n i) - (∑ i : ι, ν i) ^ 2 / (∑ i : ι, n i) = 0 ↔
      ∀ i j : ι, ν i * n j = ν j * n i := by
  by_cases hne : Nonempty ι
  · have hsum_ne := (Finset.sum_pos (fun i _ ↦ hn i) Finset.univ_nonempty).ne'
    have hterm (i j : ι) : (ν i * n j - ν j * n i) ^ 2 / (n i * n j) =
        (ν i ^ 2 / n i) * n j - 2 * (ν i * ν j) + n i * (ν j ^ 2 / n j) := by
      have := (hn i).ne'; have := (hn j).ne'; field_simp; ring
    have hlag : 2 * (∑ i : ι, n i) * ((∑ i : ι, ν i ^ 2 / n i) - (∑ i : ι, ν i) ^ 2 /
        (∑ i : ι, n i)) = ∑ i : ι, ∑ j : ι, (ν i * n j - ν j * n i) ^ 2 / (n i * n j) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, sq]; field_simp; ring
    have hnn (i j : ι) : 0 ≤ (ν i * n j - ν j * n i) ^ 2 / (n i * n j) :=
      div_nonneg (sq_nonneg _) (mul_pos (hn i) (hn j)).le
    rw [← mul_eq_zero_iff_left (mul_ne_zero two_ne_zero hsum_ne), hlag,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j]
    refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [h i j]⟩
    simpa [(mul_pos (hn i) (hn j)).ne', sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ hnn i j).mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
  · simp [not_nonempty_iff.mp hne]

/-- Strict positivity of the Cauchy--Schwarz defect when `ν ≠ 0` and `n` is not collinear
with `ν`. -/
theorem sum_sq_div_sub_sq_sum_div_pos [Fintype ι] {n : ι → ℝ} (hn : ∀ i, 0 < n i)
    {ν : ι → ℝ} (hν : ν ≠ 0) (hnc : ¬ ∃ k : ℝ, ∀ i, n i = k * ν i) :
    0 < (∑ i : ι, ν i ^ 2 / n i) - (∑ i : ι, ν i) ^ 2 / (∑ i : ι, n i) := by
  refine lt_of_le_of_ne (sum_sq_div_sub_sq_sum_div_nonneg hn ν) fun hzero ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hν; exact hnc ⟨n i₀ / ν i₀, fun i ↦ by
    have := (sum_sq_div_sub_sq_sum_div_eq_zero_iff hn ν).mp hzero.symm i₀ i
    rw [div_mul_eq_mul_div, eq_div_iff hi₀]; linarith⟩

/-- Positive amounts cannot be proportional to a vector with positive and negative entries. -/
theorem not_collinear_of_pos_neg {n ν : ι → ℝ} (hn : ∀ i, 0 < n i)
    (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) : ¬ ∃ k : ℝ, ∀ i, n i = k * ν i :=
  fun ⟨_, hk⟩ ↦ let ⟨p, q, hp, hq⟩ := hpq; by have := hk p ▸ hn p; have := hk q ▸ hn q; nlinarith

/-- Strict positivity of the Cauchy--Schwarz defect when `ν` has positive and negative entries. -/
theorem sum_sq_div_sub_sq_sum_div_pos_of_pos_neg [Fintype ι] {n : ι → ℝ} (hn : ∀ i, 0 < n i)
    {ν : ι → ℝ} (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) :
    0 < (∑ i : ι, ν i ^ 2 / n i) - (∑ i : ι, ν i) ^ 2 / (∑ i : ι, n i) :=
  sum_sq_div_sub_sq_sum_div_pos hn (fun h ↦ by obtain ⟨p, _, hp, _⟩ := hpq; simp [h] at hp)
    (not_collinear_of_pos_neg hn hpq)

/-- Explicit derivative of `ξ ↦ Real.log (activityQuotient (moleFraction (n₀ + ξ • ν)) ν)`. -/
theorem hasDerivAt_log_activityQuotient_moleFraction [Fintype ι] {n₀ ν : ι → ℝ} {ξ : ℝ}
    (hpos : ∀ i, 0 < n₀ i + ξ * ν i) :
    HasDerivAt (fun x ↦ Real.log (activityQuotient (moleFraction (fun i ↦ n₀ i + x * ν i)) ν))
      ((∑ i : ι, ν i ^ 2 / (n₀ i + ξ * ν i)) -
        (∑ i : ι, ν i) ^ 2 / (∑ i : ι, (n₀ i + ξ * ν i))) ξ := by
  by_cases hne : Nonempty ι
  · have hN := (Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty).ne'
    have hsum : HasDerivAt (fun x ↦ ∑ i : ι, (n₀ i + x * ν i)) (∑ i : ι, ν i) ξ :=
      HasDerivAt.fun_sum fun i _ ↦ by
        simpa using ((hasDerivAt_id ξ).mul_const (ν i)).const_add (n₀ i)
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.mono
      ((isOpen_linear_pos n₀ ν).mem_nhds hpos) fun x hx ↦ log_activityQuotient_moleFraction hx ν)
    convert (hasDerivAt_sum_mul_log n₀ ν hpos).sub
      ((hsum.log hN).const_mul (∑ i : ι, ν i)) using 1; ring
  · have := not_nonempty_iff.mp hne; simpa [activityQuotient_def] using hasDerivAt_const ξ 0

/-- Explicit derivative of `ξ ↦ activityQuotient (moleFraction (n₀ + ξ • ν)) ν`. -/
theorem hasDerivAt_activityQuotient_moleFraction [Fintype ι] {n₀ ν : ι → ℝ} {ξ : ℝ}
    (hpos : ∀ i, 0 < n₀ i + ξ * ν i) :
    HasDerivAt (fun x ↦ activityQuotient (moleFraction (fun i ↦ n₀ i + x * ν i)) ν)
      (activityQuotient (moleFraction (fun i ↦ n₀ i + ξ * ν i)) ν *
        ((∑ i : ι, ν i ^ 2 / (n₀ i + ξ * ν i)) -
          (∑ i : ι, ν i) ^ 2 / (∑ i : ι, (n₀ i + ξ * ν i)))) ξ := by
  by_cases hne : Nonempty ι
  · refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.mono
      ((isOpen_linear_pos n₀ ν).mem_nhds hpos)
      fun x hx ↦ (Real.exp_log (activityQuotient_pos (moleFraction_pos hx) ν)).symm)
    have hexp := (hasDerivAt_log_activityQuotient_moleFraction hpos).exp
    rwa [Real.exp_log (activityQuotient_pos (moleFraction_pos hpos) ν)] at hexp
  · have := not_nonempty_iff.mp hne; simpa [activityQuotient_def] using hasDerivAt_const ξ 1

private lemma strictMonoOn_of_hasDerivAt_pos {S : Set ℝ} (hS : Convex ℝ S)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ S, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ S, 0 < f' x) :
    StrictMonoOn f S := fun _ ha _ hb hab ↦ by
  have hIcc := hS.ordConnected.out ha hb
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x hx ↦ (hf x (hIcc hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf x (hIcc (Ioo_subset_Icc_self hx)))
  have hc_pos := hpos c (hIcc (Ioo_subset_Icc_self hc))
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hab)] at hc_pos; linarith

/-- Constancy of `Q` along a non-collinear feasible path forces dynamic equilibrium. -/
theorem IsFeasiblePath.isDynamicEquilibriumPath_of_const_Q_of_not_collinear [Fintype ι]
    {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × (ι → ℝ)}
    (hγ : IsFeasiblePath ν Q γ) {f : ℝ} (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q (γ t).1 (γ t).2.1 = f)
    (hnc : ν = 0 ∨ ¬ ∃ k : ℝ, ∀ i, (γ 0).2.2 i = k * ν i) : IsDynamicEquilibriumPath ν Q γ := by
  refine (isDynamicEquilibriumPath_def ν Q γ).mpr ⟨hγ, fun t ht i ↦ ?_⟩
  obtain ⟨ξ, hξ0, _, hξ_eq⟩ := hγ.exists_extent
  refine derivWithin_eq_zero_of_const (c := (γ 0).2.2 i) (fun s hs ↦ ?_) t ht
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [hξ_eq s hs i]
  · let g : ℝ → ℝ := fun x ↦
      Real.log (activityQuotient (moleFraction (fun j ↦ (γ 0).2.2 j + x * ν j)) ν)
    have hg_mono := strictMonoOn_of_hasDerivAt_pos (convex_linear_pos (γ 0).2.2 ν)
      (fun _ hx ↦ hasDerivAt_log_activityQuotient_moleFraction hx) fun x hx ↦
        sum_sq_div_sub_sq_sum_div_pos hx hν fun ⟨k, hk⟩ ↦
          hnc.resolve_left hν ⟨k - x, fun j ↦ by linarith [hk j]⟩
    have ha (u) (hu : u ∈ Icc (0 : ℝ) 1) : g (ξ u) = Real.log f := by
      have hq := hQ u hu; rw [hγ.2.2.2 u hu] at hq
      simpa [g, funext fun j ↦ (hξ_eq u hu j).symm] using congrArg Real.log hq
    have hgs : g (ξ s) = g 0 := by rw [ha s hs, ← hξ0, ha 0 (left_mem_Icc.mpr zero_le_one)]
    rw [hξ_eq s hs i, hg_mono.injOn (fun j ↦ (hξ_eq s hs j).symm ▸ (hγ.2.1 s hs).2.2 j)
      (fun j ↦ by simpa using (hγ.2.1 0 (left_mem_Icc.mpr zero_le_one)).2.2 j) hgs,
      zero_mul, add_zero]

-- ## Section 2: Lemma \label{implies}

/-- If `1 < Fintype.card ι` and `Q(x) = 1`, `n₀` is not a multiple of `ν`. -/
theorem not_collinear_of_activityQuotient_eq_one [Fintype ι] (hcard : 1 < Fintype.card ι)
    {n₀ : ι → ℝ} (hn₀ : ∀ i, 0 < n₀ i) (ν : ι → ℝ)
    (hQ : activityQuotient (moleFraction n₀) ν = 1) : ¬ ∃ k : ℝ, ∀ i, n₀ i = k * ν i := by
  classical
  rintro ⟨k, hk⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hlog_neg (i : ι) : Real.log (moleFraction n₀ i) < 0 := by
    obtain ⟨j, hj⟩ := exists_ne i; have h1 := sum_moleFraction_eq_one (moleCount_pos hn₀).ne'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 := Finset.single_le_sum (f := moleFraction n₀) (fun _ _ ↦ (moleFraction_pos hn₀ _).le)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact Real.log_neg (moleFraction_pos hn₀ i) (by linarith [moleFraction_pos hn₀ j])
  have hlog_zero : ∑ i : ι, ν i * Real.log (moleFraction n₀ i) = 0 := by
    rw [← log_activityQuotient (moleFraction_pos hn₀) ν, hQ, Real.log_one]
  have hp := Finset.sum_pos (fun i _ ↦ mul_pos (hn₀ i) (neg_pos.mpr (hlog_neg i)))
    Finset.univ_nonempty; simp_rw [hk, mul_neg, Finset.sum_neg_distrib, mul_assoc,
    ← Finset.mul_sum, hlog_zero, mul_zero, neg_zero] at hp; exact lt_irrefl 0 hp

/-- Any feasible path with ≥ 2 species and `Q = 1` is a dynamic equilibrium path. -/
theorem isDynamicEquilibriumPath_of_const_Q_one [Fintype ι] (hcard : 1 < Fintype.card ι)
    {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × (ι → ℝ)}
    (hγ : IsFeasiblePath ν Q γ) (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q (γ t).1 (γ t).2.1 = 1) :
    IsDynamicEquilibriumPath ν Q γ :=
  hγ.isDynamicEquilibriumPath_of_const_Q_of_not_collinear hQ <| Or.inr <|
    not_collinear_of_activityQuotient_eq_one hcard (hγ.2.1 0 (left_mem_Icc.mpr zero_le_one)).2.2 ν
      (by rw [← hγ.2.2.2 0 (left_mem_Icc.mpr zero_le_one), hQ 0 (left_mem_Icc.mpr zero_le_one)])

/-- `Lemma \label{implies}` (`Q = 1`): straight-line feasible path with `Q = 1` is dynamic eq. -/
theorem straightLineFeasible_isDynamicEq_of_Q_eq_one [Fintype ι] (hcard : 1 < Fintype.card ι)
    {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ} {P₀ T P₁ : ℝ} {γ : ℝ → ℝ × ℝ × (ι → ℝ)}
    (hstr : IsStraightLineFeasiblePath ν Q P₀ T P₁ γ)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q (γ t).1 (γ t).2.1 = 1) : IsDynamicEquilibriumPath ν Q γ :=
  isDynamicEquilibriumPath_of_const_Q_one hcard hstr.1 hQ

/-- `Lemma \label{implies}`: straight-line chemical eq. path from `Q T P₀ = 1` is dynamic eq. -/
theorem straightLineChemicalEq_isDynamicEq [Fintype ι] (hcard : 1 < Fintype.card ι)
    {dGdξ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {R P₀ T P₁ : ℝ} (hR : R ≠ 0)
    {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × (ι → ℝ)}
    (hstr : IsStraightLineFeasiblePath ν Q P₀ T P₁ γ) (hche : IsChemicalEquilibriumPath dGdξ ν Q γ)
    (hdG : ∀ P, 0 < P → dGdξ T P = dG₀ T + R * T * Real.log (Q T P)) (hQP₀ : Q T P₀ = 1) :
    IsDynamicEquilibriumPath ν Q γ := by
  have hT_pos : 0 < T := hstr.2.1 ▸ (hstr.1.2.1 0 (left_mem_Icc.mpr zero_le_one)).1
  have hdG₀ : dG₀ T = 0 := by
    have h0 := (isChemicalEquilibrium_def dGdξ _ _).mp (hche.2 0 (left_mem_Icc.mpr zero_le_one))
    have h1 := hdG P₀ (hstr.2.2.1 ▸ (hstr.1.2.1 0 (left_mem_Icc.mpr zero_le_one)).2.1)
    rw [hstr.2.1, hstr.2.2.1] at h0; rw [h0, hQP₀, Real.log_one, mul_zero, add_zero] at h1
    exact h1.symm
  refine isDynamicEquilibriumPath_of_const_Q_one hcard hstr.1 fun t ht ↦ ?_
  have hTt := hstr.2.2.2.2.2 t ht; have hlog : Real.log (Q T (γ t).2.1) = 0 := by
    have heq := hTt ▸ (isChemicalEquilibrium_def dGdξ _ _).mp (hche.2 t ht)
    have h := hdG (γ t).2.1 (hstr.1.2.1 t ht).2.1; rw [heq, hdG₀, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hR hT_pos.ne')
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hQp : 0 < Q T (γ t).2.1 := hTt ▸ (hstr.1.2.2.2 t ht).symm ▸
    activityQuotient_pos (moleFraction_pos (hstr.1.2.1 t ht).2.2) ν
  rw [hTt, ← Real.exp_log hQp, hlog, Real.exp_zero]

/-- `Lemma \label{implies}` (2nd claim): `(T, P₀)` with `Q T P₀ = 1` is simple dynamic eq. -/
theorem stdPressure_isSimpleDynamicEq {Q : ℝ → ℝ → ℝ} {T P₀ : ℝ} (hQ : Q T P₀ = 1) :
    IsSimpleDynamicEquilibriumPoint Q T P₀ := (isSimpleDynamicEquilibriumPoint_def Q T P₀).mpr hQ

-- ## Section 3: Lemma \label{feasible}

private lemma activityQuotient_moleFraction_pos [Fintype ι] (ν : ι → ℝ) {n : ι → ℝ}
    (hn : ∀ i, 0 < n i) : 0 < activityQuotient (moleFraction n) ν := by
  classical
  exact if hne : Nonempty ι then activityQuotient_pos (moleFraction_pos hn) ν
  else by have := not_nonempty_iff.mp hne; simp [activityQuotient_def]

/-- Along a dynamic equilibrium path, `(T(t), P(t))` stays in a positive level curve `C_f`. -/
theorem IsDynamicEquilibriumPath.exists_levelSetC [Fintype ι] {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (ι → ℝ)} (hγ : IsDynamicEquilibriumPath ν Q γ) :
    ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f :=
  ⟨activityQuotient (moleFraction (γ 0).2.2) ν,
    activityQuotient_moleFraction_pos ν (hγ.1.2.1 0 (left_mem_Icc.mpr zero_le_one)).2.2,
    fun t ht ↦ by rw [mem_levelSetC, hγ.1.2.2.2 t ht]; congr 2; ext i; exact hγ.const_mole t ht i⟩

/-- Along a dynamic equilibrium path, `dQ/dt = 0` on `[0, 1]`. -/
theorem IsDynamicEquilibriumPath.derivWithin_Q_eq_zero [Fintype ι] {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (ι → ℝ)} (hγ : IsDynamicEquilibriumPath ν Q γ) :
    ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0 :=
  have ⟨_, _, hf⟩ := hγ.exists_levelSetC
  derivWithin_eq_zero_of_const fun s hs ↦ mem_levelSetC.mp (hf s hs)

/-- On any feasible path, `pr₁₂(γ) ⊆ C_f` for some `f > 0` iff `dQ/dt = 0` on `[0, 1]`. -/
theorem IsFeasiblePath.mem_levelSetC_iff_derivWithin_Q_eq_zero [Fintype ι] {ν : ι → ℝ}
    {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × (ι → ℝ)} (hγ : IsFeasiblePath ν Q γ) :
    (∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0 := by
  refine ⟨fun ⟨_, _, hf⟩ ↦ derivWithin_eq_zero_of_const fun s hs ↦ mem_levelSetC.mp (hf s hs),
    fun hderiv ↦ ?_⟩; let g : ℝ → ℝ := fun s ↦ activityQuotient (moleFraction (γ s).2.2) ν
  have hg_diff : DifferentiableOn ℝ g (Icc 0 1) := by
    by_cases hne : Nonempty ι
    · refine fun s hs ↦ DifferentiableWithinAt.fun_finsetProd fun i _ ↦
        DifferentiableWithinAt.rpow_const ?_ (Or.inl (moleFraction_pos (hγ.2.1 s hs).2.2 i).ne')
      simp only [moleFraction_def, moleCount_def]
      exact ((differentiableWithinAt_pi.mp (hγ.1 s hs).snd.snd) i).div
        (DifferentiableWithinAt.fun_sum fun j _ ↦
          (differentiableWithinAt_pi.mp (hγ.1 s hs).snd.snd) j)
        (moleCount_pos (hγ.2.1 s hs).2.2).ne'
    · have := not_nonempty_iff.mp hne; simp [g, activityQuotient_def, differentiableOn_const]
  refine ⟨g 0, activityQuotient_moleFraction_pos ν
      (hγ.2.1 0 (left_mem_Icc.mpr zero_le_one)).2.2, fun t ht ↦ ?_⟩
  rw [mem_levelSetC, hγ.2.2.2 t ht]
  refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hg_diff (fun s hs ↦ ?_) ht
    (left_mem_Icc.mpr zero_le_one)
  rw [(hg_diff s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs),
    derivWithin_congr (fun u hu ↦ (hγ.2.2.2 u hu).symm) (hγ.2.2.2 s hs).symm, hderiv s hs]
  ext; simp

/-- `Lemma \label{feasible}`: full 3-way equivalence for non-collinear feasible paths. -/
theorem isDynamicEqPath_iff_mem_levelSetC_iff_deriv_eq_zero [Fintype ι] {ν : ι → ℝ}
    {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × (ι → ℝ)} (hγ : IsFeasiblePath ν Q γ)
    (hnc : ν = 0 ∨ ¬ ∃ k : ℝ, ∀ i, (γ 0).2.2 i = k * ν i) : (IsDynamicEquilibriumPath ν Q γ ↔
        ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ∧
      ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ↔
        ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0) :=
  ⟨⟨fun hdyn ↦ hdyn.exists_levelSetC, fun ⟨_, _, hf⟩ ↦
    hγ.isDynamicEquilibriumPath_of_const_Q_of_not_collinear
      (fun t ht ↦ mem_levelSetC.mp (hf t ht)) hnc⟩, hγ.mem_levelSetC_iff_derivWithin_Q_eq_zero⟩

/-- `Lemma \label{feasible}` when `ν` has both positive and negative coefficients. -/
theorem isDynamicEqPath_iff_of_pos_neg [Fintype ι] {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (ι → ℝ)} (hγ : IsFeasiblePath ν Q γ) (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) :
    (IsDynamicEquilibriumPath ν Q γ ↔
        ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ∧
      ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ↔
        ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0) :=
  isDynamicEqPath_iff_mem_levelSetC_iff_deriv_eq_zero hγ
    (Or.inr (not_collinear_of_pos_neg (hγ.2.1 0 (left_mem_Icc.mpr zero_le_one)).2.2 hpq))

/-- Any path with constant `(T, P)` projection satisfies `dQ/dt = 0` unconditionally. -/
theorem derivWithin_Q_eq_zero_of_const_proj {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × (ι → ℝ)} {T₀ P₀ : ℝ}
    (hproj : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = T₀ ∧ (γ t).2.1 = P₀) :
    ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0 :=
  derivWithin_eq_zero_of_const (c := Q T₀ P₀) fun s hs ↦ by simp [(hproj s hs).1, (hproj s hs).2]

/-- Non-collinear feasible paths with constant `(T, P)` projection are dynamic equilibrium paths. -/
theorem isDynamicEqPath_of_const_proj [Fintype ι] {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (ι → ℝ)} (hγ : IsFeasiblePath ν Q γ) {T₀ P₀ : ℝ}
    (hproj : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = T₀ ∧ (γ t).2.1 = P₀)
    (hnc : ν = 0 ∨ ¬ ∃ k : ℝ, ∀ i, (γ 0).2.2 i = k * ν i) : IsDynamicEquilibriumPath ν Q γ :=
  hγ.isDynamicEquilibriumPath_of_const_Q_of_not_collinear (f := Q T₀ P₀)
    (fun t ht ↦ by simp [(hproj t ht).1, (hproj t ht).2]) hnc

-- ## Section 4: Lemma \label{exists}

private lemma exists_neg_log_le [Fintype ι] (ν : ι → ℝ) (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0)
    (y : ℝ) : ∃ ξ : ℝ, (∀ i : ι, 0 < 1 + ξ * ν i) ∧ ξ < 0 ∧
      Real.log (activityQuotient (moleFraction (fun i ↦ 1 + ξ * ν i)) ν) ≤ y := by
  classical
  obtain ⟨p, q, hp, hq⟩ := hpq; have : Nonempty ι := ⟨p⟩
  let Ppos := Finset.univ.filter fun i ↦ 0 < ν i
  have hne : Ppos.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let a := Ppos.sup' hne fun i ↦ -(1 / ν i)
  obtain ⟨i₀, hi₀_mem, ha_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ -(1 / ν i))
  have hi₀_pos : 0 < ν i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have ha_neg : a < 0 := by
    rw [show a = -(1 / ν i₀) from ha_eq]; exact neg_lt_zero.mpr (one_div_pos.mpr hi₀_pos)
  let C : ℝ := |∑ i : ι, ν i| * Real.log (∑ j : ι, (1 + (-a) * |ν j|))
  let δ : ℝ := min (-a / 2) (Real.exp ((y - C) / ν i₀) / ν i₀)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hξ_neg : a + δ < 0 := by linarith [min_le_left (-a / 2) (Real.exp ((y - C) / ν i₀) / ν i₀)]
  have hpos (i : ι) : 0 < 1 + (a + δ) * ν i := (le_or_gt (ν i) 0).elim
    (fun hle ↦ by linarith [mul_nonneg_of_nonpos_of_nonpos hξ_neg.le hle]) fun hgt ↦ by
      have hle := Finset.le_sup' (s := Ppos) (fun j ↦ -(1 / ν j))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
      have := mul_lt_mul_of_pos_right (lt_of_le_of_lt hle (by linarith : a < a + δ)) hgt
      rw [neg_mul, one_div, inv_mul_cancel₀ hgt.ne'] at this; linarith
  refine ⟨a + δ, hpos, hξ_neg, ?_⟩
  have hN_ge : 1 ≤ ∑ j : ι, (1 + (a + δ) * ν j) := le_trans (by nlinarith)
    (Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ q))
  have hN_le : ∑ j : ι, (1 + (a + δ) * ν j) ≤ ∑ j : ι, (1 + (-a) * |ν j|) :=
    Finset.sum_le_sum fun j _ ↦ by
      have : |a + δ| ≤ -a := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (ν j), le_abs_self ((a + δ) * ν j), abs_mul (a + δ) (ν j)]
  have h_sum_le : ∑ i : ι, ν i * Real.log (1 + (a + δ) * ν i) ≤
      ν i₀ * Real.log (1 + (a + δ) * ν i₀) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun i _ ↦ (le_or_gt (ν i) 0).elim
      (fun h ↦ mul_nonpos_of_nonpos_of_nonneg h (Real.log_nonneg (by nlinarith)))
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos h.le (Real.log_nonpos (hpos i).le (by nlinarith)))
  have h_tail : -((∑ i : ι, ν i) * Real.log (∑ j : ι, (1 + (a + δ) * ν j))) ≤ C :=
    (le_abs_self _).trans <| by
      rw [abs_neg, abs_mul, abs_of_nonneg (Real.log_nonneg hN_ge)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hN_le) (abs_nonneg _)
  have h_log_i₀ : ν i₀ * Real.log (1 + (a + δ) * ν i₀) ≤ y - C := by
    have h1 : 1 + a * ν i₀ = 0 := by rw [show a = -(1 / ν i₀) from ha_eq]; field_simp; ring
    have hle : 1 + (a + δ) * ν i₀ ≤ Real.exp ((y - C) / ν i₀) := by
      have : δ * ν i₀ ≤ Real.exp ((y - C) / ν i₀) := (mul_le_mul_of_nonneg_right
        (min_le_right _ _) hi₀_pos.le).trans_eq (div_mul_cancel₀ _ hi₀_pos.ne')
      rw [add_mul]; linarith
    have h2 := (Real.log_le_log (hpos i₀) hle).trans_eq (Real.log_exp _)
    exact (mul_le_mul_of_nonneg_left h2 hi₀_pos.le).trans_eq (mul_div_cancel₀ _ hi₀_pos.ne')
  rw [log_activityQuotient_moleFraction hpos ν]; linarith

private lemma exists_log_activityQuotient_inv [Fintype ι] {ν : ι → ℝ}
    (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ (∀ y : ℝ, ∀ i : ι, 0 < 1 + g y * ν i) ∧
      (∀ y : ℝ, Real.log (activityQuotient (moleFraction (fun i ↦ 1 + g y * ν i)) ν) = y) := by
  let S : Set ℝ := {ξ : ℝ | ∀ i : ι, 0 < 1 + ξ * ν i}
  let F : ℝ → ℝ := fun ξ ↦ Real.log (activityQuotient (moleFraction (fun i ↦ 1 + ξ * ν i)) ν)
  have hF_mono : StrictMonoOn F S := strictMonoOn_of_hasDerivAt_pos (convex_linear_pos _ _)
    (fun _ ↦ hasDerivAt_log_activityQuotient_moleFraction)
    fun _ hξ ↦ sum_sq_div_sub_sq_sum_div_pos_of_pos_neg hξ hpq
  have hF_surj (y : ℝ) : ∃ ξ ∈ S, F ξ = y := by
    obtain ⟨ξ₁, hξ₁, _, h1⟩ := exists_neg_log_le ν hpq y
    obtain ⟨p, q, hp, hq⟩ := hpq; have : Nonempty ι := ⟨p⟩
    obtain ⟨ξ', hξ', _, h2⟩ := exists_neg_log_le (-ν) ⟨q, p, by simp [hq], by simp [hp]⟩ (-y)
    have hξ₂ : -ξ' ∈ S := fun i ↦ by simpa [mul_neg] using hξ' i
    have hact : activityQuotient (moleFraction (fun i ↦ 1 + ξ' * (-ν) i)) (-ν) =
        (activityQuotient (moleFraction (fun i ↦ 1 + (-ξ') * ν i)) ν)⁻¹ := by
      simp only [Pi.neg_apply, mul_neg, neg_mul, activityQuotient_def, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦
        by simpa [neg_mul] using Real.rpow_neg (moleFraction_pos hξ₂ i).le (ν i)
    rw [hact, Real.log_inv] at h2; have hIcc := (convex_linear_pos _ _).ordConnected.out hξ₁ hξ₂
    obtain ⟨ξ, hξm, hξe⟩ := intermediate_value_Icc (by linarith)
      (fun x hx ↦ (hasDerivAt_log_activityQuotient_moleFraction
        (hIcc hx)).continuousAt.continuousWithinAt) ⟨h1, by linarith⟩; exact ⟨ξ, hIcc hξm, hξe⟩
  let g : ℝ → ℝ := fun y ↦ Classical.choose (hF_surj y)
  have hg_mem (y) : g y ∈ S := (Classical.choose_spec (hF_surj y)).1
  have hg_inv (y) : F (g y) = y := (Classical.choose_spec (hF_surj y)).2
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_linear_pos _ ν) (g y₀) (hg_mem y₀)
      let η := min (ε / 2) (r / 2); have hη : 0 < η := lt_min (by linarith) (by linarith)
      have hmem (s) (hs : |s| ≤ η) : g y₀ + s ∈ S := hr_sub <| by
        simpa [Real.dist_eq] using hs.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hl := hmem (-η) (by simp [abs_of_pos hη]); have hr := hmem η (by simp [abs_of_pos hη])
      refine ⟨min (y₀ - F (g y₀ + -η)) (F (g y₀ + η) - y₀),
        lt_min (sub_pos.mpr <| (hF_mono hl (hg_mem y₀) (by linarith)).trans_eq (hg_inv y₀))
          (sub_pos.mpr <| (hg_inv y₀).symm.trans_lt (hF_mono (hg_mem y₀) hr (by linarith))),
        fun {y} hy ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hy ⊢; have h1 := (hF_mono.lt_iff_lt hl (hg_mem y)).mp (by
        rw [hg_inv]; linarith [hy.1, min_le_left (y₀ - F (g y₀ + -η)) (F (g y₀ + η) - y₀)])
      have h2 := (hF_mono.lt_iff_lt (hg_mem y) hr).mp (by
        rw [hg_inv]; linarith [hy.2, min_le_right (y₀ - F (g y₀ + -η)) (F (g y₀ + η) - y₀)])
      exact ⟨by linarith [min_le_left (ε / 2) (r / 2)], by linarith [min_le_left (ε / 2) (r / 2)]⟩
  exact ⟨g, fun y ↦ ((hasDerivAt_log_activityQuotient_moleFraction
    (hg_mem y)).of_local_left_inverse hg_cont.continuousAt
    (sum_sq_div_sub_sq_sum_div_pos_of_pos_neg (hg_mem y) hpq).ne'
    (Eventually.of_forall hg_inv)).differentiableAt, hg_mem, hg_inv⟩

/-- `Lemma \label{exists}`: feasible path over a positive curve when `ν` mixes signs. -/
theorem exists_feasiblePath_over_curve [Fintype ι] {ν : ι → ℝ}
    (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) {δ : ℝ → ℝ × ℝ} (hδ_diff : DifferentiableOn ℝ δ (Icc 0 1))
    (hδ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (δ t).1 ∧ 0 < (δ t).2)
    {Q : ℝ → ℝ → ℝ} (hQ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Q (δ t).1 (δ t).2)
    (hQ_diff : DifferentiableOn ℝ (fun t ↦ Q (δ t).1 (δ t).2) (Icc 0 1)) :
    ∃ γ : ℝ → ℝ × ℝ × (ι → ℝ),
      IsFeasiblePath ν Q γ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) = δ t := by
  obtain ⟨g, hg_diff, hg_pos, hg_inv⟩ := exists_log_activityQuotient_inv hpq
  let ξ : ℝ → ℝ := fun t ↦ g (Real.log (Q (δ t).1 (δ t).2))
  have hξ_diff : DifferentiableOn ℝ ξ (Icc 0 1) := fun t ht ↦
    (hg_diff _).comp_differentiableWithinAt t ((hQ_diff t ht).log (hQ_pos t ht).ne')
  refine ⟨fun t ↦ ((δ t).1, (δ t).2, fun i ↦ 1 + ξ t * ν i), (isFeasiblePath_def _ _ _).mpr
    ⟨fun t ht ↦ (hδ_diff t ht).fst.prodMk ((hδ_diff t ht).snd.prodMk
      (differentiableWithinAt_pi.mpr fun i ↦ (differentiableWithinAt_const 1).add
        ((hξ_diff t ht).mul_const (ν i)))),
     fun t ht ↦ ⟨(hδ_pos t ht).1, (hδ_pos t ht).2, hg_pos _⟩,
     fun t ht ↦ ⟨derivWithin ξ (Icc 0 1) t, fun i ↦ ((hasDerivWithinAt_const t (Icc 0 1) 1).add
      ((hξ_diff t ht).hasDerivWithinAt.mul_const (ν i))).congr_deriv (by ring)
      |>.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)⟩,
     fun t ht ↦ have : Nonempty ι := ⟨hpq.choose⟩; by
       simpa [Real.exp_log (activityQuotient_pos (moleFraction_pos (hg_pos _)) ν),
         Real.exp_log (hQ_pos t ht), eq_comm] using
         congrArg Real.exp (hg_inv (Real.log (Q (δ t).1 (δ t).2)))⟩, fun _ _ ↦ Prod.eta _⟩

/-- Existence of positive species amounts attaining unit ideal activity quotient `Q = 1`. -/
theorem exists_mole_activityQuotient_eq_one [Fintype ι] [Nonempty ι] (ν : ι → ℝ)
    (hν : Fintype.card ι = 1 ∨ ν = 0 ∨ ∃ p q : ι, 0 < ν p ∧ ν q < 0) :
    ∃ n₀ : ι → ℝ, (∀ i, 0 < n₀ i) ∧ activityQuotient (moleFraction n₀) ν = 1 := by
  rcases hν with hcard | rfl | hpq
  · refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩
    rw [activityQuotient_def]; refine Finset.prod_eq_one fun i _ ↦ ?_
    have hu : (Finset.univ : Finset ι) = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ i, fun j _ ↦ (Fintype.card_le_one_iff.mp hcard.le) j i⟩
    simp [moleFraction_def, moleCount_def, hu]
  · exact ⟨fun _ ↦ 1, fun _ ↦ one_pos, by simp [activityQuotient_def]⟩
  · obtain ⟨g, _, hg_pos, hg_inv⟩ := exists_log_activityQuotient_inv hpq
    exact ⟨fun i ↦ 1 + g 0 * ν i, hg_pos 0, by
      simpa [Real.exp_log (activityQuotient_pos (moleFraction_pos (hg_pos 0)) ν)]
        using congrArg Real.exp (hg_inv 0)⟩

-- ## Section 5: Fixed-Solvent Rational Non-Vanishing

/-- Explicit log-derivative of the fixed-solvent reaction quotient. -/
theorem hasDerivAt_log_solvent_Q [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀) (m₀ ν : ι → ℝ) {x : ℝ}
    (hpos : ∀ i, 0 < m₀ i + x * ν i) : HasDerivAt
      (fun t ↦ Real.log (solventSelfFraction n₀ (fun i ↦ m₀ i + t * ν i) *
        activityQuotient (solventMoleFraction n₀ (fun i ↦ m₀ i + t * ν i)) ν))
      ((∑ i : ι, ν i ^ 2 / (m₀ i + x * ν i)) -
        (1 + ∑ i : ι, ν i) * (∑ i : ι, ν i) / (n₀ + ∑ i : ι, (m₀ i + x * ν i))) x := by
  have hN : n₀ + ∑ i : ι, (m₀ i + x * ν i) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun i _ ↦ (hpos i).le)).ne'
  have hsum : HasDerivAt (fun t ↦ n₀ + ∑ i : ι, (m₀ i + t * ν i)) (∑ i : ι, ν i) x :=
    (HasDerivAt.fun_sum fun i _ ↦ by
      simpa using ((hasDerivAt_id x).mul_const (ν i)).const_add (m₀ i)).const_add n₀
  refine ((((hasDerivAt_sum_mul_log m₀ ν hpos).const_add (Real.log n₀)).fun_sub
    ((hsum.log hN).const_mul (1 + ∑ i : ι, ν i))).congr_deriv
      (by rw [mul_div_assoc])).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_linear_pos m₀ ν).mem_nhds hpos] with t ht
  have hNt : n₀ + ∑ j : ι, (m₀ j + t * ν j) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun j _ ↦ (ht j).le)).ne'
  have ht_eq (i) : Real.log (solventMoleFraction n₀ (fun j ↦ m₀ j + t * ν j) i) =
      Real.log (m₀ i + t * ν i) - Real.log (n₀ + ∑ j : ι, (m₀ j + t * ν j)) := by
    rw [solventMoleFraction_def, moleCount_def, Real.log_div (ht i).ne' hNt]
  rw [Real.log_mul (solventSelfFraction_pos hn₀ ht).ne'
      (activityQuotient_pos (solventMoleFraction_pos hn₀ ht) ν).ne', solventSelfFraction_def,
    moleCount_def, Real.log_div hn₀.ne' hNt, log_activityQuotient (solventMoleFraction_pos hn₀ ht)]
  simp_rw [ht_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

/-- Fixed-solvent rational non-vanishing: constant solvent-included `Q` forces constant `m`. -/
theorem const_extent_of_const_solvent_Q [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀)
    (m₀ ν : ι → ℝ) {ξ : ℝ → ℝ} (hξ_cont : ContinuousOn ξ (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 < m₀ i + ξ t * ν i) (hconst : ∀ t ∈ Icc (0 : ℝ) 1,
      solventSelfFraction n₀ (fun i ↦ m₀ i + ξ t * ν i) *
        activityQuotient (solventMoleFraction n₀ (fun i ↦ m₀ i + ξ t * ν i)) ν =
      solventSelfFraction n₀ (fun i ↦ m₀ i + ξ 0 * ν i) *
        activityQuotient (solventMoleFraction n₀ (fun i ↦ m₀ i + ξ 0 * ν i)) ν) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, m₀ i + ξ t * ν i = m₀ i + ξ 0 * ν i := by
  classical
  by_cases hν : ν = 0
  · intro t _ i; simp [hν]
  let L : ℝ → ℝ := fun x ↦ Real.log (solventSelfFraction n₀ (fun i ↦ m₀ i + x * ν i) *
    activityQuotient (solventMoleFraction n₀ (fun i ↦ m₀ i + x * ν i)) ν)
  let lam : ℝ := ∑ i : ι, ν i; let f : ℝ → ℝ := fun x ↦ (∑ i : ι, ν i ^ 2 / (m₀ i + x * ν i)) -
    (1 + lam) * lam / (n₀ + ∑ i : ι, (m₀ i + x * ν i))
  by_cases hlam : lam = 0
  · have hL_mono := strictMonoOn_of_hasDerivAt_pos (convex_linear_pos _ _)
      (fun x hx ↦ hasDerivAt_log_solvent_Q hn₀ m₀ ν hx) fun x hx ↦ by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hν
        simpa [f, lam, hlam] using lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hi₀) (hx i₀))
          (Finset.single_le_sum (f := fun j ↦ ν j ^ 2 / (m₀ j + x * ν j))
            (fun j _ ↦ div_nonneg (sq_nonneg _) (hx j).le) (Finset.mem_univ i₀))
    intro t ht i; rw [hL_mono.injOn (hpos t ht) (hpos 0 (left_mem_Icc.mpr zero_le_one))
      (congrArg Real.log (hconst t ht))]
  · intro t₀ ht₀ i₀; by_contra hne
    let u := min (ξ 0) (ξ t₀); let v := max (ξ 0) (ξ t₀); have huv : u < v := by
      rcases lt_or_gt_of_ne (fun h ↦ hne (by rw [h]) : ξ t₀ ≠ ξ 0) with h | h <;>
        simp [u, v, h.le, h]
    have hIoo_sub : Ioo u v ⊆ ξ '' Icc 0 1 := fun x hx ↦ by
      have hsub : Icc 0 t₀ ⊆ Icc 0 1 := Icc_subset_Icc_right ht₀.2
      obtain ⟨t, ht, rfl⟩ := (le_total (ξ 0) (ξ t₀)).elim
        (fun h ↦ intermediate_value_Icc ht₀.1 (hξ_cont.mono hsub)
          (by simpa [u, v, h] using Ioo_subset_Icc_self hx))
        fun h ↦ intermediate_value_Icc' ht₀.1 (hξ_cont.mono hsub)
          (by simpa [u, v, h] using Ioo_subset_Icc_self hx); exact ⟨t, hsub ht, rfl⟩
    have hf_zero : ∀ x ∈ Ioo u v, f x = 0 := fun x hx ↦ by
      have hL_ev : L =ᶠ[𝓝 x] fun _ ↦ L (ξ 0) := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx)
        fun y hy ↦ let ⟨t, ht, e⟩ := hIoo_sub hy; e ▸ congrArg Real.log (hconst t ht)
      obtain ⟨t, ht, rfl⟩ := hIoo_sub hx
      have hdx : deriv L (ξ t) = f (ξ t) := (hasDerivAt_log_solvent_Q hn₀ m₀ ν (hpos t ht)).deriv
      rw [← hdx, (hasDerivAt_const (ξ t) (L (ξ 0))).congr_of_eventuallyEq hL_ev |>.deriv]
    let N₀ : ℝ := n₀ + ∑ i : ι, m₀ i
    have hN_eq (x : ℝ) : n₀ + ∑ i : ι, (m₀ i + x * ν i) = N₀ + x * lam := by
      simp only [N₀, lam, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    let D (i : ι) : Polynomial ℝ := Polynomial.C (m₀ i) + Polynomial.C (ν i) * Polynomial.X
    let Dtot : Polynomial ℝ := Polynomial.C N₀ + Polynomial.C lam * Polynomial.X
    let P : Polynomial ℝ := (∑ i : ι, Polynomial.C (ν i ^ 2) * Dtot *
        ∏ j ∈ Finset.univ.erase i, D j) - Polynomial.C ((1 + lam) * lam) * ∏ j : ι, D j
    have hP_eval (x : ℝ) (hx : ∀ i, m₀ i + x * ν i ≠ 0) (hN : N₀ + x * lam ≠ 0) :
        P.eval x = f x * (N₀ + x * lam) * ∏ j : ι, (m₀ j + x * ν j) := by
      have hD (i) : (D i).eval x = m₀ i + x * ν i := by simp [D, mul_comm x]
      have hDt : Dtot.eval x = N₀ + x * lam := by simp [Dtot, mul_comm x lam]
      have hs : (∑ i : ι, Polynomial.C (ν i ^ 2) * Dtot * ∏ j ∈ Finset.univ.erase i, D j).eval x =
          (∑ i : ι, ν i ^ 2 / (m₀ i + x * ν i)) * (N₀ + x * lam) * ∏ j : ι, (m₀ j + x * ν j) := by
        rw [← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, hD, hDt, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ m₀ j + x * ν j) (Finset.mem_univ i),
            mul_assoc (ν i ^ 2 / _), mul_left_comm (N₀ + x * lam), ← mul_assoc (ν i ^ 2 / _),
            div_mul_cancel₀ _ (hx i)]; ring
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, hD, hs, f, hN_eq x, sub_mul, div_mul_cancel₀ _ hN]
    have hP_zero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
      (Set.Ioo_infinite huv).mono fun x hx ↦ by
        obtain ⟨t, ht, rfl⟩ := hIoo_sub hx
        have hN_pos : 0 < N₀ + ξ t * lam := hN_eq (ξ t) ▸
          add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun j _ ↦ (hpos t ht j).le)
        simp [Polynomial.IsRoot.def, hP_eval (ξ t) (fun i ↦ (hpos t ht i).ne') hN_pos.ne',
          hf_zero (ξ t) hx]
    have hev_lin (a b : ℝ) (hb : b ≠ 0) : ∀ᶠ x in atTop, a + x * b ≠ 0 :=
      eventually_atTop.mpr ⟨|a / b| + 1, fun x hx h0 ↦
        by linarith [neg_le_abs (a / b), show x = -(a / b) by field_simp [hb]; linarith]⟩
    have hev_ne : ∀ᶠ x in atTop, ∀ i : ι, m₀ i + x * ν i ≠ 0 :=
      eventually_all.mpr fun i ↦ if hi : ν i = 0 then Eventually.of_forall fun _ ↦ by
        simpa [hi] using (hpos 0 (left_mem_Icc.mpr zero_le_one) i).ne' else hev_lin (m₀ i) (ν i) hi
    have hf_ev_zero : ∀ᶠ x in atTop, f x = 0 := by
      filter_upwards [hev_ne, hev_lin N₀ lam hlam] with x hx_ne hN_ne
      have hp0 := (hP_eval x hx_ne hN_ne).symm.trans (by simp [hP_zero] : P.eval x = 0)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hp0).resolve_right
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx_ne j))).resolve_right hN_ne
    have htend_div (a c d : ℝ) (hd : d ≠ 0) :
        Tendsto (fun x : ℝ ↦ x * (a / (c + x * d))) atTop (𝓝 (a / d)) := by
      have hden := ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).add
        (tendsto_const_nhds (x := d))
      have hlim : Tendsto (fun x : ℝ ↦ a * (c / x + d)⁻¹) atTop (𝓝 (a / d)) := by
        simpa [div_eq_mul_inv] using (hden.inv₀ (by simpa using hd)).const_mul a
      exact hlim.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by field_simp [hx.ne']
    have hsum_lim (s : Finset ι) :
        Tendsto (fun x ↦ ∑ i ∈ s, x * (ν i ^ 2 / (m₀ i + x * ν i))) atTop (𝓝 (∑ i ∈ s, ν i)) := by
      induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
        have ha' : Tendsto (fun x ↦ x * (ν a ^ 2 / (m₀ a + x * ν a))) atTop (𝓝 (ν a)) := by
          by_cases hi : ν a = 0; · simp [hi]
          have h := htend_div (ν a ^ 2) (m₀ a) (ν a) hi
          rwa [show ν a ^ 2 / ν a = ν a by rw [sq, mul_div_cancel_right₀ _ hi]] at h
        simpa [Finset.sum_insert ha] using ha'.add ih
    have htend1 : Tendsto (fun x ↦ x * f x) atTop (𝓝 (-1)) := by
      rw [show (fun x ↦ x * f x) = fun x ↦ (∑ i : ι, x * (ν i ^ 2 / (m₀ i + x * ν i))) -
          x * ((1 + lam) * lam / (N₀ + x * lam)) from
        funext fun x ↦ by simp only [f, hN_eq x, mul_sub, Finset.mul_sum]]
      convert (hsum_lim Finset.univ).sub (by
        simpa [mul_div_cancel_right₀ _ hlam] using htend_div ((1 + lam) * lam) N₀ lam hlam)
        using 2; simp [lam]
    exact absurd (tendsto_nhds_unique ((tendsto_const_nhds (x := (0 : ℝ))).congr'
      (hf_ev_zero.mono fun x hx ↦ by simp [hx])) htend1) (by norm_num)

-- ## Section 6: Direction Optimization and Lemma \label{standardpressure2}

private lemma inner_sq_add_orth_sq (g : ℝ × ℝ) (θ : ℝ) : (g.1 * Real.cos θ + g.2 * Real.sin θ) ^ 2 +
    (g.1 * Real.sin θ - g.2 * Real.cos θ) ^ 2 = g.1 ^ 2 + g.2 ^ 2 := by
  linear_combination (g.1 ^ 2 + g.2 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Cauchy--Schwarz bound along unit directions `(cos θ, sin θ)`. -/
theorem inner_unit_abs_le_norm (g : ℝ × ℝ) (θ : ℝ) :
    |g.1 * Real.cos θ + g.2 * Real.sin θ| ≤ Real.sqrt (g.1 ^ 2 + g.2 ^ 2) := by
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _)); rw [Real.sq_sqrt (by positivity)]
  linarith [inner_sq_add_orth_sq g θ, sq_nonneg (g.1 * Real.sin θ - g.2 * Real.cos θ)]

private lemma sqrt_sq_add_sq_pos {g : ℝ × ℝ} (hg : g ≠ 0) : 0 < Real.sqrt (g.1 ^ 2 + g.2 ^ 2) :=
  Real.sqrt_pos.mpr <| by_contra fun hle ↦ hg <| Prod.ext
    (sq_eq_zero_iff.mp (by linarith [sq_nonneg g.1, sq_nonneg g.2]))
    (sq_eq_zero_iff.mp (by linarith [sq_nonneg g.1, sq_nonneg g.2]))

private lemma inner_unit_eq_sign_iff {g : ℝ × ℝ} (hg : g ≠ 0) (θ s : ℝ) (hs : s ^ 2 = 1) :
    g.1 * Real.cos θ + g.2 * Real.sin θ = s * Real.sqrt (g.1 ^ 2 + g.2 ^ 2) ↔
      (Real.cos θ, Real.sin θ) = (s * (Real.sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹) • g := by
  let r := Real.sqrt (g.1 ^ 2 + g.2 ^ 2); have hr := sqrt_sq_add_sq_pos hg
  have hr2 : r ^ 2 = g.1 ^ 2 + g.2 ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : (g.1 * Real.cos θ + g.2 * Real.sin θ) ^ 2 = r ^ 2 := by rw [h, mul_pow, hs, one_mul]
    have horth : g.1 * Real.sin θ - g.2 * Real.cos θ = 0 :=
      sq_eq_zero_iff.mp (by linarith [inner_sq_add_orth_sq g θ])
    have hsolve (c g₁ : ℝ) (hc : r ^ 2 * c = g₁ * (s * r)) : c = s * r⁻¹ * g₁ := by
      have := mul_left_cancel₀ hr.ne' (by linear_combination hc : r * (r * c) = r * (s * g₁))
      field_simp [hr.ne']; rw [eq_div_iff hr.ne']; linarith
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · exact hsolve (Real.cos θ) g.1 (by rw [← h, hr2]; linear_combination -g.2 * horth)
    · exact hsolve (Real.sin θ) g.2 (by rw [← h, hr2]; linear_combination g.1 * horth)
  · have hc := congrArg Prod.fst h; have hs' := congrArg Prod.snd h
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc hs'
    rw [hc, hs']; field_simp [hr.ne']; rw [Real.sq_sqrt (by positivity)]

/-- Equality `|g · u(θ)| = ‖g‖` holds iff `u(θ) = ± ‖g‖⁻¹ • g`. -/
theorem inner_unit_abs_eq_norm_iff {g : ℝ × ℝ} (hg : g ≠ 0) (θ : ℝ) :
    |g.1 * Real.cos θ + g.2 * Real.sin θ| = Real.sqrt (g.1 ^ 2 + g.2 ^ 2) ↔
      (Real.cos θ, Real.sin θ) = (Real.sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g ∨
        (Real.cos θ, Real.sin θ) = -((Real.sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g) := by
  have hp := inner_unit_eq_sign_iff hg θ 1 (one_pow 2)
  have hn := inner_unit_eq_sign_iff hg θ (-1) (by norm_num)
  simp only [one_mul, neg_mul, neg_smul] at hp hn; rw [abs_eq (sqrt_sq_add_sq_pos hg).le, hp, hn]

/-- Equality `g · u(θ) = ‖g‖` holds iff `u(θ) = ‖g‖⁻¹ • g`. -/
theorem inner_unit_eq_norm_iff {g : ℝ × ℝ} (hg : g ≠ 0) (θ : ℝ) :
    g.1 * Real.cos θ + g.2 * Real.sin θ = Real.sqrt (g.1 ^ 2 + g.2 ^ 2) ↔
      (Real.cos θ, Real.sin θ) = (Real.sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g := by
  simpa using inner_unit_eq_sign_iff hg θ 1 (one_pow 2)

/-- `Lemma \label{standardpressure2}`: on `D' ⊆ chemEqLocus dGdξ`, `Q` const iff `ΔG° / T` const. -/
theorem const_Q_iff_const_stdGibbsChange_div_T_on_chemEqLocus {dGdξ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ}
    {R : ℝ} (hR : R ≠ 0) {Q : ℝ → ℝ → ℝ} {D' : Set (ℝ × ℝ)} (hD' : D' ⊆ chemEqLocus dGdξ)
    (hpos : ∀ p ∈ D', 0 < p.1 ∧ 0 < Q p.1 p.2)
    (hdG : ∀ p ∈ D', dGdξ p.1 p.2 = dG₀ p.1 + R * p.1 * Real.log (Q p.1 p.2)) :
    (∃ c : ℝ, ∀ p ∈ D', Q p.1 p.2 = c) ↔ ∃ k : ℝ, ∀ p ∈ D', dG₀ p.1 / p.1 = k := by
  have hrel (p) (hp : p ∈ D') : dG₀ p.1 / p.1 = -(R * Real.log (Q p.1 p.2)) := by
    have h1 := hdG p hp; rw [(isChemicalEquilibrium_def dGdξ _ _).mp (mem_chemEqLocus.mp (hD' hp))]
      at h1; field_simp [(hpos p hp).1.ne']; linarith
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨-(R * Real.log c), fun p hp ↦ by rw [hrel p hp, hc p hp]⟩,
    fun ⟨k, hk⟩ ↦ ⟨Real.exp (-k / R), fun p hp ↦ ?_⟩⟩
  have h1 := (hrel p hp).symm.trans (hk p hp)
  rw [← show Real.log (Q p.1 p.2) = -k / R by field_simp [hR]; linarith, Real.exp_log (hpos p hp).2]

/-- `Lemma \label{standardpressure2}`: on `C' ⊆ levelSetC Q c`, chem. eq. iff `ΔG°/T = -R ln c`. -/
theorem chemEq_on_levelSetC_iff {dGdξ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {R c : ℝ}
    {Q : ℝ → ℝ → ℝ} {C' : Set (ℝ × ℝ)} (hC' : C' ⊆ levelSetC Q c) (hT : ∀ p ∈ C', 0 < p.1)
    (hdG : ∀ p ∈ C', dGdξ p.1 p.2 = dG₀ p.1 + R * p.1 * Real.log (Q p.1 p.2)) :
    (∀ p ∈ C', IsChemicalEquilibrium dGdξ p.1 p.2) ↔ ∀ p ∈ C', dG₀ p.1 / p.1 = -(R * Real.log c) :=
  ⟨fun h p hp ↦ by
    have h1 := hdG p hp; rw [(isChemicalEquilibrium_def dGdξ _ _).mp (h p hp),
      mem_levelSetC.mp (hC' hp)] at h1; field_simp [(hT p hp).ne']; linarith,
   fun h p hp ↦ by
    have h1 := h p hp; rw [isChemicalEquilibrium_def, hdG p hp, mem_levelSetC.mp (hC' hp)]
    field_simp [(hT p hp).ne'] at h1; linarith⟩

/-- `Lemma \label{standardpressure2}`: for `ΔG° / T` inj., `Q` const on `D'` iff `T` const. -/
theorem const_Q_iff_const_T_on_chemEqLocus {dGdξ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {R : ℝ}
    (hR : R ≠ 0) {Q : ℝ → ℝ → ℝ} {D' : Set (ℝ × ℝ)} (hD' : D' ⊆ chemEqLocus dGdξ)
    (hpos : ∀ p ∈ D', 0 < p.1 ∧ 0 < Q p.1 p.2)
    (hdG : ∀ p ∈ D', dGdξ p.1 p.2 = dG₀ p.1 + R * p.1 * Real.log (Q p.1 p.2))
    (hinj : InjOn (fun T ↦ dG₀ T / T) (Ioi 0)) :
    (∃ c : ℝ, ∀ p ∈ D', Q p.1 p.2 = c) ↔ ∃ T₀ : ℝ, ∀ p ∈ D', p.1 = T₀ := by
  rw [const_Q_iff_const_stdGibbsChange_div_T_on_chemEqLocus hR hD' hpos hdG]
  refine ⟨fun ⟨k, hk⟩ ↦ D'.eq_empty_or_nonempty.elim (fun he ↦ ⟨1, fun _ hp ↦ by simp [he] at hp⟩)
    fun ⟨p₀, hp₀⟩ ↦ ⟨p₀.1, fun p hp ↦ hinj (hpos p hp).1 (hpos p₀ hp₀).1
      ((hk p hp).trans (hk p₀ hp₀).symm)⟩,
    fun ⟨T₀, hT₀⟩ ↦ ⟨dG₀ T₀ / T₀, fun p hp ↦ by rw [hT₀ p hp]⟩⟩

/-- `Lemma \label{standardpressure2}`: chem. & dynamic eq. feasible path is isothermal. -/
theorem chemAndDynamicEqPath_isStraightLine [Fintype ι] {dGdξ : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ}
    {R : ℝ} {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × (ι → ℝ)}
    (hche : IsChemicalEquilibriumPath dGdξ ν Q γ) (hdyn : IsDynamicEquilibriumPath ν Q γ)
    (hdG : ∀ t ∈ Icc (0 : ℝ) 1,
      dGdξ (γ t).1 (γ t).2.1 = dG₀ (γ t).1 + R * (γ t).1 * Real.log (Q (γ t).1 (γ t).2.1))
    (hinj : InjOn (fun T ↦ dG₀ T / T) (Ioi 0)) :
    IsStraightLineFeasiblePath ν Q (γ 0).2.1 (γ 0).1 (γ 1).2.1 γ := by
  obtain ⟨c, _, hc⟩ := hdyn.exists_levelSetC
  have hrel (t) (ht : t ∈ Icc (0 : ℝ) 1) : dG₀ (γ t).1 / (γ t).1 = -(R * Real.log c) := by
    have h1 := hdG t ht; rw [(isChemicalEquilibrium_def dGdξ _ _).mp (hche.2 t ht),
      mem_levelSetC.mp (hc t ht)] at h1; field_simp [(hche.1.2.1 t ht).1.ne']; linarith
  have hT_const (t) (ht : t ∈ Icc (0 : ℝ) 1) : (γ t).1 = (γ 0).1 :=
    hinj (hche.1.2.1 t ht).1 (hche.1.2.1 0 (left_mem_Icc.mpr zero_le_one)).1
      ((hrel t ht).trans (hrel 0 (left_mem_Icc.mpr zero_le_one)).symm)
  exact (isStraightLineFeasiblePath_def ν Q (γ 0).2.1 (γ 0).1 (γ 1).2.1 γ).mpr
    ⟨hche.1, rfl, rfl, hT_const 1 (right_mem_Icc.mpr zero_le_one), rfl, hT_const⟩

/-- `Lemma \label{standardpressure2}`: dynamic eq. path at standard pressure `Q (T t) P₀ = 1`. -/
theorem exists_dynamicEqPath_at_stdPressure [Fintype ι] [Nonempty ι] {ν : ι → ℝ}
    (hν : Fintype.card ι = 1 ∨ ν = 0 ∨ ∃ p q : ι, 0 < ν p ∧ ν q < 0)
    {P₀ : ℝ} (hP₀ : 0 < P₀) {T : ℝ → ℝ} (hT_diff : DifferentiableOn ℝ T (Icc 0 1))
    (hT_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T t) {Q : ℝ → ℝ → ℝ}
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q (T t) P₀ = 1) : ∃ γ : ℝ → ℝ × ℝ × (ι → ℝ),
      IsDynamicEquilibriumPath ν Q γ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = T t ∧ (γ t).2.1 = P₀ := by
  obtain ⟨n₀, hn₀_pos, hn₀_Q⟩ := exists_mole_activityQuotient_eq_one ν hν
  have hderiv (t) (ht : t ∈ Icc (0 : ℝ) 1) (i) : derivWithin (fun _ : ℝ ↦ n₀ i) (Icc 0 1) t = 0 :=
    derivWithin_eq_zero_of_const (fun _ _ ↦ rfl) t ht
  exact ⟨fun t ↦ (T t, P₀, n₀), (isDynamicEquilibriumPath_def _ _ _).mpr
    ⟨(isFeasiblePath_def _ _ _).mpr ⟨fun t ht ↦ (hT_diff t ht).prodMk
        ((differentiableWithinAt_const P₀).prodMk (differentiableWithinAt_const n₀)),
      fun t ht ↦ ⟨hT_pos t ht, hP₀, hn₀_pos⟩,
      fun t ht ↦ ⟨0, fun i ↦ by rw [mul_zero]; exact hderiv t ht i⟩,
      fun t ht ↦ by simp [hQ t ht, hn₀_Q]⟩, hderiv⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

end Papers.arxiv_2209_12363
