module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.Example2
public import Papers.arxiv_2212_13493.RadialCutoffSol

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 2: Erratum Refutations and Sharpness Counterexamples

Formalization of the refutations and sharpness witnesses for Example 2 (`arXiv:2212.13493`,
Section 2, `main.tex:739-907`):

* `Papers.«arxiv-2212.13493».not_isAlmostSemiMultiplicative_phiInv_example2Phi`:
  refutation of the literal small-$t$ exponent $-\nu$ in `(e2.2.2)` (`main.tex:752-758`) when
  $\nu < 0$, showing $\varphi^{-1}$ fails almost semi-multiplicativity `(1.7)`.
* `Papers.«arxiv-2212.13493».not_example2_literal_e223_at_neg_p`,
  `Papers.«arxiv-2212.13493».not_example2_literal_e223_at_neg_p_repaired`,
  `Papers.«arxiv-2212.13493».not_example2_literal_e223_at_neg_p_example2Phi`:
  explicit $s = -p$ counterexample $u(x) = \max(|x| - 1, 0)$ refuting literal `(e2.2.3)`
  (`main.tex:820`, $s \ge -p$) for every $n \ge 2$, $p > 1$, and any `IsPhiProfile n φ`.
* `Papers.«arxiv-2212.13493».example2_sharpness_nu_ge_neg_p_of_deriv`,
  `Papers.«arxiv-2212.13493».example2_sharpness_nu_ge_neg_p_repaired`,
  `Papers.«arxiv-2212.13493».example2_sharpness_nu_ge_neg_p_example2Phi`:
  first sharpness construction (`main.tex:824-871`, $\nu \ge -p$, $s \in \mathbb{R}$),
  $u(x) = \exp(\exp(|x|^{(p + |s|) / p})) - \exp(\exp(r_0^{(p + |s|) / p}))$ for $|x| > r_0$.
* `Papers.«arxiv-2212.13493».example2_sharpness_nu_lt_neg_p_s_lt_neg_p_of_deriv`,
  `Papers.«arxiv-2212.13493».example2_sharpness_nu_lt_neg_p_s_lt_neg_p_repaired`,
  `Papers.«arxiv-2212.13493».example2_sharpness_nu_lt_neg_p_s_lt_neg_p_example2Phi`:
  second sharpness construction (`main.tex:873-907`, $\nu < -p$, $s < -p$),
  $u(x) = \exp(|x|^{(s + p) / (p + \nu)}) - \exp(r_0^{(s + p) / (p + \nu)})$ for $|x| > r_0$.

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Section 2, Example 2 `(e2.2.2)` (`main.tex:752-758`):
  `not_isAlmostSemiMultiplicative_phiInv_example2Phi`.
* Section 2, Example 2 `(e2.2.3)` (`main.tex:820`):
  `not_example2_literal_e223_at_neg_p`.
* Section 2, Example 2 sharpness (`main.tex:824-907`, `(e2.2.4)`):
  `example2_sharpness_nu_ge_neg_p_of_deriv`,
  `example2_sharpness_nu_lt_neg_p_s_lt_neg_p_of_deriv`.

## Formalization notes

In `(e2.2.2)` (`main.tex:752-758`), the small-$t$ exponent $-\nu$ violates `(1.7)` whenever
$\nu < 0$. In `(e2.2.3)` (`main.tex:820`), the boundary value $s = -p$ admits non-trivial
nonnegative weak solutions whenever $n \ge 2$. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_13493

/-! ### 1. Refutation of literal `(e2.2.2)` when `ν < 0` -/

section RefuteE222

/-- Refutation of literal `(e2.2.2)` (`main.tex:752-758`): when $p > 1$ and $\nu < 0$, the
profile `example2Phi p ν` (with small-$t$ asymptotics $t^{p-1} \log^{-\nu}(1/t)$) fails
almost semi-multiplicativity `(1.7)` for its inverse $\varphi^{-1}$. -/
theorem not_isAlmostSemiMultiplicative_phiInv_example2Phi {p ν : ℝ}
    (hp : 1 < p) (hν : ν < 0) :
    ¬ Subadditive.IsAlmostSemiMultiplicative (phiInv (example2Phi p ν)) := by
  rintro ⟨c, hc_pos, _, hmul⟩
  have hprof : IsPhiProfile 1 (example2Phi p ν) := isPhiProfile_example2Phi hp ν
  set E := Real.exp (1 + |ν| / (p - 1))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  set C₀ := (Real.log (E + 1)) ^ (2 * ν)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  set K : ℝ := C₀⁻¹ * c ^ (-(p - 1)) * (3 : ℝ) ^ (-ν)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (max K 1 ^ (1 / (-ν))))
  set T₀ : ℝ := max (max (N : ℝ) 4) (max (E + c⁻¹ + 1) (max (2 * c⁻¹ + 2) c))
  have hT₀_ge_4 : 4 ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le (by norm_num) hT₀_ge_4
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans hT₀_gt1
  set t : ℝ := T₀⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hT₀_pos
  have ht_lt1 : t < 1 := inv_lt_one_of_one_lt₀ hT₀_gt1
  have hc_inv_t_lt1 : t ^ 2 / c < 1 := by
    have hT2_gt : 2 * c⁻¹ + 2 ≤ T₀ ^ 2 := by
      have h1 : 2 * c⁻¹ + 2 ≤ T₀ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      nlinarith
    have hc_mul : 1 < c * T₀ ^ 2 := by
      have hcT : 2 + 2 * c ≤ c * T₀ ^ 2 := by
        calc 2 + 2 * c = c * (2 * c⁻¹ + 2) := by field_simp [hc_pos.ne']
          _ ≤ c * T₀ ^ 2 := mul_le_mul_of_nonneg_left hT2_gt hc_pos.le
      linarith
    have hpow : t ^ 2 / c = (c * T₀ ^ 2)⁻¹ := by
      dsimp only [t]; rw [inv_pow, div_eq_mul_inv, mul_inv, mul_comm]
    rw [hpow]; exact inv_lt_one_of_one_lt₀ hc_mul
  set y : ℝ := example2Phi p ν t
  have hy_pos : 0 < y := example2Phi_pos ν ht_pos
  have hy_inv : phiInv (example2Phi p ν) y = t := phiInv_phi hprof ht_pos
  have h_asm := hmul y hy_pos y hy_pos
  rw [hy_inv] at h_asm
  have h_inv_le : phiInv (example2Phi p ν) (y * y) ≤ t ^ 2 / c := by
    rw [le_div_iff₀ hc_pos]; linarith
  have h_phi_le : y * y ≤ example2Phi p ν (t ^ 2 / c) := by
    have h1 := hprof.strictMonoOn_Ici.monotoneOn
      (mem_Ici.mpr (phiInv_nonneg hprof (y * y)))
      (mem_Ici.mpr (div_pos (pow_pos ht_pos 2) hc_pos).le) h_inv_le
    rwa [phi_phiInv hprof (mul_pos hy_pos hy_pos)] at h1
  have hy_eq : y = C₀ * t ^ (p - 1) * (Real.log (E + T₀)) ^ (-ν) := by
    dsimp only [y]
    rw [example2Phi_of_pos_of_lt_one ht_pos ht_lt1]
    dsimp only [t]
    rw [inv_inv]
  have htc_eq : example2Phi p ν (t ^ 2 / c) =
      C₀ * c ^ (-(p - 1)) * (t ^ 2) ^ (p - 1) * (Real.log (E + c * T₀ ^ 2)) ^ (-ν) := by
    have htc_pos : 0 < t ^ 2 / c := div_pos (pow_pos ht_pos 2) hc_pos
    rw [example2Phi_of_pos_of_lt_one htc_pos hc_inv_t_lt1]
    have hdiv_pow : (t ^ 2 / c) ^ (p - 1) = c ^ (-(p - 1)) * (t ^ 2) ^ (p - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow (pow_nonneg ht_pos.le 2) (inv_nonneg.mpr hc_pos.le),
        Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le, mul_comm]
    have hdiv_inv : (t ^ 2 / c)⁻¹ = c * T₀ ^ 2 := by
      dsimp only [t]; rw [inv_div, inv_pow, div_inv_eq_mul, mul_comm]
    rw [hdiv_pow, hdiv_inv]; ring
  rw [hy_eq, htc_eq] at h_phi_le
  have ht2_pow : (t ^ 2) ^ (p - 1) = t ^ (p - 1) * t ^ (p - 1) := by
    rw [sq, Real.mul_rpow ht_pos.le ht_pos.le]
  have hlog_T : 0 < Real.log (E + T₀) := Real.log_pos (by linarith)
  have hlog_cmp : Real.log (E + c * T₀ ^ 2) ≤ 3 * Real.log (E + T₀) := by
    have h_et_ge : E + c⁻¹ + 1 ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hEcT : E + c * T₀ ^ 2 ≤ (E + T₀) ^ 3 := by
      have hc_le : c ≤ T₀ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hE_le : E ≤ T₀ := by have : 0 < c⁻¹ := inv_pos.mpr hc_pos; linarith
      have h1 : E + c * T₀ ^ 2 ≤ T₀ + T₀ ^ 3 := by
        calc E + c * T₀ ^ 2
            ≤ T₀ + T₀ * T₀ ^ 2 :=
              add_le_add hE_le (mul_le_mul_of_nonneg_right hc_le (sq_nonneg T₀))
          _ = T₀ + T₀ ^ 3 := by ring
      have h2 : T₀ + T₀ ^ 3 ≤ (E + T₀) ^ 3 := by
        have hE1 : 1 ≤ E := hE_gt1.le
        calc T₀ + T₀ ^ 3 ≤ (1 + T₀) ^ 3 := by nlinarith [sq_nonneg T₀]
          _ ≤ (E + T₀) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      exact h1.trans h2
    calc Real.log (E + c * T₀ ^ 2)
        ≤ Real.log ((E + T₀) ^ 3) := Real.log_le_log (by positivity) hEcT
      _ = 3 * Real.log (E + T₀) := by rw [Real.log_pow]; norm_num
  have hlog_cancel : (Real.log (E + T₀)) ^ (-ν) ≤ K := by
    have hfac_pos : 0 < C₀ * (t ^ (p - 1) * t ^ (p - 1)) * (Real.log (E + T₀)) ^ (-ν) :=
      mul_pos (mul_pos hC₀_pos (mul_pos (Real.rpow_pos_of_pos ht_pos _)
        (Real.rpow_pos_of_pos ht_pos _))) (Real.rpow_pos_of_pos hlog_T _)
    have h1 : (C₀ * t ^ (p - 1) * Real.log (E + T₀) ^ (-ν)) *
          (C₀ * t ^ (p - 1) * Real.log (E + T₀) ^ (-ν)) =
        (C₀ * (Real.log (E + T₀)) ^ (-ν)) *
          (C₀ * (t ^ (p - 1) * t ^ (p - 1)) * (Real.log (E + T₀)) ^ (-ν)) := by ring
    have h2 : C₀ * c ^ (-(p - 1)) * (t ^ 2) ^ (p - 1) * Real.log (E + c * T₀ ^ 2) ^ (-ν) ≤
        (c ^ (-(p - 1)) * (3 : ℝ) ^ (-ν)) *
          (C₀ * (t ^ (p - 1) * t ^ (p - 1)) * (Real.log (E + T₀)) ^ (-ν)) := by
      have hr : Real.log (E + c * T₀ ^ 2) ^ (-ν) ≤ (3 : ℝ) ^ (-ν) * Real.log (E + T₀) ^ (-ν) := by
        have hEcT_gt1 : 1 < E + c * T₀ ^ 2 := by
          linarith [hE_gt1, mul_pos hc_pos (sq_pos_of_pos hT₀_pos)]
        calc Real.log (E + c * T₀ ^ 2) ^ (-ν)
            ≤ (3 * Real.log (E + T₀)) ^ (-ν) :=
              Real.rpow_le_rpow (Real.log_pos hEcT_gt1).le hlog_cmp (by linarith)
          _ = (3 : ℝ) ^ (-ν) * Real.log (E + T₀) ^ (-ν) :=
              Real.mul_rpow zero_le_three hlog_T.le
      rw [ht2_pow]
      calc C₀ * c ^ (-(p - 1)) * (t ^ (p - 1) * t ^ (p - 1)) * Real.log (E + c * T₀ ^ 2) ^ (-ν)
          ≤ C₀ * c ^ (-(p - 1)) * (t ^ (p - 1) * t ^ (p - 1)) *
              ((3 : ℝ) ^ (-ν) * Real.log (E + T₀) ^ (-ν)) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (c ^ (-(p - 1)) * (3 : ℝ) ^ (-ν)) *
              (C₀ * (t ^ (p - 1) * t ^ (p - 1)) * (Real.log (E + T₀)) ^ (-ν)) := by ring
    have h3 := (h1.symm.trans_le (h_phi_le.trans h2))
    have h4 := le_of_mul_le_mul_right h3 hfac_pos
    calc (Real.log (E + T₀)) ^ (-ν)
        = C₀⁻¹ * (C₀ * (Real.log (E + T₀)) ^ (-ν)) := by field_simp [hC₀_pos.ne']
      _ ≤ C₀⁻¹ * (c ^ (-(p - 1)) * (3 : ℝ) ^ (-ν)) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hC₀_pos.le)
      _ = K := by dsimp only [K]; ring
  have h_log_gt : max K 1 ^ (1 / (-ν)) < Real.log (E + T₀) := by
    have hNT : (N : ℝ) ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
    have hET : Real.exp (max K 1 ^ (1 / (-ν))) < E + T₀ := by linarith [hN, hE_gt1]
    calc max K 1 ^ (1 / (-ν))
        = Real.log (Real.exp (max K 1 ^ (1 / (-ν)))) := (Real.log_exp _).symm
      _ < Real.log (E + T₀) := Real.log_lt_log (Real.exp_pos _) hET
  have hpow_gt : max K 1 < (Real.log (E + T₀)) ^ (-ν) := by
    have h := Real.rpow_lt_rpow (by positivity) h_log_gt (by linarith : 0 < -ν)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : (-ν) ≠ 0),
      Real.rpow_one] at h
  linarith [le_max_left K 1]

end RefuteE222

/-! ### 2. Weight helper and refutation of literal `(e2.2.3)` at `s = -p` -/

section WeightHelper

private lemma memLploc_const_mul_max_rpow {n : ℕ} {c₁ r₀ s : ℝ} (hr₀ : 0 < r₀) :
    MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal)
      (fun x ↦ c₁ * (max ‖x‖ r₀) ^ s) := by
  intro R _
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ c₁ * (max ‖x‖ r₀) ^ s) :=
    continuous_const.mul ((continuous_norm.max continuous_const).rpow_const
      fun x ↦ Or.inl (lt_of_lt_of_le hr₀ (le_max_right _ _)).ne')
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hcont.continuousOn
  refine memLp_top_of_bound hcont.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem
    ((omegaBall (n := n) (⊤ : Opens (EuclideanSpace ℝ (Fin n))) R).isOpen.measurableSet)]
    with x hx
  exact hM x (Metric.ball_subset_closedBall hx.2)

end WeightHelper

section RefuteE223AtNegP

/-- Refutation of literal `(e2.2.3)` (`main.tex:820`, $s \ge -p$) at the critical exponent
$s = -p$: for any $n \ge 2$, $p > 1$, and any `IsPhiProfile n φ`, the function
$u(x) = \max(|x| - 1, 0)$ is a nontrivial nonnegative weak solution of
$\mathcal{L}_\varphi u \ge c(x) |u|^{p - 1}$ in $\mathbb{R}^n$ with
$c \in L_{\infty,\mathrm{loc}}(\mathbb{R}^n)$ satisfying `(e2.1.2)` ($c(x) \sim |x|^{-p}$). -/
theorem not_example2_literal_e223_at_neg_p {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ (-p) ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ (-p)) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) := by
  have : NeZero n := ⟨by omega⟩
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hφ1 : 0 < φ 1 := hφ.map_pos zero_lt_one
  set c₁ : ℝ := φ 1 * ((n : ℝ) - 1)
  have hc₁ : 0 < c₁ := mul_pos hφ1 hn1
  let c : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c₁ * (max ‖x‖ 1) ^ (-p)
  refine ⟨c, c₁, c₁, 1, hc₁, hc₁, zero_lt_one, memLploc_const_mul_max_rpow zero_lt_one,
    fun x ↦ mul_nonneg hc₁.le (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _),
    fun x hx ↦ ?_, ?_⟩
  · have hmax : max ‖x‖ 1 = ‖x‖ := max_eq_left hx.le
    dsimp only [c]; rw [hmax]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hsup, hunn, hnt⟩ := isWeakPhiSuperSol_radial_of_cutoff hp hφ zero_lt_one
      (fun r ↦ r - 1) (fun _ ↦ 1) (fun _ ↦ φ 1) (fun _ ↦ 0)
      (sub_self 1) ((continuous_id.sub continuous_const).continuousOn)
      (fun r _ ↦ by simpa using (hasDerivAt_id r).sub_const (1 : ℝ))
      continuousOn_const (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ rfl)
      (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ ⟨0, fun _ _ ↦ by norm_num⟩)
      (memLploc_const_mul_max_rpow zero_lt_one)
      (fun x ↦ mul_nonneg hc₁.le (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _))
      fun r hr x hxr ↦ by
        have hr_pos : 0 < r := zero_lt_one.trans hr
        have hmax : max ‖x‖ 1 = r := by rw [hxr]; exact max_eq_left hr.le
        have hpow_le : (r - 1) ^ (p - 1) ≤ r ^ (p - 1) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hr.le) (by linarith) hp1.le
        have hcomb : r ^ (-p) * r ^ (p - 1) = r⁻¹ := by
          rw [← Real.rpow_add hr_pos, show -p + (p - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
        rw [hmax]
        calc c₁ * r ^ (-p) * (r - 1) ^ (p - 1)
            ≤ c₁ * r ^ (-p) * r ^ (p - 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = c₁ * (r ^ (-p) * r ^ (p - 1)) := by ring
          _ = φ 1 * ((n : ℝ) - 1) * r⁻¹ := by dsimp [c₁]; rw [hcomb]
          _ = 0 + ((n : ℝ) - 1) / r * φ 1 := by ring
    exact ⟨_, _, hsup, hunn, hnt⟩

/-- Corollary of `not_example2_literal_e223_at_neg_p` for `example2PhiRepaired p ν`. -/
theorem not_example2_literal_e223_at_neg_p_repaired {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    (ν : ℝ) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ (-p) ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ (-p)) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (example2PhiRepaired p ν)
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) :=
  not_example2_literal_e223_at_neg_p hn hp (isPhiProfile_example2PhiRepaired hp ν)

/-- Corollary of `not_example2_literal_e223_at_neg_p` for `example2Phi p ν`. -/
theorem not_example2_literal_e223_at_neg_p_example2Phi {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    (ν : ℝ) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ (-p) ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ (-p)) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (example2Phi p ν)
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) :=
  not_example2_literal_e223_at_neg_p hn hp (isPhiProfile_example2Phi hp ν)

end RefuteE223AtNegP

/-! ### 3. First sharpness construction (`ν ≥ -p`, `s ∈ ℝ`, `main.tex:824-871`) -/

section SharpnessNuGeNegP

/-- First sharpness construction for Example 2 (`main.tex:824-871`): when $p > 1$, $\nu \ge -p$,
$s \in \mathbb{R}$, and $\varphi$ satisfies `(e2.2.4)`, the double-exponential radial function
$u(x) = \max(\exp(\exp(|x|^{(p+|s|)/p})) - \exp(\exp(r_0^{(p+|s|)/p})), 0)$ is a nontrivial
nonnegative weak solution of $\mathcal{L}_\varphi u \ge c(x) |u|^{p - 1}$ in $\mathbb{R}^n$ with
$c \in L_{\infty,\mathrm{loc}}(\mathbb{R}^n)$ satisfying `(e2.1.2)`. -/
theorem example2_sharpness_nu_ge_neg_p_of_deriv {n : ℕ} [NeZero n] {p ν : ℝ}
    (hp : 1 < p) (hν : -p ≤ ν) (s : ℝ) {φ φ' : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_top_deriv : ∃ a₁ a₂ T₁ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₁ ∧
      ∀ t ≥ T₁, HasDerivAt φ (φ' t) t ∧
        a₁ * t ^ (p - 2) * (Real.log t) ^ ν ≤ φ' t ∧
        φ' t ≤ a₂ * t ^ (p - 2) * (Real.log t) ^ ν) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ s ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ s) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) := by
  obtain ⟨a₁, a₂, T₁, ha₁, ha₂, hT₁, hφ'⟩ := h_top_deriv
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    linarith
  set α : ℝ := (p + |s|) / p
  have hα_ge1 : 1 ≤ α := by rw [le_div_iff₀ hp0]; linarith [abs_nonneg s]
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
  set r₀ : ℝ := max (max 1 (8 * α)) (Real.log (max T₁ 2) + 1)
  have hr₀_ge1 : 1 ≤ r₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_ge1
  let w : ℝ → ℝ := fun r ↦ Real.exp (Real.exp (r ^ α)) - Real.exp (Real.exp (r₀ ^ α))
  let w' : ℝ → ℝ := fun r ↦ α * r ^ (α - 1) * Real.exp (r ^ α) * Real.exp (Real.exp (r ^ α))
  let w'' : ℝ → ℝ := fun r ↦
    ((α - 1) * r⁻¹ + α * r ^ (α - 1) + α * r ^ (α - 1) * Real.exp (r ^ α)) * w' r
  let v : ℝ → ℝ := fun r ↦ φ (w' r)
  let v' : ℝ → ℝ := fun r ↦ φ' (w' r) * w'' r
  have hw'_pos : ∀ r > 0, 0 < w' r := fun r hr ↦ by dsimp [w']; positivity
  have hw_deriv : ∀ r > 0, HasDerivAt w (w' r) r := fun r hr ↦ by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * r ^ (α - 1)) r := by
      simpa using (hasDerivAt_id r).rpow_const (Or.inl hr.ne')
    refine ((hrpow.exp.exp).sub_const _).congr_deriv ?_
    dsimp [w']; ring
  have hw'_deriv : ∀ r > 0, HasDerivAt w' (w'' r) r := fun r hr ↦ by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * r ^ (α - 1)) r := by
      simpa using (hasDerivAt_id r).rpow_const (Or.inl hr.ne')
    have hrpow1 : HasDerivAt (fun t : ℝ ↦ α * t ^ (α - 1))
        (α * ((α - 1) * r ^ (α - 2))) r := by
      have h1 := ((hasDerivAt_id r).rpow_const (p := α - 1) (Or.inl hr.ne')).const_mul α
      simpa only [Function.comp_def, id_eq, one_mul, show α - 1 - 1 = α - 2 by ring] using h1
    have hmul := (hrpow1.mul hrpow.exp).mul hrpow.exp.exp
    refine hmul.congr_deriv ?_
    have hr_split : r ^ (α - 2) = r ^ (α - 1) * r⁻¹ := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
    dsimp only [w'', w', Pi.mul_apply]
    rw [hr_split]; ring
  have hw'_ge : ∀ r ≥ r₀, T₁ ≤ w' r ∧
      Real.exp (r ^ α) ≤ Real.log (w' r) ∧ Real.log (w' r) ≤ 2 * Real.exp (r ^ α) := by
    intro r hr
    have hr1 : 1 ≤ r := hr₀_ge1.trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrα_ge_r : r ≤ r ^ α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr1 hα_ge1
    have h8α_le : 8 * α ≤ r ^ α :=
      (((le_max_right 1 (8 * α)).trans (le_max_left _ _)).trans hr).trans hrα_ge_r
    have hu_ge8 : 8 ≤ r ^ α := by linarith
    have hu_ge1 : 1 ≤ r ^ α := by linarith
    have hpref_ge1 : 1 ≤ α * r ^ (α - 1) * Real.exp (r ^ α) := by
      have hr1_ge1 : 1 ≤ r ^ (α - 1) := Real.one_le_rpow hr1 (sub_nonneg.mpr hα_ge1)
      have hexp1 : 1 ≤ Real.exp (r ^ α) := Real.one_le_exp (by positivity)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hα_ge1 hr1_ge1) hexp1
    have hlog_le_exp : Real.log α + (α - 1) * Real.log r + r ^ α ≤ Real.exp (r ^ α) := by
      have hlogα : Real.log α ≤ α := (Real.log_le_sub_one_of_pos hα_pos).trans (by linarith)
      have hlogr : Real.log r ≤ r ^ α := (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
      have hmul_log : (α - 1) * Real.log r ≤ (α - 1) * r ^ α :=
        mul_le_mul_of_nonneg_left hlogr (sub_nonneg.mpr hα_ge1)
      have hhalf : r ^ α / 2 ≤ Real.exp (r ^ α / 2) := by
        linarith [Real.add_one_le_exp (r ^ α / 2)]
      have hexp_sq : (r ^ α / 2) ^ 2 ≤ Real.exp (r ^ α) := by
        have h1 : Real.exp (r ^ α) = Real.exp (r ^ α / 2) * Real.exp (r ^ α / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (r ^ α / 2)]
      nlinarith
    have hw'_gt_exp : Real.exp (Real.exp (r ^ α)) ≤ w' r := by
      have heq : w' r = (α * r ^ (α - 1) * Real.exp (r ^ α)) * Real.exp (Real.exp (r ^ α)) := by
        dsimp [w']
      rw [heq]
      exact le_mul_of_one_le_left (Real.exp_pos _).le hpref_ge1
    have hT₁_le : T₁ ≤ w' r := by
      have hlogT : Real.log (max T₁ 2) ≤ r := by
        linarith [le_max_right (max 1 (8 * α)) (Real.log (max T₁ 2) + 1)]
      have h1 : max T₁ 2 ≤ Real.exp (Real.exp (r ^ α)) := by
        have hexp_r : max T₁ 2 ≤ Real.exp r := by
          calc max T₁ 2 = Real.exp (Real.log (max T₁ 2)) := (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp r := Real.exp_le_exp.mpr hlogT
        have hexp_u : r ≤ Real.exp (r ^ α) :=
          hrα_ge_r.trans (by linarith [Real.add_one_le_exp (r ^ α)])
        exact hexp_r.trans (Real.exp_le_exp.mpr hexp_u)
      exact (le_max_left T₁ 2).trans (h1.trans hw'_gt_exp)
    have hlog_lo : Real.exp (r ^ α) ≤ Real.log (w' r) := by
      calc Real.exp (r ^ α) = Real.log (Real.exp (Real.exp (r ^ α))) := (Real.log_exp _).symm
        _ ≤ Real.log (w' r) := Real.log_le_log (Real.exp_pos _) hw'_gt_exp
    have hlog_hi : Real.log (w' r) ≤ 2 * Real.exp (r ^ α) := by
      have heq : Real.log (w' r) = Real.log α + (α - 1) * Real.log r + r ^ α +
          Real.exp (r ^ α) := by
        dsimp only [w']
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul hα_pos.ne' (Real.rpow_pos_of_pos hr_pos _).ne',
          Real.log_rpow hr_pos, Real.log_exp, Real.log_exp]
      linarith
    exact ⟨hT₁_le, hlog_lo, hlog_hi⟩
  have hw_cont : ContinuousOn w (Ioi 0) :=
    (Real.continuous_exp.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne'))).sub
      continuousOn_const
  have hw'_cont : ContinuousOn w' (Ioi 0) := by
    have hc1 : ContinuousOn (fun r : ℝ ↦ α * r ^ (α - 1)) (Ioi 0) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')
    have hc2 : ContinuousOn (fun r : ℝ ↦ Real.exp (r ^ α)) (Ioi 0) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')
    exact (hc1.mul hc2).mul (Real.continuous_exp.comp_continuousOn hc2)
  have hv_deriv : ∀ r > r₀, HasDerivAt v (v' r) r := fun r hr ↦
    (hφ' (w' r) (hw'_ge r hr.le).1).1.comp r (hw'_deriv r (hr₀_pos.trans hr))
  have hv'_bdd : ∀ R > r₀, ∃ M : ℝ, ∀ r ∈ Ioc r₀ R, |v' r| ≤ M := fun R _ ↦ by
    let F_bd : ℝ → ℝ := fun r ↦ a₂ * (w' r) ^ (p - 2) * (Real.log (w' r)) ^ ν * |w'' r|
    have hw'_Icc : ContinuousOn w' (Icc r₀ R) := hw'_cont.mono fun _ hr ↦ hr₀_pos.trans_le hr.1
    have hw''_Icc : ContinuousOn w'' (Icc r₀ R) := by
      have hr_inv : ContinuousOn (fun r : ℝ ↦ (α - 1) * r⁻¹) (Icc r₀ R) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun _ hr ↦ (hr₀_pos.trans_le hr.1).ne')
      have hpow : ContinuousOn (fun r : ℝ ↦ α * r ^ (α - 1)) (Icc r₀ R) :=
        continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (hr₀_pos.trans_le hr.1).ne')
      have hexp : ContinuousOn (fun r : ℝ ↦ Real.exp (r ^ α)) (Icc r₀ R) :=
        Real.continuous_exp.comp_continuousOn
          (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (hr₀_pos.trans_le hr.1).ne')
      exact ((hr_inv.add hpow).add (hpow.mul hexp)).mul hw'_Icc
    have hF_cont : ContinuousOn F_bd (Icc r₀ R) := by
      have hp_w' : ContinuousOn (fun r ↦ (w' r) ^ (p - 2)) (Icc r₀ R) :=
        hw'_Icc.rpow_const fun r hr ↦ Or.inl (hw'_pos r (hr₀_pos.trans_le hr.1)).ne'
      have hlog_w' : ContinuousOn (fun r ↦ Real.log (w' r)) (Icc r₀ R) :=
        hw'_Icc.log fun r hr ↦ (hw'_pos r (hr₀_pos.trans_le hr.1)).ne'
      have hlog_pow : ContinuousOn (fun r ↦ (Real.log (w' r)) ^ ν) (Icc r₀ R) :=
        hlog_w'.rpow_const fun r hr ↦
          Or.inl (Real.log_pos (hT₁.trans_le (hw'_ge r hr.1).1)).ne'
      exact ((continuousOn_const.mul hp_w').mul hlog_pow).mul hw''_Icc.abs
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
    refine ⟨M, fun r hr ↦ ?_⟩
    have hIcc : r ∈ Icc r₀ R := Ioc_subset_Icc_self hr
    obtain ⟨_, hφ'_lo, hφ'_hi⟩ := hφ' (w' r) (hw'_ge r hIcc.1).1
    have hlog_pos : 0 < Real.log (w' r) := Real.log_pos (hT₁.trans_le (hw'_ge r hIcc.1).1)
    have hw'_p : 0 < w' r := hw'_pos r (hr₀_pos.trans_le hIcc.1)
    have hφ'_nn : 0 ≤ φ' (w' r) := le_trans (by positivity) hφ'_lo
    have hle_bd : |v' r| ≤ F_bd r := by
      dsimp only [v', F_bd]; rw [abs_mul, abs_of_nonneg hφ'_nn]
      exact mul_le_mul_of_nonneg_right hφ'_hi (abs_nonneg _)
    exact hle_bd.trans ((le_abs_self (F_bd r)).trans (hM r hIcc))
  set c₁ : ℝ := a₁ * α ^ p * min 1 ((2 : ℝ) ^ ν)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let c : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c₁ * (max ‖x‖ r₀) ^ s
  refine ⟨c, c₁, c₁, r₀, hc₁, hc₁, hr₀_pos, memLploc_const_mul_max_rpow hr₀_pos,
    fun x ↦ mul_nonneg hc₁.le (Real.rpow_nonneg (le_trans hr₀_pos.le (le_max_right _ _)) _),
    fun x hx ↦ ?_, ?_⟩
  · dsimp only [c]; rw [max_eq_left hx.le]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hsup, hunn, hnt⟩ := isWeakPhiSuperSol_radial_of_cutoff hp hφ hr₀_pos
      w w' v v' (sub_self _) hw_cont hw_deriv hw'_cont hw'_pos
      (fun _ _ ↦ rfl) hv_deriv hv'_bdd (c := c) (memLploc_const_mul_max_rpow hr₀_pos)
      (fun x ↦ mul_nonneg hc₁.le (Real.rpow_nonneg (le_trans hr₀_pos.le (le_max_right _ _)) _))
      fun r hr x hxr ↦ by
        have hr_ge : r₀ ≤ r := hr.le
        have hr1 : 1 ≤ r := hr₀_ge1.trans hr_ge
        have hr_pos : 0 < r := zero_lt_one.trans_le hr1
        obtain ⟨hT₁_r, hlog_lo, hlog_hi⟩ := hw'_ge r hr_ge
        obtain ⟨_, hφ'_lo, _⟩ := hφ' (w' r) hT₁_r
        have hw'_p : 0 < w' r := hw'_pos r hr_pos
        have hw''_lb : α * r ^ (α - 1) * Real.exp (r ^ α) * w' r ≤ w'' r := by
          dsimp only [w'']
          have h1 : 0 ≤ ((α - 1) * r⁻¹ + α * r ^ (α - 1)) * w' r :=
            mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hα_ge1) (inv_nonneg.mpr hr_pos.le))
              (by positivity)) hw'_p.le
          linarith
        have hlog_pos : 0 < Real.log (w' r) := Real.log_pos (hT₁.trans_le hT₁_r)
        have hφ'_nn : 0 ≤ φ' (w' r) := le_trans (by positivity) hφ'_lo
        have hstep1 : a₁ * (w' r) ^ (p - 1) * (α * r ^ (α - 1) * Real.exp (r ^ α)) *
            (Real.log (w' r)) ^ ν ≤ v' r := by
          have hmul_w' : (w' r) ^ (p - 2) * w' r = (w' r) ^ (p - 1) := by
            nth_rw 2 [← Real.rpow_one (w' r)]
            rw [← Real.rpow_add hw'_p]; congr 1; ring
          calc a₁ * (w' r) ^ (p - 1) * (α * r ^ (α - 1) * Real.exp (r ^ α)) *
                (Real.log (w' r)) ^ ν
              = a₁ * (w' r) ^ (p - 2) * (Real.log (w' r)) ^ ν *
                  (α * r ^ (α - 1) * Real.exp (r ^ α) * w' r) := by rw [← hmul_w']; ring
            _ ≤ φ' (w' r) * (α * r ^ (α - 1) * Real.exp (r ^ α) * w' r) :=
                  mul_le_mul_of_nonneg_right hφ'_lo (by positivity)
            _ ≤ φ' (w' r) * w'' r := mul_le_mul_of_nonneg_left hw''_lb hφ'_nn
        have hw_le_exp : 0 ≤ w r ∧ w r ≤ Real.exp (Real.exp (r ^ α)) := by
          have hmono : r₀ ^ α ≤ r ^ α := Real.rpow_le_rpow hr₀_pos.le hr_ge hα_pos.le
          have hsub : Real.exp (Real.exp (r₀ ^ α)) ≤ Real.exp (Real.exp (r ^ α)) :=
            Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hmono)
          exact ⟨sub_nonneg.mpr hsub, by dsimp [w]; linarith [Real.exp_pos (Real.exp (r₀ ^ α))]⟩
        have hw_pow : (w r) ^ (p - 1) ≤ (Real.exp (Real.exp (r ^ α))) ^ (p - 1) :=
          Real.rpow_le_rpow hw_le_exp.1 hw_le_exp.2 hp1.le
        have hpref_pow : α ^ p * r ^ s * (Real.exp (r ^ α)) ^ p ≤
            (α * r ^ (α - 1) * Real.exp (r ^ α)) ^ (p - 1) *
              (α * r ^ (α - 1) * Real.exp (r ^ α)) := by
          have h_p1_p : (α * r ^ (α - 1) * Real.exp (r ^ α)) ^ (p - 1) *
              (α * r ^ (α - 1) * Real.exp (r ^ α)) =
              (α * r ^ (α - 1) * Real.exp (r ^ α)) ^ p := by
            nth_rw 2 [← Real.rpow_one (α * r ^ (α - 1) * Real.exp (r ^ α))]
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          rw [h_p1_p, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
            Real.mul_rpow hα_pos.le (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le]
          have hexp_s : s ≤ (α - 1) * p := by
            dsimp only [α]; field_simp [hp0.ne']; linarith [le_abs_self s]
          have hr_le : r ^ s ≤ r ^ ((α - 1) * p) :=
            Real.rpow_le_rpow_of_exponent_le hr1 hexp_s
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by positivity))
            (by positivity)
        have hexp_nu : min 1 ((2 : ℝ) ^ ν) ≤ (Real.exp (r ^ α)) ^ p * (Real.log (w' r)) ^ ν := by
          have hexp_ge1 : 1 ≤ Real.exp (r ^ α) := Real.one_le_exp (by positivity)
          have hpn_nn : 0 ≤ p + ν := by linarith
          have hlog_nu : min 1 ((2 : ℝ) ^ ν) * (Real.exp (r ^ α)) ^ ν ≤ (Real.log (w' r)) ^ ν := by
            rcases le_or_gt 0 ν with hν0 | hν0
            · calc min 1 ((2 : ℝ) ^ ν) * (Real.exp (r ^ α)) ^ ν
                  ≤ 1 * (Real.exp (r ^ α)) ^ ν :=
                    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
                _ = (Real.exp (r ^ α)) ^ ν := one_mul _
                _ ≤ (Real.log (w' r)) ^ ν := Real.rpow_le_rpow (Real.exp_pos _).le hlog_lo hν0
            · have hmul2 : (2 : ℝ) ^ ν * (Real.exp (r ^ α)) ^ ν = (2 * Real.exp (r ^ α)) ^ ν :=
                (Real.mul_rpow zero_le_two (Real.exp_pos _).le).symm
              calc min 1 ((2 : ℝ) ^ ν) * (Real.exp (r ^ α)) ^ ν
                  ≤ (2 : ℝ) ^ ν * (Real.exp (r ^ α)) ^ ν :=
                    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
                _ = (2 * Real.exp (r ^ α)) ^ ν := hmul2
                _ ≤ (Real.log (w' r)) ^ ν :=
                    Real.rpow_le_rpow_of_nonpos ((Real.exp_pos _).trans_le hlog_lo)
                      hlog_hi hν0.le
          have hcomb : (Real.exp (r ^ α)) ^ p * (Real.exp (r ^ α)) ^ ν =
              (Real.exp (r ^ α)) ^ (p + ν) := (Real.rpow_add (Real.exp_pos _) _ _).symm
          calc min 1 ((2 : ℝ) ^ ν)
              ≤ min 1 ((2 : ℝ) ^ ν) * (Real.exp (r ^ α)) ^ (p + ν) :=
                le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hexp_ge1 hpn_nn)
            _ = (Real.exp (r ^ α)) ^ p * (min 1 ((2 : ℝ) ^ ν) * (Real.exp (r ^ α)) ^ ν) := by
                rw [← hcomb]; ring
            _ ≤ (Real.exp (r ^ α)) ^ p * (Real.log (w' r)) ^ ν :=
                mul_le_mul_of_nonneg_left hlog_nu (by positivity)
        have hv_tail : 0 ≤ ((n : ℝ) - 1) / r * v r :=
          mul_nonneg (div_nonneg hn1 hr_pos.le) (hφ.map_pos (hw'_pos r hr_pos)).le
        have hc_eval : c x = c₁ * r ^ s := by
          dsimp only [c]
          rw [hxr, max_eq_left hr_ge]
        rw [hc_eval]
        have hw'_split : (w' r) ^ (p - 1) =
            (α * r ^ (α - 1) * Real.exp (r ^ α)) ^ (p - 1) *
              (Real.exp (Real.exp (r ^ α))) ^ (p - 1) := by
          dsimp only [w']
          exact Real.mul_rpow (by positivity) (Real.exp_pos _).le
        have hc_le_v' : c₁ * r ^ s * (w r) ^ (p - 1) ≤ v' r := by
          calc c₁ * r ^ s * (w r) ^ (p - 1)
              = a₁ * (α ^ p * r ^ s * min 1 ((2 : ℝ) ^ ν)) * (w r) ^ (p - 1) := by
                dsimp [c₁]; ring
            _ ≤ a₁ * (α ^ p * r ^ s * ((Real.exp (r ^ α)) ^ p * (Real.log (w' r)) ^ ν)) *
                  (Real.exp (Real.exp (r ^ α))) ^ (p - 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_nu (by positivity)) ha₁.le)
                  hw_pow (Real.rpow_nonneg hw_le_exp.1 _) (by positivity)
            _ = a₁ * ((α ^ p * r ^ s * (Real.exp (r ^ α)) ^ p) *
                  (Real.exp (Real.exp (r ^ α))) ^ (p - 1)) * (Real.log (w' r)) ^ ν := by ring
            _ ≤ a₁ * (((α * r ^ (α - 1) * Real.exp (r ^ α)) ^ (p - 1) *
                  (α * r ^ (α - 1) * Real.exp (r ^ α))) *
                  (Real.exp (Real.exp (r ^ α))) ^ (p - 1)) * (Real.log (w' r)) ^ ν :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hpref_pow (by positivity)) ha₁.le) (by positivity)
            _ = a₁ * (w' r) ^ (p - 1) * (α * r ^ (α - 1) * Real.exp (r ^ α)) *
                  (Real.log (w' r)) ^ ν := by rw [hw'_split]; ring
            _ ≤ v' r := hstep1
        linarith
    exact ⟨_, _, hsup, hunn, hnt⟩

/-- Corollary of `example2_sharpness_nu_ge_neg_p_of_deriv` for `example2PhiRepaired p ν`. -/
theorem example2_sharpness_nu_ge_neg_p_repaired {n : ℕ} [NeZero n] {p ν : ℝ}
    (hp : 1 < p) (hν : -p ≤ ν) (s : ℝ) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ s ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ s) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (example2PhiRepaired p ν)
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) :=
  example2_sharpness_nu_ge_neg_p_of_deriv hp hν s (isPhiProfile_example2PhiRepaired hp ν)
    (example2PhiRepaired_deriv_asymp_top hp ν)

/-- Corollary of `example2_sharpness_nu_ge_neg_p_of_deriv` for `example2Phi p ν`. -/
theorem example2_sharpness_nu_ge_neg_p_example2Phi {n : ℕ} [NeZero n] {p ν : ℝ}
    (hp : 1 < p) (hν : -p ≤ ν) (s : ℝ) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ s ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ s) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (example2Phi p ν)
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) :=
  example2_sharpness_nu_ge_neg_p_of_deriv hp hν s (isPhiProfile_example2Phi hp ν)
    (example2Phi_deriv_asymp_top hp ν)

end SharpnessNuGeNegP

/-! ### 4. Second sharpness construction (`ν < -p`, `s < -p`, `main.tex:873-907`) -/

section SharpnessNuLtNegP

/-- Second sharpness construction for Example 2 (`main.tex:873-907`): when $p > 1$, $\nu < -p$,
$s < -p$, and $\varphi$ satisfies `(e2.2.4)`, the radial function
$u(x) = \max(\exp(|x|^{(s + p)/(p + \nu)}) - \exp(r_0^{(s + p)/(p + \nu)}), 0)$ is a nontrivial
nonnegative weak solution of $\mathcal{L}_\varphi u \ge c(x) |u|^{p - 1}$ in $\mathbb{R}^n$ with
$c \in L_{\infty,\mathrm{loc}}(\mathbb{R}^n)$ satisfying `(e2.1.2)`. -/
theorem example2_sharpness_nu_lt_neg_p_s_lt_neg_p_of_deriv {n : ℕ} [NeZero n] {p ν s : ℝ}
    (hp : 1 < p) (hν : ν < -p) (hs : s < -p) {φ φ' : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_top_deriv : ∃ a₁ a₂ T₁ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₁ ∧
      ∀ t ≥ T₁, HasDerivAt φ (φ' t) t ∧
        a₁ * t ^ (p - 2) * (Real.log t) ^ ν ≤ φ' t ∧
        φ' t ≤ a₂ * t ^ (p - 2) * (Real.log t) ^ ν) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ s ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ s) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) := by
  obtain ⟨a₁, a₂, T₁, ha₁, ha₂, hT₁, hφ'⟩ := h_top_deriv
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    linarith
  have hsp_neg : s + p < 0 := by linarith
  have hpν_neg : p + ν < 0 := by linarith
  set β : ℝ := (s + p) / (p + ν)
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg hsp_neg hpν_neg
  set k : ℕ := ⌈|β - 1|⌉₊ + 1
  set M : ℕ := ⌈(k : ℝ) / β⌉₊ + 1
  have hkM_le : (k : ℝ) ≤ (M : ℝ) * β := by
    have h1 : (k : ℝ) / β ≤ (M : ℝ) := by
      have hc := Nat.le_ceil ((k : ℝ) / β)
      push_cast [M]; linarith
    exact (div_le_iff₀ hβ_pos).mp h1
  set C_big : ℝ := max β β⁻¹ * (2 * ((M : ℝ) + 1)) ^ (M + 1)
  set U₀ : ℝ := max (max 1 (2 * max (1 - β) 1 / β)) (max C_big (2 * Real.log (max T₁ 2)))
  have hU₀_ge1 : 1 ≤ U₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hU₀_pos : 0 < U₀ := zero_lt_one.trans_le hU₀_ge1
  set r₀ : ℝ := max 1 (U₀ ^ (1 / β))
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_ge1
  let w : ℝ → ℝ := fun r ↦ Real.exp (r ^ β) - Real.exp (r₀ ^ β)
  let w' : ℝ → ℝ := fun r ↦ β * r ^ (β - 1) * Real.exp (r ^ β)
  let w'' : ℝ → ℝ := fun r ↦ ((β * r ^ β + (β - 1)) / r) * w' r
  let v : ℝ → ℝ := fun r ↦ φ (w' r)
  let v' : ℝ → ℝ := fun r ↦ φ' (w' r) * w'' r
  have hw'_pos : ∀ r > 0, 0 < w' r := fun r hr ↦ by dsimp [w']; positivity
  have hw_deriv : ∀ r > 0, HasDerivAt w (w' r) r := fun r hr ↦ by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ β) (β * r ^ (β - 1)) r := by
      simpa using (hasDerivAt_id r).rpow_const (Or.inl hr.ne')
    refine ((hrpow.exp).sub_const _).congr_deriv ?_
    dsimp [w']; ring
  have hw'_deriv : ∀ r > 0, HasDerivAt w' (w'' r) r := fun r hr ↦ by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ β) (β * r ^ (β - 1)) r := by
      simpa using (hasDerivAt_id r).rpow_const (Or.inl hr.ne')
    have hrpow1 : HasDerivAt (fun t : ℝ ↦ β * t ^ (β - 1))
        (β * ((β - 1) * r ^ (β - 2))) r := by
      have h1 := ((hasDerivAt_id r).rpow_const (p := β - 1) (Or.inl hr.ne')).const_mul β
      simpa only [Function.comp_def, id_eq, one_mul, show β - 1 - 1 = β - 2 by ring] using h1
    refine (hrpow1.mul hrpow.exp).congr_deriv ?_
    have hr_split : r ^ (β - 2) = r ^ (β - 1) * r⁻¹ := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
    have hr_split2 : r ^ β = r * r ^ (β - 1) := by
      nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr]; congr 1; ring
    dsimp only [w'', w']
    rw [hr_split, hr_split2]; field_simp [hr.ne']; ring
  have hw_bounds : ∀ r ≥ r₀,
      T₁ ≤ w' r ∧
      (1 / 2 : ℝ) * r ^ β ≤ Real.log (w' r) ∧
      Real.log (w' r) ≤ 2 * r ^ β ∧
      (β / 2) * r ^ (β - 1) * w' r ≤ w'' r := by
    intro r hr
    have hr1 : 1 ≤ r := hr₀_ge1.trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hu_ge_U₀ : U₀ ≤ r ^ β := by
      have h1 : U₀ ^ (1 / β) ≤ r := (le_max_right 1 _).trans hr
      have h2 := Real.rpow_le_rpow (by positivity) h1 hβ_pos.le
      rwa [← Real.rpow_mul hU₀_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at h2
    have hu_pos : 0 < r ^ β := Real.rpow_pos_of_pos hr_pos _
    have hC_le_u : C_big ≤ r ^ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hu_ge_U₀
    have h2M_pos : 0 < 2 * ((M : ℝ) + 1) := by positivity
    have hpow_exp : (r ^ β / (2 * ((M : ℝ) + 1))) ^ (M + 1) ≤ Real.exp (r ^ β / 2) := by
      have h1 : 0 ≤ r ^ β / (2 * ((M : ℝ) + 1)) := by positivity
      have h2 : r ^ β / (2 * ((M : ℝ) + 1)) ≤ Real.exp (r ^ β / (2 * ((M : ℝ) + 1))) := by
        linarith [Real.add_one_le_exp (r ^ β / (2 * ((M : ℝ) + 1)))]
      calc (r ^ β / (2 * ((M : ℝ) + 1))) ^ (M + 1)
          ≤ (Real.exp (r ^ β / (2 * ((M : ℝ) + 1)))) ^ (M + 1) := pow_le_pow_left₀ h1 h2 _
        _ = Real.exp (((M + 1 : ℕ) : ℝ) * (r ^ β / (2 * ((M : ℝ) + 1)))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp (r ^ β / 2) := by congr 1; push_cast; field_simp
    have hmax_le_exp : max β β⁻¹ * (r ^ β) ^ M ≤ Real.exp (r ^ β / 2) := by
      have h1 : max β β⁻¹ * (2 * ((M : ℝ) + 1)) ^ (M + 1) * (r ^ β) ^ M ≤
          (r ^ β) * (r ^ β) ^ M :=
        mul_le_mul_of_nonneg_right hC_le_u (by positivity)
      have h2 : max β β⁻¹ * (r ^ β) ^ M ≤ (r ^ β / (2 * ((M : ℝ) + 1))) ^ (M + 1) := by
        rw [div_pow, le_div_iff₀ (pow_pos h2M_pos _)]
        calc max β β⁻¹ * (r ^ β) ^ M * (2 * ((M : ℝ) + 1)) ^ (M + 1)
            = max β β⁻¹ * (2 * ((M : ℝ) + 1)) ^ (M + 1) * (r ^ β) ^ M := by ring
          _ ≤ (r ^ β) * (r ^ β) ^ M := h1
          _ = (r ^ β) ^ (M + 1) := (pow_succ' (r ^ β) M).symm
      exact h2.trans hpow_exp
    have hk_ge_abs : |β - 1| ≤ (k : ℝ) := by
      have := Nat.le_ceil |β - 1|; push_cast [k]; linarith
    have hr_beta_le : r ^ (β - 1) ≤ (r ^ β) ^ M := by
      have hexp : β - 1 ≤ (M : ℝ) * β := (le_abs_self _).trans (hk_ge_abs.trans hkM_le)
      calc r ^ (β - 1) ≤ r ^ ((M : ℝ) * β) := Real.rpow_le_rpow_of_exponent_le hr1 hexp
        _ = (r ^ β) ^ (M : ℝ) := by rw [mul_comm, Real.rpow_mul hr_pos.le]
        _ = (r ^ β) ^ M := Real.rpow_natCast _ M
    have hr_inv_beta_le : (r ^ (β - 1))⁻¹ ≤ (r ^ β) ^ M := by
      have hexp : 1 - β ≤ (M : ℝ) * β := by
        linarith [neg_le_abs (β - 1), hk_ge_abs, hkM_le]
      rw [← Real.rpow_neg hr_pos.le, show -(β - 1) = 1 - β by ring]
      calc r ^ (1 - β) ≤ r ^ ((M : ℝ) * β) := Real.rpow_le_rpow_of_exponent_le hr1 hexp
        _ = (r ^ β) ^ (M : ℝ) := by rw [mul_comm, Real.rpow_mul hr_pos.le]
        _ = (r ^ β) ^ M := Real.rpow_natCast _ M
    have hpref_hi : β * r ^ (β - 1) ≤ Real.exp (r ^ β / 2) :=
      (mul_le_mul (le_max_left β β⁻¹) hr_beta_le (by positivity) (by positivity)).trans
        hmax_le_exp
    have hpref_lo : Real.exp (-(r ^ β / 2)) ≤ β * r ^ (β - 1) := by
      have hinv : (β * r ^ (β - 1))⁻¹ ≤ Real.exp (r ^ β / 2) := by
        rw [mul_inv]
        exact (mul_le_mul (le_max_right β β⁻¹) hr_inv_beta_le (by positivity) (by positivity)).trans
          hmax_le_exp
      calc Real.exp (-(r ^ β / 2)) = (Real.exp (r ^ β / 2))⁻¹ := Real.exp_neg _
        _ ≤ ((β * r ^ (β - 1))⁻¹)⁻¹ := inv_anti₀ (by positivity) hinv
        _ = β * r ^ (β - 1) := inv_inv _
    have hT₁_r : T₁ ≤ w' r := by
      have hlogT : 2 * Real.log (max T₁ 2) ≤ r ^ β :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hu_ge_U₀
      have hexp_half : max T₁ 2 ≤ Real.exp (r ^ β / 2) := by
        calc max T₁ 2 = Real.exp (Real.log (max T₁ 2)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (r ^ β / 2) := Real.exp_le_exp.mpr (by linarith)
      have hw'_exp : Real.exp (r ^ β / 2) ≤ w' r := by
        dsimp only [w']
        calc Real.exp (r ^ β / 2) = Real.exp (-(r ^ β / 2)) * Real.exp (r ^ β) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ β * r ^ (β - 1) * Real.exp (r ^ β) :=
              mul_le_mul_of_nonneg_right hpref_lo (Real.exp_pos _).le
      exact (le_max_left T₁ 2).trans (hexp_half.trans hw'_exp)
    have hlog_pref : -(r ^ β / 2) ≤ Real.log (β * r ^ (β - 1)) ∧
        Real.log (β * r ^ (β - 1)) ≤ r ^ β / 2 := by
      refine ⟨?_, ?_⟩
      · calc -(r ^ β / 2) = Real.log (Real.exp (-(r ^ β / 2))) := (Real.log_exp _).symm
          _ ≤ Real.log (β * r ^ (β - 1)) := Real.log_le_log (Real.exp_pos _) hpref_lo
      · calc Real.log (β * r ^ (β - 1)) ≤ Real.log (Real.exp (r ^ β / 2)) :=
              Real.log_le_log (by positivity) hpref_hi
          _ = r ^ β / 2 := Real.log_exp _
    have hlog_w' : Real.log (w' r) = Real.log (β * r ^ (β - 1)) + r ^ β := by
      dsimp only [w']
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have hw''_lb : (β / 2) * r ^ (β - 1) * w' r ≤ w'' r := by
      have h1m : 2 * max (1 - β) 1 / β ≤ r ^ β :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hu_ge_U₀
      have h1_le : 1 - β ≤ (β / 2) * r ^ β := by
        have h2 := (div_le_iff₀ hβ_pos).mp h1m
        linarith [le_max_left (1 - β) 1]
      have hnum : (β / 2) * r ^ β ≤ β * r ^ β + (β - 1) := by linarith
      have hdiv : (β / 2) * r ^ (β - 1) ≤ (β * r ^ β + (β - 1)) / r := by
        have hr_split : r ^ β / r = r ^ (β - 1) := by
          nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_sub hr_pos]
        calc (β / 2) * r ^ (β - 1) = ((β / 2) * r ^ β) / r := by rw [← hr_split]; ring
          _ ≤ (β * r ^ β + (β - 1)) / r := div_le_div_of_nonneg_right hnum hr_pos.le
      dsimp only [w'']
      exact mul_le_mul_of_nonneg_right hdiv (hw'_pos r hr_pos).le
    exact ⟨hT₁_r, by linarith, by linarith, hw''_lb⟩
  have hw_cont : ContinuousOn w (Ioi 0) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')).sub
      continuousOn_const
  have hw'_cont : ContinuousOn w' (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
      Or.inl (mem_Ioi.mp hr).ne')).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne'))
  have hv_deriv : ∀ r > r₀, HasDerivAt v (v' r) r := fun r hr ↦
    (hφ' (w' r) (hw_bounds r hr.le).1).1.comp r (hw'_deriv r (hr₀_pos.trans hr))
  have hv'_bdd : ∀ R > r₀, ∃ M : ℝ, ∀ r ∈ Ioc r₀ R, |v' r| ≤ M := fun R _ ↦ by
    let F_bd : ℝ → ℝ := fun r ↦ a₂ * (w' r) ^ (p - 2) * (Real.log (w' r)) ^ ν * |w'' r|
    have hw'_Icc : ContinuousOn w' (Icc r₀ R) := hw'_cont.mono fun _ hr ↦ hr₀_pos.trans_le hr.1
    have hw''_Icc : ContinuousOn w'' (Icc r₀ R) := by
      have hpow : ContinuousOn (fun r : ℝ ↦ β * r ^ β) (Icc r₀ R) :=
        continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (hr₀_pos.trans_le hr.1).ne')
      have hnum : ContinuousOn (fun r : ℝ ↦ β * r ^ β + (β - 1)) (Icc r₀ R) :=
        hpow.add continuousOn_const
      exact (hnum.div continuousOn_id fun _ hr ↦ (hr₀_pos.trans_le hr.1).ne').mul hw'_Icc
    have hF_cont : ContinuousOn F_bd (Icc r₀ R) := by
      have hp_w' : ContinuousOn (fun r ↦ (w' r) ^ (p - 2)) (Icc r₀ R) :=
        hw'_Icc.rpow_const fun r hr ↦ Or.inl (hw'_pos r (hr₀_pos.trans_le hr.1)).ne'
      have hlog_w' : ContinuousOn (fun r ↦ Real.log (w' r)) (Icc r₀ R) :=
        hw'_Icc.log fun r hr ↦ (hw'_pos r (hr₀_pos.trans_le hr.1)).ne'
      have hlog_pow : ContinuousOn (fun r ↦ (Real.log (w' r)) ^ ν) (Icc r₀ R) :=
        hlog_w'.rpow_const fun r hr ↦
          Or.inl (Real.log_pos (hT₁.trans_le (hw_bounds r hr.1).1)).ne'
      exact ((continuousOn_const.mul hp_w').mul hlog_pow).mul hw''_Icc.abs
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
    refine ⟨M, fun r hr ↦ ?_⟩
    have hIcc : r ∈ Icc r₀ R := Ioc_subset_Icc_self hr
    obtain ⟨_, hφ'_lo, hφ'_hi⟩ := hφ' (w' r) (hw_bounds r hIcc.1).1
    have hlog_pos : 0 < Real.log (w' r) := Real.log_pos (hT₁.trans_le (hw_bounds r hIcc.1).1)
    have hw'_p : 0 < w' r := hw'_pos r (hr₀_pos.trans_le hIcc.1)
    have hφ'_nn : 0 ≤ φ' (w' r) := le_trans (by positivity) hφ'_lo
    have hle_bd : |v' r| ≤ F_bd r := by
      dsimp only [v', F_bd]; rw [abs_mul, abs_of_nonneg hφ'_nn]
      exact mul_le_mul_of_nonneg_right hφ'_hi (abs_nonneg _)
    exact hle_bd.trans ((le_abs_self (F_bd r)).trans (hM r hIcc))
  set c₁ : ℝ := a₁ * (β ^ p / 2) * (2 : ℝ) ^ ν
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let c : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c₁ * (max ‖x‖ r₀) ^ s
  refine ⟨c, c₁, c₁, r₀, hc₁, hc₁, hr₀_pos, memLploc_const_mul_max_rpow hr₀_pos,
    fun x ↦ mul_nonneg hc₁.le (Real.rpow_nonneg (le_trans hr₀_pos.le (le_max_right _ _)) _),
    fun x hx ↦ ?_, ?_⟩
  · dsimp only [c]; rw [max_eq_left hx.le]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hsup, hunn, hnt⟩ := isWeakPhiSuperSol_radial_of_cutoff hp hφ hr₀_pos
      w w' v v' (sub_self _) hw_cont hw_deriv hw'_cont hw'_pos
      (fun _ _ ↦ rfl) hv_deriv hv'_bdd (c := c) (memLploc_const_mul_max_rpow hr₀_pos)
      (fun x ↦ mul_nonneg hc₁.le (Real.rpow_nonneg (le_trans hr₀_pos.le (le_max_right _ _)) _))
      fun r hr x hxr ↦ by
        have hr_ge : r₀ ≤ r := hr.le
        have hr_pos : 0 < r := hr₀_pos.trans hr
        obtain ⟨hT₁_r, hlog_lo, hlog_hi, hw''_lb⟩ := hw_bounds r hr_ge
        obtain ⟨_, hφ'_lo, _⟩ := hφ' (w' r) hT₁_r
        have hw'_p : 0 < w' r := hw'_pos r hr_pos
        have hlog_pos : 0 < Real.log (w' r) := Real.log_pos (hT₁.trans_le hT₁_r)
        have hφ'_nn : 0 ≤ φ' (w' r) := le_trans (by positivity) hφ'_lo
        have hstep1 : a₁ * (β / 2) * (w' r) ^ (p - 1) * r ^ (β - 1) * (Real.log (w' r)) ^ ν ≤
            v' r := by
          have hmul_w' : (w' r) ^ (p - 2) * w' r = (w' r) ^ (p - 1) := by
            nth_rw 2 [← Real.rpow_one (w' r)]
            rw [← Real.rpow_add hw'_p]; congr 1; ring
          calc a₁ * (β / 2) * (w' r) ^ (p - 1) * r ^ (β - 1) * (Real.log (w' r)) ^ ν
              = a₁ * (w' r) ^ (p - 2) * (Real.log (w' r)) ^ ν * ((β / 2) * r ^ (β - 1) * w' r) := by
                  rw [← hmul_w']; ring
            _ ≤ φ' (w' r) * ((β / 2) * r ^ (β - 1) * w' r) :=
                  mul_le_mul_of_nonneg_right hφ'_lo (by positivity)
            _ ≤ φ' (w' r) * w'' r := mul_le_mul_of_nonneg_left hw''_lb hφ'_nn
        have hw_le_exp : 0 ≤ w r ∧ w r ≤ Real.exp (r ^ β) := by
          have hsub : Real.exp (r₀ ^ β) ≤ Real.exp (r ^ β) :=
            Real.exp_le_exp.mpr (Real.rpow_le_rpow hr₀_pos.le hr_ge hβ_pos.le)
          exact ⟨sub_nonneg.mpr hsub, by dsimp [w]; linarith [Real.exp_pos (r₀ ^ β)]⟩
        have hw_pow : (w r) ^ (p - 1) ≤ (Real.exp (r ^ β)) ^ (p - 1) :=
          Real.rpow_le_rpow hw_le_exp.1 hw_le_exp.2 hp1.le
        have hlog_nu : (2 : ℝ) ^ ν * r ^ (β * ν) ≤ (Real.log (w' r)) ^ ν := by
          have hlog_pos : 0 < Real.log (w' r) := by
            have := Real.rpow_pos_of_pos hr_pos β; linarith
          calc (2 : ℝ) ^ ν * r ^ (β * ν)
              = (2 : ℝ) ^ ν * (r ^ β) ^ ν := by rw [← Real.rpow_mul hr_pos.le]
            _ = (2 * r ^ β) ^ ν := (Real.mul_rpow zero_le_two (Real.rpow_nonneg hr_pos.le _)).symm
            _ ≤ (Real.log (w' r)) ^ ν := Real.rpow_le_rpow_of_nonpos hlog_pos hlog_hi (by linarith)
        have hpow_comb : β ^ p * r ^ s =
            β * ((β * r ^ (β - 1)) ^ (p - 1) * r ^ (β - 1) * r ^ (β * ν)) := by
          rw [Real.mul_rpow hβ_pos.le (Real.rpow_nonneg hr_pos.le _),
            ← Real.rpow_mul hr_pos.le]
          have hbp : β * (β ^ (p - 1)) = β ^ p := by
            nth_rw 1 [← Real.rpow_one β]; rw [← Real.rpow_add hβ_pos]; congr 1; ring
          have hr_exp : r ^ ((β - 1) * (p - 1)) * r ^ (β - 1) * r ^ (β * ν) = r ^ s := by
            rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1
            have hβ_eq : β * (p + ν) = s + p := by
              dsimp only [β]; exact div_mul_cancel₀ _ hpν_neg.ne
            linarith
          calc β ^ p * r ^ s = (β * β ^ (p - 1)) * (r ^ ((β - 1) * (p - 1)) *
                  r ^ (β - 1) * r ^ (β * ν)) := by rw [hbp, hr_exp]
            _ = β * (β ^ (p - 1) * r ^ ((β - 1) * (p - 1)) * r ^ (β - 1) * r ^ (β * ν)) := by ring
        have hw'_split : (w' r) ^ (p - 1) =
            (β * r ^ (β - 1)) ^ (p - 1) * (Real.exp (r ^ β)) ^ (p - 1) := by
          dsimp only [w']; exact Real.mul_rpow (by positivity) (Real.exp_pos _).le
        have hv_tail : 0 ≤ ((n : ℝ) - 1) / r * v r :=
          mul_nonneg (div_nonneg hn1 hr_pos.le) (hφ.map_pos (hw'_pos r hr_pos)).le
        have hmax : max ‖x‖ r₀ = r := by rw [hxr]; exact max_eq_left hr_ge
        dsimp only [c]; rw [hmax]
        have hc_le_v' : c₁ * r ^ s * (w r) ^ (p - 1) ≤ v' r := by
          calc c₁ * r ^ s * (w r) ^ (p - 1)
              = a₁ * ((2 : ℝ) ^ ν / 2) * (β ^ p * r ^ s) * (w r) ^ (p - 1) := by
                dsimp [c₁]; ring
            _ = a₁ * (β / 2) * ((β * r ^ (β - 1)) ^ (p - 1) * r ^ (β - 1)) *
                  ((2 : ℝ) ^ ν * r ^ (β * ν)) * (w r) ^ (p - 1) := by
                rw [hpow_comb]; ring
            _ ≤ a₁ * (β / 2) * ((β * r ^ (β - 1)) ^ (p - 1) * r ^ (β - 1)) *
                  (Real.log (w' r)) ^ ν * (Real.exp (r ^ β)) ^ (p - 1) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_nu (by positivity))
                  hw_pow (Real.rpow_nonneg hw_le_exp.1 _) (by positivity)
            _ = a₁ * (β / 2) * (w' r) ^ (p - 1) * r ^ (β - 1) * (Real.log (w' r)) ^ ν := by
                rw [hw'_split]; ring
            _ ≤ v' r := hstep1
        linarith
    exact ⟨_, _, hsup, hunn, hnt⟩

/-- Corollary of `example2_sharpness_nu_lt_neg_p_s_lt_neg_p_of_deriv` for
`example2PhiRepaired p ν`. -/
theorem example2_sharpness_nu_lt_neg_p_s_lt_neg_p_repaired {n : ℕ} [NeZero n] {p ν s : ℝ}
    (hp : 1 < p) (hν : ν < -p) (hs : s < -p) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ s ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ s) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (example2PhiRepaired p ν)
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) :=
  example2_sharpness_nu_lt_neg_p_s_lt_neg_p_of_deriv hp hν hs
    (isPhiProfile_example2PhiRepaired hp ν) (example2PhiRepaired_deriv_asymp_top hp ν)

/-- Corollary of `example2_sharpness_nu_lt_neg_p_s_lt_neg_p_of_deriv` for `example2Phi p ν`. -/
theorem example2_sharpness_nu_lt_neg_p_s_lt_neg_p_example2Phi {n : ℕ} [NeZero n] {p ν s : ℝ}
    (hp : 1 < p) (hν : ν < -p) (hs : s < -p) :
    ∃ (c : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ r₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧
      MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ →
        c₁ * ‖x‖ ^ s ≤ c x ∧ c x ≤ c₂ * ‖x‖ ^ s) ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (example2Phi p ν)
          (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
        ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) :=
  example2_sharpness_nu_lt_neg_p_s_lt_neg_p_of_deriv hp hν hs
    (isPhiProfile_example2Phi hp ν) (example2Phi_deriv_asymp_top hp ν)

end SharpnessNuLtNegP

section NontrivialNonVacuity

/-- Joint non-vacuity witness with a **nontrivial** (`¬ u =ᵐ 0`) nonnegative supersolution:
`IsKonkovSystem`, `(t2.1.1)`, `(t2.2.1)`, `IsWeakPhiSuperSol`, `VanishesOnBoundary`, `0 ≤ u`, and
`¬ (u =ᵐ 0)` are simultaneously inhabited at `n = 2`, `p = 2`, `ν = -3`, `s = -3`. -/
theorem konkovSystem_nontrivial_supersol_nonvacuous :
    ∃ (φ : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (r₀ σ : ℝ) (f g : ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsKonkovSystem 2 ⊤ φ F r₀ σ f g ∧
      IntegrableOn (targetIntegrand21 φ g) (Ioi 1) volume ∧
      IntegrableOn (targetIntegrand22 φ g) (Ioi 1) volume ∧
      IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) φ F u gradU ∧
      VanishesOnBoundary (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) u ∧
      (∀ᵐ x ∂volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin 2))), 0 ≤ u x) ∧
      ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))] 0) := by
  have hp : (1 : ℝ) < 2 := by norm_num
  have hν : (-3 : ℝ) < -2 := by norm_num
  have hs : (-3 : ℝ) < -2 := by norm_num
  obtain ⟨c, c₁, _, r₀, hc₁, _, hr₀, _, hc_nn, hc_asymp, u, gradU, hsup, hu_nn, hu_nt⟩ :=
    example2_sharpness_nu_lt_neg_p_s_lt_neg_p_repaired (n := 2) hp hν hs
  let φ : ℝ → ℝ := example2PhiRepaired 2 (-3)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ c x * |t| ^ ((2 : ℝ) - 1)
  set r₀' := max (2 * r₀) 2
  have hr₀' : 0 < r₀' := lt_max_of_lt_left (mul_pos zero_lt_two hr₀)
  set c_scale : ℝ := c₁ * (2 : ℝ) ^ (-3 : ℝ)
  have hc_scale : 0 < c_scale := mul_pos hc₁ (by positivity)
  let f : ℝ → ℝ := fun r ↦ c_scale * r ^ (-3 : ℝ)
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ ((2 : ℝ) - 1) else 0
  have hprof : IsPhiProfile 2 φ := isPhiProfile_example2PhiRepaired hp (-3)
  have hφ_asm : Subadditive.IsAlmostSemiMultiplicative (phiInv φ) :=
    isAlmostSemiMultiplicative_phiInv_example2PhiRepaired (n := 2) hp (by norm_num)
  have hg_asm : Subadditive.IsAlmostSemiMultiplicative g := by
    refine ⟨1, zero_lt_one, ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact Real.rpow_pos_of_pos ht _
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos ht₁ ht₂) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h,
        Real.mul_rpow ht₁.le ht₂.le, one_mul]
  have hsys : IsKonkovSystem 2 ⊤ φ F r₀' 2 f g := by
    refine ⟨isUnboundedOpen_top, hprof, hφ_asm,
      fun x _ t _ ↦ mul_nonneg (hc_nn x) (Real.rpow_nonneg (abs_nonneg t) _),
      hr₀', fun r hr ↦ ?_, one_lt_two, fun r hr t ht x hx ↦ ?_,
      fun r hr ↦ mul_nonneg hc_scale.le (Real.rpow_nonneg (hr₀'.le.trans hr) _),
      ?_, fun R _ ↦ ?_, hg_asm,
      Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const,
      fun a b ha _ ↦ ?_⟩
    · refine ⟨r • EuclideanSpace.single 0 1, Set.mem_univ _, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (hr₀'.le.trans hr)]
    · rw [mem_omegaAnnulus_iff] at hx
      have hr_ge_2r₀ : 2 * r₀ ≤ r := (le_max_left _ _).trans hr
      have hr_pos : 0 < r := hr₀'.trans_le hr
      have hx_gt : r₀ < ‖x‖ := by linarith [hx.2.2]
      have hx_pos : 0 < ‖x‖ := hr₀.trans hx_gt
      have hfr_le : f r ≤ c x := by
        calc c₁ * (2 : ℝ) ^ (-3 : ℝ) * r ^ (-3 : ℝ)
            = c₁ * ((2 : ℝ) ^ (-3 : ℝ) * r ^ (-3 : ℝ)) := by ring
          _ = c₁ * (2 * r) ^ (-3 : ℝ) := by rw [Real.mul_rpow zero_le_two hr_pos.le]
          _ ≤ c₁ * ‖x‖ ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hx_pos hx.2.1.le (by norm_num)) hc₁.le
          _ ≤ c x := (hc_asymp x hx_gt).1
      dsimp only [F, g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right hfr_le (Real.rpow_nonneg ht.le _)
    · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (hr₀'.trans hr).ne')).aestronglyMeasurable measurableSet_Ioi)
    · refine ⟨c_scale * r₀' ^ (-3 : ℝ), ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr₀' (mem_Icc.mp hr).1 (by norm_num)) hc_scale.le
    · refine ⟨a ^ ((2 : ℝ) - 1), b ^ ((2 : ℝ) - 1), Real.rpow_pos_of_pos ha _, fun t ht ↦ ?_⟩
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_le ht.1) h]
      exact ⟨Real.rpow_le_rpow ha.le ht.1 (by norm_num),
        Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 (by norm_num)⟩
  exact ⟨φ, F, r₀', 2, f, g, u, gradU, hsys,
    integrableOn_targetIntegrand21_of_asymp hp hν hprof (example2PhiRepaired_asymp_top 2 (-3)),
    integrableOn_targetIntegrand22_of_asymp hp hν hprof (example2PhiRepaired_asymp_top 2 (-3)),
    hsup, vanishesOnBoundary_top hsup.1, .of_forall hu_nn, hu_nt⟩

end NontrivialNonVacuity

end Papers.arxiv_2212_13493
