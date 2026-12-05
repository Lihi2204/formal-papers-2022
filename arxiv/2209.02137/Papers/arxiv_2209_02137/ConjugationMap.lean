module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Kunde, "There is no complete
   numerical invariant for smooth conjugacy of circle diffeomorphisms", arXiv:2209.02137v1,
   https://arxiv.org/abs/2209.02137v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02137.ModelMap

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift

/-!
# Section 4.1 (Part II): Cyclic Conjugation Diffeomorphisms and Lemma 4.7 (`lem:normH`)

Formalization of the $q$-cyclic smooth circle diffeomorphisms $h_{q_n}$ and $h_{\mathbf{a}, n}$,
equation `eq:equiv`, equation `eq:t`, equation `eq:normh`, and Lemma 4.7 (`lem:normH`), together
with the Subsection 5.1 rescaled variant $\overline{h}_{q_n}$ of Philipp Kunde's *There is no
complete numerical invariant for smooth conjugacy of circle diffeomorphisms* (`arXiv:2209.02137`):

- Unified $s$-rescaled $q$-cyclic $C^\infty$ real lift `scaledCyclicLift s q t` and circle
  diffeomorphism `scaledCyclicDiff` ($s = 1$ gives $h_{q_n}$ in §4.1; $s = 2^{n+1}$ gives
  $\overline{h}_{q_n}$ in §5.1).
- Commutation `scaledCyclicDiff_comm_rot_div` (`eq:equiv`), pointwise fixing of
  $(q^{-1}\mathbb{Z})/\mathbb{Z}$, and uniform $C^0$ displacement bound $\le 1 / q$ for both $h$
  and $h^{-1}$.
- Stage parameter $t_n = q_n^{1 - 2n}$ (`stageParamT`, `eq:t`), stage conjugation diffeomorphism
  `stageConjDiff`, stage norm bound `symmCkNorm_stageConjDiff_le` (`eq:normh`), and Lemma 4.7
  (`lem:normH`, `exists_symmCkNorm_comp_stageConjDiff_le`).
-/

public section

namespace Papers.arxiv_2209_02137

open Dynamics Filter Function Set
open scoped ContDiff Topology

section CyclicLiftAndNormBounds

/-- Unified $s$-rescaled $q$-cyclic real lift
$F_{s, q, t}(x) = x + (sq)^{-1} \delta_t(s \cdot \mathrm{fract}(qx))$:
- $s = 1$ gives the lift of $\tilde{h}_n = \hat{h}_{t_n}$ in Subsection 4.1;
- $s = 2^{n+1}$ gives the lift of $\breve{h}_{t_n}$ in Subsection 5.1. -/
@[expose] noncomputable def scaledCyclicLift (s q : ℕ) (t x : ℝ) : ℝ :=
  x + ((s : ℝ) * (q : ℝ))⁻¹ * hatHDelta t ((s : ℝ) * Int.fract ((q : ℝ) * x))

/-- Definitional unfolding of `scaledCyclicLift`. -/
lemma scaledCyclicLift_def (s q : ℕ) (t x : ℝ) :
    scaledCyclicLift s q t x =
      x + ((s : ℝ) * (q : ℝ))⁻¹ * hatHDelta t ((s : ℝ) * Int.fract ((q : ℝ) * x)) := rfl

/-- Equivariance $F_{s, q, t}(x + m / q) = F_{s, q, t}(x) + m / q$ for all $m \in \mathbb{Z}$ and
$q \ge 1$. -/
theorem scaledCyclicLift_add_div (s : ℕ) {q : ℕ} (hq : 1 ≤ q) (t x : ℝ) (m : ℤ) :
    scaledCyclicLift s q t (x + (m : ℝ) / (q : ℝ)) =
      scaledCyclicLift s q t x + (m : ℝ) / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold scaledCyclicLift
  have hmul : (q : ℝ) * (x + (m : ℝ) / (q : ℝ)) = (q : ℝ) * x + (m : ℤ) := by
    field_simp [hq0]
  rw [hmul, Int.fract_add_intCast]
  ring

/-- $1$-equivariance $F_{s, q, t}(x + 1) = F_{s, q, t}(x) + 1$ for $q \ge 1$. -/
theorem scaledCyclicLift_add_one (s : ℕ) {q : ℕ} (hq : 1 ≤ q) (t x : ℝ) :
    scaledCyclicLift s q t (x + 1) = scaledCyclicLift s q t x + 1 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : ℝ) = ((q : ℤ) : ℝ) / (q : ℝ) := by push_cast; exact (div_self hq0).symm
  nth_rw 1 [h1]
  rw [scaledCyclicLift_add_div s hq t x q, ← h1]

/-- $F_{s, q, t}$ fixes every rational point $m / q$ ($m \in \mathbb{Z}$) when
$0 < t \le 1 / 20$. -/
theorem scaledCyclicLift_div_int (s : ℕ) {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht0 : 0 < t)
    (ht20 : t ≤ 1 / 20) (m : ℤ) :
    scaledCyclicLift s q t ((m : ℝ) / (q : ℝ)) = (m : ℝ) / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold scaledCyclicLift
  rw [mul_div_cancel₀ _ hq0, Int.fract_intCast, mul_zero,
    hatHDelta_eq_zero_of_le ht0 ht20 ht0.le, mul_zero, add_zero]

private lemma scaledCyclicLift_eventuallyEq_id_of_mul_eq_int {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q)
    {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) {x₀ : ℝ} {m : ℤ} (hm : (q : ℝ) * x₀ = m) :
    scaledCyclicLift s q t =ᶠ[𝓝 x₀] id := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  let δ : ℝ := t / ((s : ℝ) * (q : ℝ))
  have hδ : 0 < δ := by positivity
  have hx₀ : x₀ = (m : ℝ) / (q : ℝ) := eq_div_of_mul_eq hq_pos.ne' (by linarith)
  filter_upwards [Ioo_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)]
    with y hy
  rw [hx₀] at hy
  have hts_lt1 : t / (s : ℝ) < 1 := by
    rw [div_lt_one hs_pos]; linarith
  rcases le_or_gt ((m : ℝ) / (q : ℝ)) y with hmy | hmy
  · have hqy_ge : (m : ℝ) ≤ (q : ℝ) * y := (div_le_iff₀' hq_pos).mp hmy
    have hqy_lt : (q : ℝ) * y < (m : ℝ) + t / (s : ℝ) := by
      have h1 : (q : ℝ) * y < (q : ℝ) * ((m : ℝ) / (q : ℝ) + δ) :=
        mul_lt_mul_of_pos_left hy.2 hq_pos
      dsimp only [δ] at h1
      have heq : (q : ℝ) * ((m : ℝ) / (q : ℝ) + t / ((s : ℝ) * (q : ℝ))) =
          (m : ℝ) + t / (s : ℝ) := by field_simp [hq_pos.ne', hs_pos.ne']
      rwa [heq] at h1
    have hfl : ⌊(q : ℝ) * y⌋ = m := Int.floor_eq_iff.mpr ⟨hqy_ge, by linarith⟩
    have hfr_le : (s : ℝ) * Int.fract ((q : ℝ) * y) ≤ t := by
      rw [Int.fract, hfl]
      have hsub : (q : ℝ) * y - (m : ℝ) < t / (s : ℝ) := by linarith
      calc (s : ℝ) * ((q : ℝ) * y - (m : ℝ)) ≤ (s : ℝ) * (t / (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hsub.le hs_pos.le
        _ = t := mul_div_cancel₀ t hs_pos.ne'
    unfold scaledCyclicLift
    rw [hatHDelta_eq_zero_of_le ht0 ht20 hfr_le, mul_zero, add_zero]; rfl
  · have hqy_lt : (q : ℝ) * y < (m : ℝ) := (lt_div_iff₀' hq_pos).mp hmy
    have hqy_gt : (m : ℝ) - t / (s : ℝ) < (q : ℝ) * y := by
      have h1 : (q : ℝ) * ((m : ℝ) / (q : ℝ) - δ) < (q : ℝ) * y :=
        mul_lt_mul_of_pos_left hy.1 hq_pos
      dsimp only [δ] at h1
      have heq : (q : ℝ) * ((m : ℝ) / (q : ℝ) - t / ((s : ℝ) * (q : ℝ))) =
          (m : ℝ) - t / (s : ℝ) := by field_simp [hq_pos.ne', hs_pos.ne']
      rwa [heq] at h1
    have hfl : ⌊(q : ℝ) * y⌋ = m - 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr_ge : 1 - t ≤ (s : ℝ) * Int.fract ((q : ℝ) * y) := by
      rw [Int.fract, hfl]; push_cast
      have hsub : 1 - t / (s : ℝ) < (q : ℝ) * y - ((m : ℝ) - 1) := by linarith
      calc 1 - t ≤ (s : ℝ) - t := by linarith
        _ = (s : ℝ) * (1 - t / (s : ℝ)) := by field_simp [hs_pos.ne']
        _ ≤ (s : ℝ) * ((q : ℝ) * y - ((m : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hsub.le hs_pos.le
    unfold scaledCyclicLift
    rw [hatHDelta_eq_zero_of_ge ht0 ht20 hfr_ge, mul_zero, add_zero]; rfl

private lemma scaledCyclicLift_eventuallyEq_affine_of_not_int {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q)
    (t : ℝ) {x₀ : ℝ} (hnot : ∀ m : ℤ, (q : ℝ) * x₀ ≠ m) :
    let m : ℤ := ⌊(q : ℝ) * x₀⌋
    scaledCyclicLift s q t =ᶠ[𝓝 x₀] fun y ↦
      (m : ℝ) / (q : ℝ) +
        ((s : ℝ) * (q : ℝ))⁻¹ * hatHBase t ((s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ)) := by
  intro m
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hm_lt : (m : ℝ) < (q : ℝ) * x₀ := lt_of_le_of_ne (Int.floor_le _) (hnot m).symm
  have hm_gt : (q : ℝ) * x₀ < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hx_lo : (m : ℝ) / (q : ℝ) < x₀ := (div_lt_iff₀' hq_pos).mpr hm_lt
  have hx_hi : x₀ < ((m : ℝ) + 1) / (q : ℝ) := (lt_div_iff₀' hq_pos).mpr hm_gt
  filter_upwards [Ioo_mem_nhds hx_lo hx_hi] with y hy
  have hfl : ⌊(q : ℝ) * y⌋ = m := Int.floor_eq_iff.mpr
    ⟨(div_le_iff₀' hq_pos).mp hy.1.le, (lt_div_iff₀' hq_pos).mp hy.2⟩
  change scaledCyclicLift s q t y = (m : ℝ) / (q : ℝ) +
    ((s : ℝ) * (q : ℝ))⁻¹ * hatHBase t ((s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ))
  rw [scaledCyclicLift_def, hatHBase_def, Int.fract, hfl]
  have harg : (s : ℝ) * ((q : ℝ) * y - (m : ℝ)) = (s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ) := by
    ring
  rw [harg]
  field_simp [hs_pos.ne', hq_pos.ne']; ring

/-- `scaledCyclicLift s q t` is $C^\infty$ on all of $\mathbb{R}$ whenever $s \ge 1$, $q \ge 1$,
and $0 < t \le 1 / 20$. -/
theorem contDiff_scaledCyclicLift {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ} (ht0 : 0 < t)
    (ht20 : t ≤ 1 / 20) : ContDiff ℝ ∞ (scaledCyclicLift s q t) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hint : ∃ m : ℤ, (q : ℝ) * x₀ = m
  · obtain ⟨m, hm⟩ := hint
    exact contDiff_id.contDiffAt.congr_of_eventuallyEq
      (scaledCyclicLift_eventuallyEq_id_of_mul_eq_int hs hq ht0 ht20 hm)
  · push Not at hint
    have hsm : ContDiff ℝ ∞ (fun y : ℝ ↦ (⌊(q : ℝ) * x₀⌋ : ℝ) / (q : ℝ) +
        ((s : ℝ) * (q : ℝ))⁻¹ *
          hatHBase t ((s : ℝ) * (q : ℝ) * y - (s : ℝ) * (⌊(q : ℝ) * x₀⌋ : ℝ))) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_hatHBase t).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    exact hsm.contDiffAt.congr_of_eventuallyEq
      (scaledCyclicLift_eventuallyEq_affine_of_not_int hs hq t hint)

/-- Uniform derivative lower bound $F_{s, q, t}'(x) \ge t > 0$ on all of $\mathbb{R}$. -/
theorem deriv_scaledCyclicLift_ge {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ} (ht0 : 0 < t)
    (ht20 : t ≤ 1 / 20) (x₀ : ℝ) :
    t ≤ deriv (scaledCyclicLift s q t) x₀ := by
  by_cases hint : ∃ m : ℤ, (q : ℝ) * x₀ = m
  · obtain ⟨m, hm⟩ := hint
    rw [Filter.EventuallyEq.deriv_eq
      (scaledCyclicLift_eventuallyEq_id_of_mul_eq_int hs hq ht0 ht20 hm), deriv_id]
    linarith
  · push Not at hint
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    let m : ℤ := ⌊(q : ℝ) * x₀⌋
    rw [Filter.EventuallyEq.deriv_eq (scaledCyclicLift_eventuallyEq_affine_of_not_int hs hq t hint)]
    have h1 : HasDerivAt (fun y : ℝ ↦ (s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ))
        ((s : ℝ) * (q : ℝ)) x₀ := by
      have h := ((hasDerivAt_id' x₀).const_mul ((s : ℝ) * (q : ℝ))).sub_const ((s : ℝ) * (m : ℝ))
      rwa [mul_one] at h
    have h2 : HasDerivAt (fun y : ℝ ↦ (m : ℝ) / (q : ℝ) +
          ((s : ℝ) * (q : ℝ))⁻¹ * hatHBase t ((s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ)))
        (0 + ((s : ℝ) * (q : ℝ))⁻¹ *
          (deriv (hatHBase t) ((s : ℝ) * (q : ℝ) * x₀ - (s : ℝ) * (m : ℝ)) *
            ((s : ℝ) * (q : ℝ)))) x₀ :=
      (hasDerivAt_const x₀ _).add
        ((((contDiff_hatHBase t).differentiable
          (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) _).hasDerivAt.comp x₀ h1).const_mul _)
    rw [h2.deriv]
    have hcancel : 0 + ((s : ℝ) * (q : ℝ))⁻¹ *
        (deriv (hatHBase t) ((s : ℝ) * (q : ℝ) * x₀ - (s : ℝ) * (m : ℝ)) *
          ((s : ℝ) * (q : ℝ))) =
        deriv (hatHBase t) ((s : ℝ) * (q : ℝ) * x₀ - (s : ℝ) * (m : ℝ)) := by
      field_simp [hs_pos.ne', hq_pos.ne']; ring
    rw [hcancel]
    exact deriv_hatHBase_ge ht0 ht20 _

/-- Higher-derivative bound $|F_{s, q, t}^{(r)}(x)| \le s^r B_r q^r (t^{-1})^{2r+1}$ for
$r \ge 1$. -/
theorem abs_iteratedDeriv_scaledCyclicLift_le {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) {r : ℕ} (hr : 1 ≤ r) (x₀ : ℝ) :
    |iteratedDeriv r (scaledCyclicLift s q t) x₀| ≤
      (s : ℝ) ^ r * hatHDerivConst r * (q : ℝ) ^ r * (t⁻¹) ^ (2 * r + 1) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht_inv1 : 1 ≤ t⁻¹ := by rw [one_le_inv₀ ht0]; linarith
  by_cases hint : ∃ m : ℤ, (q : ℝ) * x₀ = m
  · obtain ⟨m, hm⟩ := hint
    rw [Filter.EventuallyEq.iteratedDeriv_eq r
      (scaledCyclicLift_eventuallyEq_id_of_mul_eq_int hs hq ht0 ht20 hm), iteratedDeriv_id]
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ↓reduceIte]
    have h1_le : 1 ≤ (s : ℝ) ^ r * hatHDerivConst r * (q : ℝ) ^ r * (t⁻¹) ^ (2 * r + 1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) (one_le_hatHDerivConst r))
          (one_le_pow₀ hq1))
        (one_le_pow₀ ht_inv1)
    split_ifs
    · simpa using h1_le
    · rw [abs_zero]; exact zero_le_one.trans h1_le
  · push Not at hint
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    let m : ℤ := ⌊(q : ℝ) * x₀⌋
    rw [Filter.EventuallyEq.iteratedDeriv_eq r
      (scaledCyclicLift_eventuallyEq_affine_of_not_int hs hq t hint)]
    have hrew : (fun y : ℝ ↦ (m : ℝ) / (q : ℝ) +
          ((s : ℝ) * (q : ℝ))⁻¹ * hatHBase t ((s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ))) =
        fun y : ℝ ↦ (m : ℝ) / (q : ℝ) + ((s : ℝ) * (q : ℝ))⁻¹ *
          hatHBase t (((s : ℝ) * (q : ℝ)) * (y - (m : ℝ) / (q : ℝ))) :=
      funext fun y ↦ by congr 2; field_simp [hq_pos.ne']
    rw [hrew, iteratedDeriv_const_add (by omega : 0 < r), iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_mul_sub ((contDiff_hatHBase t).of_le (WithTop.coe_le_coe.mpr le_top))
        ((s : ℝ) * (q : ℝ)) ((m : ℝ) / (q : ℝ)) x₀,
      abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hs_pos hq_pos)),
      abs_of_pos (pow_pos (mul_pos hs_pos hq_pos) r)]
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hpow_simp : ((s : ℝ) * (q : ℝ))⁻¹ * ((s : ℝ) * (q : ℝ)) ^ (r' + 1) =
        ((s : ℝ) * (q : ℝ)) ^ r' := by rw [pow_succ']; field_simp [hs_pos.ne', hq_pos.ne']
    rw [← mul_assoc, hpow_simp]
    have hsq_le : ((s : ℝ) * (q : ℝ)) ^ r' ≤ (s : ℝ) ^ (r' + 1) * (q : ℝ) ^ (r' + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hs1 hq1) (Nat.le_succ r')
    calc ((s : ℝ) * (q : ℝ)) ^ r' * |iteratedDeriv (r' + 1) (hatHBase t) _|
        ≤ ((s : ℝ) ^ (r' + 1) * (q : ℝ) ^ (r' + 1)) *
            (hatHDerivConst (r' + 1) * (t⁻¹) ^ (2 * (r' + 1) + 1)) :=
          mul_le_mul hsq_le (abs_iteratedDeriv_hatHBase_le ht0 ht20 (by omega) _)
            (abs_nonneg _) (by positivity)
      _ = (s : ℝ) ^ (r' + 1) * hatHDerivConst (r' + 1) * (q : ℝ) ^ (r' + 1) *
            (t⁻¹) ^ (2 * (r' + 1) + 1) := by ring

/-- Smooth circle diffeomorphism induced by `scaledCyclicLift s q t`. -/
@[expose] noncomputable def scaledCyclicDiff {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) : SmoothCircleDiff :=
  SmoothCircleDiff.ofSmoothLift (scaledCyclicLift s q t)
    (contDiff_scaledCyclicLift hs hq ht0 ht20)
    (scaledCyclicLift_add_one s hq t)
    (fun x ↦ ht0.trans_le (deriv_scaledCyclicLift_ge hs hq ht0 ht20 x))

/-- Evaluation of `scaledCyclicDiff` on real representatives. -/
@[simp] theorem scaledCyclicDiff_coe {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ} (ht0 : 0 < t)
    (ht20 : t ≤ 1 / 20) (x : ℝ) :
    scaledCyclicDiff hs hq ht0 ht20 (x : UnitAddCircle) =
      (scaledCyclicLift s q t x : UnitAddCircle) :=
  SmoothCircleDiff.ofSmoothLift_coe _ _ _ _ x

/-- **Commutation condition `eq:equiv` (§4.1)**: `scaledCyclicDiff` commutes with every rational
rotation `SmoothCircleDiff.rot (p / q)` ($p \in \mathbb{Z}$), and in particular with
`rot (1 / q)`. -/
theorem scaledCyclicDiff_comm_rot_div {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ} (ht0 : 0 < t)
    (ht20 : t ≤ 1 / 20) (p : ℤ) :
    scaledCyclicDiff hs hq ht0 ht20 * SmoothCircleDiff.rot ((p : ℝ) / (q : ℝ)) =
      SmoothCircleDiff.rot ((p : ℝ) / (q : ℝ)) * scaledCyclicDiff hs hq ht0 ht20 := by
  ext z; induction z using QuotientAddGroup.induction_on with | H x =>
  rw [SmoothCircleDiff.mul_apply, SmoothCircleDiff.mul_apply, SmoothCircleDiff.rot_coe,
    scaledCyclicDiff_coe, scaledCyclicLift_add_div s hq t x p, scaledCyclicDiff_coe,
    SmoothCircleDiff.rot_coe]

/-- Pointwise fixing of $(q^{-1}\mathbb{Z})/\mathbb{Z}$ by `scaledCyclicDiff` and its inverse. -/
theorem scaledCyclicDiff_fix_div_int {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ} (ht0 : 0 < t)
    (ht20 : t ≤ 1 / 20) (m : ℤ) :
    scaledCyclicDiff hs hq ht0 ht20 (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
        (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) ∧
      (scaledCyclicDiff hs hq ht0 ht20)⁻¹ (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
        (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  have h1 : scaledCyclicDiff hs hq ht0 ht20 (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
      (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
    rw [scaledCyclicDiff_coe, scaledCyclicLift_div_int s hq ht0 ht20 m]
  refine ⟨h1, ?_⟩
  apply (scaledCyclicDiff hs hq ht0 ht20).injective
  change (scaledCyclicDiff hs hq ht0 ht20 * (scaledCyclicDiff hs hq ht0 ht20)⁻¹) _ = _
  rw [mul_inv_cancel, SmoothCircleDiff.one_apply, h1]

/-- Real-lift $C^0$ displacement bound $|F_{s, q, t}(x) - x| \le 1 / q$. -/
theorem abs_scaledCyclicLift_sub_self_le {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) (x : ℝ) :
    |scaledCyclicLift s q t x - x| ≤ 1 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hsm : StrictMono (scaledCyclicLift s q t) :=
    strictMono_of_deriv_pos fun u ↦ ht0.trans_le (deriv_scaledCyclicLift_ge hs hq ht0 ht20 u)
  let m : ℤ := ⌊(q : ℝ) * x⌋
  have hx_lo : (m : ℝ) / (q : ℝ) ≤ x := (div_le_iff₀' hq_pos).mpr (Int.floor_le _)
  have hx_hi : x ≤ ((m + 1 : ℤ) : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀' hq_pos]; push_cast; exact (Int.lt_floor_add_one _).le
  have hf_lo : (m : ℝ) / (q : ℝ) ≤ scaledCyclicLift s q t x := by
    rw [← scaledCyclicLift_div_int s hq ht0 ht20 m]; exact hsm.monotone hx_lo
  have hf_hi : scaledCyclicLift s q t x ≤ ((m + 1 : ℤ) : ℝ) / (q : ℝ) := by
    rw [← scaledCyclicLift_div_int s hq ht0 ht20 (m + 1)]; exact hsm.monotone hx_hi
  have hspan : ((m + 1 : ℤ) : ℝ) / (q : ℝ) - (m : ℝ) / (q : ℝ) = 1 / (q : ℝ) := by
    push_cast; field_simp [hq_pos.ne']; ring
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform $C^0$ distance bound `c0Dist (scaledCyclicDiff ...) 1 ≤ 1 / q` and similarly for its
inverse (used in Lemma 5.1 `lem:convH`). -/
theorem c0Dist_scaledCyclicDiff_one_le {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ} (ht0 : 0 < t)
    (ht20 : t ≤ 1 / 20) :
    c0Dist (scaledCyclicDiff hs hq ht0 ht20) 1 ≤ 1 / (q : ℝ) ∧
      c0Dist (scaledCyclicDiff hs hq ht0 ht20)⁻¹ 1 ≤ 1 / (q : ℝ) := by
  let h := scaledCyclicDiff hs hq ht0 ht20
  have h1 : c0Dist h 1 ≤ 1 / (q : ℝ) := by
    rw [c0Dist_le_iff]; intro z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [scaledCyclicDiff_coe, SmoothCircleDiff.one_apply, dist_eq_norm, ← AddCircle.coe_sub]
    refine (UnitAddCircle.norm_coe_le_abs_add_int _ 0).trans ?_
    rw [Int.cast_zero, add_zero]
    exact abs_scaledCyclicLift_sub_self_le hs hq ht0 ht20 x
  refine ⟨h1, ?_⟩
  rw [c0Dist_le_iff]; intro z
  have hz := dist_le_c0Dist h 1 (h⁻¹ z)
  have hrew : h (h⁻¹ z) = z := by
    change (h * h⁻¹) z = z; rw [mul_inv_cancel, SmoothCircleDiff.one_apply]
  rw [hrew, SmoothCircleDiff.one_apply, dist_comm] at hz
  simpa only [SmoothCircleDiff.one_apply] using hz.trans h1

/-- Stage parameter $t_n(q) = q^{1 - 2n} = (q^{2n - 1})^{-1}$ from equation `eq:t` (§4.1). -/
@[expose] noncomputable def stageParamT (n q : ℕ) : ℝ :=
  ((q : ℝ) ^ (2 * n - 1))⁻¹

/-- Definitional unfolding of `stageParamT`. -/
lemma stageParamT_def (n q : ℕ) :
    stageParamT n q = ((q : ℝ) ^ (2 * n - 1))⁻¹ := rfl

/-- For $n \ge 1$ and $q \ge 20$, $0 < t_n(q) \le 1 / 20$. -/
theorem stageParamT_pos_and_le_one_twentieth {n q : ℕ} (hn : 1 ≤ n) (hq : 20 ≤ q) :
    0 < stageParamT n q ∧ stageParamT n q ≤ 1 / 20 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq20 : (20 : ℝ) ≤ q := by exact_mod_cast hq
  have hexp : 1 ≤ 2 * n - 1 := by omega
  have hpow : (20 : ℝ) ≤ (q : ℝ) ^ (2 * n - 1) :=
    hq20.trans ((pow_one (q : ℝ)).symm.trans_le (pow_le_pow_right₀ hq1 hexp))
  refine ⟨by unfold stageParamT; positivity, ?_⟩
  unfold stageParamT
  rw [one_div]
  exact inv_anti₀ (by norm_num) hpow

/-- Stage conjugation diffeomorphism $h_{\mathbf{a}, n}$ (with scale $s = 1$ for §4.1 and
$s = 2^{n+1}$ for §5.1): equals `scaledCyclicDiff` when `bit = false` ($a_n = 0$) and its inverse
when `bit = true` ($a_n = 1$). -/
@[expose] noncomputable def stageConjDiff {s n q : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hq : 20 ≤ q)
    (bit : Bool) : SmoothCircleDiff :=
  let ht := stageParamT_pos_and_le_one_twentieth hn hq
  if bit then
    (scaledCyclicDiff hs (by omega : 1 ≤ q) ht.1 ht.2)⁻¹
  else
    scaledCyclicDiff hs (by omega : 1 ≤ q) ht.1 ht.2

/-- Definitional unfolding of `stageConjDiff`. -/
lemma stageConjDiff_def {s n q : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hq : 20 ≤ q) (bit : Bool) :
    stageConjDiff hs hn hq bit =
      let ht := stageParamT_pos_and_le_one_twentieth hn hq
      if bit then (scaledCyclicDiff hs (by omega : 1 ≤ q) ht.1 ht.2)⁻¹
      else scaledCyclicDiff hs (by omega : 1 ≤ q) ht.1 ht.2 := rfl

/-- Commutation `eq:equiv` for `stageConjDiff` with every rational rotation `rot (p / q)`. -/
theorem stageConjDiff_comm_rot_div {s n q : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hq : 20 ≤ q)
    (bit : Bool) (p : ℤ) :
    stageConjDiff hs hn hq bit * SmoothCircleDiff.rot ((p : ℝ) / (q : ℝ)) =
      SmoothCircleDiff.rot ((p : ℝ) / (q : ℝ)) * stageConjDiff hs hn hq bit := by
  let ht := stageParamT_pos_and_le_one_twentieth hn hq
  have hcomm := scaledCyclicDiff_comm_rot_div hs (by omega : 1 ≤ q) ht.1 ht.2 p
  unfold stageConjDiff
  cases bit
  · simpa using hcomm
  · simp only [↓reduceIte]
    let h0 := scaledCyclicDiff hs (by omega : 1 ≤ q) ht.1 ht.2
    let R := SmoothCircleDiff.rot ((p : ℝ) / (q : ℝ))
    calc h0⁻¹ * R = h0⁻¹ * R * (h0 * h0⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = h0⁻¹ * (R * h0) * h0⁻¹ := by group
      _ = h0⁻¹ * (h0 * R) * h0⁻¹ := by rw [← hcomm]
      _ = R * h0⁻¹ := by group

/-- Pointwise fixing of $(q^{-1}\mathbb{Z})/\mathbb{Z}$ (and in particular $0$) by
`stageConjDiff` and its inverse. -/
theorem stageConjDiff_fix_div_int {s n q : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hq : 20 ≤ q)
    (bit : Bool) (m : ℤ) :
    stageConjDiff hs hn hq bit (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
        (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) ∧
      (stageConjDiff hs hn hq bit)⁻¹ (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
        (((m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  let ht := stageParamT_pos_and_le_one_twentieth hn hq
  obtain ⟨h1, h2⟩ := scaledCyclicDiff_fix_div_int hs (by omega : 1 ≤ q) ht.1 ht.2 m
  unfold stageConjDiff
  cases bit
  · exact ⟨h1, h2⟩
  · simp only [↓reduceIte, inv_inv]; exact ⟨h2, h1⟩

/-- Uniform $C^0$ distance bound $\le 1 / q$ for `stageConjDiff` and its inverse. -/
theorem c0Dist_stageConjDiff_one_le {s n q : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hq : 20 ≤ q)
    (bit : Bool) :
    c0Dist (stageConjDiff hs hn hq bit) 1 ≤ 1 / (q : ℝ) ∧
      c0Dist (stageConjDiff hs hn hq bit)⁻¹ 1 ≤ 1 / (q : ℝ) := by
  let ht := stageParamT_pos_and_le_one_twentieth hn hq
  obtain ⟨h1, h2⟩ := c0Dist_scaledCyclicDiff_one_le hs (by omega : 1 ≤ q) ht.1 ht.2
  unfold stageConjDiff
  cases bit
  · exact ⟨h1, h2⟩
  · simp only [↓reduceIte, inv_inv]; exact ⟨h2, h1⟩

/-- Positive integer exponent $N(n, r) \ge 1$ in equation `eq:normh` (§4.1, line 501). -/
def stageNormExp (n r : ℕ) : ℕ :=
  max 1 ((r + (2 * n - 1) * (2 * r + 2)) * r ^ 2)

/-- `1 ≤ stageNormExp n r` for all `n, r : ℕ`. -/
theorem one_le_stageNormExp (n r : ℕ) : 1 ≤ stageNormExp n r := le_max_left _ _

/-- Explicit constant $C_{s, n, r} \ge 1$ in equation `eq:normh` (§4.1, line 501), independent of
$q$ and the sequence $\mathbf{a} \in \{0, 1\}^\mathbb{N}$. -/
noncomputable def stageNormConst (s r : ℕ) : ℝ :=
  invFaaConst r * ((s : ℝ) ^ r * hatHDerivConst r) ^ (r ^ 2)

/-- `1 ≤ stageNormConst s r` for $s \ge 1$. -/
theorem one_le_stageNormConst {s : ℕ} (hs : 1 ≤ s) (r : ℕ) : 1 ≤ stageNormConst s r := by
  unfold stageNormConst
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : 1 ≤ (s : ℝ) ^ r * hatHDerivConst r :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) (one_le_hatHDerivConst r)
  exact one_le_mul_of_one_le_of_one_le (one_le_invFaaConst r) (one_le_pow₀ h1)

/-- **Stage norm estimate `eq:normh` (§4.1, line 501)**: for every $n \ge 1$, $q \ge 20$,
`bit : Bool`, and $r \in \mathbb{N}$,
$\vertiii{h_{\mathbf{a}, n}}_r \le C_{s, r} \cdot q_n^{N(n, r)}$. -/
theorem symmCkNorm_stageConjDiff_le {s n q : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hq : 20 ≤ q)
    (bit : Bool) (r : ℕ) :
    symmCkNorm r (stageConjDiff hs hn hq bit) ≤
      stageNormConst s r * (q : ℝ) ^ stageNormExp n r := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hC1 : 1 ≤ stageNormConst s r := one_le_stageNormConst hs r
  have hrhs1 : 1 ≤ stageNormConst s r * (q : ℝ) ^ stageNormExp n r :=
    one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hq1)
  cases r with
  | zero =>
    rw [symmCkNorm_def, ckNorm_zero, ckNorm_zero, max_self]
    linarith
  | succ r' =>
    let r := r' + 1
    let ht := stageParamT_pos_and_le_one_twentieth hn hq
    let t := stageParamT n q
    have ht_inv : t⁻¹ = (q : ℝ) ^ (2 * n - 1) := inv_inv _
    let F := scaledCyclicLift s q t
    have hFs : ContDiff ℝ ∞ F := contDiff_scaledCyclicLift hs (by omega) ht.1 ht.2
    have hFper : ∀ x : ℝ, F (x + 1) = F x + 1 := scaledCyclicLift_add_one s (by omega) t
    have hFlo : ∀ x : ℝ, t ≤ deriv F x := deriv_scaledCyclicLift_ge hs (by omega) ht.1 ht.2
    let h0 := scaledCyclicDiff hs (by omega : 1 ≤ q) ht.1 ht.2
    have hbit_symm : symmCkNorm r (stageConjDiff hs hn hq bit) = symmCkNorm r h0 := by
      unfold stageConjDiff
      cases bit <;> simp [h0]
    rw [hbit_symm, symmCkNorm_def]
    let M : ℝ := (s : ℝ) ^ r * hatHDerivConst r * (q : ℝ) ^ r * (t⁻¹) ^ (2 * r + 1)
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have ht_inv1 : 1 ≤ t⁻¹ := by rw [ht_inv]; exact one_le_pow₀ hq1
    have hM1 : 1 ≤ M :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) (one_le_hatHDerivConst r))
          (one_le_pow₀ hq1))
        (one_le_pow₀ ht_inv1)
    have hK1 : 1 ≤ M * t⁻¹ := one_le_mul_of_one_le_of_one_le hM1 ht_inv1
    have hK_nn : 0 ≤ M * t⁻¹ := zero_le_one.trans hK1
    have hF_hi : ∀ j : ℕ, 1 ≤ j → j ≤ r → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M := by
      intro j hj1 hjr x
      refine (abs_iteratedDeriv_scaledCyclicLift_le hs (by omega) ht.1 ht.2 hj1 x).trans ?_
      dsimp only [M]
      have h1 : (s : ℝ) ^ j ≤ (s : ℝ) ^ r := pow_le_pow_right₀ hs1 hjr
      have h2 : hatHDerivConst j ≤ hatHDerivConst r := monotone_hatHDerivConst hjr
      have h3 : (q : ℝ) ^ j ≤ (q : ℝ) ^ r := pow_le_pow_right₀ hq1 hjr
      have h4 : (t⁻¹) ^ (2 * j + 1) ≤ (t⁻¹) ^ (2 * r + 1) :=
        pow_le_pow_right₀ ht_inv1 (by omega)
      have hhd_nn : 0 ≤ hatHDerivConst j := zero_le_one.trans (one_le_hatHDerivConst j)
      have hhd_r_nn : 0 ≤ hatHDerivConst r := zero_le_one.trans (one_le_hatHDerivConst r)
      exact mul_le_mul
        (mul_le_mul
          (mul_le_mul h1 h2 hhd_nn (pow_nonneg (zero_le_one.trans hs1) r))
          h3 (pow_nonneg (zero_le_one.trans hq1) j)
          (mul_nonneg (pow_nonneg (zero_le_one.trans hs1) r) hhd_r_nn))
        h4 (pow_nonneg (zero_le_one.trans ht_inv1) _)
        (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hs1) r) hhd_r_nn)
          (pow_nonneg (zero_le_one.trans hq1) r))
    have hK_eq : M * t⁻¹ =
        ((s : ℝ) ^ r * hatHDerivConst r) * (q : ℝ) ^ (r + (2 * n - 1) * (2 * r + 2)) := by
      dsimp only [M]
      rw [ht_inv]
      have heq_p : ((q : ℝ) ^ (2 * n - 1)) ^ (2 * r + 1) * (q : ℝ) ^ (2 * n - 1) =
          (q : ℝ) ^ ((2 * n - 1) * (2 * r + 2)) := by
        rw [← pow_mul, ← pow_add]; congr 1
      calc (s : ℝ) ^ r * hatHDerivConst r * (q : ℝ) ^ r *
              ((q : ℝ) ^ (2 * n - 1)) ^ (2 * r + 1) * (q : ℝ) ^ (2 * n - 1)
          = ((s : ℝ) ^ r * hatHDerivConst r) *
              ((q : ℝ) ^ r *
                (((q : ℝ) ^ (2 * n - 1)) ^ (2 * r + 1) * (q : ℝ) ^ (2 * n - 1))) := by ring
        _ = ((s : ℝ) ^ r * hatHDerivConst r) *
              ((q : ℝ) ^ r * (q : ℝ) ^ ((2 * n - 1) * (2 * r + 2))) := by rw [heq_p]
        _ = ((s : ℝ) ^ r * hatHDerivConst r) *
              (q : ℝ) ^ (r + (2 * n - 1) * (2 * r + 2)) := by rw [← pow_add]
    have hmain_rhs : invFaaConst r * (M * t⁻¹) ^ (r ^ 2) ≤
        stageNormConst s r * (q : ℝ) ^ stageNormExp n r := by
      rw [hK_eq, mul_pow, ← pow_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (le_max_right _ _)) ?_
      have hsc := one_le_stageNormConst hs r
      unfold stageNormConst at hsc; linarith
    refine max_le ?_ ?_
    · rw [ckNorm_le_iff]
      refine ⟨by linarith, fun i hi1 hir z ↦ ?_⟩
      induction z using QuotientAddGroup.induction_on with | H x =>
      rw [circleIteratedDeriv_coe_eq_of_lift hi1 hFs.continuous
        (scaledCyclicDiff_coe hs (by omega) ht.1 ht.2) x]
      have hb : |iteratedDeriv i F x| ≤ M := hF_hi i hi1 hir x
      have hM_le : M ≤ invFaaConst r * (M * t⁻¹) ^ (r ^ 2) := by
        have h1 : M ≤ M * t⁻¹ := le_mul_of_one_le_right (zero_le_one.trans hM1) ht_inv1
        have h2 : M * t⁻¹ ≤ (M * t⁻¹) ^ (r ^ 2) :=
          le_self_pow₀ hK1 (pow_ne_zero 2 (by omega))
        calc M ≤ M * t⁻¹ := h1
          _ ≤ (M * t⁻¹) ^ (r ^ 2) := h2
          _ ≤ invFaaConst r * (M * t⁻¹) ^ (r ^ 2) :=
              le_mul_of_one_le_left (pow_nonneg hK_nn _) (one_le_invFaaConst r)
      exact hb.trans (hM_le.trans hmain_rhs)
    · let G0 := h0⁻¹.normalizedLift
      have hG0_s : ContDiff ℝ ∞ G0 := h0⁻¹.contDiff_normalizedLift
      have hFG_coe : ∀ x : ℝ, ((G0 (F x) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := fun x ↦ by
        rw [h0⁻¹.coe_normalizedLift, ← scaledCyclicDiff_coe hs (by omega) ht.1 ht.2 x]
        change (h0⁻¹ * h0) (x : UnitAddCircle) = _
        rw [inv_mul_cancel, SmoothCircleDiff.one_apply]
      obtain ⟨m_int, hm_int⟩ := CircleDeg1Lift.exists_int_of_continuous_of_forall_mem_zmultiples
        ((hG0_s.comp hFs).continuous.sub continuous_id) fun x ↦ by
          change ((G0 (F x) - x : ℝ) : UnitAddCircle) = 0
          rw [AddCircle.coe_sub, sub_eq_zero]; exact hFG_coe x
      let G : ℝ → ℝ := fun y ↦ G0 y - (m_int : ℝ)
      have hGs : ContDiff ℝ ∞ G := hG0_s.sub contDiff_const
      have hGF : ∀ x : ℝ, G (F x) = x := fun x ↦ by
        have hx := hm_int x; dsimp [G, Function.comp_apply] at hx ⊢; linarith
      have hsurj_F : Surjective F := by
        have hint : ∀ x : ℝ, ∀ k : ℤ, F (x + k) = F x + k := fun x k ↦ by
          simpa only [mul_one] using AddCircle.lift_add_int_mul hFper x k
        intro y
        let a : ℝ := (⌊y - F 0⌋ : ℝ)
        let b : ℝ := (⌈y - F 0⌉ : ℝ)
        have ha : F a ≤ y := by
          have := hint 0 ⌊y - F 0⌋; rw [zero_add] at this; linarith [Int.floor_le (y - F 0)]
        have hb : y ≤ F b := by
          have := hint 0 ⌈y - F 0⌉; rw [zero_add] at this; linarith [Int.le_ceil (y - F 0)]
        have hab : a ≤ b := Int.cast_le.mpr (Int.floor_le_ceil (y - F 0))
        obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hFs.continuous.continuousOn ⟨ha, hb⟩
        exact ⟨x, hx⟩
      have hG_lift : ∀ y : ℝ, h0⁻¹ (y : UnitAddCircle) = (G y : UnitAddCircle) := fun y ↦ by
        dsimp only [G]
        have hm0 : ((m_int : ℝ) : UnitAddCircle) = 0 :=
          (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m_int, by ring⟩
        rw [AddCircle.coe_sub, hm0, sub_zero, h0⁻¹.coe_normalizedLift]
      rw [ckNorm_le_iff]
      refine ⟨by linarith, fun i hi1 hir z ↦ ?_⟩
      induction z using QuotientAddGroup.induction_on with | H y =>
      rw [circleIteratedDeriv_coe_eq_of_lift hi1 hGs.continuous hG_lift y]
      have hinv := abs_iteratedDeriv_inv_le_of_comp_id hFs hGs hGF hsurj_F ht.1
        (ht.2.trans (by norm_num)) hM1 hFlo hF_hi hi1 hir y
      have hconst_le : invFaaConst i ≤ invFaaConst r := monotone_invFaaConst hir
      have hpow_le : (M * t⁻¹) ^ (i ^ 2) ≤ (M * t⁻¹) ^ (r ^ 2) :=
        pow_le_pow_right₀ hK1 (Nat.pow_le_pow_left hir 2)
      exact hinv.trans ((mul_le_mul hconst_le hpow_le (pow_nonneg hK_nn _)
        (zero_le_one.trans (one_le_invFaaConst r))).trans hmain_rhs)

/-- **Lemma 4.7 (`lem:normH`)**: quantitative $C^k$ composition norm bound
$\vertiii{H_{\mathrm{prev}} \circ h_{\mathbf{a}, n}}_k \le C(n, H_{\mathrm{prev}}, k) \cdot
q_n^{k \cdot N(n, k)}$ where $C(n, H_{\mathrm{prev}}, k)$ depends solely on
$s, n, H_{\mathrm{prev}}, k$ and is independent of $q_n$ and
$\mathbf{a} \in \{0, 1\}^\mathbb{N}$. -/
theorem exists_symmCkNorm_comp_stageConjDiff_le (s n k : ℕ) (hs : 1 ≤ s) (hn : 1 ≤ n) :
    ∃ C : SmoothCircleDiff → ℝ, (∀ H, 1 ≤ C H) ∧
      ∀ (H_prev : SmoothCircleDiff) {q : ℕ} (hq : 20 ≤ q) (bit : Bool),
        symmCkNorm k (H_prev * stageConjDiff hs hn hq bit) ≤
          C H_prev * (q : ℝ) ^ (k * stageNormExp n k) := by
  cases k with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun H_prev q hq bit ↦ ?_⟩
    rw [symmCkNorm_def, ckNorm_zero, ckNorm_zero, max_self, zero_mul, pow_zero, mul_one]
    norm_num
  | succ k' =>
    let k := k' + 1
    have hk1 : 1 ≤ k := Nat.succ_pos k'
    obtain ⟨C_comp, hCc_pos, hCc⟩ := exists_ckNorm_comp_le k
    let C_fn : SmoothCircleDiff → ℝ := fun H_prev ↦
      max 1 (C_comp * (symmCkNorm k H_prev) ^ k * (stageNormConst s k) ^ k)
    refine ⟨C_fn, fun _ ↦ le_max_left _ _, fun H_prev q hq bit ↦ ?_⟩
    let h := stageConjDiff hs hn hq bit
    have hH1 : 1 ≤ symmCkNorm k H_prev := one_le_symmCkNorm hk1 H_prev
    have hh1 : 1 ≤ symmCkNorm k h := one_le_symmCkNorm hk1 h
    have hh_ub := symmCkNorm_stageConjDiff_le hs hn hq bit k
    have hfwd : ckNorm k (H_prev * h) ≤
        C_comp * (symmCkNorm k H_prev) ^ k * (symmCkNorm k h) ^ k := by
      calc ckNorm k (H_prev * h)
          ≤ C_comp * ckNorm k H_prev * (ckNorm k h) ^ k := hCc H_prev h
        _ ≤ C_comp * (symmCkNorm k H_prev) ^ k * (symmCkNorm k h) ^ k := by
            have h1 : ckNorm k H_prev ≤ (symmCkNorm k H_prev) ^ k :=
              (ckNorm_le_symmCkNorm k H_prev).trans (le_self_pow₀ hH1 (by omega))
            have h2 : (ckNorm k h) ^ k ≤ (symmCkNorm k h) ^ k :=
              pow_le_pow_left₀ (ckNorm_pos k h).le (ckNorm_le_symmCkNorm k h) k
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCc_pos.le) h2
              (pow_nonneg (ckNorm_pos k h).le k)
              (mul_nonneg hCc_pos.le (pow_nonneg (zero_le_one.trans hH1) k))
    have hbwd : ckNorm k (H_prev * h)⁻¹ ≤
        C_comp * (symmCkNorm k H_prev) ^ k * (symmCkNorm k h) ^ k := by
      rw [mul_inv_rev]
      calc ckNorm k (h⁻¹ * H_prev⁻¹)
          ≤ C_comp * ckNorm k h⁻¹ * (ckNorm k H_prev⁻¹) ^ k := hCc h⁻¹ H_prev⁻¹
        _ ≤ C_comp * (symmCkNorm k h) ^ k * (symmCkNorm k H_prev) ^ k := by
            have h1 : ckNorm k h⁻¹ ≤ (symmCkNorm k h) ^ k :=
              (ckNorm_inv_le_symmCkNorm k h).trans (le_self_pow₀ hh1 (by omega))
            have h2 : (ckNorm k H_prev⁻¹) ^ k ≤ (symmCkNorm k H_prev) ^ k :=
              pow_le_pow_left₀ (ckNorm_pos k H_prev⁻¹).le (ckNorm_inv_le_symmCkNorm k H_prev) k
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCc_pos.le) h2
              (pow_nonneg (ckNorm_pos k H_prev⁻¹).le k)
              (mul_nonneg hCc_pos.le (pow_nonneg (zero_le_one.trans hh1) k))
        _ = C_comp * (symmCkNorm k H_prev) ^ k * (symmCkNorm k h) ^ k := by ring
    have hcomb : symmCkNorm k (H_prev * h) ≤
        C_comp * (symmCkNorm k H_prev) ^ k * (symmCkNorm k h) ^ k :=
      max_le hfwd hbwd
    have hq_nn : 0 ≤ (q : ℝ) ^ (k * stageNormExp n k) :=
      pow_nonneg (Nat.cast_nonneg q) _
    calc symmCkNorm k (H_prev * h)
        ≤ C_comp * (symmCkNorm k H_prev) ^ k *
            (stageNormConst s k * (q : ℝ) ^ stageNormExp n k) ^ k :=
          hcomb.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans hh1) hh_ub k)
            (mul_nonneg hCc_pos.le (pow_nonneg (zero_le_one.trans hH1) k)))
      _ = (C_comp * (symmCkNorm k H_prev) ^ k * (stageNormConst s k) ^ k) *
            (q : ℝ) ^ (k * stageNormExp n k) := by
          rw [mul_pow, ← pow_mul, mul_comm (stageNormExp n k) k]; ring
      _ ≤ C_fn H_prev * (q : ℝ) ^ (k * stageNormExp n k) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hq_nn

end CyclicLiftAndNormBounds

end Papers.arxiv_2209_02137
