module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077v1,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05077.CaputoWeights

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity, Lower Bounds, Summation by Parts, and Discrete Coercivity

Formalizes Lemmas 3.2, 3.3, and 3.4 along with `(59)` and `(65)` from Section 3 of
Eric Ngondiep (`arXiv:2205.05077v1`), under standard Lean axioms.

## Formalization notes

1. Lemma `\label{l2}`'s monotonicity inequality `(37)` omits `α ≥ 1 / 5` on `α ∈ (0, 1 / 2)`
   (`not_caputoCoeffFull_strictMono_small_alpha`). By contrast, Lemma `\label{l2}`'s lower bound
   `(38)` on its stated range `l ≤ n + s - 1 / 2` (`caputoCoeffFull_gt_lower`,
   `caputoCoeffHalfRepaired_gt_lower`) and Lemma `\label{l3}`'s quadratic identity `(39a)`
   (`mul_discreteCaputoFull_eq`, `mul_discreteCaputoHalfRepaired_eq`) hold for all `0 < α` and
   `0 < β < 2 / 3`, while extending `(38)` to the top index `l = n + s` requires `α ≥ 1 / 5`
   (`caputoCoeffFull_gt_lower_all`, `caputoCoeffHalfRepaired_gt_lower_all`,
   `not_caputoCoeffFull_gt_lower_small_alpha`).
2. Equation `\label{39a}` of Lemma `\label{l3}` peels off `r = 0` alongside `(a_{n+s,n+s})^{-1}
   (W^{n+s-1/2})^2` and references `a_{n+s, 1}`; when `s = 1 / 2, n = 0`, `l = 1` is out of range
   (`not_lemma33_eq_half_zero`) and the exact identity is given by
   `mul_discreteCaputoHalfRepaired_zero_eq`.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open Set
open scoped Topology

/-! ### 1. Differential Calculus & Exponential Helpers -/

section CalculusHelpers

private def symL (a b r z : ℝ) : ℝ := a * (1 + z) ^ r + b * (1 - z) ^ r

private lemma hasDerivAt_symL (a b r r' : ℝ) (hr : r - 1 = r') {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) : HasDerivAt (symL a b r) (r * symL a (-b) r' z) z := by
  subst hr
  exact ((((Real.hasDerivAt_rpow_const (p := r) (Or.inl (by linarith [hz.1] : 0 < 1 + z).ne')).comp
    z ((hasDerivAt_id z).const_add 1)).const_mul a).add (((Real.hasDerivAt_rpow_const (p := r)
    (Or.inl (sub_pos.mpr hz.2).ne')).comp z ((hasDerivAt_id z).const_sub 1)).const_mul
    b)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
    (by dsimp [symL]; ring)

private lemma hasDerivAt_id_symL (c a b r r' : ℝ) (hr : r - 1 = r') {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) : HasDerivAt (fun t : ℝ ↦ c * t * symL a b r t)
      (c * symL a b r z + c * r * z * symL a (-b) r' z) z :=
  ((((hasDerivAt_id z).const_mul c).mul (hasDerivAt_symL a b r r' hr hz)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [symL]; ring)

private lemma hd_add {f g : ℝ → ℝ} {f' g' x d : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hd : f' + g' = d) : HasDerivAt (fun t ↦ f t + g t) d x :=
  ((hf.add hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv hd

private lemma hd_sub {f g : ℝ → ℝ} {f' g' x d : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hd : f' - g' = d) : HasDerivAt (fun t ↦ f t - g t) d x :=
  ((hf.sub hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv hd

private lemma hd_sub2 {f g h : ℝ → ℝ} {f' g' h' x d : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) (hd : f' - g' - h' = d) :
    HasDerivAt (fun t ↦ f t - g t - h t) d x := hd_sub (hd_sub hf hg rfl) hh hd

private lemma pos_Ioo {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hf0 : f 0 = 0)
    (hf : ∀ x ∈ Ico 0 b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioo 0 b, 0 < f' x) :
    ∀ x ∈ Ioo 0 b, 0 < f x := fun x hx ↦ by
  simpa [hf0] using strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 b)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact (hf t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact hpos t ht) ⟨le_refl 0, hb⟩ ⟨hx.1.le, hx.2⟩ hx.1

private lemma euler_neg {P P1 P2 : ℝ → ℝ} (k : ℝ) {b : ℝ} (hb : 0 < b) (h0 : P 0 = 0)
    (h1 : ∀ z ∈ Ico 0 b, HasDerivAt P (P1 z) z) (h2 : ∀ z ∈ Ico 0 b, HasDerivAt P1 (P2 z) z)
    (hneg : ∀ z ∈ Ioo 0 b, z * P2 z - (k - 1) * P1 z < 0) :
    ∀ z ∈ Ioo 0 b, z * P1 z - k * P z < 0 := fun z hz ↦ by
  linarith [pos_Ioo hb (f := fun t ↦ k * P t - t * P1 t)
    (f' := fun t ↦ -(t * P2 t - (k - 1) * P1 t)) (by simp [h0]) (fun t ht ↦ hd_sub
      ((h1 t ht).const_mul k) ((hasDerivAt_id t).mul (h2 t ht)) (by dsimp; ring))
    (fun t ht ↦ neg_pos.mpr (hneg t ht)) z hz]

private lemma euler_neg2 {P P1 P2 P3 : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (h0 : P 0 = 0)
    (h0' : P1 0 = 0) (h1 : ∀ z ∈ Ico 0 b, HasDerivAt P (P1 z) z)
    (h2 : ∀ z ∈ Ico 0 b, HasDerivAt P1 (P2 z) z) (h3 : ∀ z ∈ Ico 0 b, HasDerivAt P2 (P3 z) z)
    (hneg : ∀ z ∈ Ioo 0 b, P3 z < 0) : ∀ z ∈ Ioo 0 b, z * P1 z - 2 * P z < 0 :=
  euler_neg 2 hb h0 h1 h2 fun z hz ↦ by
    simpa [show (2 : ℝ) - 1 = 1 by ring] using euler_neg 1 hb h0' h2 h3
      (fun t ht ↦ by simpa using mul_neg_of_pos_of_neg ht.1 (hneg t ht)) z hz

private lemma strictAntiOn_div_pow {P P' : ℝ → ℝ} {k : ℕ} {b : ℝ} (hk : 1 ≤ k)
    (hc : ContinuousOn P (Ioc 0 b)) (hP : ∀ z ∈ Ioo 0 b, HasDerivAt P (P' z) z)
    (hF : ∀ z ∈ Ioo 0 b, z * P' z - (k : ℝ) * P z < 0) :
    StrictAntiOn (fun z : ℝ ↦ P z / z ^ k) (Ioc 0 b) :=
  strictAntiOn_of_hasDerivWithinAt_neg (f := fun z : ℝ ↦ P z / z ^ k) (convex_Ioc 0 b)
    (hc.div (continuous_pow k).continuousOn fun _ hz ↦ pow_ne_zero k hz.1.ne')
    (fun z hz ↦ by rw [interior_Ioc] at hz; exact (((hP z hz).div (hasDerivAt_pow k z)
      (pow_ne_zero k hz.1.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [interior_Ioc] at hz; obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      have heq : (P' z * z ^ (k' + 1) - P z * (↑(k' + 1) * z ^ (k' + 1 - 1))) /
          (z ^ (k' + 1)) ^ 2 = (z * P' z - (↑(k' + 1) : ℝ) * P z) / z ^ (k' + 2) := by
        simp only [Nat.add_sub_cancel, pow_add, pow_one, Nat.cast_add, Nat.cast_one]
        field_simp [hz.1.ne']
      exact heq ▸ div_neg_of_neg_of_pos (hF z hz) (pow_pos hz.1 _))

private lemma exp_sum_le4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial, div_one, Nat.cast_one] at h; norm_num at h; linarith

private lemma symm_setup {X β p Y z : ℝ} (hX : 1 < X) (hβ1 : β < 1) (hp : p = 1 - β)
    (hY : Y = X - 1 / 2) (hz : z = 1 / (2 * Y)) :
    0 < Y ∧ 0 < z ∧ z < 1 ∧ 0 < p ∧ (X - 1) ^ p = Y ^ p * (1 - z) ^ p ∧
      caputoTD X β = Y ^ p * symL 1 (-1) p z ∧
      (p + 1) * z * caputoTF X β =
        Y ^ p * (symL 1 (-1) (p + 1) z - (1 / 2) * (p + 1) * z * symL 1 3 p z) := by
  have hY0 : 0 < Y := by linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hYz : Y * z = 1 / 2 := by rw [hz]; field_simp [hY0.ne']
  have hX1 : X = Y * (1 + z) := by rw [mul_add, mul_one, hYz]; linarith
  have hX0 : X - 1 = Y * (1 - z) := by rw [mul_sub, mul_one, hYz]; linarith
  have hsc : ∀ r : ℝ, X ^ r = Y ^ r * (1 + z) ^ r ∧ (X - 1) ^ r = Y ^ r * (1 - z) ^ r := fun r ↦
    ⟨by rw [hX1, Real.mul_rpow hY0.le (by positivity)],
     by rw [hX0, Real.mul_rpow hY0.le (by linarith)]⟩
  have hYp : Y ^ (p + 1) = Y * Y ^ p := by rw [Real.rpow_add hY0, Real.rpow_one]; ring
  refine ⟨hY0, hz0, hz1, by linarith, (hsc p).2, ?_, ?_⟩
  · rw [caputoTD_def, ← hp, (hsc p).1, (hsc p).2]; dsimp [symL]; ring
  · rw [caputoTF_def, show 1 - β = p by linarith, show 2 - β = p + 1 by linarith,
      (hsc (p + 1)).1, (hsc (p + 1)).2, (hsc p).1, (hsc p).2, hYp]
    calc (p + 1) * z * ((2 / (p + 1)) * (Y * Y ^ p * (1 + z) ^ (p + 1) -
          Y * Y ^ p * (1 - z) ^ (p + 1)) -
        (1 / 2) * (Y ^ p * (1 + z) ^ p + 3 * (Y ^ p * (1 - z) ^ p)))
        = (2 * (Y * z)) * Y ^ p * ((1 + z) ^ (p + 1) - (1 - z) ^ (p + 1)) -
          (1 / 2) * (p + 1) * z * Y ^ p * ((1 + z) ^ p + 3 * (1 - z) ^ p) := by
          field_simp [(by linarith : p + 1 ≠ 0)]
      _ = _ := by rw [hYz]; dsimp [symL]; ring

private lemma contOn_symL {a b r : ℝ} (hr : 0 ≤ r) : ContinuousOn (symL a b r) (Ioc 0 1) :=
  (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
    fun z hz ↦ Or.inl (by linarith [hz.1] : 0 < 1 + z).ne')).add
    (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun _ _ ↦ Or.inr hr))

end CalculusHelpers

/-! ### 2. Analytic Quadrature Steps -/

section AnalyticSteps

private lemma symL_pos_ab {a b r t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < symL a b r t :=
  add_pos_of_nonneg_of_pos (mul_nonneg ha (Real.rpow_pos_of_pos (by linarith [ht.1]) _).le)
    (mul_pos hb (Real.rpow_pos_of_pos (by linarith [ht.2]) _))

private lemma caputoTF_gt_half_mul {X β : ℝ} (hX : 1 < X) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 / 2 : ℝ) * (1 - β) * (X - 1 / 2) ^ (-β) < caputoTF X β := by
  set p := 1 - β; set Y := X - 1 / 2; set z := 1 / (2 * Y)
  obtain ⟨hY0, hz0, hz1, hp0, _, _, htf⟩ := symm_setup (p := p) (Y := Y) (z := z) hX hβ1 rfl rfl rfl
  let K : ℝ → ℝ := fun t ↦
    symL 1 (-1) (p + 1) t - (1 / 2) * (p + 1) * t * symL 1 3 p t - p * (p + 1) * t ^ 2
  let K1 : ℝ → ℝ := fun t ↦ (1 / 2) * (p + 1) * symL 1 (-1) p t -
    2 * p * (p + 1) * t - (1 / 2) * p * (p + 1) * t * symL 1 (-3) (p - 1) t
  let K2 : ℝ → ℝ := fun t ↦ p * (p + 1) * (2 * (1 - t) ^ (p - 1) - 2) -
    (1 / 2) * p * (p + 1) * (p - 1) * t * symL 1 3 (p - 2) t
  have hK1 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < K1 t := pos_Ioo (f := K1) (f' := K2) one_pos
    (by dsimp [K1]; simp [symL]) (fun s hs ↦ hd_sub2
      ((hasDerivAt_symL 1 (-1) p (p - 1) rfl hs).const_mul ((1 / 2) * (p + 1)))
      ((hasDerivAt_id s).const_mul (2 * p * (p + 1)))
      (hasDerivAt_id_symL ((1 / 2) * p * (p + 1)) 1 (-3) (p - 1) (p - 2) (by ring) hs)
      (by dsimp [K2, symL]; ring))
    (fun s hs ↦ by
      have h1 : 1 < (1 - s) ^ (p - 1) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg
        (by linarith [hs.2]) (by linarith [hs.1]) (by linarith)
      have hA : 0 < p * (p + 1) * (2 * (1 - s) ^ (p - 1) - 2) := by
        nlinarith [mul_pos hp0 (by linarith : 0 < p + 1)]
      have hB : 0 < (1 / 2) * p * (p + 1) * (1 - p) * s * symL 1 3 (p - 2) s := mul_pos
        (mul_pos (mul_pos (by positivity) (by linarith : 0 < 1 - p)) hs.1)
        (symL_pos_ab zero_le_one (by norm_num) hs)
      dsimp [K2]; linarith)
  have hKz : 0 < K z := pos_Ioo (f := K) (f' := K1) one_pos (by dsimp [K]; simp [symL])
    (fun t ht ↦ hd_sub2 (hasDerivAt_symL 1 (-1) (p + 1) p (by ring) ht)
      (hasDerivAt_id_symL ((1 / 2) * (p + 1)) 1 3 p (p - 1) rfl ht)
      ((hasDerivAt_pow 2 t).const_mul (p * (p + 1))) (by dsimp [K1, symL]; ring)) hK1 z ⟨hz0, hz1⟩
  have hYβ : Y ^ (-β) = 2 * z * Y ^ p := by
    rw [show -β = p - 1 by dsimp [p]; ring, Real.rpow_sub hY0, Real.rpow_one]
    dsimp [z]; field_simp [hY0.ne']
  have hid : (p + 1) * z * (caputoTF X β - (1 / 2 : ℝ) * (1 - β) * Y ^ (-β)) = Y ^ p * K z := by
    rw [mul_sub, htf, hYβ]; dsimp [K, p]; ring
  linarith [(mul_pos_iff_of_pos_left (mul_pos (by linarith) hz0)).mp
    (hid ▸ mul_pos (Real.rpow_pos_of_pos hY0 _) hKz)]

private lemma caputoTD_sub_caputoTF_lt_caputoTF {X β : ℝ} (hX : 1 < X) (hβ0 : 0 < β)
    (hβ1 : β < 1) : caputoTD X β - caputoTF X β < caputoTF X β := by
  set p := 1 - β; set Y := X - 1 / 2; set z := 1 / (2 * Y)
  obtain ⟨hY0, hz0, hz1, hp0, _, htd, htf⟩ :=
    symm_setup (p := p) (Y := Y) (z := z) hX hβ1 rfl rfl rfl
  let H : ℝ → ℝ := fun t ↦ symL 1 (-1) (p + 1) t - (p + 1) * t * symL 1 1 p t
  let H1 : ℝ → ℝ := fun t ↦ -p * (p + 1) * t * symL 1 (-1) (p - 1) t
  have hHz : 0 < H z := pos_Ioo (f := H) (f' := H1) one_pos (by dsimp [H]; simp [symL])
    (fun t ht ↦ hd_sub (hasDerivAt_symL 1 (-1) (p + 1) p (by ring) ht)
      (hasDerivAt_id_symL (p + 1) 1 1 p (p - 1) rfl ht) (by dsimp [H1, symL]; ring))
    (fun t ht ↦ by
      have h2 : (1 + t) ^ (p - 1) < (1 - t) ^ (p - 1) :=
        Real.rpow_lt_rpow_of_neg (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
      have hp1 : 0 < p * (p + 1) * t := mul_pos (mul_pos hp0 (by linarith)) ht.1
      dsimp [H1, symL]; nlinarith [mul_pos hp1 (sub_pos.mpr h2)]) z ⟨hz0, hz1⟩
  have hid : (p + 1) * z * (2 * caputoTF X β - caputoTD X β) = 2 * Y ^ p * H z := by
    rw [mul_sub, mul_left_comm _ 2, htf, htd]; dsimp [H, symL]; ring
  linarith [(mul_pos_iff_of_pos_left (mul_pos (by linarith) hz0)).mp
    (hid ▸ mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hY0 _)) hHz)]

private lemma rpow_half_sub_lt_caputoTF_succ {X β : ℝ} (hX : 0 < X) (hβ0 : 0 < β)
    (hβ1 : β < 1) : (X + 1 / 2) ^ (1 - β) - X ^ (1 - β) < caputoTF (X + 1) β := by
  set p := 1 - β; set Y := X + 1 / 2; set z := 1 / (2 * Y)
  obtain ⟨hY0, hz0, hz1, hp0, hX0p, _, htf⟩ := symm_setup (X := X + 1) (p := p) (Y := Y)
    (z := z) (by linarith) hβ1 rfl (by dsimp [Y]; ring) rfl
  rw [add_sub_cancel_right] at hX0p
  let H : ℝ → ℝ := fun t ↦
    symL 1 (-1) (p + 1) t - (p + 1) * t - (1 / 2) * (p + 1) * t * symL 1 1 p t
  let H1 : ℝ → ℝ := fun t ↦ (1 / 2) * (p + 1) * symL 1 1 p t - (p + 1) -
    (1 / 2) * p * (p + 1) * t * symL 1 (-1) (p - 1) t
  let H2 : ℝ → ℝ := fun t ↦ -(1 / 2) * p * (p + 1) * (p - 1) * t * symL 1 1 (p - 2) t
  have hH1 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < H1 t := pos_Ioo (f := H1) (f' := H2) one_pos
    (by dsimp [H1]; simp [symL]; ring) (fun t ht ↦ hd_sub2
      ((hasDerivAt_symL 1 1 p (p - 1) rfl ht).const_mul ((1 / 2) * (p + 1)))
      (hasDerivAt_const t (p + 1))
      (hasDerivAt_id_symL ((1 / 2) * p * (p + 1)) 1 (-1) (p - 1) (p - 2) (by ring) ht)
      (by dsimp [H2, symL]; ring))
    (fun t ht ↦ by
      have hc : 0 < (1 / 2) * p * (p + 1) * (1 - p) * t :=
        mul_pos (mul_pos (by positivity) (by linarith : 0 < 1 - p)) ht.1
      have hpos := mul_pos hc (symL_pos_ab zero_le_one one_pos (r := p - 2) ht)
      dsimp [H2]; linarith)
  have hHz : 0 < H z := pos_Ioo (f := H) (f' := H1) one_pos (by dsimp [H]; simp [symL])
    (fun t ht ↦ hd_sub2 (hasDerivAt_symL 1 (-1) (p + 1) p (by ring) ht)
      ((hasDerivAt_id t).const_mul (p + 1))
      (hasDerivAt_id_symL ((1 / 2) * (p + 1)) 1 1 p (p - 1) rfl ht) (by dsimp [H1, symL]; ring))
    hH1 z ⟨hz0, hz1⟩
  have hid : (p + 1) * z * (caputoTF (X + 1) β - ((X + 1 / 2) ^ (1 - β) - X ^ (1 - β))) =
      Y ^ p * H z := by
    rw [mul_sub, htf, show (X + 1 / 2) ^ (1 - β) - X ^ (1 - β) = Y ^ p - X ^ p by dsimp [Y, p],
      hX0p]; dsimp [H, symL, z]; ring
  linarith [(mul_pos_iff_of_pos_left (mul_pos (by linarith) hz0)).mp
    (hid ▸ mul_pos (Real.rpow_pos_of_pos hY0 _) hHz)]

private lemma psi_boundary_pos {p : ℝ} (hp1 : 1 / 3 < p) (hp2 : p < 1) :
    0 < (5 / 2 : ℝ) * (p + 1) + (5 / 12) * (p + 1) * ((1 / 6 : ℝ) ^ p + (11 / 6 : ℝ) ^ p) -
      2 * ((11 / 6 : ℝ) ^ (p + 1) - (1 / 6 : ℝ) ^ (p + 1)) := by
  set t := 1 - p; set a : ℝ := 179 / 100; set b : ℝ := 121 / 200
  set N : ℝ := 1 + a * t + (a * t) ^ 2 / 2 + (a * t) ^ 3 / 6 + (a * t) ^ 4 / 24
  set D : ℝ := 1 + b * t + (b * t) ^ 2 / 2 + (b * t) ^ 3 / 6
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht23 : t < 2 / 3 := by dsimp [t]; linarith
  have hD : 0 < D := by dsimp [D, b]; positivity
  have hlog6 : a < Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    dsimp [a]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlog116 : b < Real.log (11 / 6 : ℝ) := by
    have h1211 : Real.log (12 / 11 : ℝ) < 7 / 80 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [exp_sum_le4 (show (0 : ℝ) ≤ 7 / 80 by norm_num),
        show (0 : ℝ) ≤ (7 / 80) ^ 4 / 24 by positivity])
    rw [show (11 / 6 : ℝ) = 2 / (12 / 11 : ℝ) by norm_num, Real.log_div (by norm_num) (by norm_num)]
    dsimp [b]; linarith [Real.log_two_gt_d9]
  have h16_ge : (1 / 6 : ℝ) * N ≤ (1 / 6 : ℝ) ^ p := by
    have ha := (exp_sum_le4 (by dsimp [a]; positivity)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog6.le ht0.le))
    rw [show p = 1 - t by dsimp [t]; ring, Real.rpow_sub (by norm_num), Real.rpow_one,
      show (1 / 6 : ℝ) = (6 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), div_inv_eq_mul,
      Real.rpow_def_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)
  have h116_le : (11 / 6 : ℝ) ^ p ≤ (11 / 6 : ℝ) * D⁻¹ := by
    have hb : D ≤ Real.exp (Real.log (11 / 6) * t) := (show D ≤ Real.exp (b * t) by
      dsimp only [D]; linarith [exp_sum_le4 (by dsimp [b]; positivity : 0 ≤ b * t),
        show (0 : ℝ) ≤ (b * t) ^ 4 / 24 by positivity]).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog116.le ht0.le))
    rw [show p = 1 - t by dsimp [t]; ring, Real.rpow_sub (by norm_num), Real.rpow_one,
      Real.rpow_def_of_pos (by norm_num), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hD hb) (by norm_num)
  have hpoly : 0 < ((5 / 2 : ℝ) * (2 - t) + (7 / 36 - (5 / 72) * t) * N) * D -
      (187 / 36 + (55 / 72) * t) := by
    have hid : ((5 / 2 : ℝ) * (2 - t) + (7 / 36 - (5 / 72) * t) * N) * D -
        (187 / 36 + (55 / 72) * t) = t * ((1133 / 7200 : ℝ) - (593533 / 2880000) * t -
        (46578847 / 1728000000) * t ^ 2 + (49112063 / 3456000000) * t ^ 3 +
        (35236531807 / 34560000000000) * t ^ 4 - (251827897077053 / 20736000000000000) * t ^ 5 -
        (19975632661054213 / 4147200000000000000) * t ^ 6 -
        (1818730018058041 / 1658880000000000000) * t ^ 7) := by dsimp [N, D, a, b]; ring
    have hpow : ∀ k : ℕ, t ^ k ≤ (2 / 3 : ℝ) ^ k := fun k ↦ pow_le_pow_left₀ ht0.le ht23.le k
    rw [hid]; refine mul_pos ht0 ?_
    linarith [hpow 2, hpow 5, hpow 6, hpow 7, pow_nonneg ht0.le 3, pow_nonneg ht0.le 4]
  have hmul := mul_pos hpoly (inv_pos.mpr hD)
  rw [sub_mul, mul_assoc _ D D⁻¹, mul_inv_cancel₀ hD.ne', mul_one] at hmul
  rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_add (by norm_num), Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h16_ge (by linarith : 0 ≤ 7 / 6 - (5 / 12) * t),
    mul_le_mul_of_nonneg_left h116_le (by linarith : 0 ≤ 17 / 6 + (5 / 12) * t)]

private lemma caputoTF_succ_lt_caputoTD_sub_caputoTF {X β : ℝ} (hX : 6 / 5 ≤ X) (hβ0 : 0 < β)
    (hβ23 : β < 2 / 3) : caputoTF (X + 1) β < caputoTD X β - caputoTF X β := by
  set p := 1 - β; have hp1 : 1 / 3 < p := by dsimp [p]; linarith
  have hp2 : p < 1 := by dsimp [p]; linarith
  have hX0 : 0 < X := by linarith
  let P : ℝ → ℝ := fun z ↦
    3 * (p + 1) * z + (1 / 2) * (p + 1) * z * symL 1 1 p z - 2 * symL 1 (-1) (p + 1) z
  let P1 : ℝ → ℝ := fun z ↦ 3 * (p + 1) - (3 / 2) * (p + 1) * symL 1 1 p z +
    (1 / 2) * p * (p + 1) * z * symL 1 (-1) (p - 1) z
  let P2 : ℝ → ℝ := fun z ↦ -p * (p + 1) * symL 1 (-1) (p - 1) z +
    (1 / 2) * p * (p + 1) * (p - 1) * z * symL 1 1 (p - 2) z
  let P3 : ℝ → ℝ := fun z ↦ -(1 / 2) * p * (p + 1) * (p - 1) * symL 1 1 (p - 2) z +
    (1 / 2) * p * (p + 1) * (p - 1) * (p - 2) * z * symL 1 (-1) (p - 3) z
  let P4 : ℝ → ℝ := fun z ↦
    (1 / 2) * p * (p + 1) * (p - 1) * (p - 2) * (p - 3) * z * symL 1 1 (p - 4) z
  have hdP : ∀ z ∈ Ico (0 : ℝ) 1, HasDerivAt P (P1 z) z := fun z hz ↦ hd_sub
    (hd_add ((hasDerivAt_id z).const_mul (3 * (p + 1)))
      (hasDerivAt_id_symL ((1 / 2) * (p + 1)) 1 1 p (p - 1) rfl hz) rfl)
    ((hasDerivAt_symL 1 (-1) (p + 1) p (by ring) hz).const_mul 2) (by dsimp [P1, symL]; ring)
  have hdP1 : ∀ z ∈ Ico (0 : ℝ) 1, HasDerivAt P1 (P2 z) z := fun z hz ↦ hd_add
    (hd_sub (hasDerivAt_const z (3 * (p + 1)))
      ((hasDerivAt_symL 1 1 p (p - 1) rfl hz).const_mul ((3 / 2) * (p + 1))) rfl)
    (hasDerivAt_id_symL ((1 / 2) * p * (p + 1)) 1 (-1) (p - 1) (p - 2) (by ring) hz)
    (by dsimp [P2, symL]; ring)
  have hdP2 : ∀ z ∈ Ico (0 : ℝ) 1, HasDerivAt P2 (P3 z) z := fun z hz ↦ hd_add
    ((hasDerivAt_symL 1 (-1) (p - 1) (p - 2) (by ring) hz).const_mul (-p * (p + 1)))
    (hasDerivAt_id_symL ((1 / 2) * p * (p + 1) * (p - 1)) 1 1 (p - 2) (p - 3) (by ring) hz)
    (by dsimp [P3, symL]; ring)
  have hdP3 : ∀ z ∈ Ico (0 : ℝ) 1, HasDerivAt P3 (P4 z) z := fun z hz ↦ hd_add
    ((hasDerivAt_symL 1 1 (p - 2) (p - 3) (by ring) hz).const_mul
      (-(1 / 2) * p * (p + 1) * (p - 1)))
    (hasDerivAt_id_symL ((1 / 2) * p * (p + 1) * (p - 1) * (p - 2)) 1 (-1) (p - 3) (p - 4)
      (by ring) hz) (by dsimp [P4, symL]; ring)
  have hF : ∀ z ∈ Ioo 0 1, z * P1 z - 3 * P z < 0 :=
    euler_neg 3 one_pos (by dsimp [P]; simp [symL]) hdP hdP1 fun z hz ↦ by
      simpa [show (3 : ℝ) - 1 = 2 by ring] using
        euler_neg2 one_pos (by dsimp [P1]; simp [symL]; ring) (by dsimp [P2]; simp [symL])
          hdP1 hdP2 hdP3 (fun w hw ↦ by
            have h3 : (1 / 2 : ℝ) * p * (p + 1) * (p - 1) < 0 :=
              mul_neg_of_pos_of_neg (by positivity) (by linarith)
            have h23 : 0 < (p - 2) * (p - 3) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
            have hc : (1 / 2 : ℝ) * p * (p + 1) * (p - 1) * (p - 2) * (p - 3) < 0 := by nlinarith
            exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hw.1) (symL_pos_ab zero_le_one
              one_pos hw)) z hz
  have hanti := strictAntiOn_div_pow (by omega : 1 ≤ 3)
    (((continuousOn_const.mul continuousOn_id).add ((continuousOn_const.mul continuousOn_id).mul
      (contOn_symL (by linarith)))).sub (continuousOn_const.mul (contOn_symL (by linarith))))
    (fun z hz ↦ hdP z ⟨hz.1.le, hz.2⟩) hF
  have hP56 : 0 < P (5 / 6) := by
    simpa only [P, symL, show (1 : ℝ) + 5 / 6 = 11 / 6 by norm_num,
      show (1 : ℝ) - 5 / 6 = 1 / 6 by norm_num, mul_one, mul_neg, sub_neg_eq_add] using by
      linarith [psi_boundary_pos hp1 hp2]
  have hPz : 0 < P (1 / X) := by
    set z := 1 / X; have hz0 : 0 < z := one_div_pos.mpr hX0
    have hz56 : z ≤ 5 / 6 := by dsimp [z]; rw [div_le_div_iff₀ hX0 (by norm_num)]; linarith
    have hPdiv : P (5 / 6) / (5 / 6 : ℝ) ^ 3 ≤ P z / z ^ 3 :=
      hz56.eq_or_lt.elim (fun h ↦ by rw [h]) fun h ↦
        (hanti ⟨hz0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h).le
    exact (div_pos_iff_of_pos_right (pow_pos hz0 3)).mp
      (lt_of_lt_of_le (div_pos hP56 (by norm_num)) hPdiv)
  have hid : (caputoTD X β - caputoTF X β) - caputoTF (X + 1) β =
      X ^ (p + 1) / (p + 1) * P (1 / X) := by
    have hpow : ∀ r s : ℝ, 0 < s → s ^ r = X ^ r * (s / X) ^ r := fun r s hs ↦ by
      rw [← Real.mul_rpow hX0.le (div_nonneg hs.le hX0.le), mul_div_cancel₀ _ hX0.ne']
    have hXp : X ^ (p + 1) = X * X ^ p := by rw [Real.rpow_add hX0, Real.rpow_one]; ring
    rw [caputoTD_def, caputoTF_def, caputoTF_def, show 1 - β = p by rfl, show 2 - β = p + 1 by
        dsimp [p]; ring, show (X + 1) - 1 = X by ring, hpow (p + 1) (X + 1) (by linarith),
      hpow (p + 1) (X - 1) (by linarith), hpow p (X + 1) (by linarith),
      hpow p (X - 1) (by linarith), show (X - 1) / X = 1 - 1 / X by field_simp [hX0.ne'],
      show (X + 1) / X = 1 + 1 / X by field_simp [hX0.ne'], hXp]
    dsimp [P, symL]; field_simp [(by linarith : p + 1 ≠ 0), hX0.ne']; ring
  linarith [show 0 < (caputoTD X β - caputoTF X β) - caputoTF (X + 1) β from
    hid ▸ mul_pos (div_pos (Real.rpow_pos_of_pos hX0 _) (by linarith)) hPz]

private lemma caputoTD_sub_caputoTF_gt_lower {X β : ℝ} (hX : 1 < X) (hβ0 : 0 < β)
    (hβ23 : β < 2 / 3) :
    ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) * (X - 1 / 2) ^ (-β) <
      caputoTD X β - caputoTF X β := by
  set p := 1 - β; set Y := X - 1 / 2; set z₀ := 1 / (2 * Y)
  obtain ⟨hY0, hz₀_0, hz₀_1, hp0, _, htd, htf⟩ :=
    symm_setup (p := p) (Y := Y) (z := z₀) hX (hβ23.trans (by norm_num)) rfl rfl rfl
  let G : ℝ → ℝ := fun z ↦ (p + 1) * z * symL 3 1 p z - 2 * symL 1 (-1) (p + 1) z
  let G1 : ℝ → ℝ := fun z ↦ (p + 1) * symL 1 (-1) p z + p * (p + 1) * z * symL 3 (-1) (p - 1) z
  let G2 : ℝ → ℝ := fun z ↦ 4 * p * (p + 1) * symL 1 0 (p - 1) z +
    p * (p + 1) * (p - 1) * z * symL 3 1 (p - 2) z
  let G3 : ℝ → ℝ := fun z ↦ p * (p + 1) * (p - 1) *
    ((1 + z) ^ (p - 3) * (7 + (3 * p + 1) * z) + (1 - z) ^ (p - 3) * (1 + (1 - p) * z))
  have hdG : ∀ z ∈ Ico (0 : ℝ) 1, HasDerivAt G (G1 z) z := fun z hz ↦ hd_sub
    (hasDerivAt_id_symL (p + 1) 3 1 p (p - 1) rfl hz)
    ((hasDerivAt_symL 1 (-1) (p + 1) p (by ring) hz).const_mul 2) (by dsimp [G1, symL]; ring)
  have hdG1 : ∀ z ∈ Ico (0 : ℝ) 1, HasDerivAt G1 (G2 z) z := fun z hz ↦ hd_add
    ((hasDerivAt_symL 1 (-1) p (p - 1) rfl hz).const_mul (p + 1))
    (hasDerivAt_id_symL (p * (p + 1)) 3 (-1) (p - 1) (p - 2) (by ring) hz)
    (by dsimp [G2, symL]; ring)
  have hdG2 : ∀ z ∈ Ico (0 : ℝ) 1, HasDerivAt G2 (G3 z) z := fun z hz ↦ by
    have hp1z : (1 + z) ^ (p - 2) = (1 + z) ^ (p - 3) * (1 + z) := by
      simpa [show p - 3 + 1 = p - 2 by ring] using Real.rpow_add (by linarith [hz.1]) (p - 3) 1
    have hm1z : (1 - z) ^ (p - 2) = (1 - z) ^ (p - 3) * (1 - z) := by
      simpa [show p - 3 + 1 = p - 2 by ring] using Real.rpow_add (by linarith [hz.2]) (p - 3) 1
    exact hd_add ((hasDerivAt_symL 1 0 (p - 1) (p - 2) (by ring) hz).const_mul (4 * p * (p + 1)))
      (hasDerivAt_id_symL (p * (p + 1) * (p - 1)) 3 1 (p - 2) (p - 3) (by ring) hz)
      (by dsimp [G3, symL]; rw [hp1z, hm1z]; ring)
  have hN := euler_neg2 one_pos (by dsimp [G]; simp [symL]) (by dsimp [G1]; simp [symL])
    hdG hdG1 hdG2 fun z hz ↦ mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
      (by linarith)) (add_pos (mul_pos (Real.rpow_pos_of_pos (by linarith [hz.1]) _)
      (by nlinarith [hz.1])) (mul_pos (Real.rpow_pos_of_pos (by linarith [hz.2]) _)
      (by nlinarith [hz.1])))
  have hanti := strictAntiOn_div_pow (by omega : 1 ≤ 2)
    (((continuousOn_const.mul continuousOn_id).mul (contOn_symL hp0.le)).sub
      (continuousOn_const.mul (contOn_symL (by linarith)))) (fun z hz ↦ hdG z ⟨hz.1.le, hz.2⟩) hN
  have h2pow : 1 - β < (2 : ℝ) ^ (-β) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    linarith [Real.add_one_le_exp (-β * Real.log 2),
      show -β < -β * Real.log 2 by nlinarith [Real.log_two_lt_d9]]
  have hG1_lower : 4 * (p + 1) * ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) < G 1 / (1 : ℝ) ^ 2 := by
    have hG1_val : G 1 / (1 : ℝ) ^ 2 = (2 : ℝ) ^ p * (3 * p - 1) := by
      dsimp [G, symL]; rw [one_add_one_eq_two, sub_self, Real.zero_rpow hp0.ne',
        Real.zero_rpow (by linarith : p + 1 ≠ 0), Real.rpow_add (by norm_num), Real.rpow_one]
      norm_num; ring
    rw [hG1_val, show p = 1 + (-β) by dsimp [p]; ring, Real.rpow_add (by norm_num), Real.rpow_one,
      show 3 * (1 + -β) - 1 = 2 - 3 * β by ring, show 1 + -β + 1 = 2 - β by ring,
      show 4 * (2 - β) * ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) =
        2 * (2 - 3 * β) * (1 - β) by field_simp [(by linarith : 2 - β ≠ 0)]; ring]
    nlinarith [h2pow, show 0 < 2 - 3 * β by linarith]
  have hid : 4 * (p + 1) * z₀ ^ 2 * (Y ^ β * (caputoTD X β - caputoTF X β)) = G z₀ := by
    have hYβ : Y ^ β * Y ^ p = Y := by rw [← Real.rpow_add hY0]; simp [p]
    have hYz : 2 * z₀ * Y = 1 := by dsimp [z₀]; field_simp [hY0.ne']
    have hmul : 2 * (p + 1) * z₀ * (Y ^ β * (caputoTD X β - caputoTF X β)) = Y * G z₀ := by
      calc _ = Y ^ β * (2 * ((p + 1) * z₀ * caputoTD X β) -
            2 * ((p + 1) * z₀ * caputoTF X β)) := by ring
        _ = (Y ^ β * Y ^ p) * G z₀ := by rw [htf, htd]; dsimp [G, symL]; ring
        _ = _ := by rw [hYβ]
    calc _ = 2 * z₀ * (2 * (p + 1) * z₀ * (Y ^ β * (caputoTD X β - caputoTF X β))) := by ring
      _ = G z₀ * (2 * z₀ * Y) := by rw [hmul]; ring
      _ = G z₀ := by rw [hYz, mul_one]
  have hYβ_pos : 0 < Y ^ β := Real.rpow_pos_of_pos hY0 _
  have hlt := hanti ⟨hz₀_0, hz₀_1.le⟩ ⟨one_pos, le_rfl⟩ hz₀_1
  change G 1 / (1 : ℝ) ^ 2 < G z₀ / z₀ ^ 2 at hlt
  have hlt2 := lt_trans hG1_lower hlt
  rw [lt_div_iff₀ (pow_pos hz₀_0 2)] at hlt2
  have hR1 : ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) < Y ^ β * (caputoTD X β - caputoTF X β) :=
    (mul_lt_mul_iff_of_pos_left (by positivity : 0 < 4 * (p + 1) * z₀ ^ 2)).mp
      (by linarith [hid, hlt2])
  have hfin := mul_lt_mul_of_pos_right hR1 (inv_pos.mpr hYβ_pos)
  rwa [mul_comm (Y ^ β), mul_assoc, mul_inv_cancel₀ hYβ_pos.ne', mul_one,
    ← Real.rpow_neg hY0.le] at hfin

private lemma rpow_two_thirds_gt {β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3) :
    (2 - 3 * β) / (2 - β) < (2 / 3 : ℝ) ^ β := by
  have hlog32 : Real.log (3 / 2 : ℝ) < 1 / 2 := by
    have hsq : (3 / 2 : ℝ) ^ 2 < (Real.exp (1 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_gt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num)
      (by nlinarith [Real.exp_pos (1 / 2)] : (3 / 2 : ℝ) < Real.exp (1 / 2))
  have hpow : (2 / 3 : ℝ) ^ β = Real.exp (-β * Real.log (3 / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num), show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num,
      Real.log_inv]; ring_nf
  have h2 : (2 - 3 * β) / (2 - β) < 1 - β / 2 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [sq_pos_of_pos hβ0]
  nlinarith [Real.add_one_le_exp (-β * Real.log (3 / 2)), mul_lt_mul_of_pos_left hlog32 hβ0]

private lemma rpow_two_sevenths_gt {β : ℝ} (hβ0 : 0 < β) :
    1 - (3 / 2) * β < (2 / 7 : ℝ) ^ β := by
  have hlog72 : Real.log (7 / 2 : ℝ) < 3 / 2 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 7 / 2) (by norm_num : (7 / 2 : ℝ) < 4),
      Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos (by norm_num), show (2 / 7 : ℝ) = (7 / 2 : ℝ)⁻¹ by norm_num,
    Real.log_inv]
  have hexp := Real.add_one_le_exp (Real.log (7 / 2)⁻¹ * β)
  rw [Real.log_inv] at hexp; nlinarith [mul_lt_mul_of_pos_right hlog72 hβ0]

private lemma two_sevenths_rpow_mul_le {α β : ℝ} (hαlo : 1 / 5 ≤ α) (hβ0 : 0 < β) :
    (2 / 7 : ℝ) ^ β * α ^ (-β) ≤ (1 / 2 + α) ^ (-β) := by
  have hα0 : 0 < α := by linarith
  have hpow := Real.rpow_le_rpow (by norm_num)
    (by rw [le_div_iff₀ (by linarith)]; linarith : 2 / 7 ≤ α / (1 / 2 + α)) hβ0.le
  rw [Real.div_rpow hα0.le (by linarith), Real.rpow_neg hα0.le, Real.rpow_neg (by linarith)] at *
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα0 _
  have h12β : 0 < (1 / 2 + α) ^ β := Real.rpow_pos_of_pos (by linarith) _
  calc _ ≤ (α ^ β / (1 / 2 + α) ^ β) * (α ^ β)⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (inv_pos.mpr hαβ).le
    _ = _ := by field_simp [hαβ.ne', h12β.ne']

private lemma lower_mul_rpow_of_lt {X Y β : ℝ} (hX : 0 < X) (hXY : X < Y) (hβ0 : 0 < β)
    (hβ23 : β < 2 / 3) (hrat : 2 / 3 ≤ X / Y) :
    ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) * X ^ (-β) < (1 / 2 : ℝ) * (1 - β) * Y ^ (-β) := by
  have hY : 0 < Y := lt_trans hX hXY
  have hr := lt_of_lt_of_le (rpow_two_thirds_gt hβ0 hβ23)
    (Real.rpow_le_rpow (by norm_num) hrat hβ0.le)
  rw [Real.div_rpow hX.le hY.le, lt_div_iff₀ (Real.rpow_pos_of_pos hY _)] at hr
  have hXβ : 0 < X ^ β := Real.rpow_pos_of_pos hX _
  have hYβ : 0 < Y ^ β := Real.rpow_pos_of_pos hY _
  have hinv : (2 - 3 * β) / (2 - β) * X ^ (-β) < Y ^ (-β) := by
    rw [Real.rpow_neg hX.le, Real.rpow_neg hY.le]
    simpa [mul_assoc, mul_left_comm (Y ^ β), hXβ.ne', hYβ.ne'] using
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr (inv_pos.mpr hXβ)) (inv_pos.mpr hYβ)
  rw [show ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) * X ^ (-β) =
      ((1 / 2 : ℝ) * (1 - β)) * ((2 - 3 * β) / (2 - β) * X ^ (-β)) by
    field_simp [(by linarith : 2 - β ≠ 0)]]
  exact mul_lt_mul_of_pos_left hinv (by linarith)

private lemma caputoTF_gt_lower_of_gt_two {X β : ℝ} (hX2 : 2 < X) (hβ0 : 0 < β)
    (hβ23 : β < 2 / 3) :
    ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) * (X - 1) ^ (-β) < caputoTF X β :=
  lt_trans (lower_mul_rpow_of_lt (by linarith) (by linarith) hβ0 hβ23
    (by rw [le_div_iff₀ (by linarith)]; linarith))
    (caputoTF_gt_half_mul (by linarith) hβ0 (hβ23.trans (by norm_num)))

end AnalyticSteps

/-! ### 3. Lemma 3.2 (`(37)`–`(38)`), `(59)`, `thetaHat` Corollaries & Counterexamples -/

section Lemma32AndCorollaries

private lemma diff_lt_tf_plus_rpow {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    caputoTD (1 + α) β - caputoTF (1 + α) β < caputoTF (1 + α) β + α ^ (1 - β) := by
  linarith [caputoTD_sub_caputoTF_lt_caputoTF (by linarith : 1 < 1 + α) hβ0 hβ1,
    Real.rpow_pos_of_pos hα0 (1 - β)]

private lemma tf_plus_rpow_gt_lower {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) :
    ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) * α ^ (-β) < caputoTF (1 + α) β + α ^ (1 - β) := by
  have hα0 : 0 < α := by linarith
  have htf : (1 / 2 : ℝ) * (1 - β) * (1 / 2 + α) ^ (-β) < caputoTF (1 + α) β := by
    convert caputoTF_gt_half_mul (by linarith : 1 < 1 + α) hβ0 (hβ23.trans (by norm_num)) using 3
    ring
  have ha : (1 / 5 : ℝ) * α ^ (-β) ≤ α ^ (1 - β) := by
    rw [show (1 : ℝ) - β = 1 + (-β) by ring, Real.rpow_add hα0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hαlo (Real.rpow_pos_of_pos hα0 _).le
  have hcmp : (2 - 3 * β) * (1 - β) / (2 * (2 - β)) <
      (1 / 2) * (1 - β) * (2 / 7 : ℝ) ^ β + 1 / 5 := by
    have h3 : (2 - 3 * β) * (1 - β) / (2 * (2 - β)) <
        (1 / 2) * (1 - β) * (1 - (3 / 2) * β) + 1 / 5 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [sq_nonneg (β - 7 / 10), sq_nonneg (β - 1 / 5), pow_pos hβ0 3]
    nlinarith [rpow_two_sevenths_gt hβ0]
  have hαneg : 0 < α ^ (-β) := Real.rpow_pos_of_pos hα0 _
  calc _ < ((1 / 2) * (1 - β) * (2 / 7 : ℝ) ^ β + 1 / 5) * α ^ (-β) :=
        mul_lt_mul_of_pos_right hcmp hαneg
    _ = (1 / 2) * (1 - β) * ((2 / 7 : ℝ) ^ β * α ^ (-β)) + (1 / 5) * α ^ (-β) := by ring
    _ ≤ (1 / 2) * (1 - β) * (1 / 2 + α) ^ (-β) + α ^ (1 - β) := add_le_add
        (mul_le_mul_of_nonneg_left (two_sevenths_rpow_mul_le hαlo hβ0) (by linarith)) ha
    _ < _ := add_lt_add_left htf _

/-- Equation `(59)`: upper and lower bounds on `caputoCoeffFull α β n (2 * n + 1)`. -/
theorem caputoCoeffFull_last_bounds {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (n : ℕ) : α ^ (1 - β) < caputoCoeffFull α β n (2 * n + 1) ∧
      caputoCoeffFull α β n (2 * n + 1) <
        α ^ (1 - β) + (2 / (2 - β)) * ((1 + α) ^ (2 - β) - α ^ (2 - β)) := by
  rw [caputoCoeffFull_last]
  refine ⟨lt_add_of_pos_left _ ((mul_pos (by linarith) (Real.rpow_pos_of_pos
    (by linarith : 0 < 1 + α - 1 / 2) _)).trans (caputoTF_gt_half_mul (by linarith) hβ0 hβ1)), ?_⟩
  rw [caputoTF_def, show 1 + α - 1 = α by ring]
  linarith [show (0 : ℝ) < (1 + α) ^ (1 - β) + 3 * α ^ (1 - β) by positivity]

private lemma step_tf_lt_td {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3) (hαlo : 1 / 5 ≤ α)
    (n i : ℕ) (hni : i < n) :
    caputoTF ((n + 1 : ℝ) + α - (i : ℝ)) β <
      caputoTD ((n + 1 : ℝ) + α - ((i + 1 : ℕ) : ℝ)) β -
        caputoTF ((n + 1 : ℝ) + α - ((i + 1 : ℕ) : ℝ)) β := by
  have h1 : (i + 1 : ℝ) ≤ n := by exact_mod_cast hni
  have h65 : (6 / 5 : ℝ) ≤ (n + 1 : ℝ) + α - ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
  convert caputoTF_succ_lt_caputoTD_sub_caputoTF h65 hβ0 hβ23 using 2; push_cast; ring

/-- Strict monotonicity `(37)` of `caputoCoeffFull α β n` for `0 < β < 2 / 3`,
`1 / 5 ≤ α < 1 / 2`. -/
theorem caputoCoeffFull_strictMono {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (_hαhi : α < 1 / 2) {n m : ℕ} (hm : m < 2 * n + 1) :
    caputoCoeffFull α β n m < caputoCoeffFull α β n (m + 1) := by
  have hβ1 : β < 1 := hβ23.trans (by norm_num)
  rcases Nat.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hi : i ≤ n := by omega
    rw [show i + i = 2 * i by omega, caputoCoeffFull_even hi]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [caputoCoeffFull_last, show (i + 1 : ℝ) + α - (i : ℝ) = 1 + α by ring]
      exact diff_lt_tf_plus_rpow (by linarith) hβ0 hβ1
    · rw [caputoCoeffFull_odd hlt]; have hni : (i + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
      exact caputoTD_sub_caputoTF_lt_caputoTF (by linarith) hβ0 hβ1
  · have hi : i < n := by omega
    rw [caputoCoeffFull_odd hi, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
      caputoCoeffFull_even (by omega : i + 1 ≤ n)]
    exact step_tf_lt_td hβ0 hβ23 hαlo n i hi

/-- Strict monotonicity `(37)` of `caputoCoeffHalfRepaired α β n` for `0 < β < 2 / 3`,
`1 / 5 ≤ α < 1 / 2`. -/
theorem caputoCoeffHalfRepaired_strictMono {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (_hαhi : α < 1 / 2) {n m : ℕ} (hm : m < 2 * n) :
    caputoCoeffHalfRepaired α β n m < caputoCoeffHalfRepaired α β n (m + 1) := by
  have hβ1 : β < 1 := hβ23.trans (by norm_num)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  cases m with
  | zero =>
    rw [caputoCoeffHalfRepaired_succ_zero, show (0 : ℕ) + 1 = 2 * 0 + 1 by omega,
      caputoCoeffHalfRepaired_succ_odd (Nat.zero_le n')]; simp only [Nat.cast_zero, sub_zero]
    have hlt : ((n' + 1 : ℝ) + 1 / 2 + α) ^ (1 - β) - ((n' + 1 : ℝ) + α) ^ (1 - β) <
        caputoTF ((n' + 1 : ℝ) + α + 1) β := by
      convert rpow_half_sub_lt_caputoTF_succ (by positivity : 0 < (n' + 1 : ℝ) + α) hβ0 hβ1
        using 2; ring_nf
    linarith [caputoTF_succ_lt_caputoTD_sub_caputoTF (X := (n' + 1 : ℝ) + α)
      (by linarith) hβ0 hβ23]
  | succ m' =>
    rcases Nat.even_or_odd m' with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i ≤ n' := by omega
      rw [show i + i + 1 = 2 * i + 1 by omega, caputoCoeffHalfRepaired_succ_odd hi,
        show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [caputoCoeffHalfRepaired_succ_last, show (i + 1 : ℝ) + α - (i : ℝ) = 1 + α by ring]
        exact diff_lt_tf_plus_rpow (by linarith) hβ0 hβ1
      · rw [caputoCoeffHalfRepaired_succ_even hlt]
        have hni : (i + 1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hlt
        exact caputoTD_sub_caputoTF_lt_caputoTF (by linarith) hβ0 hβ1
    · have hi : i < n' := by omega
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, caputoCoeffHalfRepaired_succ_even hi,
        caputoCoeffHalfRepaired_succ_odd (by omega : i + 1 ≤ n')]
      exact step_tf_lt_td hβ0 hβ23 hαlo n' i hi

/-- Strict lower bound `(38)` on `caputoCoeffFull α β n m` on the paper-stated range
`m ≤ 2 * n` (`l = 1/2, 1, ..., n + 1/2`), valid for all `0 < α` and `0 < β < 2 / 3`. -/
theorem caputoCoeffFull_gt_lower {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hα0 : 0 < α) {n m : ℕ} (hm : m ≤ 2 * n) :
    ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) * ((n + 1 : ℝ) + α - ((m + 1 : ℝ) / 2)) ^ (-β) <
      caputoCoeffFull α β n m := by
  rcases Nat.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hi : i ≤ n := by omega
    rw [show i + i = 2 * i by omega, caputoCoeffFull_even hi]
    have hni : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    convert caputoTD_sub_caputoTF_gt_lower (by linarith : 1 < (n + 1 : ℝ) + α - (i : ℝ)) hβ0
      hβ23 using 3; push_cast; ring
  · have hi : i < n := by omega
    rw [caputoCoeffFull_odd hi]; have hni : (i + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    convert caputoTF_gt_lower_of_gt_two (by linarith : 2 < (n + 1 : ℝ) + α - (i : ℝ)) hβ0
      hβ23 using 3; push_cast; ring

/-- Extended lower bound `(38)` on `caputoCoeffFull α β n m` for all `m ≤ 2 * n + 1` (including
the top index `l = n + 1`), requiring `1 / 5 ≤ α`. -/
theorem caputoCoeffFull_gt_lower_all {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) {n m : ℕ} (hm : m ≤ 2 * n + 1) :
    ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) * ((n + 1 : ℝ) + α - ((m + 1 : ℝ) / 2)) ^ (-β) <
      caputoCoeffFull α β n m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [caputoCoeffFull_last, show (n + 1 : ℝ) + α - (((2 * n + 1 : ℕ) : ℝ) + 1) / 2 = α by
      push_cast; ring]
    exact tf_plus_rpow_gt_lower hβ0 hβ23 hαlo
  · exact caputoCoeffFull_gt_lower hβ0 hβ23 (by linarith) (by omega)

/-- Strict lower bound `(38)` on `caputoCoeffHalfRepaired α β n m` on the paper-stated range
`m < 2 * n` (`1 ≤ n`, `l = 1/2, 1, ..., n`), valid for all `0 < α` and `0 < β < 2 / 3`. -/
theorem caputoCoeffHalfRepaired_gt_lower {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hα0 : 0 < α) {n m : ℕ} (hm : m < 2 * n) :
    ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) *
        ((n : ℝ) + 1 / 2 + α - ((m + 1 : ℝ) / 2)) ^ (-β) < caputoCoeffHalfRepaired α β n m := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  cases m with
  | zero =>
    rw [caputoCoeffHalfRepaired_succ_zero]; set Y : ℝ := (n' + 1 : ℝ) + α
    have hY : 1 < Y := by dsimp [Y]; linarith [show (0 : ℝ) ≤ (n' : ℝ) by positivity]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - β))
      (fun x ↦ (1 - β) * x ^ (-β)) (by linarith : Y < Y + 1 / 2)
      (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (by linarith [hx.1]))
      fun x hx ↦ by simpa [show (1 - β) - 1 = -β by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl (by linarith [hx.1] : x ≠ 0))
    have hge : (1 / 2 : ℝ) * (1 - β) * (Y + 1 / 2) ^ (-β) ≤
        (Y + 1 / 2) ^ (1 - β) - Y ^ (1 - β) := by
      have hpow := Real.rpow_le_rpow_of_nonpos (by linarith [hξ.1]) hξ.2.le
        (by linarith : -β ≤ 0)
      rw [eq_div_iff (by norm_num : (Y + 1 / 2) - Y ≠ 0)] at hslope
      nlinarith [show (Y + 1 / 2) - Y = 1 / 2 by ring]
    have hfin := lt_of_lt_of_le (lower_mul_rpow_of_lt (by linarith)
      (by linarith : Y < Y + 1 / 2) hβ0 hβ23
      (by rw [le_div_iff₀ (by linarith)]; linarith)) hge
    convert hfin using 3; all_goals (dsimp [Y]; push_cast; ring)
  | succ m' =>
    rcases Nat.even_or_odd m' with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i ≤ n' := by omega
      rw [show i + i + 1 = 2 * i + 1 by omega, caputoCoeffHalfRepaired_succ_odd hi]
      have hni : (i : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hi
      convert caputoTD_sub_caputoTF_gt_lower
        (by linarith : 1 < (n' + 1 : ℝ) + α - (i : ℝ)) hβ0 hβ23 using 3; push_cast; ring
    · have hi : i < n' := by omega
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, caputoCoeffHalfRepaired_succ_even hi]
      have hni : (i + 1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hi
      convert caputoTF_gt_lower_of_gt_two
        (by linarith : 2 < (n' + 1 : ℝ) + α - (i : ℝ)) hβ0 hβ23 using 3; push_cast; ring

/-- Extended lower bound `(38)` on `caputoCoeffHalfRepaired α β n m` for all `m ≤ 2 * n`
(including `n = 0, m = 0` and the top index `l = n + 1/2`), requiring `1 / 5 ≤ α`. -/
theorem caputoCoeffHalfRepaired_gt_lower_all {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) {n m : ℕ} (hm : m ≤ 2 * n) :
    ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) *
        ((n : ℝ) + 1 / 2 + α - ((m + 1 : ℝ) / 2)) ^ (-β) < caputoCoeffHalfRepaired α β n m := by
  have hα0 : 0 < α := by linarith
  set c := (2 - 3 * β) * (1 - β) / (2 * (2 - β))
  cases n with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [caputoCoeffHalfRepaired_zero_zero,
      show ((0 : ℕ) : ℝ) + 1 / 2 + α - (((0 : ℕ) : ℝ) + 1) / 2 = α by norm_num]
    have hcoeff : c < (7 / 10 : ℝ) * (1 - (3 / 2) * β) := by
      dsimp [c]; rw [div_lt_iff₀ (by linarith)]
      nlinarith [mul_pos hβ0 (by linarith : 0 < 2 - 3 * β)]
    have hαneg : 0 < α ^ (-β) := Real.rpow_pos_of_pos hα0 _
    calc c * α ^ (-β) < (7 / 10 : ℝ) * (1 - (3 / 2) * β) * α ^ (-β) :=
          mul_lt_mul_of_pos_right hcoeff hαneg
      _ ≤ (7 / 10 : ℝ) * ((2 / 7 : ℝ) ^ β * α ^ (-β)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (rpow_two_sevenths_gt hβ0).le hαneg.le) (by norm_num)
      _ ≤ (7 / 10 : ℝ) * (1 / 2 + α) ^ (-β) :=
          mul_le_mul_of_nonneg_left (two_sevenths_rpow_mul_le hαlo hβ0) (by norm_num)
      _ ≤ (1 / 2 + α) * (1 / 2 + α) ^ (-β) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos (by linarith) _).le
      _ = (1 / 2 + α) ^ (1 - β) := by
          rw [show (1 : ℝ) - β = 1 + (-β) by ring, Real.rpow_add (by linarith), Real.rpow_one]
  | succ n' =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [caputoCoeffHalfRepaired_succ_last]
      have hfull := caputoCoeffFull_gt_lower_all hβ0 hβ23 hαlo (n := n' + 1)
        (m := 2 * (n' + 1) + 1) le_rfl
      rw [caputoCoeffFull_last] at hfull; convert hfull using 3; push_cast; ring
    · exact caputoCoeffHalfRepaired_gt_lower hβ0 hβ23 hα0 hlt

private lemma thetaScale_pos {k β : ℝ} (hk : 0 < k) (hβ : β < 2) :
    0 < k ^ (1 - β) / Real.Gamma (2 - β) :=
  div_pos (Real.rpow_pos_of_pos hk _) (Real.Gamma_pos_of_pos (by linarith))

private lemma lower_pos {β X : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3) (hX : 0 < X) :
    0 < ((2 - 3 * β) * (1 - β) / (2 * (2 - β))) * X ^ (-β) :=
  mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (Real.rpow_pos_of_pos hX _)

/-- Strict positivity of `caputoCoeffFull α β n m` for `m ≤ 2 * n + 1`, all `0 < α` and
`0 < β < 2 / 3`. -/
theorem caputoCoeffFull_pos {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3) (hα0 : 0 < α)
    {n m : ℕ} (hm : m ≤ 2 * n + 1) : 0 < caputoCoeffFull α β n m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact (Real.rpow_pos_of_pos hα0 _).trans
      (caputoCoeffFull_last_bounds hα0 hβ0 (hβ23.trans (by norm_num)) n).1
  · exact (lower_pos hβ0 hβ23 (by linarith [show (m : ℝ) ≤ 2 * n by exact_mod_cast (by omega : m ≤
    2 * n)])).trans
      (caputoCoeffFull_gt_lower hβ0 hβ23 hα0 (by omega))

/-- Strict positivity of `caputoCoeffHalfRepaired α β n m` for `m ≤ 2 * n`, all `0 < α` and
`0 < β < 2 / 3`. -/
theorem caputoCoeffHalfRepaired_pos {α β : ℝ} (hβ0 : 0 < β) (hβ23 : β < 2 / 3) (hα0 : 0 < α)
    {n m : ℕ} (hm : m ≤ 2 * n) : 0 < caputoCoeffHalfRepaired α β n m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · cases n with
    | zero =>
      rw [mul_zero, caputoCoeffHalfRepaired_zero_zero]
      exact Real.rpow_pos_of_pos (by linarith) _
    | succ n' =>
      rw [caputoCoeffHalfRepaired_succ_last, ← caputoCoeffFull_last (n := n')]
      exact (Real.rpow_pos_of_pos hα0 _).trans
        (caputoCoeffFull_last_bounds hα0 hβ0 (hβ23.trans (by norm_num)) n').1
  · exact (lower_pos hβ0 hβ23 (by linarith [show (m : ℝ) ≤ 2 * n by exact_mod_cast hlt.le])).trans
      (caputoCoeffHalfRepaired_gt_lower hβ0 hβ23 hα0 hlt)

/-- Strict positivity of `thetaWeightFull k α β n m` for `m ≤ 2 * n + 1`. -/
theorem thetaWeightFull_pos {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (_hαhi : α < 1 / 2) {n m : ℕ} (hm : m ≤ 2 * n + 1) :
    0 < thetaWeightFull k α β n m :=
  thetaWeightFull_def k α β n m ▸
    mul_pos (thetaScale_pos hk (by linarith)) (caputoCoeffFull_pos hβ0 hβ23 (by linarith) hm)

/-- Strict positivity of `thetaWeightHalfRepaired k α β n m` for `m ≤ 2 * n`. -/
theorem thetaWeightHalfRepaired_pos {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (_hαhi : α < 1 / 2) {n m : ℕ} (hm : m ≤ 2 * n) :
    0 < thetaWeightHalfRepaired k α β n m :=
  thetaWeightHalfRepaired_def k α β n m ▸
    mul_pos (thetaScale_pos hk (by linarith))
      (caputoCoeffHalfRepaired_pos hβ0 hβ23 (by linarith) hm)

/-- Strict monotonicity of `thetaWeightFull k α β n` for `m < 2 * n + 1`. -/
theorem thetaWeightFull_strictMono {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) {n m : ℕ} (hm : m < 2 * n + 1) :
    thetaWeightFull k α β n m < thetaWeightFull k α β n (m + 1) :=
  thetaWeightFull_def k α β n m ▸ thetaWeightFull_def k α β n (m + 1) ▸ mul_lt_mul_of_pos_left
    (caputoCoeffFull_strictMono hβ0 hβ23 hαlo hαhi hm) (thetaScale_pos hk (by linarith))

/-- Strict monotonicity of `thetaWeightHalfRepaired k α β n` for `m < 2 * n`. -/
theorem thetaWeightHalfRepaired_strictMono {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β)
    (hβ23 : β < 2 / 3) (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) {n m : ℕ} (hm : m < 2 * n) :
    thetaWeightHalfRepaired k α β n m < thetaWeightHalfRepaired k α β n (m + 1) :=
  thetaWeightHalfRepaired_def k α β n m ▸ thetaWeightHalfRepaired_def k α β n (m + 1) ▸
    mul_lt_mul_of_pos_left (caputoCoeffHalfRepaired_strictMono hβ0 hβ23 hαlo hαhi hm)
      (thetaScale_pos hk (by linarith))

/-- Strict positivity of `thetaHatStep1 k α β n m` for `n ≥ 1`, `m ≤ 2 * n`. -/
theorem thetaHatStep1_pos {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    0 < thetaHatStep1 k α β n m :=
  hm.eq_or_lt.elim (fun h ↦ h ▸ thetaHatStep1_last k α β n ▸
      thetaWeightFull_pos hk hβ0 hβ23 hαlo hαhi (n := n - 1) (m := 2 * n - 1) (by omega))
    fun h ↦ thetaHatStep1_of_lt k α β h ▸
      thetaWeightFull_pos hk hβ0 hβ23 hαlo hαhi (n := n - 1) (by omega)

/-- Strict positivity of `thetaHatStep2 k α β n m` for `m ≤ 2 * n + 1`. -/
theorem thetaHatStep2_pos {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) {n m : ℕ} (hm : m ≤ 2 * n + 1) :
    0 < thetaHatStep2 k α β n m := by
  rcases hm.eq_or_lt with rfl | h
  · rw [thetaHatStep2_last]
    exact thetaWeightHalfRepaired_pos hk hβ0 hβ23 hαlo hαhi (m := 2 * n) le_rfl
  · rw [thetaHatStep2_of_le k α β (n := n) (m := m) (by omega)]
    exact thetaWeightHalfRepaired_pos hk hβ0 hβ23 hαlo hαhi (by omega)

/-- Monotonicity of `thetaHatStep1 k α β n` for `n ≥ 1`, `m < 2 * n`. -/
theorem thetaHatStep1_mono {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) {n m : ℕ} (hn : 1 ≤ n) (hm : m < 2 * n) :
    thetaHatStep1 k α β n m ≤ thetaHatStep1 k α β n (m + 1) := by
  rw [thetaHatStep1_of_lt k α β hm]
  rcases eq_or_lt_of_le (show m + 1 ≤ 2 * n by omega) with hm1 | hm1
  · rw [hm1, thetaHatStep1_last, show m = 2 * n - 1 by omega]
  · rw [thetaHatStep1_of_lt k α β hm1]
    exact (thetaWeightFull_strictMono hk hβ0 hβ23 hαlo hαhi (by omega)).le

/-- Monotonicity of `thetaHatStep2 k α β n` for `m < 2 * n + 1`. -/
theorem thetaHatStep2_mono {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) {n m : ℕ} (hm : m < 2 * n + 1) :
    thetaHatStep2 k α β n m ≤ thetaHatStep2 k α β n (m + 1) := by
  rw [thetaHatStep2_of_le k α β (by omega)]
  rcases eq_or_lt_of_le (show m + 1 ≤ 2 * n + 1 by omega) with hm1 | hm1
  · rw [hm1, thetaHatStep2_last, show m = 2 * n by omega]
  · rw [thetaHatStep2_of_le k α β (by omega)]
    exact (thetaWeightHalfRepaired_strictMono hk hβ0 hβ23 hαlo hαhi (by omega)).le

private lemma sqrt_rat_eq_mul {a : ℝ} (ha : 0 < a) :
    a ^ (1 / 2 : ℝ) = Real.sqrt a ∧ a ^ (3 / 2 : ℝ) = a * Real.sqrt a :=
  let hs : a ^ (1 / 2 : ℝ) = Real.sqrt a := (Real.sqrt_eq_rpow a).symm
  ⟨hs, by rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one, hs]⟩

/-- Counterexample showing `(37)` fails for small `α ∈ (0, 1 / 2)`. -/
theorem not_caputoCoeffFull_strictMono_small_alpha :
    caputoCoeffFull (1 / 64) (1 / 2) 1 2 < caputoCoeffFull (1 / 64) (1 / 2) 1 1 := by
  rw [caputoCoeffFull_even (i := 1) le_rfl, caputoCoeffFull_odd (i := 0) one_pos,
    caputoTD_def, caputoTF_def, caputoTF_def]; norm_num [Nat.cast_one]
  obtain ⟨h2, h2'⟩ := sqrt_rat_eq_mul (by norm_num : (0 : ℝ) < 65 / 64)
  obtain ⟨h3, h3'⟩ := sqrt_rat_eq_mul (by norm_num : (0 : ℝ) < 129 / 64)
  rw [h2, h2', h3, h3']
  linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1008 / 1000)).mpr
      (by norm_num : (65 / 64 : ℝ) < (1008 / 1000 : ℝ) ^ 2),
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1007 / 1000 : ℝ) ^ 2 < 65 / 64),
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1420 / 1000)).mpr
      (by norm_num : (129 / 64 : ℝ) < (1420 / 1000 : ℝ) ^ 2),
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1419 / 1000 : ℝ) ^ 2 < 129 / 64)]

/-- Sharpness witness for `caputoCoeffFull_gt_lower_all`: extending the lower bound `(38)`
beyond its paper-stated range `l ≤ n + s - 1/2` to the top index `l = n + s` (`n = 0, m = 1`)
fails for small `α ∈ (0, 1 / 2)` (here `α = 1 / 256, β = 1 / 2`). -/
theorem not_caputoCoeffFull_gt_lower_small_alpha :
    caputoCoeffFull (1 / 256) (1 / 2) 0 1 <
      ((2 - 3 * (1 / 2 : ℝ)) * (1 - 1 / 2) / (2 * (2 - 1 / 2))) *
        ((0 + 1 : ℝ) + 1 / 256 - ((1 + 1 : ℝ) / 2)) ^ (-(1 / 2 : ℝ)) := by
  rw [caputoCoeffFull_last, caputoTF_def]; norm_num [Nat.cast_one]
  obtain ⟨h2, h2'⟩ := sqrt_rat_eq_mul (by norm_num : (0 : ℝ) < 257 / 256)
  rw [h2, h2']
  linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1002 / 1000)).mpr
    (by norm_num : (257 / 256 : ℝ) < (1002 / 1000 : ℝ) ^ 2)]

end Lemma32AndCorollaries

/-! ### 4. Lemma 3.4 (`(42)`): Weighted Summation by Parts -/

section Lemma34

/-- General weighted summation by parts on `Finset.Icc m₀ K` for `m₀ ≤ K`. -/
theorem sum_Icc_mul_sub_eq (w g : ℕ → ℝ) {m₀ K : ℕ} (hm : m₀ ≤ K) :
    ∑ m ∈ Finset.Icc m₀ K, w m * (g (m + 1) - g m) = w K * g (K + 1) - w m₀ * g m₀ +
      ∑ m ∈ Finset.Ico m₀ K, (w m - w (m + 1)) * g (m + 1) := by
  have htop : ∑ m ∈ Finset.Icc m₀ K, w m * g (m + 1) =
      ∑ m ∈ Finset.Ico m₀ K, w m * g (m + 1) + w K * g (K + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hm]
  have hbot : ∑ m ∈ Finset.Icc m₀ K, w m * g m =
      w m₀ * g m₀ + ∑ m ∈ Finset.Ico m₀ K, w (m + 1) * g (m + 1) := by
    rw [← Finset.insert_Icc_succ_left_eq_Icc hm, Finset.sum_insert (by simp),
      Order.succ_eq_add_one, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_add' (fun m ↦ w m * g m) m₀ K 1]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, htop, hbot]; ring

/-- Weighted summation by parts on `Finset.range (K + 1)` (`m₀ = 0`). -/
theorem sum_range_mul_sub_eq (w g : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range (K + 1), w m * (g (m + 1) - g m) = w K * g (K + 1) - w 0 * g 0 +
      ∑ m ∈ Finset.range K, (w m - w (m + 1)) * g (m + 1) := by
  simpa only [Nat.Ico_zero_eq_range, ← Nat.range_succ_eq_Icc_zero] using
    sum_Icc_mul_sub_eq w g (Nat.zero_le K)

/-- Equation `(42)` of Lemma 3.4 for `caputoCoeffFull α β n`. -/
theorem sum_Icc_caputoCoeffFull_sq_sub_sq (α β : ℝ) (v : ℕ → ℝ) {n m₀ K : ℕ} (hm : m₀ ≤ K) :
    ∑ m ∈ Finset.Icc m₀ K, caputoCoeffFull α β n m * (v (m + 1) ^ 2 - v m ^ 2) =
      caputoCoeffFull α β n K * v (K + 1) ^ 2 - caputoCoeffFull α β n m₀ * v m₀ ^ 2 +
        ∑ m ∈ Finset.Ico m₀ K,
          (caputoCoeffFull α β n m - caputoCoeffFull α β n (m + 1)) * v (m + 1) ^ 2 :=
  sum_Icc_mul_sub_eq (caputoCoeffFull α β n) (fun m ↦ v m ^ 2) hm

/-- Equation `(42)` of Lemma 3.4 for `caputoCoeffHalfRepaired α β n`. -/
theorem sum_Icc_caputoCoeffHalfRepaired_sq_sub_sq (α β : ℝ) (v : ℕ → ℝ) {n m₀ K : ℕ}
    (hm : m₀ ≤ K) :
    ∑ m ∈ Finset.Icc m₀ K, caputoCoeffHalfRepaired α β n m * (v (m + 1) ^ 2 - v m ^ 2) =
      caputoCoeffHalfRepaired α β n K * v (K + 1) ^ 2 -
        caputoCoeffHalfRepaired α β n m₀ * v m₀ ^ 2 +
        ∑ m ∈ Finset.Ico m₀ K,
          (caputoCoeffHalfRepaired α β n m - caputoCoeffHalfRepaired α β n (m + 1)) *
            v (m + 1) ^ 2 :=
  sum_Icc_mul_sub_eq (caputoCoeffHalfRepaired α β n) (fun m ↦ v m ^ 2) hm

end Lemma34

/-! ### 5. Lemma 3.3 (`(39a)`–`(39)`) & `(65)`: Discrete Caputo Coercivity -/

section Lemma33And65

private lemma weighted_alikhanov_eq (K : ℕ) {k : ℝ} (hk : k ≠ 0) (w : ℕ → ℝ)
    (hw : ∀ m ≤ K, w m ≠ 0) (u : ℕ → ℝ) :
    let d : ℕ → ℝ := fun m ↦ (u (m + 1) - u m) / (k / 2)
    let S : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range (m + 1), w r * d r
    u (K + 1) * (∑ m ∈ Finset.range (K + 1), w m * d m) =
      (1 / 2) * (∑ m ∈ Finset.range (K + 1), w m * ((u (m + 1) ^ 2 - u m ^ 2) / (k / 2))) +
        (k / 4) * ((w K)⁻¹ * S K ^ 2 +
          ∑ m ∈ Finset.range K, ((w m)⁻¹ - (w (m + 1))⁻¹) * S m ^ 2) := by
  intro d S; induction K with
  | zero => simp [S, d]; field_simp [hk, hw 0 le_rfl]; ring
  | succ K ih =>
    have hu : u (K + 2) = u (K + 1) + (k / 2) * d (K + 1) := by dsimp [d]; field_simp [hk]; ring
    have hS : S (K + 1) = S K + w (K + 1) * d (K + 1) :=
      Finset.sum_range_succ (fun r ↦ w r * d r) _
    change u (K + 2) * S (K + 1) = _
    rw [Finset.sum_range_succ (f := fun m ↦ w m * _),
      Finset.sum_range_succ (f := fun m ↦ ((w m)⁻¹ - (w (m + 1))⁻¹) * S m ^ 2), hS, hu]
    have hdiff : (u (K + 1) + k / 2 * d (K + 1)) * (S K + w (K + 1) * d (K + 1)) -
        u (K + 1) * S K =
        1 / 2 * (w (K + 1) * (((u (K + 1) + k / 2 * d (K + 1)) ^ 2 - u (K + 1) ^ 2) / (k / 2))) +
        k / 4 * ((w (K + 1))⁻¹ * (S K + w (K + 1) * d (K + 1)) ^ 2 +
          ((w K)⁻¹ - (w (K + 1))⁻¹) * S K ^ 2 - (w K)⁻¹ * S K ^ 2) := by
      field_simp [hk, hw K (by omega), hw (K + 1) le_rfl]; ring
    linarith [ih fun m hm ↦ hw m (by omega), hdiff]

private lemma weighted_alikhanov_nonneg_of_mono (K : ℕ) {k : ℝ} (hk : 0 < k) (w : ℕ → ℝ)
    (hpos : ∀ m ≤ K, 0 < w m) (hmono : ∀ m < K, w m ≤ w (m + 1)) (u : ℕ → ℝ) :
    (1 / 2 : ℝ) * (∑ m ∈ Finset.range (K + 1), w m * ((u (m + 1) ^ 2 - u m ^ 2) / (k / 2))) ≤
      u (K + 1) * (∑ m ∈ Finset.range (K + 1), w m * ((u (m + 1) - u m) / (k / 2))) := by
  rw [weighted_alikhanov_eq K hk.ne' w (fun m hm ↦ (hpos m hm).ne') u]
  let S : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range (m + 1), w r * ((u (r + 1) - u r) / (k / 2))
  have htop : 0 ≤ (w K)⁻¹ * S K ^ 2 := mul_nonneg (inv_pos.mpr (hpos K le_rfl)).le (sq_nonneg _)
  have hsum : 0 ≤ ∑ m ∈ Finset.range K, ((w m)⁻¹ - (w (m + 1))⁻¹) * S m ^ 2 :=
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (sub_nonneg.mpr (inv_anti₀
      (hpos m (by rw [Finset.mem_range] at hm; omega)) (hmono m (Finset.mem_range.mp hm))))
      (sq_nonneg _)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg htop hsum))

private lemma scaled_peeled_eq (M : ℕ) {k : ℝ} (hk : 0 < k) {β : ℝ} (hβ2 : β < 2) (a : ℕ → ℝ)
    (ha : ∀ m ≤ M + 1, a m ≠ 0) (u : ℕ → ℝ) :
    let w : ℕ → ℝ := fun m ↦ k ^ (1 - β) / Real.Gamma (2 - β) * a m
    let d : ℕ → ℝ := fun m ↦ (u (m + 1) - u m) / (k / 2)
    let W : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range (m + 1), a r * d r
    u (M + 2) * (∑ m ∈ Finset.range (M + 2), w m * d m) =
      (1 / 2) * (∑ m ∈ Finset.range (M + 2), w m * ((u (m + 1) ^ 2 - u m ^ 2) / (k / 2))) +
        (k ^ (2 - β) / (4 * Real.Gamma (2 - β))) * ((a (M + 1))⁻¹ * W (M + 1) ^ 2 +
          (a 0 - (a 1)⁻¹ * a 0 ^ 2) * d 0 ^ 2 +
          ∑ m ∈ Finset.Ico 1 (M + 1), ((a m)⁻¹ - (a (m + 1))⁻¹) * W m ^ 2) := by
  intro w d W; set c : ℝ := k ^ (1 - β) / Real.Gamma (2 - β)
  have hc0 : c ≠ 0 := (thetaScale_pos hk hβ2).ne'
  rw [weighted_alikhanov_eq (M + 1) hk.ne' w (fun m hm ↦ mul_ne_zero hc0 (ha m hm)) u]; congr 1
  have hS : ∀ m : ℕ, ∑ r ∈ Finset.range (m + 1), w r * d r = c * W m := fun m ↦ by
    dsimp [w, W, c]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinv : ∀ m : ℕ, (w m)⁻¹ = c⁻¹ * (a m)⁻¹ := fun m ↦ by dsimp [w]; rw [mul_inv]
  have hsplit : ∑ m ∈ Finset.range (M + 1), ((w m)⁻¹ - (w (m + 1))⁻¹) *
      (∑ r ∈ Finset.range (m + 1), w r * d r) ^ 2 = ((w 0)⁻¹ - (w 1)⁻¹) * (w 0 * d 0) ^ 2 +
      ∑ m ∈ Finset.Ico 1 (M + 1), ((w m)⁻¹ - (w (m + 1))⁻¹) *
        (∑ r ∈ Finset.range (m + 1), w r * d r) ^ 2 := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp only [zero_add, Finset.sum_range_one]
  have h3 : ∑ m ∈ Finset.Ico 1 (M + 1), ((w m)⁻¹ - (w (m + 1))⁻¹) *
      (∑ r ∈ Finset.range (m + 1), w r * d r) ^ 2 =
      c * ∑ m ∈ Finset.Ico 1 (M + 1), ((a m)⁻¹ - (a (m + 1))⁻¹) * W m ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hS, hinv, hinv]; field_simp [hc0]
  have h1 : (w (M + 1))⁻¹ * (∑ r ∈ Finset.range (M + 1 + 1), w r * d r) ^ 2 =
      c * ((a (M + 1))⁻¹ * W (M + 1) ^ 2) := by
    rw [show M + 1 + 1 = (M + 1) + 1 by rfl, hS, hinv]; field_simp [hc0]
  have h2 : ((w 0)⁻¹ - (w 1)⁻¹) * (w 0 * d 0) ^ 2 =
      c * ((a 0 - (a 1)⁻¹ * a 0 ^ 2) * d 0 ^ 2) := by
    change ((c * a 0)⁻¹ - (c * a 1)⁻¹) * (c * a 0 * d 0) ^ 2 = _
    rw [mul_inv, mul_inv]; field_simp [hc0, ha 0 (Nat.zero_le _)]
  have hscale : (k / 4) * c = k ^ (2 - β) / (4 * Real.Gamma (2 - β)) := by
    have hkpow : k * k ^ (1 - β) = k ^ (2 - β) := by
      rw [show 2 - β = 1 + (1 - β) by ring, Real.rpow_add hk, Real.rpow_one]
    dsimp [c]; rw [← hkpow]; ring
  change (k / 4) * ((w (M + 1))⁻¹ * (∑ r ∈ Finset.range (M + 1 + 1), w r * d r) ^ 2 +
      ∑ m ∈ Finset.range (M + 1), ((w m)⁻¹ - (w (m + 1))⁻¹) *
        (∑ r ∈ Finset.range (m + 1), w r * d r) ^ 2) = _
  rw [hsplit, h1, h2, h3, ← mul_add, ← mul_add, ← mul_assoc, hscale]; ring

/-- Equation `(39a)` of Lemma 3.3 for `s = 1` (`discreteCaputoFull`), valid for all `0 < α` and
`0 < β < 2 / 3`. -/
theorem mul_discreteCaputoFull_eq {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hα0 : 0 < α) (u : ℕ → ℝ) (n : ℕ) :
    let d : ℕ → ℝ := fun m ↦ (u (m + 1) - u m) / (k / 2)
    let W : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range (m + 1), caputoCoeffFull α β n r * d r
    u (2 * n + 2) * discreteCaputoFull k α β u n =
      (1 / 2) * discreteCaputoFull k α β (fun m ↦ u m ^ 2) n +
        (k ^ (2 - β) / (4 * Real.Gamma (2 - β))) *
          ((caputoCoeffFull α β n (2 * n + 1))⁻¹ * W (2 * n + 1) ^ 2 +
            (caputoCoeffFull α β n 0 - (caputoCoeffFull α β n 1)⁻¹ *
              caputoCoeffFull α β n 0 ^ 2) * d 0 ^ 2 +
            ∑ m ∈ Finset.Ico 1 (2 * n + 1), ((caputoCoeffFull α β n m)⁻¹ -
              (caputoCoeffFull α β n (m + 1))⁻¹) * W m ^ 2) := by
  intro d W; rw [discreteCaputoFull_def, discreteCaputoFull_def]; simp only [thetaWeightFull_def]
  exact scaled_peeled_eq (2 * n) hk (by linarith) (caputoCoeffFull α β n)
    (fun m hm ↦ (caputoCoeffFull_pos hβ0 hβ23 hα0 hm).ne') u

/-- Equation `(39a)` of Lemma 3.3 for `s = 1 / 2` and `n ≥ 1` (`discreteCaputoHalfRepaired`),
valid for all `0 < α` and `0 < β < 2 / 3`. -/
theorem mul_discreteCaputoHalfRepaired_eq {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β)
    (hβ23 : β < 2 / 3) (hα0 : 0 < α) (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let d : ℕ → ℝ := fun m ↦ (u (m + 1) - u m) / (k / 2)
    let W : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range (m + 1), caputoCoeffHalfRepaired α β n r * d r
    u (2 * n + 1) * discreteCaputoHalfRepaired k α β u n =
      (1 / 2) * discreteCaputoHalfRepaired k α β (fun m ↦ u m ^ 2) n +
        (k ^ (2 - β) / (4 * Real.Gamma (2 - β))) *
          ((caputoCoeffHalfRepaired α β n (2 * n))⁻¹ * W (2 * n) ^ 2 +
            (caputoCoeffHalfRepaired α β n 0 - (caputoCoeffHalfRepaired α β n 1)⁻¹ *
              caputoCoeffHalfRepaired α β n 0 ^ 2) * d 0 ^ 2 +
            ∑ m ∈ Finset.Ico 1 (2 * n), ((caputoCoeffHalfRepaired α β n m)⁻¹ -
              (caputoCoeffHalfRepaired α β n (m + 1))⁻¹) * W m ^ 2) := by
  intro d W; obtain ⟨M, rfl⟩ : ∃ M : ℕ, n = M + 1 := ⟨n - 1, by omega⟩
  rw [discreteCaputoHalfRepaired_def, discreteCaputoHalfRepaired_def]
  simp only [thetaWeightHalfRepaired_def]
  simpa only [show (2 * M + 1) + 2 = 2 * (M + 1) + 1 by omega,
    show (2 * M + 1) + 1 = 2 * (M + 1) by omega] using
    scaled_peeled_eq (2 * M + 1) hk (β := β) (by linarith) (caputoCoeffHalfRepaired α β (M + 1))
      (fun m hm ↦ (caputoCoeffHalfRepaired_pos hβ0 hβ23 hα0 (by omega)).ne') u

/-- Exact `s = 1 / 2, n = 0` identity for `discreteCaputoHalfRepaired`. -/
theorem mul_discreteCaputoHalfRepaired_zero_eq {k α β : ℝ} (hk : 0 < k) (hβ2 : β < 2)
    (hα : 0 ≤ α) (u : ℕ → ℝ) :
    u 1 * discreteCaputoHalfRepaired k α β u 0 =
      (1 / 2) * discreteCaputoHalfRepaired k α β (fun m ↦ u m ^ 2) 0 +
        (k ^ (2 - β) / (4 * Real.Gamma (2 - β))) *
          (caputoCoeffHalfRepaired α β 0 0 * ((u 1 - u 0) / (k / 2)) ^ 2) := by
  rw [discreteCaputoHalfRepaired_def, discreteCaputoHalfRepaired_def]
  simp only [thetaWeightHalfRepaired_def, mul_zero, zero_add, Finset.sum_range_one,
    caputoCoeffHalfRepaired_zero_zero]
  have hkpow : k * k ^ (1 - β) = k ^ (2 - β) := by
    rw [show 2 - β = 1 + (1 - β) by ring, Real.rpow_add hk, Real.rpow_one]
  have hG : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h12 : (1 / 2 + α) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  field_simp [hk.ne', hG, h12]; rw [← hkpow]; ring

/-- Discrepancy witness for `(39a)` at `s = 1 / 2, n = 0` without relying on `0⁻¹ = 0`: the
referenced weight index `l = 1` (`m = 1`) lies outside the valid range `{0}` (padded as
`caputoCoeffHalfRepaired (1 / 4) (1 / 2) 0 1 = 0`), and for any nonzero substitute `a₁ ≠ 0`
in `(39a)` on `u m = m`, equality holds if and only if `a₁ = a_{1/2, 1/2}` (so `(39a)`'s
`a_{n+s, 1}` term is undefined at `s = 1 / 2, n = 0` and fails for every `a₁ ≠ a 0`). -/
theorem not_lemma33_eq_half_zero :
    let u : ℕ → ℝ := fun m ↦ (m : ℝ)
    let a := caputoCoeffHalfRepaired (1 / 4) (1 / 2) 0
    let d0 := (u 1 - u 0) / (1 / 2 : ℝ)
    let W0 := a 0 * d0
    a 1 = 0 ∧ ∀ a₁ : ℝ, a₁ ≠ 0 →
      (u 1 * discreteCaputoHalfRepaired 1 (1 / 4) (1 / 2) u 0 =
        (1 / 2) * discreteCaputoHalfRepaired 1 (1 / 4) (1 / 2) (fun m ↦ u m ^ 2) 0 +
          ((1 : ℝ) ^ (2 - (1 / 2 : ℝ)) / (4 * Real.Gamma (2 - (1 / 2 : ℝ)))) *
            ((a 0)⁻¹ * W0 ^ 2 + (a 0 - a₁⁻¹ * a 0 ^ 2) * d0 ^ 2) ↔ a₁ = a 0) := by
  intro u a d0 W0
  refine ⟨caputoCoeffHalfRepaired_of_gt (by decide), fun a₁ ha₁ ↦ ?_⟩
  rw [mul_discreteCaputoHalfRepaired_zero_eq one_pos (by norm_num) (by norm_num)]
  have ha0 : 0 < a 0 := by
    dsimp [a]; rw [caputoCoeffHalfRepaired_zero_zero]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hG : 0 < Real.Gamma (2 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  have hW0 : (a 0)⁻¹ * W0 ^ 2 = a 0 * d0 ^ 2 := by dsimp [W0]; field_simp [ha0.ne']
  have hd0 : d0 = 2 := by dsimp [d0, u]; norm_num
  have hscale : (1 : ℝ) ^ (2 - (1 / 2 : ℝ)) / (4 * Real.Gamma (2 - (1 / 2 : ℝ))) ≠ 0 := by
    rw [Real.one_rpow]; positivity
  rw [hW0, show caputoCoeffHalfRepaired (1 / 4) (1 / 2) 0 0 * ((u 1 - u 0) / (1 / 2 : ℝ)) ^ 2 =
      a 0 * d0 ^ 2 by rfl, add_left_cancel_iff, mul_right_inj' hscale, hd0]
  constructor
  · intro heq
    have hdiff : (a 0 - a₁⁻¹ * a 0 ^ 2) * (2 : ℝ) ^ 2 = 0 := by linarith
    have hsub : a 0 = a₁⁻¹ * a 0 ^ 2 := by nlinarith
    have hmul : a₁ * a 0 = a 0 ^ 2 := by
      calc a₁ * a 0 = a₁ * (a₁⁻¹ * a 0 ^ 2) := congrArg (a₁ * ·) hsub
        _ = (a₁ * a₁⁻¹) * a 0 ^ 2 := by ring
        _ = a 0 ^ 2 := by rw [mul_inv_cancel₀ ha₁, one_mul]
    nlinarith
  · rintro rfl
    have hcancel : (a 0)⁻¹ * a 0 ^ 2 = a 0 := by field_simp [ha0.ne']
    rw [hcancel]; ring

/-- Coercivity inequality `(39)` for `discreteCaputoFull` (`s = 1`). -/
theorem half_discreteCaputoFull_sq_le {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (u : ℕ → ℝ) (n : ℕ) :
    (1 / 2 : ℝ) * discreteCaputoFull k α β (fun m ↦ u m ^ 2) n ≤
      u (2 * n + 2) * discreteCaputoFull k α β u n := by
  rw [discreteCaputoFull_def, discreteCaputoFull_def]
  exact weighted_alikhanov_nonneg_of_mono (2 * n + 1) hk (thetaWeightFull k α β n)
    (fun _ hm ↦ thetaWeightFull_pos hk hβ0 hβ23 hαlo hαhi hm)
    (fun _ hm ↦ (thetaWeightFull_strictMono hk hβ0 hβ23 hαlo hαhi hm).le) u

/-- Coercivity inequality `(39)` for `discreteCaputoHalfRepaired` (`s = 1 / 2`). -/
theorem half_discreteCaputoHalfRepaired_sq_le {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β)
    (hβ23 : β < 2 / 3) (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (u : ℕ → ℝ) (n : ℕ) :
    (1 / 2 : ℝ) * discreteCaputoHalfRepaired k α β (fun m ↦ u m ^ 2) n ≤
      u (2 * n + 1) * discreteCaputoHalfRepaired k α β u n := by
  rw [discreteCaputoHalfRepaired_def, discreteCaputoHalfRepaired_def]
  exact weighted_alikhanov_nonneg_of_mono (2 * n) hk (thetaWeightHalfRepaired k α β n)
    (fun _ hm ↦ thetaWeightHalfRepaired_pos hk hβ0 hβ23 hαlo hαhi hm)
    (fun _ hm ↦ (thetaWeightHalfRepaired_strictMono hk hβ0 hβ23 hαlo hαhi hm).le) u

/-- Extended-weight coercivity inequality `(65)` for `thetaHatStep1` (`n ≥ 1`). -/
theorem half_sum_thetaHatStep1_sq_le {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * ∑ m ∈ Finset.range (2 * n + 1),
        thetaHatStep1 k α β n m * ((u (m + 1) ^ 2 - u m ^ 2) / (k / 2)) ≤
      u (2 * n + 1) * ∑ m ∈ Finset.range (2 * n + 1),
        thetaHatStep1 k α β n m * ((u (m + 1) - u m) / (k / 2)) :=
  weighted_alikhanov_nonneg_of_mono (2 * n) hk (thetaHatStep1 k α β n)
    (fun _ hm ↦ thetaHatStep1_pos hk hβ0 hβ23 hαlo hαhi hn hm)
    (fun _ hm ↦ thetaHatStep1_mono hk hβ0 hβ23 hαlo hαhi hn hm) u

/-- Extended-weight coercivity inequality `(65)` for `thetaHatStep2`. -/
theorem half_sum_thetaHatStep2_sq_le {k α β : ℝ} (hk : 0 < k) (hβ0 : 0 < β) (hβ23 : β < 2 / 3)
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (u : ℕ → ℝ) (n : ℕ) :
    (1 / 2 : ℝ) * ∑ m ∈ Finset.range (2 * n + 2),
        thetaHatStep2 k α β n m * ((u (m + 1) ^ 2 - u m ^ 2) / (k / 2)) ≤
      u (2 * n + 2) * ∑ m ∈ Finset.range (2 * n + 2),
        thetaHatStep2 k α β n m * ((u (m + 1) - u m) / (k / 2)) :=
  weighted_alikhanov_nonneg_of_mono (2 * n + 1) hk (thetaHatStep2 k α β n)
    (fun _ hm ↦ thetaHatStep2_pos hk hβ0 hβ23 hαlo hαhi hm)
    (fun _ hm ↦ thetaHatStep2_mono hk hβ0 hβ23 hαlo hαhi hm) u

end Lemma33And65

end

end Papers.arxiv_2205_05077
