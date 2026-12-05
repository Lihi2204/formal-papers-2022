module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, "H\"older and Kurokawa
   meet Borwein--Dykshoorn and Adamchik", arXiv:2205.09492, https://arxiv.org/abs/2205.09492.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultipleSine.KurokawaValues
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Adamchik Function $E$ and Kurokawa Triple Trigonometric Identities

This module formalizes Section 4 ("The Adamchik function $E$") of J.-P. Allouche,
*"H\"older and Kurokawa meet Borwein--Dykshoorn and Adamchik"* (`arXiv:2205.09492`), proved
under standard Lean axioms:

* `adamchikPartial`, `adamchikE`: the $2N$-partial products and unconditionally convergent
  regularized infinite product defining Adamchik's function $E(z)$.
* `multipliable_adamchikE`, `tendsto_adamchikPartial`, `adamchikE_real`: unconditional
  multipliability on $\mathbb{C}$, convergence of partial products, and real-valuedness on
  $\mathbb{R}$.
* `adamchikE_eq_kurokawaSine_three`, `adamchikE_eq_kurokawaCosThree`: Theorem 2, relating $E(z)$
  to $\mathcal{S}_3(2z)/\mathcal{S}_3(z)^8$ and
  $\mathcal{C}_3(z)^8/\mathcal{S}_3(2z)$.
* `adamchikE_eq_clausen`, `clausen_duplication_polylog`, `adamchikE_eq_polylog_clausen`:
  Remark 2, connecting $E(x)$ on $(0, 1/2)$ to Clausen functions and
  polylogarithms $\mathrm{Li}_2(\pm e^{2\pi i x}), \mathrm{Li}_3(\pm e^{2\pi i x})$.
* `adamchik_quarter_product`, `adamchik_half_shifted_product`: Corollary 2, evaluating the
  exact infinite products at $x = 1/4$ and the shifted product at $x = 1/2$.
* `erratum_remark2_lik_disproof`: counterexample at $k = 2$, $x = 1$ disproving the Remark 2
  parenthetical identification $\mathrm{Li}_k(x) = \sum_{n \ge 1} \sin(nx)/n^k$.
-/

public section

namespace Papers.arxiv_2205_09492

open Filter Topology PaperLib

/-! ### Definitions and Basic Properties -/

/-- The $2N$-th partial product of Adamchik's function $E(z)$:
$\prod_{k=1}^{2N} (1 - 4z^2 / k^2)^{k^2 (-1)^{k+1}}$. -/
noncomputable def adamchikPartial (N : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 (2 * N),
    (1 - 4 * z ^ 2 / (k : ℂ) ^ 2) ^ ((k : ℤ) ^ 2 * (-1 : ℤ) ^ (k + 1))

/-- Definitional unfolding of `adamchikPartial`. -/
theorem adamchikPartial_def (N : ℕ) (z : ℂ) :
    adamchikPartial N z =
      ∏ k ∈ Finset.Icc 1 (2 * N),
        (1 - 4 * z ^ 2 / (k : ℂ) ^ 2) ^ ((k : ℤ) ^ 2 * (-1 : ℤ) ^ (k + 1)) := by
  rfl

/-- At `N = 0`, the empty partial product equals `1`. -/
@[simp] theorem adamchikPartial_zero (z : ℂ) : adamchikPartial 0 z = 1 := by
  simp [adamchikPartial_def]

/-- At `z = 0`, every partial product equals `1`. -/
@[simp] theorem adamchikPartial_arg_zero (N : ℕ) : adamchikPartial N 0 = 1 := by
  simp [adamchikPartial_def]

/-- Evenness of `adamchikPartial N`. -/
@[simp] theorem adamchikPartial_neg (N : ℕ) (z : ℂ) :
    adamchikPartial N (-z) = adamchikPartial N z := by
  simp [adamchikPartial_def]

/-- Adamchik's function $E(z)$ expressed as a regularized infinite product over $k \ge 1$:
$E(z) = \prod_{k \ge 1} \bigl(e^{4z^2} (1 - 4z^2 / k^2)^{k^2}\bigr)^{(-1)^{k+1}}$,
indexed by $k - 1 \in \mathbb{N}$. -/
noncomputable def adamchikE (z : ℂ) : ℂ :=
  ∏' k : ℕ,
    (Complex.exp (4 * z ^ 2) *
      (1 - 4 * z ^ 2 / ((k : ℂ) + 1) ^ 2) ^ ((k + 1) ^ 2)) ^ ((-1 : ℤ) ^ k)

/-- Definitional unfolding of `adamchikE`. -/
theorem adamchikE_def (z : ℂ) :
    adamchikE z =
      ∏' k : ℕ,
        (Complex.exp (4 * z ^ 2) *
          (1 - 4 * z ^ 2 / ((k : ℂ) + 1) ^ 2) ^ ((k + 1) ^ 2)) ^ ((-1 : ℤ) ^ k) := by
  rfl

/-- Value of Adamchik's function at `z = 0`: `E(0) = 1`. -/
@[simp] theorem adamchikE_zero : adamchikE 0 = 1 := by simp [adamchikE_def]

/-- Evenness of Adamchik's function: `E(-z) = E(z)`. -/
@[simp] theorem adamchikE_neg (z : ℂ) : adamchikE (-z) = adamchikE z := by simp [adamchikE_def]

/-! ### Private Auxiliary Helpers -/

private noncomputable def adamchikFactor (k : ℕ) (z : ℂ) : ℂ :=
  (Complex.exp (4 * z ^ 2) *
    (1 - 4 * z ^ 2 / ((k : ℂ) + 1) ^ 2) ^ ((k + 1) ^ 2)) ^ ((-1 : ℤ) ^ k)

private noncomputable def sineThreeFactor (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * (1 - z ^ 2 / ((n : ℂ) + 1) ^ 2) ^ ((n + 1) ^ 2)

private noncomputable def cosThreeFactor (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) *
    (1 - 4 * z ^ 2 / (2 * (n : ℂ) + 1) ^ 2) ^ (((2 * (n : ℂ) + 1) ^ 2) / 4)

private lemma norm_adamchikFactor_sub_one_le {k : ℕ} {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R)
    (hk1 : 8 * R ^ 2 ≤ ((k : ℝ) + 1) ^ 2) (hk2 : 16 * R ^ 4 ≤ ((k : ℝ) + 1) ^ 2) :
    ‖adamchikFactor k z - 1‖ ≤ 32 * R ^ 4 / ((k : ℝ) + 1) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden_norm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast]; push_cast; rfl
  set u : ℂ := 4 * z ^ 2 / ((k : ℂ) + 1) ^ 2
  have hu_norm : ‖u‖ ≤ 4 * R ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, norm_pow, hden_norm]; gcongr
  have hu_half : ‖u‖ ≤ 1 / 2 :=
    hu_norm.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  have h1u_ne : 1 - u ≠ 0 := fun h ↦ by
    rw [(sub_eq_zero.mp h).symm, norm_one] at hu_half; norm_num at hu_half
  have hmul_u : (((k + 1) ^ 2 : ℕ) : ℂ) * u = 4 * z ^ 2 := by
    dsimp only [u]; push_cast; field_simp [Nat.cast_add_one_ne_zero k]
  set H : ℂ := (((-1 : ℤ) ^ k : ℤ) : ℂ) *
    ((((k + 1) ^ 2 : ℕ) : ℂ) * (Complex.log (1 - u) + u))
  have hfac_eq : adamchikFactor k z = Complex.exp H := by
    change (Complex.exp (4 * z ^ 2) * (1 - u) ^ ((k + 1) ^ 2)) ^ ((-1 : ℤ) ^ k) = _
    rw [← Complex.exp_log h1u_ne, ← Complex.exp_nat_mul, ← Complex.exp_add,
      show 4 * z ^ 2 + (((k + 1) ^ 2 : ℕ) : ℂ) * Complex.log (1 - u) =
        (((k + 1) ^ 2 : ℕ) : ℂ) * (Complex.log (1 - u) + u) by rw [mul_add, hmul_u]; ring]
    rcases neg_one_pow_eq_or ℤ k with h | h <;> dsimp only [H]
    · rw [h, zpow_one, Int.cast_one, one_mul]
    · rw [h, zpow_neg_one, ← Complex.exp_neg, Int.cast_neg, Int.cast_one, neg_one_mul]
  have hlog_le : ‖Complex.log (1 - u) + u‖ ≤ ‖u‖ ^ 2 := by
    have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [show Complex.log (1 - u) + u = Complex.log (1 + -u) - Complex.logTaylor 2 (-u) by
      rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_zero]
      simp [sub_eq_add_neg]]
    refine (Complex.norm_log_sub_logTaylor_le 1 (by rw [norm_neg]; linarith)).trans ?_
    rw [norm_neg]; norm_num
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))
      (by norm_num)).trans_eq (by ring)
  have hH_norm : ‖H‖ ≤ 16 * R ^ 4 / ((k : ℝ) + 1) ^ 2 := by
    have hsign : ‖(((-1 : ℤ) ^ k : ℤ) : ℂ)‖ = 1 := by
      rcases neg_one_pow_eq_or ℤ k with hs | hs <;> simp [hs]
    dsimp only [H]
    rw [norm_mul, norm_mul, hsign, one_mul, Complex.norm_natCast,
      show (((k + 1) ^ 2 : ℕ) : ℝ) = ((k : ℝ) + 1) ^ 2 by push_cast; rfl]
    refine (mul_le_mul_of_nonneg_left (hlog_le.trans (pow_le_pow_left₀ (norm_nonneg u)
      hu_norm 2)) (by positivity)).trans_eq ?_
    field_simp [hk_pos.ne']; ring
  rw [hfac_eq]
  exact (Complex.norm_exp_sub_one_le (hH_norm.trans ((div_le_one (by positivity)).mpr hk2))).trans
    ((mul_le_mul_of_nonneg_left hH_norm (by norm_num)).trans_eq (by ring))

private lemma adamchikFactor_locally_summable :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ k in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖adamchikFactor k z - 1‖ ≤ u k := by
  intro R hR
  refine ⟨fun k : ℕ ↦ 32 * R ^ 4 / ((k : ℝ) + 1) ^ 2, ?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  · obtain ⟨K, hK⟩ := exists_nat_gt (max (8 * R ^ 2) (16 * R ^ 4))
    refine eventually_atTop.mpr ⟨K, fun k hk z hz ↦ ?_⟩
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hlt : max (8 * R ^ 2) (16 * R ^ 4) < (k : ℝ) + 1 :=
      lt_of_lt_of_le hK ((Nat.cast_le.mpr hk).trans (lt_add_one _).le)
    have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact norm_adamchikFactor_sub_one_le hzR
      ((le_max_left _ _).trans (hlt.le.trans hsq)) ((le_max_right _ _).trans (hlt.le.trans hsq))

private lemma adamchikTailFactor_locally_summable :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ m in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖adamchikFactor (m + 1) z - 1‖ ≤ u m := by
  intro R hR
  obtain ⟨u, hu, hle⟩ := adamchikFactor_locally_summable R hR
  obtain ⟨K, hK⟩ := eventually_atTop.mp hle
  exact ⟨fun m ↦ u (m + 1), (summable_nat_add_iff 1).mpr hu,
    eventually_atTop.mpr ⟨K, fun m hm z hz ↦ hK (m + 1) (by omega) z hz⟩⟩

private lemma prod_range_two_mul_exp_zpow (w : ℂ) (N : ℕ) :
    ∏ j ∈ Finset.range (2 * N), (Complex.exp w) ^ ((-1 : ℤ) ^ j) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, one_mul, (even_two_mul N).neg_one_pow,
      (odd_two_mul_add_one N).neg_one_pow, zpow_one, zpow_neg_one,
      mul_inv_cancel₀ (Complex.exp_ne_zero w)]

private lemma adamchikPartial_eq_prod_range (N : ℕ) (z : ℂ) :
    adamchikPartial N z = ∏ j ∈ Finset.range (2 * N), adamchikFactor j z := by
  have hIcc : Finset.Icc 1 (2 * N) = Finset.Ico 1 (2 * N + 1) := by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [adamchikPartial_def, hIcc, Finset.prod_Ico_eq_prod_range,
    show 2 * N + 1 - 1 = 2 * N by omega]
  have hexp : ∏ j ∈ Finset.range (2 * N), adamchikFactor j z =
      (∏ j ∈ Finset.range (2 * N), (Complex.exp (4 * z ^ 2)) ^ ((-1 : ℤ) ^ j)) *
        ∏ j ∈ Finset.range (2 * N),
          ((1 - 4 * z ^ 2 / ((j : ℂ) + 1) ^ 2) ^ ((j + 1) ^ 2)) ^ ((-1 : ℤ) ^ j) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_zpow _ _ _
  rw [hexp, prod_range_two_mul_exp_zpow, one_mul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show ((1 + j : ℕ) : ℂ) = (j : ℂ) + 1 by push_cast; ring,
    show (-1 : ℤ) ^ (1 + j + 1) = (-1 : ℤ) ^ j by
      rw [show 1 + j + 1 = j + 2 by ring, pow_add, neg_one_sq, mul_one],
    show ((1 + j : ℕ) : ℤ) ^ 2 * (-1 : ℤ) ^ j = (((j + 1) ^ 2 : ℕ) : ℤ) * (-1 : ℤ) ^ j by
      push_cast; ring, zpow_mul, zpow_natCast]

private lemma tprod_ofReal_iff {f : ℕ → ℝ} (hf : Multipliable (fun n : ℕ ↦ (f n : ℂ))) :
    Multipliable f ∧ (∏' n : ℕ, (f n : ℂ)) = ((∏' n : ℕ, f n : ℝ) : ℂ) := by
  obtain ⟨z, hz⟩ := hf
  have hmR : Multipliable f := ⟨z.re, ((Complex.continuous_re.tendsto z).comp hz).congr
    fun _ ↦ by simp [← Complex.ofReal_prod]⟩
  have hC : HasProd (fun n : ℕ ↦ (f n : ℂ)) ((∏' n : ℕ, f n : ℝ) : ℂ) :=
    ((Complex.continuous_ofReal.tendsto (∏' n : ℕ, f n)).comp hmR.hasProd).congr fun _ ↦ by simp
  exact ⟨hmR, hC.tprod_eq⟩

private lemma tendsto_prod_Icc_ofReal {a : ℕ} {f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Icc a (2 * N), (f k : ℂ)) atTop (𝓝 (L : ℂ))) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Icc a (2 * N), f k) atTop (𝓝 L) := by
  have hre := (Complex.continuous_re.tendsto (L : ℂ)).comp h
  rw [Complex.ofReal_re] at hre
  exact hre.congr fun N ↦ by
    dsimp only [Function.comp_def]; rw [← Complex.ofReal_prod, Complex.ofReal_re]

private lemma ofReal_not_int_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    (x : ℂ) ≠ (k : ℂ) := by
  intro h
  have hre : x = (k : ℝ) := by exact_mod_cast congrArg Complex.re h
  rcases le_or_gt k 0 with hk | hk
  · linarith [hx.1, (Int.cast_nonpos.mpr hk : (k : ℝ) ≤ 0)]
  · linarith [hx.2, (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)]

/-! ### Multipliability, Convergence, and Real-Valuedness -/

/-- Unconditional multipliability of the infinite product defining `adamchikE` on all of
$\mathbb{C}$. -/
theorem multipliable_adamchikE (z : ℂ) :
    Multipliable (fun k : ℕ ↦
      (Complex.exp (4 * z ^ 2) *
        (1 - 4 * z ^ 2 / ((k : ℂ) + 1) ^ 2) ^ ((k + 1) ^ 2)) ^ ((-1 : ℤ) ^ k)) :=
  AutomorphicForm.multipliable_of_locally_summable adamchikFactor_locally_summable z

/-- Convergence of the $2N$-partial products `adamchikPartial N z` to `adamchikE z`. -/
theorem tendsto_adamchikPartial (z : ℂ) :
    Tendsto (fun N : ℕ ↦ adamchikPartial N z) atTop (𝓝 (adamchikE z)) := by
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  exact ((multipliable_adamchikE z).tendsto_prod_tprod_nat.comp h2N).congr
    fun N ↦ (adamchikPartial_eq_prod_range N z).symm

/-- On the real axis, `adamchikE (x : ℂ)` has zero imaginary part. -/
theorem adamchikE_real (x : ℝ) : (adamchikE (x : ℂ)).im = 0 := by
  let fR : ℕ → ℝ := fun k ↦
    (Real.exp (4 * x ^ 2) * (1 - 4 * x ^ 2 / ((k : ℝ) + 1) ^ 2) ^ ((k + 1) ^ 2)) ^ ((-1 : ℤ) ^ k)
  have hterm : (fun k : ℕ ↦ adamchikFactor k (x : ℂ)) = fun k : ℕ ↦ ((fR k : ℝ) : ℂ) := by
    ext k; dsimp only [adamchikFactor, fR]
    rw [Complex.ofReal_zpow, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow]
    push_cast; rfl
  have hmC : Multipliable (fun k : ℕ ↦ ((fR k : ℝ) : ℂ)) := by
    have h := multipliable_adamchikE (x : ℂ)
    change Multipliable (fun k : ℕ ↦ adamchikFactor k (x : ℂ)) at h; rwa [hterm] at h
  rw [adamchikE_def]; change (∏' k : ℕ, adamchikFactor k (x : ℂ)).im = 0
  rw [hterm, (tprod_ofReal_iff hmC).2, Complex.ofReal_im]

/-! ### Theorem 2: Relation to Kurokawa Multiple Trigonometric Functions -/

private lemma sineThreeFactor_eq_weierstrass (n : ℕ) (z : ℂ) :
    sineThreeFactor n z =
      (Complex.weierstrassFactor 3 (z / ((n : ℂ) + 1)) *
        Complex.weierstrassFactor 3 (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (3 - 1))) ^
        ((n + 1) ^ (3 - 1)) := by
  rw [show (3 : ℕ) - 1 = 2 by rfl, show ((-1 : ℤ) ^ (2 : ℕ)) = 1 by norm_num, zpow_one]
  set w : ℂ := z / ((n : ℂ) + 1)
  have hlt : ∀ a : ℂ, -Complex.logTaylor (3 + 1) (-a) = a + a ^ 2 / 2 + a ^ 3 / 3 := fun a ↦ by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply, zero_add,
      Nat.cast_zero, div_zero, Nat.cast_one, div_one, pow_zero, pow_one, mul_one]
    norm_num; ring
  rw [neg_div, Complex.weierstrassFactor_def, Complex.weierstrassFactor_def, hlt w, hlt (-w)]
  have he : Complex.exp (w + w ^ 2 / 2 + w ^ 3 / 3) *
      Complex.exp (-w + (-w) ^ 2 / 2 + (-w) ^ 3 / 3) = Complex.exp (w ^ 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hprod : (1 - w) * Complex.exp (w + w ^ 2 / 2 + w ^ 3 / 3) *
      ((1 - -w) * Complex.exp (-w + (-w) ^ 2 / 2 + (-w) ^ 3 / 3)) =
      Complex.exp (w ^ 2) * (1 - w ^ 2) := by
    calc _ = (Complex.exp (w + w ^ 2 / 2 + w ^ 3 / 3) *
            Complex.exp (-w + (-w) ^ 2 / 2 + (-w) ^ 3 / 3)) * ((1 - w) * (1 + w)) := by ring
      _ = Complex.exp (w ^ 2) * (1 - w ^ 2) := by rw [he]; ring
  rw [hprod, mul_pow, ← Complex.exp_nat_mul]
  have hw2 : w ^ 2 = z ^ 2 / ((n : ℂ) + 1) ^ 2 := div_pow z ((n : ℂ) + 1) 2
  dsimp only [sineThreeFactor]
  rw [hw2, show (((n + 1) ^ 2 : ℕ) : ℂ) * (z ^ 2 / ((n : ℂ) + 1) ^ 2) = z ^ 2 by
    push_cast; field_simp [Nat.cast_add_one_ne_zero n]]

private lemma multipliable_sineThreeFactor (z : ℂ) :
    Multipliable (fun n : ℕ ↦ sineThreeFactor n z) := by
  simpa only [sineThreeFactor_eq_weierstrass] using
    Complex.multipliable_kurokawaSine (r := 3) (by decide) z

private lemma sineThreeFactor_two_mul_even (m : ℕ) (z : ℂ) :
    sineThreeFactor (2 * m) (2 * z) = cosThreeFactor m z ^ 4 := by
  dsimp only [sineThreeFactor, cosThreeFactor]
  have hcpow : ∀ w : ℂ,
      (w ^ (((((2 * m + 1 : ℕ) : ℂ) ^ 2) / 4))) ^ 4 = w ^ ((2 * m + 1) ^ 2) := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · rw [Complex.zero_cpow (div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
        (by norm_num)), zero_pow (by decide), zero_pow (pow_ne_zero 2 (by omega))]
    · rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul,
        show ((4 : ℕ) : ℂ) * (Complex.log w * ((((2 * m + 1 : ℕ) : ℂ) ^ 2) / 4)) =
          Complex.log w * (((2 * m + 1) ^ 2 : ℕ) : ℂ) by push_cast; ring,
        ← Complex.cpow_def_of_ne_zero hw, Complex.cpow_natCast]
  rw [mul_pow (Complex.exp (z ^ 2)) _ 4, ← Complex.exp_nat_mul,
    show (2 * z) ^ 2 = ((4 : ℕ) : ℂ) * z ^ 2 by push_cast; ring,
    show (((2 * m : ℕ) : ℂ) + 1) = ((2 * m + 1 : ℕ) : ℂ) by push_cast; rfl,
    show (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℕ) : ℂ) by push_cast; rfl, hcpow]
  simp only [Nat.cast_ofNat]

private lemma sineThreeFactor_two_mul_odd (m : ℕ) (z : ℂ) :
    sineThreeFactor (2 * m + 1) (2 * z) = sineThreeFactor m z ^ 4 := by
  dsimp only [sineThreeFactor]
  have hden : (((2 * m + 1 : ℕ) : ℂ) + 1) ^ 2 = 4 * ((m : ℂ) + 1) ^ 2 := by push_cast; ring
  have h2 : (((4 : ℕ) : ℂ) * z ^ 2) / (((2 * m + 1 : ℕ) : ℂ) + 1) ^ 2 =
      z ^ 2 / ((m : ℂ) + 1) ^ 2 := by
    rw [hden]; push_cast; field_simp [Nat.cast_add_one_ne_zero m]
  rw [mul_pow (Complex.exp (z ^ 2)) _ 4, ← Complex.exp_nat_mul,
    show (2 * z) ^ 2 = ((4 : ℕ) : ℂ) * z ^ 2 by push_cast; ring, h2,
    show ((2 * m + 1) + 1) ^ 2 = ((m + 1) ^ 2) * 4 by ring, pow_mul]

private lemma adamchikFactor_even (m : ℕ) (z : ℂ) :
    adamchikFactor (2 * m) z = sineThreeFactor (2 * m) (2 * z) := by
  dsimp only [adamchikFactor, sineThreeFactor]
  rw [(even_two_mul m).neg_one_pow, zpow_one, show (2 * z) ^ 2 = 4 * z ^ 2 by ring]

private lemma adamchikFactor_odd (m : ℕ) (z : ℂ) :
    adamchikFactor (2 * m + 1) z = (sineThreeFactor (2 * m + 1) (2 * z))⁻¹ := by
  dsimp only [adamchikFactor, sineThreeFactor]
  rw [(odd_two_mul_add_one m).neg_one_pow, zpow_neg_one, show (2 * z) ^ 2 = 4 * z ^ 2 by ring]

/-- Theorem 2 (`\label{adamchik-E}`, first equality): for every
$z \notin \mathbb{Z} \setminus \{0\}$,
$E(z) = e^{2z^2} \mathcal{S}_3(2z) / \mathcal{S}_3(z)^8$. -/
theorem adamchikE_eq_kurokawaSine_three {z : ℂ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k) :
    adamchikE z =
      Complex.exp (2 * z ^ 2) * Complex.kurokawaSine 3 (2 * z) /
        Complex.kurokawaSine 3 z ^ 8 := by
  have hm_sin := multipliable_sineThreeFactor z
  have hm_even : Multipliable (fun m : ℕ ↦ sineThreeFactor (2 * m) (2 * z)) :=
    ((Complex.multipliable_kurokawaCosThree z).pow 4).congr fun m ↦
      (sineThreeFactor_two_mul_even m z).symm
  have hm_odd : Multipliable (fun m : ℕ ↦ sineThreeFactor (2 * m + 1) (2 * z)) :=
    (hm_sin.pow 4).congr fun m ↦ (sineThreeFactor_two_mul_odd m z).symm
  have hodd_eq : (∏' m : ℕ, sineThreeFactor (2 * m + 1) (2 * z)) =
      (∏' m : ℕ, sineThreeFactor m z) ^ 4 := by
    rw [← hm_sin.tprod_pow 4]; exact tprod_congr fun m ↦ sineThreeFactor_two_mul_odd m z
  have hz_tp : Complex.kurokawaSine 3 z =
      Complex.exp (z ^ 2 / 2) * ∏' m : ℕ, sineThreeFactor m z :=
    Complex.kurokawaSine_three_eq_tprod z
  have hodd_ne : (∏' m : ℕ, sineThreeFactor (2 * m + 1) (2 * z)) ≠ 0 :=
    hodd_eq ▸ pow_ne_zero 4 fun h0 ↦
      Complex.kurokawaSine_three_ne_zero hz (by rw [hz_tp, h0, mul_zero])
  have hE_split : adamchikE z = (∏' m : ℕ, sineThreeFactor (2 * m) (2 * z)) *
      (∏' m : ℕ, sineThreeFactor (2 * m + 1) (2 * z))⁻¹ := by
    have ht := (tprod_even_mul_odd (f := fun k ↦ adamchikFactor k z)
      (hm_even.congr fun m ↦ (adamchikFactor_even m z).symm)
      ((hm_odd.inv₀ hodd_ne).congr fun m ↦ (adamchikFactor_odd m z).symm)).symm
    change (∏' k : ℕ, adamchikFactor k z) = _
    rw [ht, tprod_congr fun m ↦ adamchikFactor_even m z, ← hm_odd.tprod_inv₀ hodd_ne,
      tprod_congr fun m ↦ adamchikFactor_odd m z]
  have hS_split : (∏' k : ℕ, sineThreeFactor k (2 * z)) =
      (∏' m : ℕ, sineThreeFactor (2 * m) (2 * z)) *
        (∏' m : ℕ, sineThreeFactor (2 * m + 1) (2 * z)) :=
    (tprod_even_mul_odd (f := fun k ↦ sineThreeFactor k (2 * z)) hm_even hm_odd).symm
  have hnum : (∏' k : ℕ, sineThreeFactor k (2 * z)) =
      Complex.kurokawaSine 3 (2 * z) / Complex.exp (2 * z ^ 2) := by
    have h2z : Complex.kurokawaSine 3 (2 * z) =
        Complex.exp ((2 * z) ^ 2 / 2) * ∏' k : ℕ, sineThreeFactor k (2 * z) :=
      Complex.kurokawaSine_three_eq_tprod (2 * z)
    rw [h2z, show (2 * z) ^ 2 / 2 = 2 * z ^ 2 by ring,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hden : (∏' m : ℕ, sineThreeFactor (2 * m + 1) (2 * z)) ^ 2 =
      Complex.kurokawaSine 3 z ^ 8 / Complex.exp (4 * z ^ 2) := by
    rw [hodd_eq, ← pow_mul, show 4 * 2 = 8 by norm_num, hz_tp, mul_pow, ← Complex.exp_nat_mul,
      show ((8 : ℕ) : ℂ) * (z ^ 2 / 2) = 4 * z ^ 2 by push_cast; ring,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [show adamchikE z = (∏' k : ℕ, sineThreeFactor k (2 * z)) /
        (∏' m : ℕ, sineThreeFactor (2 * m + 1) (2 * z)) ^ 2 by
      rw [hE_split, hS_split]; field_simp [hodd_ne], hnum, hden, div_div_div_eq]
  rw [show Complex.kurokawaSine 3 (2 * z) * Complex.exp (4 * z ^ 2) /
      (Complex.exp (2 * z ^ 2) * Complex.kurokawaSine 3 z ^ 8) =
      (Complex.exp (4 * z ^ 2) / Complex.exp (2 * z ^ 2)) *
        Complex.kurokawaSine 3 (2 * z) / Complex.kurokawaSine 3 z ^ 8 by ring,
    ← Complex.exp_sub, show 4 * z ^ 2 - 2 * z ^ 2 = 2 * z ^ 2 by ring]

/-- Theorem 2 (`\label{adamchik-E}`, second equality): whenever
$2z \notin \mathbb{Z} \setminus \{0\}$,
$E(z) = e^{2z^2} \mathcal{C}_3(z)^8 / \mathcal{S}_3(2z)$. -/
theorem adamchikE_eq_kurokawaCosThree {z : ℂ} (hz : ∀ k : ℤ, k ≠ 0 → 2 * z ≠ k) :
    adamchikE z =
      Complex.exp (2 * z ^ 2) * Complex.kurokawaCosThree z ^ 8 /
        Complex.kurokawaSine 3 (2 * z) := by
  have hz_not_int : ∀ k : ℤ, k ≠ 0 → z ≠ k := fun k hk hzk ↦
    hz (2 * k) (by omega) (by push_cast; linear_combination 2 * hzk)
  rw [adamchikE_eq_kurokawaSine_three hz_not_int,
    div_eq_div_iff (pow_ne_zero 8 (Complex.kurokawaSine_three_ne_zero hz_not_int))
      (Complex.kurokawaSine_three_ne_zero hz), mul_assoc, Complex.kurokawaSine_three_two_mul z]
  ring

/-! ### Remark 2: Clausen and Polylogarithm Representations on `(0, 1/2)` -/

private lemma sin_pi_mul_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])

/-- Clausen--sine representation of Adamchik's function on $(0, 1/2)$ (Remark 2), obtained by
combining Theorem 2 with
`Complex.kurokawaSine_three_eq_mul_exp_clausen` at $x$ and $2x$. -/
theorem adamchikE_eq_clausen {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    adamchikE (x : ℂ) =
      (((2 * Real.sin (2 * Real.pi * x)) ^ (4 * x ^ 2) /
          (2 * Real.sin (Real.pi * x)) ^ (8 * x ^ 2) *
        Real.exp (2 * x ^ 2 +
          2 * x / Real.pi * Real.multipleClausen [2] (4 * Real.pi * x) -
          8 * x / Real.pi * Real.multipleClausen [2] (2 * Real.pi * x) +
          (Real.multipleClausen [3] (4 * Real.pi * x) -
            8 * Real.multipleClausen [3] (2 * Real.pi * x) +
            7 * (riemannZeta 3).re) / (2 * Real.pi ^ 2)) : ℝ) : ℂ) := by
  have hx_lt1 : x < 1 := by linarith
  have hnot_int : ∀ k : ℤ, k ≠ 0 → (x : ℂ) ≠ (k : ℂ) := fun k _ ↦
    ofReal_not_int_of_mem_Ioo ⟨hx0, hx_lt1⟩ k
  rw [adamchikE_eq_kurokawaSine_three hnot_int,
    Complex.kurokawaSine_three_eq_mul_exp_clausen hx0 hx_lt1,
    show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; rfl,
    Complex.kurokawaSine_three_eq_mul_exp_clausen (by linarith) (by linarith),
    show 2 * (x : ℂ) ^ 2 = ((2 * x ^ 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  refine congrArg Complex.ofReal ?_
  have hpos1 : 0 < 2 * Real.sin (Real.pi * x) :=
    mul_pos two_pos (sin_pi_mul_pos_of_mem_Ioo ⟨hx0, hx_lt1⟩)
  have hpow8 : ((2 * Real.sin (Real.pi * x)) ^ (x ^ 2)) ^ 8 =
      (2 * Real.sin (Real.pi * x)) ^ (8 * x ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos1.le]; congr 1; ring
  have hexp_comb : ∀ A B a b c : ℝ,
      Real.exp a * (A * Real.exp b) / (B * Real.exp c) = A / B * Real.exp (a + b - c) :=
    fun A B a b c ↦ by rw [Real.exp_sub, Real.exp_add]; ring
  rw [show Real.pi * (2 * x) = 2 * Real.pi * x by ring, show (2 * x) ^ 2 = 4 * x ^ 2 by ring,
    show 2 * Real.pi * (2 * x) = 4 * Real.pi * x by ring, mul_pow, hpow8, ← Real.exp_nat_mul,
    hexp_comb]
  congr 2; push_cast; field_simp [Real.pi_pos.ne']; ring

private lemma multiplePolylog_singleton_add_neg {k : ℕ} (hk : 2 ≤ k) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    MultipleZeta.multiplePolylog [k] w + MultipleZeta.multiplePolylog [k] (-w) =
      (1 / (2 : ℂ) ^ (k - 1)) * MultipleZeta.multiplePolylog [k] (w ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  have hsum_of : ∀ z : ℂ, ‖z‖ ≤ 1 → Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ k)) :=
    fun z hz ↦ (MultipleZeta.summable_multipleHarmonicUnit_mul_pow_div_pow (k := k) (z := z)
      (Or.inl ⟨hk, hz⟩) 0).congr fun n ↦ by
        rw [MultipleZeta.multipleHarmonicUnit_zero_right, Complex.ofReal_one, one_mul]
  let f : ℕ → ℂ := fun n ↦ w ^ (n + 1) / ((n + 1 : ℂ) ^ k) + (-w) ^ (n + 1) / ((n + 1 : ℂ) ^ k)
  have hf_lhs : HasSum f
      (MultipleZeta.multiplePolylog [k] w + MultipleZeta.multiplePolylog [k] (-w)) := by
    rw [MultipleZeta.multiplePolylog_singleton, MultipleZeta.multiplePolylog_singleton]
    exact (hsum_of w hw).hasSum.add (hsum_of (-w) (by simpa [norm_neg] using hw)).hasSum
  have hf_even : HasSum (fun m : ℕ ↦ f (2 * m)) 0 := by
    convert hasSum_zero using 1; ext m; dsimp only [f]
    rw [Odd.neg_pow ⟨m, rfl⟩, neg_div, add_neg_cancel]
  have hf_odd : HasSum (fun m : ℕ ↦ f (2 * m + 1))
      ((1 / (2 : ℂ) ^ (k - 1)) * MultipleZeta.multiplePolylog [k] (w ^ 2)) := by
    rw [MultipleZeta.multiplePolylog_singleton]
    have hsq := hsum_of (w ^ 2) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw)
    refine (hsq.hasSum.mul_left (1 / (2 : ℂ) ^ (k - 1))).congr_fun fun m ↦ ?_
    dsimp only [f]
    have hexp : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [show (-w) ^ (2 * m + 1 + 1) = (w ^ 2) ^ (m + 1) by rw [hexp, pow_mul, neg_sq],
      show w ^ (2 * m + 1 + 1) = (w ^ 2) ^ (m + 1) by rw [hexp, pow_mul],
      show ((2 * m + 1 : ℕ) + 1 : ℂ) ^ k = (2 : ℂ) ^ k * ((m + 1 : ℂ) ^ k) by
        rw [show ((2 * m + 1 : ℕ) + 1 : ℂ) = 2 * (m + 1 : ℂ) by push_cast; ring, mul_pow],
      show (2 : ℂ) ^ k = 2 * (2 : ℂ) ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk1]]
    have h2 : (2 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hm : (m + 1 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_add_one_ne_zero m)
    field_simp [h2, hm]; ring
  have hf_rhs := hf_even.even_add_odd hf_odd
  rw [zero_add] at hf_rhs; exact hf_lhs.unique hf_rhs

/-- Duplication bridge connecting $\mathrm{Cl}_2(4\pi x)$ and $\mathrm{Cl}_3(4\pi x)$ to
$\mathrm{Li}_2(\pm e^{2\pi i x})$ and $\mathrm{Li}_3(\pm e^{2\pi i x})$ (Remark 2). -/
theorem clausen_duplication_polylog (x : ℝ) :
    Real.multipleClausen [2] (4 * Real.pi * x) =
      2 * ((MultipleZeta.multiplePolylog [2] (Complex.exp (2 * Real.pi * Complex.I * x))).im +
        (MultipleZeta.multiplePolylog [2] (-Complex.exp (2 * Real.pi * Complex.I * x))).im) ∧
    Real.multipleClausen [3] (4 * Real.pi * x) =
      4 * ((MultipleZeta.multiplePolylog [3] (Complex.exp (2 * Real.pi * Complex.I * x))).re +
        (MultipleZeta.multiplePolylog [3] (-Complex.exp (2 * Real.pi * Complex.I * x))).re) := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  have hw_norm : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [show 2 * Real.pi * Complex.I * (x : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  have hw2 : w ^ 2 = Complex.exp (Complex.I * ((4 * Real.pi * x : ℝ) : ℂ)) := by
    dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 := multiplePolylog_singleton_add_neg (k := 2) le_rfl hw_norm
  have h3 := multiplePolylog_singleton_add_neg (k := 3) (by decide) hw_norm
  norm_num only [Nat.reduceSub] at h2 h3
  constructor
  · rw [Real.multipleClausen_of_even (by decide : Even ([2] : List ℕ).sum), ← hw2,
      show MultipleZeta.multiplePolylog [2] (w ^ 2) =
        2 * (MultipleZeta.multiplePolylog [2] w + MultipleZeta.multiplePolylog [2] (-w)) by
          linear_combination 2 * h2.symm]; simp
  · rw [Real.multipleClausen_of_odd (by decide : Odd ([3] : List ℕ).sum), ← hw2,
      show MultipleZeta.multiplePolylog [3] (w ^ 2) =
        4 * (MultipleZeta.multiplePolylog [3] w + MultipleZeta.multiplePolylog [3] (-w)) by
          linear_combination 4 * h3.symm]; simp

/-- Polylogarithm representation of Adamchik's function on $(0, 1/2)$ (Remark 2), deducing
Adamchik's Corollary 1 directly from Theorem 2 and Clausen
duplication. -/
theorem adamchikE_eq_polylog_clausen {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    adamchikE (x : ℂ) =
      (((2 * Real.sin (2 * Real.pi * x)) ^ (4 * x ^ 2) /
          (2 * Real.sin (Real.pi * x)) ^ (8 * x ^ 2) *
        Real.exp (2 * x ^ 2 +
          4 * x / Real.pi *
            ((MultipleZeta.multiplePolylog [2]
              (-Complex.exp (2 * Real.pi * Complex.I * x))).im -
            (MultipleZeta.multiplePolylog [2]
              (Complex.exp (2 * Real.pi * Complex.I * x))).im) +
          (4 * ((MultipleZeta.multiplePolylog [3]
              (-Complex.exp (2 * Real.pi * Complex.I * x))).re -
            (MultipleZeta.multiplePolylog [3]
              (Complex.exp (2 * Real.pi * Complex.I * x))).re) +
            7 * (riemannZeta 3).re) / (2 * Real.pi ^ 2)) : ℝ) : ℂ) := by
  rw [adamchikE_eq_clausen hx0 hx1]
  have hdup := clausen_duplication_polylog x
  have hw_arg : Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (x : ℂ) := by push_cast; ring
  have hcl2 : Real.multipleClausen [2] (2 * Real.pi * x) =
      (MultipleZeta.multiplePolylog [2] (Complex.exp (2 * Real.pi * Complex.I * x))).im := by
    rw [Real.multipleClausen_of_even (by decide : Even ([2] : List ℕ).sum), hw_arg]
  have hcl3 : Real.multipleClausen [3] (2 * Real.pi * x) =
      (MultipleZeta.multiplePolylog [3] (Complex.exp (2 * Real.pi * Complex.I * x))).re := by
    rw [Real.multipleClausen_of_odd (by decide : Odd ([3] : List ℕ).sum), hw_arg]
  rw [hdup.1, hdup.2, hcl2, hcl3]; congr 3; ring

/-! ### Corollary 2: Exact Infinite Products at `1/4` and `1/2` -/

/-- First identity of Corollary 2:
$\lim_{N \to \infty} \prod_{k=1}^{2N} (1 - 1 / (4k^2))^{k^2 (-1)^{k+1}}
= \exp(1/8 - 2G/\pi + 7\zeta(3)/(2\pi^2))$. -/
theorem adamchik_quarter_product :
    Tendsto (fun N : ℕ ↦
      ∏ k ∈ Finset.Icc 1 (2 * N),
        (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ ((k : ℤ) ^ 2 * (-1 : ℤ) ^ (k + 1)))
      atTop
      (𝓝 (Real.exp (1 / 8 - 2 * DirichletBeta.catalanConstant / Real.pi +
        7 * (riemannZeta 3).re / (2 * Real.pi ^ 2)))) := by
  have hz12 : ∀ k : ℤ, k ≠ 0 → 2 * (1 / 4 : ℂ) ≠ k := fun k _ ↦ by
    rw [show 2 * (1 / 4 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num]
    exact ofReal_not_int_of_mem_Ioo (x := 1 / 2) ⟨by norm_num, by norm_num⟩ k
  have hE14 : adamchikE (1 / 4 : ℂ) =
      ((Real.exp (1 / 8 - 2 * DirichletBeta.catalanConstant / Real.pi +
        7 * (riemannZeta 3).re / (2 * Real.pi ^ 2)) : ℝ) : ℂ) := by
    rw [adamchikE_eq_kurokawaCosThree hz12, show 2 * (1 / 4 : ℂ) = (1 / 2 : ℂ) by norm_num,
      Complex.kurokawaCosThree_quarter, Complex.kurokawaSine_three_half,
      show 2 * (1 / 4 : ℂ) ^ 2 = ((1 / 8 : ℝ) : ℂ) by push_cast; norm_num, ← Complex.ofReal_exp]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    refine congrArg Complex.ofReal ?_
    have h2pow : ((2 : ℝ) ^ (1 / 32 : ℝ)) ^ 8 = (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    have hne2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hexp_comb : ∀ A a b c : ℝ, A ≠ 0 →
        Real.exp a * (A * Real.exp b) / (A * Real.exp c) = Real.exp (a + b - c) :=
      fun A a b c hA ↦ by rw [Real.exp_sub, Real.exp_add]; field_simp [hA]
    rw [mul_pow, h2pow, ← Real.exp_nat_mul, hexp_comb _ _ _ _ hne2]; congr 1; push_cast; ring
  refine tendsto_prod_Icc_ofReal ((hE14 ▸ tendsto_adamchikPartial (1 / 4 : ℂ)).congr fun N ↦ ?_)
  rw [adamchikPartial_def]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Complex.ofReal_zpow]; congr 1; push_cast; ring

private lemma adamchikTail_eq_shifted_prod {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    ∏ k ∈ Finset.Icc 2 (2 * N),
      (1 - 4 * z ^ 2 / (k : ℂ) ^ 2) ^ ((k : ℤ) ^ 2 * (-1 : ℤ) ^ (k + 1)) =
    Complex.exp (4 * z ^ 2) * ∏ m ∈ Finset.range (2 * N - 1), adamchikFactor (m + 1) z := by
  have hexp_tail :
      ∏ m ∈ Finset.range (2 * N - 1), (Complex.exp (4 * z ^ 2)) ^ ((-1 : ℤ) ^ (m + 1)) =
        Complex.exp (-4 * z ^ 2) := by
    rw [show 2 * N - 1 = 2 * (N - 1) + 1 by omega, Finset.prod_range_succ,
      show (∏ m ∈ Finset.range (2 * (N - 1)),
            (Complex.exp (4 * z ^ 2)) ^ ((-1 : ℤ) ^ (m + 1))) =
          (∏ m ∈ Finset.range (2 * (N - 1)), (Complex.exp (4 * z ^ 2)) ^ ((-1 : ℤ) ^ m))⁻¹ by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun m _ ↦ by rw [pow_succ (-1 : ℤ) m, mul_neg_one, zpow_neg],
      prod_range_two_mul_exp_zpow, inv_one, one_mul, (odd_two_mul_add_one (N - 1)).neg_one_pow,
      zpow_neg_one, ← Complex.exp_neg, neg_mul]
  have hprod : ∏ m ∈ Finset.range (2 * N - 1), adamchikFactor (m + 1) z =
      Complex.exp (-4 * z ^ 2) * ∏ m ∈ Finset.range (2 * N - 1),
        ((1 - 4 * z ^ 2 / ((m : ℂ) + 2) ^ 2) ^ ((m + 2) ^ 2)) ^ ((-1 : ℤ) ^ (m + 1)) := by
    rw [← hexp_tail, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ ↦ by
      dsimp only [adamchikFactor]
      rw [mul_zpow, show ((m + 1 : ℕ) : ℂ) + 1 = (m : ℂ) + 2 by push_cast; ring,
        show m + 1 + 1 = m + 2 by omega]
  rw [hprod, show Finset.Icc 2 (2 * N) = Finset.Ico 2 (2 * N + 1) by ext; simp,
    Finset.prod_Ico_eq_prod_range, show 2 * N + 1 - 2 = 2 * N - 1 by omega, ← mul_assoc,
    ← Complex.exp_add, show 4 * z ^ 2 + -4 * z ^ 2 = 0 by ring, Complex.exp_zero, one_mul]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [show ((2 + m : ℕ) : ℂ) = (m : ℂ) + 2 by push_cast; ring,
    show (-1 : ℤ) ^ (2 + m + 1) = (-1 : ℤ) ^ (m + 1) by
      rw [show 2 + m + 1 = (m + 1) + 2 by ring, pow_add, neg_one_sq, mul_one],
    show ((2 + m : ℕ) : ℤ) ^ 2 * (-1 : ℤ) ^ (m + 1) =
      (((m + 2) ^ 2 : ℕ) : ℤ) * (-1 : ℤ) ^ (m + 1) by push_cast; ring, zpow_mul, zpow_natCast]

private lemma tendsto_adamchikTail_half :
    Tendsto (fun x : ℝ ↦ ∏' m : ℕ, adamchikFactor (m + 1) (x : ℂ))
      (𝓝 (1 / 2 : ℝ)) (𝓝 (∏' m : ℕ, adamchikFactor (m + 1) (1 / 2 : ℂ))) := by
  let bound : ℕ → ℝ := fun m ↦ 32 * (5 / 8 : ℝ) ^ 4 / ((m : ℝ) + 2) ^ 2
  have hbound_sum : Summable bound := by
    simpa only [bound, Nat.cast_add, Nat.cast_ofNat, mul_one_div] using
      ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  have hbound_ev :
      ∀ᶠ (x : ℝ) in 𝓝 (1 / 2 : ℝ), ∀ m : ℕ, ‖adamchikFactor (m + 1) (x : ℂ) - 1‖ ≤ bound m := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 5 / 8)] with x hx m
    have hx_norm : ‖(x : ℂ)‖ ≤ 5 / 8 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm_ge2 : (4 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    have hle := norm_adamchikFactor_sub_one_le (k := m + 1) hx_norm (by linarith) (by linarith)
    dsimp only [bound]; convert hle using 2; push_cast; ring
  have hpt : ∀ m : ℕ,
      Tendsto (fun x : ℝ ↦ adamchikFactor (m + 1) (x : ℂ) - 1) (𝓝 (1 / 2 : ℝ))
        (𝓝 (adamchikFactor (m + 1) (1 / 2 : ℂ) - 1)) := by
    intro m
    have hbase_ne : 1 - 4 * (1 / 2 : ℂ) ^ 2 / (((m + 1 : ℕ) : ℂ) + 1) ^ 2 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      intro h0
      rw [show 1 - 4 * (1 / 2 : ℂ) ^ 2 / (((m + 1 : ℕ) : ℂ) + 1) ^ 2 =
          ((1 - 1 / ((m : ℝ) + 2) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_eq_zero] at h0
      have h14 : 1 / ((m : ℝ) + 2) ^ 2 ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    have hpow_cont : ContinuousAt
        (fun x : ℝ ↦ Complex.exp (4 * (x : ℂ) ^ 2) *
          (1 - 4 * (x : ℂ) ^ 2 / (((m + 1 : ℕ) : ℂ) + 1) ^ 2) ^ ((m + 1 + 1) ^ 2)) (1 / 2) :=
      (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2))).mul
        ((continuousAt_const.sub ((continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.pow 2)).div_const _)).pow _)
    have hprod_ne := mul_ne_zero (Complex.exp_ne_zero (4 * (1 / 2 : ℂ) ^ 2))
      (pow_ne_zero ((m + 1 + 1) ^ 2) hbase_ne)
    have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    have hzpow_cont : ContinuousAt (fun x : ℝ ↦ adamchikFactor (m + 1) (x : ℂ) - 1) (1 / 2) := by
      rcases neg_one_pow_eq_or ℤ (m + 1) with hpow | hpow
      · simp_rw [adamchikFactor, hpow, zpow_one]; exact hpow_cont.sub continuousAt_const
      · simp_rw [adamchikFactor, hpow, zpow_neg_one]
        exact (hpow_cont.inv₀ (by simpa [h12] using hprod_ne)).sub continuousAt_const
    simpa [ContinuousAt, h12] using hzpow_cont.tendsto
  simpa only [add_sub_cancel] using
    tendsto_tprod_one_add_of_dominated_convergence hbound_sum hpt hbound_ev

/-- Second identity of Corollary 2:
$\lim_{N \to \infty} \prod_{k=2}^{2N} (1 - 1 / k^2)^{k^2 (-1)^{k+1}}
= \frac{\pi}{4} \exp(1/2 + 7\zeta(3)/\pi^2)$. -/
theorem adamchik_half_shifted_product :
    Tendsto (fun N : ℕ ↦
      ∏ k ∈ Finset.Icc 2 (2 * N),
        (1 - 1 / (k : ℝ) ^ 2) ^ ((k : ℤ) ^ 2 * (-1 : ℤ) ^ (k + 1)))
      atTop
      (𝓝 (Real.pi / 4 * Real.exp (1 / 2 + 7 * (riemannZeta 3).re / Real.pi ^ 2))) := by
  let T : ℂ → ℂ := fun z ↦ ∏' m : ℕ, adamchikFactor (m + 1) z
  have hm_tail : ∀ z : ℂ, Multipliable (fun m : ℕ ↦ adamchikFactor (m + 1) z) := fun z ↦
    AutomorphicForm.multipliable_of_locally_summable adamchikTailFactor_locally_summable z
  have hE_split : ∀ z : ℂ, adamchikE z = Complex.exp (4 * z ^ 2) * (1 - 4 * z ^ 2) * T z := by
    intro z
    have ht := tprod_eq_zero_mul' (f := fun k ↦ adamchikFactor k z) (hm_tail z)
    change (∏' k : ℕ, adamchikFactor k z) = _
    rw [ht, show adamchikFactor 0 z = Complex.exp (4 * z ^ 2) * (1 - 4 * z ^ 2) by
      simp [adamchikFactor]]
  have hLHS_lim : Tendsto (fun x : ℝ ↦ Complex.exp (4 * (x : ℂ) ^ 2) * T (x : ℂ))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (Complex.exp 1 * T (1 / 2 : ℂ))) := by
    have hexp : Tendsto (fun x : ℝ ↦ Complex.exp (4 * (x : ℂ) ^ 2))
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 (Complex.exp 1)) := by
      have hc : Continuous (fun x : ℝ ↦ Complex.exp (4 * (x : ℂ) ^ 2)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
      convert (hc.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds using 2; norm_num
    exact hexp.mul (tendsto_adamchikTail_half.mono_left nhdsWithin_le_nhds)
  let L : ℂ := ((Real.pi / 4 * Real.exp (1 / 2 + 7 * (riemannZeta 3).re / Real.pi ^ 2) : ℝ) : ℂ)
  have hRHS_lim : Tendsto (fun x : ℝ ↦ Complex.exp (4 * (x : ℂ) ^ 2) * T (x : ℂ))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 L) := by
    have hderiv_lim : Tendsto (fun x : ℝ ↦
        -((Complex.kurokawaSine 3 (2 * (x : ℂ)) - Complex.kurokawaSine 3 1) / (2 * (x : ℂ) - 1)))
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 (2 * (Real.pi : ℂ))) := by
      have h2x_tend : Tendsto (fun x : ℝ ↦ (2 * (x : ℂ))) (𝓝[<] (1 / 2 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          have hc : Continuous (fun x : ℝ ↦ 2 * (x : ℂ)) :=
            continuous_const.mul Complex.continuous_ofReal
          convert (hc.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds using 2; norm_num, by
          filter_upwards [self_mem_nhdsWithin] with x hx h
          have hre : 2 * x = 1 := by exact_mod_cast congrArg Complex.re h
          linarith [Set.mem_Iio.mp hx]⟩
      have hslope := ((hasDerivAt_iff_tendsto_slope.mp
        Complex.hasDerivAt_kurokawaSine_three_one).comp h2x_tend).neg
      rw [show -(-2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) by ring] at hslope
      exact hslope.congr fun x ↦ by dsimp only [Function.comp_def]; rw [slope_def_field]
    have h12_ne : Complex.kurokawaSine 3 (1 / 2 : ℂ) ≠ 0 :=
      Complex.kurokawaSine_three_ne_zero fun k _ ↦ by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
        exact ofReal_not_int_of_mem_Ioo (x := 1 / 2) ⟨by norm_num, by norm_num⟩ k
    have hpre_lim : Tendsto (fun x : ℝ ↦ Complex.exp (2 * (x : ℂ) ^ 2) /
        ((1 + 2 * (x : ℂ)) * Complex.kurokawaSine 3 (x : ℂ) ^ 8)) (𝓝[<] (1 / 2 : ℝ))
        (𝓝 (Complex.exp (1 / 2) / (2 * Complex.kurokawaSine 3 (1 / 2 : ℂ) ^ 8))) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Complex.exp (2 * (x : ℂ) ^ 2) /
          ((1 + 2 * (x : ℂ)) * Complex.kurokawaSine 3 (x : ℂ) ^ 8)) (1 / 2) :=
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2))).div
          ((continuousAt_const.add (continuousAt_const.mul
            Complex.continuous_ofReal.continuousAt)).mul
            ((Complex.differentiable_kurokawaSine_three.continuous.comp
              Complex.continuous_ofReal).continuousAt.pow 8))
          (by rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
                show (1 : ℂ) + 2 * (1 / 2 : ℂ) = 2 by norm_num]
              exact mul_ne_zero two_ne_zero (pow_ne_zero 8 h12_ne))
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have hlim_val : (Complex.exp (1 / 2) / (2 * Complex.kurokawaSine 3 (1 / 2 : ℂ) ^ 8)) *
        (2 * (Real.pi : ℂ)) = L := by
      dsimp only [L]
      rw [Complex.kurokawaSine_three_half, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_exp, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      refine congrArg Complex.ofReal ?_
      have h2pow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 8 = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
      have hexp_comb : ∀ a b : ℝ, Real.exp a / (2 * (4 * Real.exp b)) * (2 * Real.pi) =
          Real.pi / 4 * Real.exp (a - b) := fun a b ↦ by rw [Real.exp_sub]; ring
      rw [mul_pow, h2pow, ← Real.exp_nat_mul, hexp_comb]; congr 2; ring
    refine (hlim_val ▸ hpre_lim.mul hderiv_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx_not_int : ∀ k : ℤ, k ≠ 0 → (x : ℂ) ≠ (k : ℂ) := fun k _ ↦
      ofReal_not_int_of_mem_Ioo ⟨hx.1, by linarith [hx.2]⟩ k
    have hE := adamchikE_eq_kurokawaSine_three hx_not_int
    rw [hE_split (x : ℂ)] at hE
    have h14x : 1 - 4 * (x : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by nlinarith [hx.1, hx.2] : (1 - 4 * x ^ 2 : ℝ) ≠ 0)
    have hSz8 : Complex.kurokawaSine 3 (x : ℂ) ^ 8 ≠ 0 :=
      pow_ne_zero 8 (Complex.kurokawaSine_three_ne_zero hx_not_int)
    have hdiv : Complex.exp (4 * (x : ℂ) ^ 2) * T (x : ℂ) =
        Complex.exp (2 * (x : ℂ) ^ 2) * Complex.kurokawaSine 3 (2 * (x : ℂ)) /
          (Complex.kurokawaSine 3 (x : ℂ) ^ 8 * (1 - 4 * (x : ℂ) ^ 2)) := by
      rw [eq_div_iff (mul_ne_zero hSz8 h14x)]; rw [eq_div_iff hSz8] at hE; linear_combination hE
    rw [Complex.kurokawaSine_three_one, sub_zero, hdiv,
      show 1 - 4 * (x : ℂ) ^ 2 = (1 + 2 * (x : ℂ)) * (-(2 * (x : ℂ) - 1)) by ring]
    field_simp [(by exact_mod_cast (by linarith [hx.2] : (2 * x - 1 : ℝ) ≠ 0)),
      (by exact_mod_cast (by linarith [hx.1] : (1 + 2 * x : ℝ) ≠ 0)), hSz8]
  have hT_lim : Tendsto (fun N : ℕ ↦
      Complex.exp 1 * ∏ m ∈ Finset.range (2 * N - 1), adamchikFactor (m + 1) (1 / 2 : ℂ))
      atTop (𝓝 (Complex.exp 1 * T (1 / 2 : ℂ))) :=
    tendsto_const_nhds.mul ((hm_tail (1 / 2 : ℂ)).tendsto_prod_tprod_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩))
  rw [tendsto_nhds_unique hLHS_lim hRHS_lim] at hT_lim
  refine tendsto_prod_Icc_ofReal (hT_lim.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hshift := adamchikTail_eq_shifted_prod hN (1 / 2 : ℂ)
  rw [show 4 * (1 / 2 : ℂ) ^ 2 = 1 by norm_num] at hshift; rw [← hshift]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Complex.ofReal_zpow]; push_cast; rfl

/-- Disproof at $k = 2$ and $x = 1$ of the Remark 2 parenthetical identification
$\mathrm{Li}_k(x) = \sum_{n \ge 1} \sin(nx)/n^k$: $\mathrm{Re}(\mathrm{Li}_2(1)) = \sum_{n \ge 1}
1/n^2$ strictly exceeds $\sum_{n \ge 1} \sin(n)/n^2$. -/
theorem erratum_remark2_lik_disproof :
    MultipleZeta.multiplePolylog [2] (1 : ℂ) ≠
      ((∑' n : ℕ, Real.sin (((n : ℝ) + 1) * 1) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := fun n ↦ by positivity
  have hsum1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hsum2 : Summable (fun n : ℕ ↦ Real.sin (((n : ℝ) + 1) * 1) / ((n : ℝ) + 1) ^ 2) :=
    hsum1.of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos n)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (hpos n).le
  have hsin1 : Real.sin 1 < 1 :=
    (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_gt_three])).trans_eq
      Real.sin_pi_div_two
  have hlt := hsum2.tsum_lt_tsum (i := 0)
    (fun n ↦ div_le_div_of_nonneg_right (Real.sin_le_one _) (hpos n).le)
    (by simpa using hsin1) hsum1
  have hre_lhs : (MultipleZeta.multiplePolylog [2] (1 : ℂ)).re =
      ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    rw [MultipleZeta.multiplePolylog_singleton, ← Complex.reCLM_apply, Complex.reCLM.map_tsum]
    · exact tsum_congr fun n ↦ by
        rw [one_pow, Complex.reCLM_apply,
          show ((1 : ℂ) / ((n : ℂ) + 1) ^ 2) = (((1 : ℝ) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) by
            push_cast; rfl,
          Complex.ofReal_re]
    · exact (Complex.summable_ofReal.mpr hsum1).congr fun n ↦ by
        rw [one_pow]; push_cast; rfl
  intro h
  have hre := congrArg Complex.re h
  rw [hre_lhs, Complex.ofReal_re] at hre
  linarith

end Papers.arxiv_2205_09492
