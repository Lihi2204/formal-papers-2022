module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Papers.arxiv_2210_02280.IndefiniteThetaDecomp

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Papers.arxiv_2210_02280.ThetaCuspFourier

/-!
# Dense Theta Nonvanishing, Fourier Uniqueness, and Holomorphy of $g_k^{(1)}$ (Sections 9.3, 11)

This module establishes analytic infrastructure used in Sections 9.3, 10, and 11 of Minoru
Wakimoto, *Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v1`):

- **Dense nonvanishing & Fourier uniqueness**: `dense_compl_lattice`,
  `dense_thetaPlus_zero_half_ne_zero`, `dense_thetaMinus_zero_half_ne_zero`, and
  `eq_zero_of_sum_thetaPlus_symm_eq_on_dense` extending vanishing of a theta combination from a
  dense subset of $\mathbb{C}$ to all coefficients.
- **Holomorphy of $g_k^{(1)[m,p]\,\ast}(\tau)$ on $\mathbb{H}$**: `differentiableOn_g1_k` and
  `mdiff_g1_k`, proved via locally uniform Weierstrass M-bounds on horizontal strips
  $T < \mathrm{Im}\,\tau < U$ inside $\mathbb{H}$.

## Source correspondence

Supports Sections 9.3, 10, and 11 of `main.tex`
(`arXiv:2210.02280v1`).

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Manifold Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Dense nonvanishing of $\theta_{0,\frac12}^{(\pm)}(\tau, \cdot)$ and Fourier uniqueness -/

/-- The lattice complement $\mathbb{C} \setminus (\mathbb{Z}\tau + \mathbb{Z})$ is dense in
$\mathbb{C}$ whenever $\mathrm{Im}\,\tau > 0$. -/
theorem dense_compl_lattice {τ : ℂ} (hτ : 0 < τ.im) :
    Dense ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice : Set ℂ)ᶜ := by
  rw [Metric.dense_iff]
  intro x r hr
  let L := (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice
  by_cases hx : x ∉ L
  · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  · have hxL : x ∈ L := not_not.mp hx
    let δ : ℝ := min (r / 2) (min τ.im 1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos (lt_min hτ zero_lt_one))
    have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have hδ_norm : ‖(δ : ℂ)‖ < min τ.im 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self (lt_min hτ zero_lt_one))
    have hnot : x + δ ∉ L := by
      intro hmem
      have hdiff : (δ : ℂ) ∈ L := by
        simpa [add_sub_cancel_left] using L.sub_mem hmem hxL
      exact hδ_norm.not_ge (mem_lattice_norm_ge hτ hdiff hδ_ne)
    refine ⟨x + δ, ?_, hnot⟩
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hδ_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)

/-- `{z : ℂ | thetaPlus 0 (1 / 2) τ z ≠ 0}` is dense in $\mathbb{C}$ for $\mathrm{Im}\,\tau > 0$. -/
theorem dense_thetaPlus_zero_half_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    Dense {z : ℂ | thetaPlus 0 (1 / 2) τ z ≠ 0} := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ z / 2 + (τ - 1) / 2
      invFun := fun w ↦ 2 * w - τ + 1
      left_inv := fun z ↦ by ring
      right_inv := fun w ↦ by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hd : Dense (e ⁻¹' ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice : Set ℂ)ᶜ) :=
    (dense_compl_lattice hτ).preimage e.isOpenMap
  refine hd.mono fun z hz ↦ ?_
  change z / 2 + (τ - 1) / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice at hz
  intro h0
  have hv := vartheta11_half_add_sub_one 0 τ z
  simp only [Int.cast_zero, mul_zero, zero_add, one_mul] at hv
  have hvv : vartheta11 τ (z / 2 + (τ - 1) / 2) = 0 := by rw [hv, h0]; ring
  exact hz ((vartheta11_eq_zero_iff hτ _).mp hvv)

/-- `{z : ℂ | thetaMinus 0 (1 / 2) τ z ≠ 0}` is dense in $\mathbb{C}$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem dense_thetaMinus_zero_half_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    Dense {z : ℂ | thetaMinus 0 (1 / 2) τ z ≠ 0} := by
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  refine (dense_thetaPlus_zero_half_ne_zero hτ1).mono fun z hz ↦ ?_
  change thetaPlus 0 (1 / 2) (τ + 1) z ≠ 0 at hz
  change thetaMinus 0 (1 / 2) τ z ≠ 0
  rwa [← thetaPlus_zero_half_add_one_tau τ z]

/-- Fourier linear independence on a dense set: if a linear combination of
`[\theta_{k,m} + \theta_{-k,m}](\tau, z)` ($0 \le k \le m$) vanishes on a dense set $S \subseteq
\mathbb{C}$, all coefficients are zero. -/
theorem eq_zero_of_sum_thetaPlus_symm_eq_on_dense {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {S : Set ℂ} (hS : Dense S) (c : Fin (m + 1) → ℂ)
    (hc : ∀ z ∈ S,
      ∑ k : Fin (m + 1), c k * (thetaPlus (k : ℝ) m τ z + thetaPlus (-k : ℝ) m τ z) = 0) :
    ∀ k : Fin (m + 1), c k = 0 := by
  have hm_R : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let F : ℂ → ℂ := fun z ↦
    ∑ k : Fin (m + 1), c k * (thetaPlus (k : ℝ) m τ z + thetaPlus (-k : ℝ) m τ z)
  have hF_diff : Differentiable ℂ F :=
    Differentiable.fun_sum fun k _ ↦
      ((differentiable_thetaPlus_z (k : ℝ) hm_R.ne' hτ).add
        (differentiable_thetaPlus_z (-k : ℝ) hm_R.ne' hτ)).const_mul (c k)
  have hclosed : IsClosed {z : ℂ | F z = 0} := isClosed_eq hF_diff.continuous continuous_const
  have hall : ∀ z : ℂ, F z = 0 := by
    have hc' : S ⊆ {z : ℂ | F z = 0} := fun z hz ↦ by simpa [F] using hc z hz
    have hsub := hS.closure_eq ▸ closure_minimal hc' hclosed
    exact fun z ↦ hsub (Set.mem_univ z)
  exact eq_zero_of_sum_thetaPlus_symm_eq_zero hm hτ c hall

/-! ### Holomorphy of $g_k^{(1)[m,p]\,\ast}(\tau)$ on $\mathbb{H}$ -/

private lemma summable_exp_neg_quad_abs_mul_nat {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Summable fun j : ℤ ↦
      ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
  let c : ℝ := a / 2
  have hc : 0 < c := half_pos ha
  have hbase : Summable fun j : ℤ ↦ (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) :=
    (summable_exp_neg_quad_abs hc B).mul_left (1 / c + 2)
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  have hjabs : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : (j.natAbs : ℝ) + 1 ≤ (j : ℝ) ^ 2 + 2 := by
    rw [hjabs]; nlinarith [sq_abs (j : ℝ), sq_nonneg (|(j : ℝ)| - 1 / 2)]
  have h2 : (j : ℝ) ^ 2 ≤ Real.exp (c * (j : ℝ) ^ 2) / c := by
    have := Real.add_one_le_exp (c * (j : ℝ) ^ 2); rw [le_div_iff₀ hc]; linarith
  have h3 : (1 : ℝ) ≤ Real.exp (c * (j : ℝ) ^ 2) := Real.one_le_exp (by positivity)
  have h4 : ((j.natAbs + 1 : ℕ) : ℝ) ≤ (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by
    calc
      ((j.natAbs + 1 : ℕ) : ℝ) = (j.natAbs : ℝ) + 1 := by push_cast; ring
      _ ≤ (j : ℝ) ^ 2 + 2 := h1
      _ ≤ Real.exp (c * (j : ℝ) ^ 2) / c + 2 * Real.exp (c * (j : ℝ) ^ 2) := by gcongr; linarith
      _ = (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by ring
  calc
    ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|)
      ≤ ((1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2)) *
          Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by gcongr
    _ = (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [c]; ring

private lemma norm_cexp_two_pi_I_mul_real' (τ : ℂ) (x : ℝ) :
    ‖cexp (2 * π * I * τ * (x : ℂ))‖ = Real.exp (-2 * π * τ.im * x) := by
  rw [Complex.norm_exp, show 2 * π * I * τ * (x : ℂ) = (((2 * π * x : ℝ) : ℂ) * τ) * I by
    push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
  ring_nf

private lemma differentiableOn_indBlock_tsum (isBlock2 : Bool) {eps : ℂ}
    (heps : eps = 1 ∨ eps = -1) {m : ℕ} (hm : 0 < m) (p : ℕ) (k : ℤ) (hk0 : 0 ≤ k)
    (hkm : k ≤ m) :
    DifferentiableOn ℂ (fun τ ↦ ∑' j : ℤ,
      if isBlock2 then
        (∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff eps m p τ j r k) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff eps m p τ j r k
      else
        (∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff eps m p τ j r k) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff eps m p τ j r k)
      UpperHalfPlane.upperHalfPlaneSet := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c : ℝ := 1 / 2 + 2 * (p : ℝ) * m / (2 * m + 1)
  let M : ℝ := |(p : ℝ)| + 1
  let C1 : ℝ := 2 * (m + 1 / 2) * |c| + 2 * m * M
  have hC1_nn : 0 ≤ C1 := by positivity
  have heps_n : ‖eps ^ k‖ = 1 := by rw [norm_zpow]; rcases heps with rfl | rfl <;> simp
  intro τ₀ hτ₀
  change 0 < τ₀.im at hτ₀
  let T : ℝ := τ₀.im / 2
  let U_hi : ℝ := τ₀.im + 1
  have hT_pos : 0 < T := half_pos hτ₀
  let S : Set ℂ := {τ : ℂ | T < τ.im ∧ τ.im < U_hi}
  have hS_open : IsOpen S :=
    (continuous_im.isOpen_preimage _ isOpen_Ioi).inter
      (continuous_im.isOpen_preimage _ isOpen_Iio)
  have hS_mem : τ₀ ∈ S := ⟨half_lt_self hτ₀, by dsimp [U_hi]; linarith⟩
  let D : ℝ := Real.exp (2 * π * U_hi * (m * M ^ 2))
  let B : ℝ := 2 * π * U_hi * C1
  let u : ℤ → ℝ := fun j ↦ D * (((j.natAbs + 1 : ℕ) : ℝ) *
    Real.exp (-(π * T) * (j : ℝ) ^ 2 + B * |(j : ℝ)|))
  have hu : Summable u := (summable_exp_neg_quad_abs_mul_nat (by positivity) B).mul_left D
  have hS_diff : DifferentiableOn ℂ (fun τ ↦ ∑' j : ℤ,
      if isBlock2 then
        (∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff eps m p τ j r k) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff eps m p τ j r k
      else
        (∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff eps m p τ j r k) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff eps m p τ j r k) S := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun j ↦ ?_) hS_open
      fun j τ hτS ↦ ?_
    · apply Differentiable.differentiableOn
      cases isBlock2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine Differentiable.sub (Differentiable.fun_sum fun r _ ↦ ?_)
          (Differentiable.fun_sum fun r _ ↦ ?_) <;>
          · simp_rw [indBlock1Coeff_def]; fun_prop
      · refine Differentiable.sub (Differentiable.fun_sum fun r _ ↦ ?_)
          (Differentiable.fun_sum fun r _ ↦ ?_) <;>
          · simp_rw [indBlock2Coeff_def]; fun_prop
    · have hτim : 0 < τ.im := hT_pos.trans hτS.1
      have bound_single (s : ℝ) (hs : |s| ≤ m) (j r : ℤ) (hr : |r| ≤ |j|) :
          Real.exp (-2 * π * τ.im * ((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
              (2 * m * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m))) ≤
            D * Real.exp (-(π * T) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
        have hr_abs : |(r : ℝ)| ≤ |(j : ℝ)| := by exact_mod_cast hr
        have hquad_tri :
            |2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p| ≤ 2 * m * (|(j : ℝ)| + M) := by
          have h1 : |2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p| ≤
              |2 * (m : ℝ) * (r : ℝ)| + |m + s + 2 * (m : ℝ) * p| := by
            rw [show 2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p =
              2 * m * r + (m + s + 2 * m * p) by ring]
            exact abs_add_le _ _
          have h2 : |2 * (m : ℝ) * (r : ℝ)| ≤ 2 * m * |(j : ℝ)| := by
            rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hm0)]; gcongr
          have h3 : |m + s + 2 * (m : ℝ) * p| ≤ 2 * m * M := by
            have hms : |m + s| ≤ 2 * m := by
              have := abs_add_le (m : ℝ) s; rw [abs_of_pos hm0] at this; linarith
            have hmp : |2 * (m : ℝ) * p| = 2 * m * |(p : ℝ)| := by
              rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hm0)]
            have htri := abs_add_le (m + s) (2 * (m : ℝ) * p)
            dsimp [M]; linarith
          linarith
        have hsq_bound :
            (2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m) ≤
              m * (|(j : ℝ)| + M) ^ 2 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hquad_tri 2
          rw [sq_abs] at hsq
          calc
            (2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m)
              ≤ (2 * m * (|(j : ℝ)| + M)) ^ 2 / (4 * m) := by gcongr
            _ = m * (|(j : ℝ)| + M) ^ 2 := by field_simp [hm0.ne']; ring
        have hjc : (j : ℝ) ^ 2 - 2 * |c| * |(j : ℝ)| ≤ ((j : ℝ) + c) ^ 2 := by
          have htri0 : -(|c| * |(j : ℝ)|) ≤ c * (j : ℝ) := by
            rw [← abs_mul]; exact (abs_le.mp le_rfl).1
          have hsqc : (0 : ℝ) ≤ c ^ 2 := sq_nonneg c
          have hexp : ((j : ℝ) + c) ^ 2 = (j : ℝ) ^ 2 + 2 * (c * (j : ℝ)) + c ^ 2 := by ring
          linarith
        have hA_ge :
            (1 / 2 : ℝ) * (j : ℝ) ^ 2 - C1 * |(j : ℝ)| - m * M ^ 2 ≤
              (m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
                (2 * m * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m) := by
          have h1 := mul_le_mul_of_nonneg_left hjc (by positivity : (0 : ℝ) ≤ m + 1 / 2)
          have h2 : m * (|(j : ℝ)| + M) ^ 2 =
              m * (j : ℝ) ^ 2 + 2 * m * M * |(j : ℝ)| + m * M ^ 2 := by
            rw [add_sq, sq_abs]; ring
          dsimp [C1]; linarith
        have hτT : T < τ.im := hτS.1
        have hτU : τ.im < U_hi := hτS.2
        have hm1 : -2 * π * τ.im *
              ((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
                (2 * m * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m)) ≤
            -(π * τ.im) * (j : ℝ) ^ 2 + 2 * π * τ.im * (C1 * |(j : ℝ)| + m * M ^ 2) := by
          have := mul_le_mul_of_nonneg_left hA_ge (by positivity : 0 ≤ 2 * π * τ.im)
          linarith
        have hTj : -(π * τ.im) * (j : ℝ) ^ 2 ≤ -(π * T) * (j : ℝ) ^ 2 := by
          have hsqj : 0 ≤ π * (j : ℝ) ^ 2 := by positivity
          nlinarith
        have hUB : 2 * π * τ.im * (C1 * |(j : ℝ)| + m * M ^ 2) ≤
            2 * π * U_hi * (C1 * |(j : ℝ)| + m * M ^ 2) := by
          have hnn : 0 ≤ 2 * π * (C1 * |(j : ℝ)| + m * M ^ 2) := by positivity
          nlinarith
        rw [← Real.exp_add, Real.exp_le_exp]
        dsimp [D, B]; linarith
      have hks : |(k : ℝ)| ≤ m := by
        rw [abs_of_nonneg (by exact_mod_cast hk0)]; exact_mod_cast hkm
      have hnks : |((-k : ℤ) : ℝ)| ≤ m := by
        push_cast; rw [abs_neg, abs_of_nonneg (by exact_mod_cast hk0)]; exact_mod_cast hkm
      have hneg1 : ‖(-1 : ℂ) ^ j‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
      have sum_le (R : Finset ℤ) (hc : (R.card : ℕ) ≤ j.natAbs + 1) (coeff : ℤ → ℂ)
          (hb : ∀ r ∈ R, ‖coeff r‖ ≤ D * Real.exp (-(π * T) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) :
          ‖∑ r ∈ R, coeff r‖ ≤ u j := by
        refine (norm_sum_le _ _).trans ?_
        have hc' : (R.card : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hc
        calc
          ∑ r ∈ R, ‖coeff r‖
            ≤ ∑ _r ∈ R, D * Real.exp (-(π * T) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) :=
              Finset.sum_le_sum hb
          _ = (R.card : ℝ) * (D * Real.exp (-(π * T) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
              simp [nsmul_eq_mul]
          _ ≤ ((j.natAbs + 1 : ℕ) : ℝ) *
                (D * Real.exp (-(π * T) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by gcongr
          _ = u j := by dsimp [u]; ring
      cases isBlock2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have hnorm1 (r : ℤ) (hr : |r| ≤ |j|) :
            ‖indBlock1Coeff eps m p τ j r k‖ ≤
              D * Real.exp (-(π * T) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
          rw [indBlock1Coeff_def, norm_mul, norm_mul, norm_mul, heps_n, hneg1, one_mul, one_mul,
            ← Complex.norm_mul, ← Complex.exp_add]
          have hexp :
              2 * π * I * τ *
                  (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * (p : ℤ) * m / (2 * m + 1)) ^ 2) +
                2 * π * I * τ *
                  (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) - k + 2 * m * (p : ℤ)) ^ 2) / (4 * m)) =
              2 * π * I * τ * ((((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
                (2 * m * ((r : ℝ) + 1 / 2) + ((-k : ℤ) : ℝ) + 2 * m * p) ^ 2 / (4 * m) : ℝ) :
                  ℂ)) := by
            dsimp [c]; push_cast; ring
          rw [hexp, norm_cexp_two_pi_I_mul_real']
          exact bound_single ((-k : ℤ) : ℝ) hnks j r hr
        by_cases hj : 0 ≤ j
        · rw [Finset.Ioo_eq_empty (by omega), Finset.sum_empty, sub_zero]
          refine sum_le _ (by rw [Int.card_Icc]; exact Int.toNat_le.mpr (by omega)) _ fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          exact hnorm1 r (by rw [abs_of_nonneg hr.1, abs_of_nonneg (by omega)]; exact hr.2)
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_sub, norm_neg]
          refine sum_le _ (by rw [Int.card_Ioo]; exact Int.toNat_le.mpr (by omega)) _ fun r hr ↦ ?_
          rw [Finset.mem_Ioo] at hr
          exact hnorm1 r (by rw [abs_of_neg hr.2, abs_of_neg (by omega)]; omega)
      · have hnorm2 (r : ℤ) (hr : |r| ≤ |j|) :
            ‖indBlock2Coeff eps m p τ j r k‖ ≤
              D * Real.exp (-(π * T) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
          rw [indBlock2Coeff_def, norm_mul, norm_mul, norm_mul, heps_n, hneg1, one_mul, one_mul,
            ← Complex.norm_mul, ← Complex.exp_add]
          have hexp :
              2 * π * I * τ *
                  (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * (p : ℤ) * m / (2 * m + 1)) ^ 2) +
                2 * π * I * τ *
                  (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) + k + 2 * m * (p : ℤ)) ^ 2) / (4 * m)) =
              2 * π * I * τ * ((((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
                (2 * m * ((r : ℝ) + 1 / 2) + k + 2 * m * p) ^ 2 / (4 * m) : ℝ) : ℂ)) := by
            dsimp [c]; push_cast; ring
          rw [hexp, norm_cexp_two_pi_I_mul_real']
          exact bound_single (k : ℝ) hks j r hr
        by_cases hj : 0 ≤ j
        · rw [Finset.Ico_eq_empty (not_lt.mpr hj), Finset.sum_empty, sub_zero]
          refine sum_le _ (by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega)) _ fun r hr ↦ ?_
          rw [Finset.mem_Ico] at hr
          exact hnorm2 r (by rw [abs_of_nonneg hr.1, abs_of_nonneg (by omega)]; exact hr.2.le)
        · rw [Finset.Ico_eq_empty (not_lt.mpr (le_of_not_ge hj)), Finset.sum_empty,
            zero_sub, norm_neg]
          refine sum_le _ (by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega)) _ fun r hr ↦ ?_
          rw [Finset.mem_Ico] at hr
          exact hnorm2 r (by rw [abs_of_neg hr.2, abs_of_neg (by omega)]; omega)
  exact (hS_diff.differentiableAt (hS_open.mem_nhds hS_mem)).differentiableWithinAt

/-- For $m \in \mathbb{N}_+$ and $k \le m$, $g_k^{(1)[m,p]\,\ast}(\tau)$ is holomorphic on
$\mathbb{H}$. -/
theorem differentiableOn_g1_k {m : ℕ} (hm : 0 < m) (p k : ℕ) (hk : k ≤ m) :
    DifferentiableOn ℂ (fun τ ↦ g1_k m p k τ) UpperHalfPlane.upperHalfPlaneSet := by
  have hm_half : 0 < (m : ℝ) + 1 / 2 := by positivity
  have hth : DifferentiableOn ℂ
      (fun τ ↦ thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0)
      UpperHalfPlane.upperHalfPlaneSet :=
    differentiableOn_thetaMinus_tau _ hm_half 0
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hb1 := differentiableOn_indBlock_tsum false (Or.inr rfl) hm p 0 le_rfl (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hb1
    have heq : Set.EqOn (fun τ ↦ g1_k m p 0 τ)
        (fun τ ↦ -(∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r 0) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r 0)) -
          thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
            ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)))
        UpperHalfPlane.upperHalfPlaneSet := fun τ _ ↦ g1_k_zero m p τ
    refine (DifferentiableOn.sub hb1.neg (hth.mul ?_)).congr heq
    exact Differentiable.differentiableOn (Differentiable.fun_sum fun r _ ↦ by fun_prop)
  · rcases lt_or_eq_of_le hk with hlt | hkm
    · have hb2 := differentiableOn_indBlock_tsum true (Or.inr rfl) hm p k (by omega) (by omega)
      have hb1 := differentiableOn_indBlock_tsum false (Or.inr rfl) hm p k (by omega) (by omega)
      simp only [↓reduceIte, Bool.false_eq_true] at hb2 hb1
      have heq : Set.EqOn (fun τ ↦ g1_k m p k τ)
          (fun τ ↦ -(∑' j : ℤ, ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff (-1) m p τ j r k) -
              ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff (-1) m p τ j r k)) -
            (∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r k) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r k)) -
            thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
              ∑ r ∈ Finset.Ioc (-(p : ℤ)) p, (-1 : ℂ) ^ k *
                cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)))
          UpperHalfPlane.upperHalfPlaneSet := fun τ _ ↦ g1_k_pos_lt hkpos hlt p τ
      refine ((hb2.neg.sub hb1).sub (hth.mul ?_)).congr heq
      exact Differentiable.differentiableOn (Differentiable.fun_sum fun r _ ↦ by fun_prop)
    · subst k
      have hb1 := differentiableOn_indBlock_tsum false (Or.inr rfl) hm p m (by omega) le_rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hb1
      have heq : Set.EqOn (fun τ ↦ g1_k m p m τ)
          (fun τ ↦ -(∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r m) -
              ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r m)) -
            (1 / 2 : ℂ) * (-1 : ℂ) ^ m *
              thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
              ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2)))
          UpperHalfPlane.upperHalfPlaneSet := fun τ _ ↦ g1_k_self hm p τ
      refine (hb1.neg.sub (((differentiableOn_const _).mul hth).mul ?_)).congr heq
      exact Differentiable.differentiableOn (Differentiable.fun_sum fun r _ ↦ by fun_prop)

/-- Manifold holomorphy `MDiff` on $\mathbb{H}$ of $\tau \mapsto g_k^{(1)[m,p]\,\ast}(\tau)$. -/
theorem mdiff_g1_k {m : ℕ} (hm : 0 < m) (p k : ℕ) (hk : k ≤ m) :
    MDiff (fun τ : ℍ ↦ g1_k m p k (τ : ℂ)) :=
  UpperHalfPlane.mdifferentiable_iff.mpr
    ((differentiableOn_g1_k hm p k hk).congr fun z hz ↦ by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz])

end Papers.arxiv_2210_02280
