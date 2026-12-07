module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_04334.PolyhedralGainConditions
public import Papers.arxiv_2207_04334.MotorCertificates

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Section 5 Examples: DC Motor and Compartmental System

Formalizes Section 5.1 (lines 1367–1596) of Kousoulidis and Forni (`arXiv:2207.04334v1`) inside
`Papers.arxiv_2207_04334`:
1. Nominal DC motor speed dynamics (Eq. (34)), exact positive analytical impulse
   response, exact `ℒ_∞` gain `1 / 20.02 = 50 / 1001`, and concrete 4-sided (`≤ 0.050`) and 3-sided
   (`≤ 0.083`) H-representation certificates witnessing `IsLinftyGainFeasible` and
   `linftyIncrGainRel`.
2. Uncertain DC motor speed dynamics (Eq. (35), `δ_s = 8`), 8-vertex
   `(1 / J, b, E)` trilinear interval-box differential polyhedral relaxation, the worst-case vertex
   ODE trajectory and `ℒ_∞` gain `400 / 189 ≈ 2.12`, and certified 4-, 6-, 8-, and
   10-sided polyhedral upper bounds (`6.6`, `5.23`, `4.8`, `4.43`).
3. DC motor position control (Eqs. (42)–(48), `δ_p = 1.4`),
   4-vertex `(1 / J, E)` bilinear box relaxation, certified 12-sided polyhedral
   closed-loop bounds (`0.26` for output feedback `K_o`, `0.18` for state feedback `K_s`), and a
   verified worst-case vertex lower bound `11809 / 68750 ≈ 0.171767 > 0.17` for `K_s`.

## Source correspondence

`paper.tex` (`arXiv:2207.04334v1`), Section 5.1, lines 1367–1596.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for details on the trilinear/bilinear box vertex
parameterizations, numerical certificate bounds (`5.23`, `4.43`, `0.18`, `5.64`), worst-case
`K_s` vertex lower bound (`11809 / 68750 > 0.17`), and direct closed-loop `ℒ₁` small-gain leak
robustness theorem.
-/

public section

namespace Papers.arxiv_2207_04334

open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix NNReal Pointwise Topology

noncomputable section

/-! ### 1. General Interval-Box Convex Hull Helpers -/

section BoxHelpers

private def box3Equiv : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := 2) (n := 2))).trans
    (finProdFinEquiv (m := 2) (n := 4))

private def box2Equiv : Fin 2 × Fin 2 ≃ Fin 4 :=
  finProdFinEquiv (m := 2) (n := 2)

private def intervalWeights (lo hi x : ℝ) : Fin 2 → ℝ :=
  ![(hi - x) / (hi - lo), (x - lo) / (hi - lo)]

private lemma intervalWeights_nonneg {lo hi x : ℝ} (hlo : lo < hi) (hx : x ∈ Set.Icc lo hi)
    (i : Fin 2) : 0 ≤ intervalWeights lo hi x i := by
  have hden : 0 < hi - lo := sub_pos.mpr hlo
  fin_cases i
  · exact div_nonneg (sub_nonneg.mpr hx.2) hden.le
  · exact div_nonneg (sub_nonneg.mpr hx.1) hden.le

private lemma sum_intervalWeights {lo hi x : ℝ} (hlo : lo < hi) :
    ∑ i : Fin 2, intervalWeights lo hi x i = 1 := by
  have hne : hi - lo ≠ 0 := (sub_pos.mpr hlo).ne'
  simp only [Fin.sum_univ_two, intervalWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hne]; ring

private lemma sum_intervalWeights_mul {lo hi x : ℝ} (hlo : lo < hi) :
    ∑ i : Fin 2, intervalWeights lo hi x i * (if i = 0 then lo else hi) = x := by
  have hne : hi - lo ≠ 0 := (sub_pos.mpr hlo).ne'
  simp only [Fin.sum_univ_two, intervalWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  field_simp [hne]; ring

private lemma mem_convexHull_box3 {n : Type*}
    (lo₀ hi₀ lo₁ hi₁ lo₂ hi₂ : ℝ) (h₀ : lo₀ < hi₀) (h₁ : lo₁ < hi₁) (h₂ : lo₂ < hi₂)
    (M : ℝ → ℝ → ℝ → Matrix n n ℝ)
    (hM_aff : ∀ a b c x y z : ℝ,
      a • M x b c + (1 - a) • M y b c = M (a * x + (1 - a) * y) b c ∧
      a • M z x c + (1 - a) • M z y c = M z (a * x + (1 - a) * y) c ∧
      a • M z c x + (1 - a) • M z c y = M z c (a * x + (1 - a) * y))
    (verts : Fin 8 → Matrix n n ℝ)
    (hverts : ∀ i j k : Fin 2,
      verts (box3Equiv (i, (j, k))) =
        M (if i = 0 then lo₀ else hi₀) (if j = 0 then lo₁ else hi₁)
          (if k = 0 then lo₂ else hi₂))
    {x₀ x₁ x₂ : ℝ} (hx₀ : x₀ ∈ Set.Icc lo₀ hi₀) (hx₁ : x₁ ∈ Set.Icc lo₁ hi₁)
    (hx₂ : x₂ ∈ Set.Icc lo₂ hi₂) :
    M x₀ x₁ x₂ ∈ convexHull ℝ (Set.range verts) := by
  let w₀ := intervalWeights lo₀ hi₀ x₀
  let w₁ := intervalWeights lo₁ hi₁ x₁
  let w₂ := intervalWeights lo₂ hi₂ x₂
  let w : Fin 8 → ℝ := fun idx ↦
    let p := box3Equiv.symm idx
    w₀ p.1 * w₁ p.2.1 * w₂ p.2.2
  have hs0 : w₀ 0 + w₀ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_intervalWeights (x := x₀) h₀
  have hs1 : w₁ 0 + w₁ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_intervalWeights (x := x₁) h₁
  have hs2 : w₂ 0 + w₂ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_intervalWeights (x := x₂) h₂
  have h1 : ∑ idx : Fin 8, w idx = 1 := by
    rw [← Equiv.sum_comp box3Equiv]
    simp only [w, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hs0, hs1, hs2]; ring
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun idx _ ↦ ?_, h1, ?_⟩
  · dsimp only [w]
    exact mul_nonneg (mul_nonneg (intervalWeights_nonneg h₀ hx₀ _)
      (intervalWeights_nonneg h₁ hx₁ _)) (intervalWeights_nonneg h₂ hx₂ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
      ← Equiv.sum_comp box3Equiv]
    simp only [w, Equiv.symm_apply_apply, hverts, Fintype.sum_prod_type, Fin.sum_univ_two,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    have hw₀ : w₀ 1 = 1 - w₀ 0 := eq_sub_of_add_eq' hs0
    have hw₁ : w₁ 1 = 1 - w₁ 0 := eq_sub_of_add_eq' hs1
    have hw₂ : w₂ 1 = 1 - w₂ 0 := eq_sub_of_add_eq' hs2
    have hx₀_eq : w₀ 0 * lo₀ + (1 - w₀ 0) * hi₀ = x₀ := by
      rw [← hw₀]; simpa [Fin.sum_univ_two] using sum_intervalWeights_mul (x := x₀) h₀
    have hx₁_eq : w₁ 0 * lo₁ + (1 - w₁ 0) * hi₁ = x₁ := by
      rw [← hw₁]; simpa [Fin.sum_univ_two] using sum_intervalWeights_mul (x := x₁) h₁
    have hx₂_eq : w₂ 0 * lo₂ + (1 - w₂ 0) * hi₂ = x₂ := by
      rw [← hw₂]; simpa [Fin.sum_univ_two] using sum_intervalWeights_mul (x := x₂) h₂
    have h00 : w₂ 0 • M lo₀ lo₁ lo₂ + (1 - w₂ 0) • M lo₀ lo₁ hi₂ = M lo₀ lo₁ x₂ := by
      rw [(hM_aff (w₂ 0) 0 lo₁ lo₂ hi₂ lo₀).2.2, hx₂_eq]
    have h01 : w₂ 0 • M lo₀ hi₁ lo₂ + (1 - w₂ 0) • M lo₀ hi₁ hi₂ = M lo₀ hi₁ x₂ := by
      rw [(hM_aff (w₂ 0) 0 hi₁ lo₂ hi₂ lo₀).2.2, hx₂_eq]
    have h10 : w₂ 0 • M hi₀ lo₁ lo₂ + (1 - w₂ 0) • M hi₀ lo₁ hi₂ = M hi₀ lo₁ x₂ := by
      rw [(hM_aff (w₂ 0) 0 lo₁ lo₂ hi₂ hi₀).2.2, hx₂_eq]
    have h11 : w₂ 0 • M hi₀ hi₁ lo₂ + (1 - w₂ 0) • M hi₀ hi₁ hi₂ = M hi₀ hi₁ x₂ := by
      rw [(hM_aff (w₂ 0) 0 hi₁ lo₂ hi₂ hi₀).2.2, hx₂_eq]
    have h0_mid : w₁ 0 • M lo₀ lo₁ x₂ + (1 - w₁ 0) • M lo₀ hi₁ x₂ = M lo₀ x₁ x₂ := by
      rw [(hM_aff (w₁ 0) 0 x₂ lo₁ hi₁ lo₀).2.1, hx₁_eq]
    have h1_mid : w₁ 0 • M hi₀ lo₁ x₂ + (1 - w₁ 0) • M hi₀ hi₁ x₂ = M hi₀ x₁ x₂ := by
      rw [(hM_aff (w₁ 0) 0 x₂ lo₁ hi₁ hi₀).2.1, hx₁_eq]
    simp only [hw₀, hw₁, hw₂, mul_smul, ← smul_add]
    rw [h00, h01, h10, h11, h0_mid, h1_mid, (hM_aff (w₀ 0) x₁ x₂ lo₀ hi₀ 0).1, hx₀_eq]

private lemma mem_convexHull_box2 {n : Type*}
    (lo₀ hi₀ lo₁ hi₁ : ℝ) (h₀ : lo₀ < hi₀) (h₁ : lo₁ < hi₁)
    (M : ℝ → ℝ → Matrix n n ℝ)
    (hM_aff : ∀ a b x y z : ℝ,
      a • M x b + (1 - a) • M y b = M (a * x + (1 - a) * y) b ∧
      a • M z x + (1 - a) • M z y = M z (a * x + (1 - a) * y))
    (verts : Fin 4 → Matrix n n ℝ)
    (hverts : ∀ i j : Fin 2,
      verts (box2Equiv (i, j)) = M (if i = 0 then lo₀ else hi₀) (if j = 0 then lo₁ else hi₁))
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Set.Icc lo₀ hi₀) (hx₁ : x₁ ∈ Set.Icc lo₁ hi₁) :
    M x₀ x₁ ∈ convexHull ℝ (Set.range verts) := by
  let w₀ := intervalWeights lo₀ hi₀ x₀
  let w₁ := intervalWeights lo₁ hi₁ x₁
  let w : Fin 4 → ℝ := fun idx ↦
    let p := box2Equiv.symm idx
    w₀ p.1 * w₁ p.2
  have hs0 : w₀ 0 + w₀ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_intervalWeights (x := x₀) h₀
  have hs1 : w₁ 0 + w₁ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_intervalWeights (x := x₁) h₁
  have h1 : ∑ idx : Fin 4, w idx = 1 := by
    rw [← Equiv.sum_comp box2Equiv]
    simp only [w, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hs0, hs1]; ring
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun idx _ ↦ ?_, h1, ?_⟩
  · dsimp only [w]
    exact mul_nonneg (intervalWeights_nonneg h₀ hx₀ _) (intervalWeights_nonneg h₁ hx₁ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
      ← Equiv.sum_comp box2Equiv]
    simp only [w, Equiv.symm_apply_apply, hverts, Fintype.sum_prod_type, Fin.sum_univ_two,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    have hw₀ : w₀ 1 = 1 - w₀ 0 := eq_sub_of_add_eq' hs0
    have hw₁ : w₁ 1 = 1 - w₁ 0 := eq_sub_of_add_eq' hs1
    have hx₀_eq : w₀ 0 * lo₀ + (1 - w₀ 0) * hi₀ = x₀ := by
      rw [← hw₀]; simpa [Fin.sum_univ_two] using sum_intervalWeights_mul (x := x₀) h₀
    have hx₁_eq : w₁ 0 * lo₁ + (1 - w₁ 0) * hi₁ = x₁ := by
      rw [← hw₁]; simpa [Fin.sum_univ_two] using sum_intervalWeights_mul (x := x₁) h₁
    have h0_mid : w₁ 0 • M lo₀ lo₁ + (1 - w₁ 0) • M lo₀ hi₁ = M lo₀ x₁ := by
      rw [(hM_aff (w₁ 0) 0 lo₁ hi₁ lo₀).2, hx₁_eq]
    have h1_mid : w₁ 0 • M hi₀ lo₁ + (1 - w₁ 0) • M hi₀ hi₁ = M hi₀ x₁ := by
      rw [(hM_aff (w₁ 0) 0 lo₁ hi₁ hi₀).2, hx₁_eq]
    simp only [hw₀, hw₁, mul_smul, ← smul_add]
    rw [h0_mid, h1_mid, (hM_aff (w₀ 0) x₁ lo₀ hi₀ 0).1, hx₀_eq]

end BoxHelpers

/-! ### 2. Exponential Integral and Modal Trajectory Helpers -/

section ExpIntegrals

theorem integrableOn_exp_mul_Ici {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Set.Ici 0) :=
  (integrableOn_exp_mul_Ioi ha 0).congr_set_ae Ioi_ae_eq_Ici.symm

theorem integral_exp_mul_Ici_zero {a : ℝ} (ha : a < 0) :
    (∫ t in Set.Ici (0 : ℝ), Real.exp (a * t)) = -(1 / a) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi ha 0]
  simp [neg_div]

private lemma integrableOn_exp_diff_Ici {c a₁ a₂ : ℝ} (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    IntegrableOn (fun t : ℝ ↦ c * (Real.exp (a₁ * t) - Real.exp (a₂ * t))) (Set.Ici 0) :=
  ((integrableOn_exp_mul_Ici ha₁).sub (integrableOn_exp_mul_Ici ha₂)).const_mul c

private lemma integral_exp_diff_Ici_zero {c a₁ a₂ : ℝ} (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    (∫ t in Set.Ici (0 : ℝ), c * (Real.exp (a₁ * t) - Real.exp (a₂ * t))) =
      c * (a₁ - a₂) / (a₁ * a₂) := by
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrableOn_exp_mul_Ici ha₁) (integrableOn_exp_mul_Ici ha₂),
    integral_exp_mul_Ici_zero ha₁, integral_exp_mul_Ici_zero ha₂]
  have ha₁_ne : a₁ ≠ 0 := ha₁.ne
  have ha₂_ne : a₂ ≠ 0 := ha₂.ne
  field_simp [ha₁_ne, ha₂_ne]; ring

theorem exp_neg_le_inv_sum_pow {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    Real.exp (-x) ≤ (∑ k ∈ Finset.range (N + 1), x ^ k / (Nat.factorial k : ℝ))⁻¹ := by
  rw [Real.exp_neg]
  have hsum : 0 < ∑ k ∈ Finset.range (N + 1), x ^ k / (Nat.factorial k : ℝ) := by
    have hmem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), x ^ k / (Nat.factorial k : ℝ) := by
      simpa using Finset.single_le_sum (f := fun k ↦ x ^ k / (Nat.factorial k : ℝ))
        (fun k _ ↦ by positivity) hmem
    linarith
  exact inv_anti₀ hsum (Real.sum_le_exp_of_nonneg hx (N + 1))

theorem pow_one_sub_le_exp_neg (N : ℕ) {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ (N + 1 : ℝ)) :
    (1 - x / (N + 1 : ℝ)) ^ (N + 1) ≤ Real.exp (-x) := by
  have hbase_nn : 0 ≤ 1 - x / (N + 1 : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hx1
  have h1 : 1 - x / (N + 1 : ℝ) ≤ Real.exp (-x / (N + 1 : ℝ)) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(x / (N + 1 : ℝ)))]
  have hpow : (1 - x / (N + 1 : ℝ)) ^ (N + 1) ≤ (Real.exp (-x / (N + 1 : ℝ))) ^ (N + 1) :=
    pow_le_pow_left₀ hbase_nn h1 _
  refine hpow.trans_eq ?_
  rw [← Real.exp_nat_mul]
  have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  congr 1
  push_cast
  field_simp [hne]

/-- Exponential sum `t ↦ (i ↦ ∑ k, Real.exp (-(rates k) * t) * coeffs k i)`. -/
@[expose] def expSum {M n : ℕ} (rates : Fin M → ℝ) (coeffs : Fin M → Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  fun i ↦ ∑ k : Fin M, Real.exp (-(rates k) * t) * coeffs k i

theorem expSum_apply {M n : ℕ} (rates : Fin M → ℝ) (coeffs : Fin M → Fin n → ℝ)
    (t : ℝ) (i : Fin n) :
    expSum rates coeffs t i = ∑ k : Fin M, Real.exp (-(rates k) * t) * coeffs k i := by
  simp [expSum]

theorem hasDerivAt_expSum {M n : ℕ} (rates : Fin M → ℝ) (coeffs : Fin M → Fin n → ℝ)
    (t : ℝ) :
    HasDerivAt (expSum rates coeffs)
      (fun i ↦ ∑ k : Fin M, Real.exp (-(rates k) * t) * (-(rates k) * coeffs k i)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_pi_nhds]
  intro i
  simp only [Pi.smul_apply, Pi.sub_apply]
  refine (hasDerivAt_iff_tendsto_slope_zero (f := fun s ↦ expSum rates coeffs s i)).mp ?_
  change HasDerivAt (fun s ↦ ∑ k : Fin M, Real.exp (-(rates k) * s) * coeffs k i) _ t
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hd : HasDerivAt (fun s ↦ Real.exp (-(rates k) * s))
      (Real.exp (-(rates k) * t) * (-(rates k))) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(rates k))).exp
  simpa [mul_assoc, mul_comm, mul_left_comm] using hd.mul_const (coeffs k i)

theorem isOpenStateSpaceTraj_expSum {M n nw nz : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin nw) ℝ)
    (C : Matrix (Fin nz) (Fin n) ℝ)
    (rates : Fin M → ℝ) (vs : Fin M → Fin n → ℝ) (us : Fin M → Fin nw → ℝ)
    (hmodes : ∀ k : Fin M, A *ᵥ vs k + rates k • vs k + B *ᵥ us k = 0)
    (hsum0 : ∑ k : Fin M, vs k = 0) :
    IsOpenStateSpaceTraj (fun x ↦ A *ᵥ x) B C (expSum rates vs) (expSum rates us)
      (fun t ↦ C *ᵥ expSum rates vs t) := by
  refine ⟨fun t _ ↦ ?_, ?_, fun t _ ↦ rfl⟩
  · refine (hasDerivAt_expSum rates vs t).hasDerivWithinAt.congr_deriv ?_
    ext i
    simp only [expSum, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm,
      Finset.sum_comm (f := fun j k ↦ B i j * (Real.exp (-(rates k) * t) * us k j))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun (hmodes k) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec, dotProduct]
      at hk
    have hA : (∑ j : Fin n, A i j * (Real.exp (-(rates k) * t) * vs k j)) =
        Real.exp (-(rates k) * t) * ∑ j : Fin n, A i j * vs k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hB : (∑ j : Fin nw, B i j * (Real.exp (-(rates k) * t) * us k j)) =
        Real.exp (-(rates k) * t) * ∑ j : Fin nw, B i j * us k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hA, hB]
    linear_combination -Real.exp (-(rates k) * t) * hk
  · ext i
    have hi := congrFun hsum0 i
    simpa [expSum] using hi

private lemma linftyIncrGainRel_ge_of_expSum {M n : ℕ} [NeZero M]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ)
    (rates : Fin M → ℝ) (vs : Fin M → Fin n → ℝ) (us : Fin M → Fin 1 → ℝ)
    (hr0 : rates 0 = 0) (hr_pos : ∀ k : Fin M, k ≠ 0 → 0 < rates k)
    (hmodes : ∀ k : Fin M, A *ᵥ vs k + rates k • vs k + B *ᵥ us k = 0)
    (hsum0 : ∑ k : Fin M, vs k = 0)
    (hu_nonneg : ∀ t ≥ 0, 0 ≤ expSum rates us t 0)
    (hu_le : ∀ t ≥ 0, expSum rates us t 0 ≤ 1)
    (hu0_pos : 0 < expSum rates us 0 0)
    (γ : ℝ) (hγ : γ ≤ |((C *ᵥ vs 0) 0)|) :
    ENNReal.ofReal γ ≤ linftyIncrGainRel (openStateSpaceRel (fun x ↦ A *ᵥ x) B C) := by
  let x := expSum rates vs
  let w := expSum rates us
  let z : ℝ → Fin 1 → ℝ := fun t ↦ C *ᵥ x t
  have htraj : IsOpenStateSpaceTraj (fun y ↦ A *ᵥ y) B C x w z :=
    isOpenStateSpaceTraj_expSum A B C rates vs us hmodes hsum0
  have htraj0 : IsOpenStateSpaceTraj (fun y ↦ A *ᵥ y) B C 0 0 0 :=
    ⟨fun _ _ ↦ (hasDerivWithinAt_const _ _ 0).congr_deriv (by simp), rfl, fun _ _ ↦ by simp⟩
  have hw_le1 : linftySignalNorm (w - 0) ≤ ENNReal.ofReal 1 := by
    rw [sub_zero, linftySignalNorm_le_ofReal_iff _ zero_le_one]
    intro t ht
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg t ht)]
    exact hu_le t ht
  have hw_inf : IsLinftyVecSignal (w - 0) :=
    lt_of_le_of_lt hw_le1 ENNReal.ofReal_lt_top
  have hw_pos : 0 < linftySignalNorm (w - 0) := by
    rw [sub_zero, linftySignalNorm_def]
    have hlt : ENNReal.ofReal ‖w 0‖ ≤
        ⨆ t : Set.Ici (0 : ℝ), ENNReal.ofReal ‖w t‖ :=
      le_iSup (fun t : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖w t‖) ⟨0, le_rfl⟩
    refine lt_of_lt_of_le ?_ hlt
    rw [ENNReal.ofReal_pos]
    have hn : 0 < |w 0 0| := abs_pos.mpr hu0_pos.ne'
    exact lt_of_lt_of_le hn (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (w 0) 0)
  have htend : Tendsto (fun t : ℝ ↦ z t 0) atTop (𝓝 ((C *ᵥ vs 0) 0)) := by
    have hxt : Tendsto x atTop (𝓝 (vs 0)) := by
      rw [tendsto_pi_nhds]; intro i
      have hterm : ∀ k : Fin M,
          Tendsto (fun t ↦ Real.exp (-(rates k) * t) * vs k i) atTop
            (𝓝 (if k = 0 then vs k i else 0)) := fun k ↦ by
        by_cases hk : k = 0
        · subst hk; simp [hr0]
        · simp only [hk, ↓reduceIte]
          have hd : Tendsto (fun t ↦ Real.exp (-(rates k) * t)) atTop (𝓝 0) := by
            have hinv : Tendsto (fun t : ℝ ↦ (rates k * t)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (hr_pos k hk))
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
              (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
            have hrt : 0 < rates k * t := mul_pos (hr_pos k hk) (by linarith)
            have hexp : rates k * t ≤ Real.exp (rates k * t) := by
              linarith [Real.add_one_le_exp (rates k * t)]
            rw [neg_mul, Real.exp_neg]
            exact inv_anti₀ hrt hexp
          simpa using hd.mul_const (vs k i)
      have hsum : ∀ s : Finset (Fin M),
          Tendsto (fun t ↦ ∑ k ∈ s, Real.exp (-(rates k) * t) * vs k i) atTop
            (𝓝 (∑ k ∈ s, if k = 0 then vs k i else 0)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hterm a).add ih
      simpa [x, expSum] using hsum Finset.univ
    have hzcont : Continuous (fun v : Fin n → ℝ ↦ (C *ᵥ v) 0) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact (hzcont.tendsto (vs 0)).comp hxt
  have hz_lb : ENNReal.ofReal |((C *ᵥ vs 0) 0)| ≤ linftySignalNorm (z - 0) := by
    have htend_e : Tendsto (fun t : ℝ ↦ ENNReal.ofReal |z t 0|) atTop
        (𝓝 (ENNReal.ofReal |((C *ᵥ vs 0) 0)|)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htend.abs)
    refine le_of_tendsto htend_e (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    have h1 : ENNReal.ofReal |z t 0| ≤ ENNReal.ofReal ‖(z - 0) t‖ := by
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z t) 0
    exact h1.trans (le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal ‖(z - 0) s‖) ⟨t, ht⟩)
  have hmem : linftySignalNorm (z - 0) / linftySignalNorm (w - 0) ≤
      linftyIncrGainRel (openStateSpaceRel (fun y ↦ A *ᵥ y) B C) :=
    le_sSup ⟨w, z, 0, 0, ⟨x, htraj⟩, ⟨0, htraj0⟩, hw_inf, hw_pos, rfl⟩
  have hq : ENNReal.ofReal γ ≤ linftySignalNorm (z - 0) / linftySignalNorm (w - 0) := by
    calc ENNReal.ofReal γ ≤ ENNReal.ofReal |((C *ᵥ vs 0) 0)| := ENNReal.ofReal_le_ofReal hγ
      _ ≤ linftySignalNorm (z - 0) := hz_lb
      _ = linftySignalNorm (z - 0) / ENNReal.ofReal 1 := by simp
      _ ≤ linftySignalNorm (z - 0) / linftySignalNorm (w - 0) :=
          ENNReal.div_le_div_left hw_le1 _
  exact hq.trans hmem

end ExpIntegrals

/-! ### 3. Section 5.1: DC Motor Speed Analysis -/

section DCMotorSpeed

/-- Nominal DC motor inertia `J₀ = 0.01`. -/
@[expose] def dcMotorJ0 : ℝ := 1 / 100
/-- Nominal DC motor viscous friction constant `b₀ = 0.1`. -/
@[expose] def dcMotorB0 : ℝ := 1 / 10
/-- Nominal DC motor electromagnetic field constant `E₀ = 0.01`. -/
@[expose] def dcMotorE0 : ℝ := 1 / 100
/-- Nominal DC motor resistance `R₀ = 1`. -/
@[expose] def dcMotorR0 : ℝ := 1
/-- Nominal DC motor inductance `L₀ = 0.5`. -/
@[expose] def dcMotorL0 : ℝ := 1 / 2

/-- State matrix of the DC motor speed dynamics (Eq. (34)). -/
@[expose] def dcMotorSpeedA (J b E R L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-b / J, E / J; -E / L, -R / L]

/-- Disturbance input matrix of the DC motor speed dynamics (Eq. (34)). -/
@[expose] def dcMotorSpeedB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Regulated output matrix of the DC motor speed dynamics (Eq. (34)). -/
@[expose] def dcMotorSpeedC : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- Nominal DC motor speed state matrix `!![-10, 1; -1/50, -2]`. -/
@[expose] def dcMotorNominalA : Matrix (Fin 2) (Fin 2) ℝ :=
  dcMotorSpeedA dcMotorJ0 dcMotorB0 dcMotorE0 dcMotorR0 dcMotorL0

theorem dcMotorNominalA_eq : dcMotorNominalA = !![-10, 1; -(1 / 50), -2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dcMotorNominalA, dcMotorSpeedA, dcMotorJ0, dcMotorB0, dcMotorE0, dcMotorR0,
      dcMotorL0] <;> norm_num

/-- Dominant eigenvalue `λ₁ = -6 + √(799 / 50)` of `dcMotorNominalA`. -/
@[expose] def dcMotorLam1 : ℝ := -6 + Real.sqrt (799 / 50)

/-- Second eigenvalue `λ₂ = -6 - √(799 / 50)` of `dcMotorNominalA`. -/
@[expose] def dcMotorLam2 : ℝ := -6 - Real.sqrt (799 / 50)

private lemma sqrt_799_50_pos : 0 < Real.sqrt (799 / 50) :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sq_sqrt_799_50 : (Real.sqrt (799 / 50)) ^ 2 = 799 / 50 :=
  Real.sq_sqrt (by norm_num)

private lemma dcMotorLam1_sub_lam2 : dcMotorLam1 - dcMotorLam2 = 2 * Real.sqrt (799 / 50) := by
  simp only [dcMotorLam1, dcMotorLam2]; ring

private lemma dcMotorLam1_sub_lam2_pos : 0 < dcMotorLam1 - dcMotorLam2 := by
  rw [dcMotorLam1_sub_lam2]; exact mul_pos two_pos sqrt_799_50_pos

private lemma dcMotorLam1_mul_lam2 : dcMotorLam1 * dcMotorLam2 = 1001 / 50 := by
  have hsq := sq_sqrt_799_50
  calc dcMotorLam1 * dcMotorLam2
      = (-6) ^ 2 - (Real.sqrt (799 / 50)) ^ 2 := by simp only [dcMotorLam1, dcMotorLam2]; ring
    _ = 1001 / 50 := by linarith

private lemma dcMotorLam1_neg : dcMotorLam1 < 0 := by
  have hlt : Real.sqrt (799 / 50) < 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only [dcMotorLam1]; linarith

private lemma dcMotorLam2_neg : dcMotorLam2 < 0 := by
  have hpos := sqrt_799_50_pos
  simp only [dcMotorLam2]; linarith

private lemma dcMotorLam1_quad : -(1 / 50) - 2 * (dcMotorLam1 + 10) =
    dcMotorLam1 * (dcMotorLam1 + 10) := by
  have hsq := sq_sqrt_799_50
  have h1 : dcMotorLam1 ^ 2 + 12 * dcMotorLam1 + 1001 / 50 = 0 := by
    calc dcMotorLam1 ^ 2 + 12 * dcMotorLam1 + 1001 / 50
        = (Real.sqrt (799 / 50)) ^ 2 - 799 / 50 := by simp only [dcMotorLam1]; ring
      _ = 0 := sub_eq_zero.mpr hsq
  linarith

private lemma dcMotorLam2_quad : -(1 / 50) - 2 * (dcMotorLam2 + 10) =
    dcMotorLam2 * (dcMotorLam2 + 10) := by
  have hsq := sq_sqrt_799_50
  have h2 : dcMotorLam2 ^ 2 + 12 * dcMotorLam2 + 1001 / 50 = 0 := by
    calc dcMotorLam2 ^ 2 + 12 * dcMotorLam2 + 1001 / 50
        = (Real.sqrt (799 / 50)) ^ 2 - 799 / 50 := by simp only [dcMotorLam2]; ring
      _ = 0 := sub_eq_zero.mpr hsq
  linarith

/-- Analytical impulse response of the nominal DC motor speed system (Eq. (34)). -/
@[expose] def dcMotorNominalImpulse (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![(Real.exp (dcMotorLam1 * t) - Real.exp (dcMotorLam2 * t)) / (dcMotorLam1 - dcMotorLam2)]

/-- Two-state impulse response trajectory of the nominal DC motor speed system. -/
@[expose] def dcMotorNominalStateImpulse (t : ℝ) : Fin 2 → ℝ :=
  ![(Real.exp (dcMotorLam1 * t) - Real.exp (dcMotorLam2 * t)) / (dcMotorLam1 - dcMotorLam2),
    ((dcMotorLam1 + 10) * Real.exp (dcMotorLam1 * t) -
      (dcMotorLam2 + 10) * Real.exp (dcMotorLam2 * t)) / (dcMotorLam1 - dcMotorLam2)]

/-- Initial condition `x(0) = [0, 1]ᵀ = B` for `dcMotorNominalStateImpulse`. -/
theorem dcMotorNominalStateImpulse_zero : dcMotorNominalStateImpulse 0 = ![0, 1] := by
  have hne : dcMotorLam1 - dcMotorLam2 ≠ 0 := dcMotorLam1_sub_lam2_pos.ne'
  ext i; fin_cases i <;> simp [dcMotorNominalStateImpulse, hne]

/-- Output identity `C x(t) = h(t)` for `dcMotorNominalStateImpulse`. -/
theorem dcMotorSpeedC_mulVec_stateImpulse (t : ℝ) :
    dcMotorSpeedC *ᵥ dcMotorNominalStateImpulse t = fun _ ↦ dcMotorNominalImpulse t 0 0 := by
  ext i; fin_cases i
  simp [dcMotorSpeedC, dcMotorNominalStateImpulse, dcMotorNominalImpulse, Matrix.mulVec,
    dotProduct]

/-- Exact linear ODE `x'(t) = A₀ x(t)` satisfied by `dcMotorNominalStateImpulse`. -/
theorem hasDerivAt_dcMotorNominalStateImpulse (t : ℝ) :
    HasDerivAt dcMotorNominalStateImpulse
      (dcMotorNominalA *ᵥ dcMotorNominalStateImpulse t) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (dcMotorLam1 * s))
      (dcMotorLam1 * Real.exp (dcMotorLam1 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul dcMotorLam1).exp
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (dcMotorLam2 * s))
      (dcMotorLam2 * Real.exp (dcMotorLam2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul dcMotorLam2).exp
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_pi_nhds]; intro i
  simp only [Pi.smul_apply, Pi.sub_apply]
  refine (hasDerivAt_iff_tendsto_slope_zero (f := fun s ↦ dcMotorNominalStateImpulse s i)).mp ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hcoord : (fun s ↦ dcMotorNominalStateImpulse s 0) =
        fun s ↦ (Real.exp (dcMotorLam1 * s) - Real.exp (dcMotorLam2 * s)) /
          (dcMotorLam1 - dcMotorLam2) := rfl
    rw [hcoord]
    refine ((hd1.sub hd2).div_const (dcMotorLam1 - dcMotorLam2)).congr_deriv ?_
    simp only [dcMotorNominalA_eq, dcMotorNominalStateImpulse, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hcoord : (fun s ↦ dcMotorNominalStateImpulse s 1) =
        fun s ↦ ((dcMotorLam1 + 10) * Real.exp (dcMotorLam1 * s) -
          (dcMotorLam2 + 10) * Real.exp (dcMotorLam2 * s)) / (dcMotorLam1 - dcMotorLam2) := rfl
    rw [hcoord]
    refine (((hd1.const_mul (dcMotorLam1 + 10)).sub
      (hd2.const_mul (dcMotorLam2 + 10))).div_const (dcMotorLam1 - dcMotorLam2)).congr_deriv ?_
    simp only [dcMotorNominalA_eq, dcMotorNominalStateImpulse, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hq1 := dcMotorLam1_quad
    have hq2 := dcMotorLam2_quad
    calc ((dcMotorLam1 + 10) * (dcMotorLam1 * Real.exp (dcMotorLam1 * t)) -
            (dcMotorLam2 + 10) * (dcMotorLam2 * Real.exp (dcMotorLam2 * t))) /
            (dcMotorLam1 - dcMotorLam2)
        = (dcMotorLam1 * (dcMotorLam1 + 10) * Real.exp (dcMotorLam1 * t) -
            dcMotorLam2 * (dcMotorLam2 + 10) * Real.exp (dcMotorLam2 * t)) /
            (dcMotorLam1 - dcMotorLam2) := by ring
      _ = ((-(1 / 50) - 2 * (dcMotorLam1 + 10)) * Real.exp (dcMotorLam1 * t) -
            (-(1 / 50) - 2 * (dcMotorLam2 + 10)) * Real.exp (dcMotorLam2 * t)) /
            (dcMotorLam1 - dcMotorLam2) := by rw [← hq1, ← hq2]
      _ = -(1 / 50) * ((Real.exp (dcMotorLam1 * t) - Real.exp (dcMotorLam2 * t)) /
            (dcMotorLam1 - dcMotorLam2)) +
          -2 * (((dcMotorLam1 + 10) * Real.exp (dcMotorLam1 * t) -
            (dcMotorLam2 + 10) * Real.exp (dcMotorLam2 * t)) / (dcMotorLam1 - dcMotorLam2)) := by
            ring

/-- Positivity of the nominal DC motor impulse response for all `t ≥ 0` (Remark 1). -/
theorem isEntrywiseNonneg_dcMotorNominalImpulse {t : ℝ} (ht : 0 ≤ t) :
    IsEntrywiseNonneg (dcMotorNominalImpulse t) := by
  intro i j; fin_cases i; fin_cases j
  simp only [dcMotorNominalImpulse]
  refine div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) dcMotorLam1_sub_lam2_pos.le
  exact mul_le_mul_of_nonneg_right (by linarith [dcMotorLam1_sub_lam2_pos]) ht

/-- Exact analytical `ℒ_∞` gain `1 / 20.02 = 50 / 1001` of the nominal DC motor (lines 1421–1422).
-/
theorem impulseLinftyFormula_dcMotorNominalImpulse :
    impulseLinftyFormula dcMotorNominalImpulse = ENNReal.ofReal (50 / 1001) := by
  have hint : ∀ i j, IntegrableOn (fun t ↦ dcMotorNominalImpulse t i j) (Set.Ici 0) := by
    intro i j; fin_cases i; fin_cases j
    simpa [dcMotorNominalImpulse, div_eq_inv_mul] using
      integrableOn_exp_diff_Ici (c := (dcMotorLam1 - dcMotorLam2)⁻¹)
        dcMotorLam1_neg dcMotorLam2_neg
  rw [impulseLinftyFormula_eq_ofReal_sup' hint]
  congr 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton,
    Finset.sum_singleton, integral_abs_eq_integral_of_nonneg
      (fun _ ht ↦ isEntrywiseNonneg_dcMotorNominalImpulse ht)]
  have heq : (fun t ↦ dcMotorNominalImpulse t 0 0) =
      fun t ↦ (dcMotorLam1 - dcMotorLam2)⁻¹ *
        (Real.exp (dcMotorLam1 * t) - Real.exp (dcMotorLam2 * t)) := by
    ext t; simp [dcMotorNominalImpulse, div_eq_inv_mul]
  rw [heq, integral_exp_diff_Ici_zero dcMotorLam1_neg dcMotorLam2_neg]
  have hne : dcMotorLam1 - dcMotorLam2 ≠ 0 := dcMotorLam1_sub_lam2_pos.ne'
  rw [inv_mul_eq_div, div_div, mul_comm (dcMotorLam1 - dcMotorLam2),
    div_mul_cancel_right₀ hne, dcMotorLam1_mul_lam2]
  norm_num

/-- Explicit 4-sided symmetric H-representation matrix for the nominal DC motor speed system. -/
@[expose] def dcMotorNominalH : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; -1, 0; -(1 / 3999), 400 / 3999; 1 / 3999, -(400 / 3999)]

/-- Disturbance-scaling parameter `η_w > 0` for `dcMotorNominalH`. -/
@[expose] def dcMotorNominalEtaW : ℝ := 1601599 / 80000

/-- Output-scaling parameter `η_z > 0` for `dcMotorNominalH`. -/
@[expose] def dcMotorNominalEtaZ : ℝ := 1

/-- Metzler transition matrix `M` witnessing H-rep forward invariance for `dcMotorNominalH`. -/
@[expose] def dcMotorNominalM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(3999 / 400), 0, 3999 / 400, 0;
     0, -(3999 / 400), 0, 3999 / 400;
     0, 1 / (400 * 3999), -(801 / 400), 0;
     1 / (400 * 3999), 0, 0, -(801 / 400)]

/-- Nonnegative multiplier matrix `P` witnessing output containment for `dcMotorNominalH`. -/
@[expose] def dcMotorNominalP : Matrix (Fin 1 ⊕ Fin 1) (Fin 4) ℝ :=
  Matrix.of fun r j ↦ Sum.elim (fun _ ↦ ![1, 0, 0, 0] j) (fun _ ↦ ![0, 1, 0, 0] j) r

/-- The 4-sided H-representation polyhedron `hRepSet dcMotorNominalH` is a C-set. -/
theorem isCSet_hRepSet_dcMotorNominalH : IsCSet (hRepSet dcMotorNominalH) := by
  refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_hRepSet dcMotorNominalH,
    isBounded_iff_forall_norm_le.mpr ⟨10, fun x hx ↦ ?_⟩⟩,
    convex_hRepSet dcMotorNominalH, zero_mem_interior_hRepSet dcMotorNominalH⟩
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  simp only [dcMotorNominalH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.one_apply]
    at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, abs_le] <;>
    constructor <;> linarith

/-- Explicit Theorem 2 (`IsLinftyGainFeasible`) certificate on the nominal DC motor speed system
(4 facets, gain `80000 / 1601599 ≈ 0.04995 ≤ 0.050`). -/
theorem dcMotorNominal_isLinftyGainFeasible :
    IsLinftyGainFeasible (fun _ : Unit ↦ dcMotorNominalA) dcMotorSpeedB dcMotorSpeedC
      dcMotorNominalH dcMotorNominalEtaZ dcMotorNominalEtaW dcMotorNominalP
      (fun _ : Unit ↦ dcMotorNominalM) := by
  refine ⟨⟨by norm_num [dcMotorNominalEtaW], fun _ ↦ ⟨fun i j hij ↦ ?_, ?_, ?_⟩⟩,
    ⟨fun r j ↦ ?_, ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [dcMotorNominalM]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [dcMotorNominalH, dcMotorNominalA_eq, dcMotorNominalM, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_four] <;> norm_num
  · ext i; fin_cases i <;>
      simp [dcMotorNominalEtaW, linftyInputFacetNorms_apply, dcMotorSpeedB, dcMotorNominalH,
        dcMotorNominalM, vecL1Norm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_four] <;> norm_num
  · cases r with
    | inl r =>
        fin_cases r; fin_cases j <;> simp [dcMotorNominalP]
    | inr r =>
        fin_cases r; fin_cases j <;> simp [dcMotorNominalP]
  · ext r j
    cases r with
    | inl r =>
        fin_cases r; fin_cases j <;>
          simp [vStack_apply_inl, dcMotorSpeedC, dcMotorNominalP, dcMotorNominalH,
            Matrix.mul_apply, Fin.sum_univ_four]
    | inr r =>
        fin_cases r; fin_cases j <;>
          simp [vStack_apply_inr, dcMotorSpeedC, dcMotorNominalP, dcMotorNominalH,
            Matrix.mul_apply, Fin.sum_univ_four]
  · ext r
    cases r with
    | inl r =>
        fin_cases r
        simp [dcMotorNominalEtaZ, dcMotorNominalP, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
    | inr r =>
        fin_cases r
        simp [dcMotorNominalEtaZ, dcMotorNominalP, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]

/-- Certified `ℒ_∞` incremental gain upper bound on the nominal DC motor from Theorem 2. -/
theorem dcMotorNominal_linftyIncrGainRel_le :
    linftyIncrGainRel (openStateSpaceRel (fun x ↦ dcMotorNominalA *ᵥ x)
      dcMotorSpeedB dcMotorSpeedC) ≤
      ENNReal.ofReal (dcMotorNominalEtaZ / dcMotorNominalEtaW) :=
  linftyIncrGainRel_le_of_isLinftyGainFeasible
    (hasDiffPolyhedralRelaxation_mulVec dcMotorNominalA) dcMotorNominal_isLinftyGainFeasible

/-- Explicit 4-sided numerical `ℒ_∞` gain bound `≤ 0.050` for the nominal DC motor (lines
1416–1424). -/
theorem dcMotorNominal_linftyIncrGainRel_le_fifty_thousandths :
    linftyIncrGainRel (openStateSpaceRel (fun x ↦ dcMotorNominalA *ᵥ x)
      dcMotorSpeedB dcMotorSpeedC) ≤ ENNReal.ofReal (50 / 1000) :=
  dcMotorNominal_linftyIncrGainRel_le.trans
    (ENNReal.ofReal_le_ofReal (by norm_num [dcMotorNominalEtaZ, dcMotorNominalEtaW]))

/-- Explicit 3-sided H-representation matrix for the nominal DC motor speed system. -/
@[expose] def dcMotorNominal3H : Matrix (Fin 3) (Fin 2) ℝ :=
  !![250 / 337581, -(49975 / 337581);
     834500 / 834003, -(50 / 834003);
     -(835 / 159), 100 / 159]

/-- Disturbance-scaling parameter `η_w = 13` for `dcMotorNominal3H` (gain `1 / 13 ≤ 0.083`). -/
@[expose] def dcMotorNominal3EtaW : ℝ := 13

/-- Output-scaling parameter `η_z = 1` for `dcMotorNominal3H`. -/
@[expose] def dcMotorNominal3EtaZ : ℝ := 1

/-- Metzler transition matrix `M` witnessing H-rep forward invariance for `dcMotorNominal3H`. -/
@[expose] def dcMotorNominal3M : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(657665 / 333633), 539043939 / 13904711330, 2986443947 / 375427205910;
     242183110 / 10305589737, -(901251 / 556055), 740386362053 / 463751538165;
     240020091 / 147354575, 23815419 / 147354575, -(16625902 / 1668165)]

/-- Nonnegative multiplier matrix `P` witnessing output containment for `dcMotorNominal3H`. -/
@[expose] def dcMotorNominal3P : Matrix (Fin 1 ⊕ Fin 1) (Fin 3) ℝ :=
  Matrix.of fun r j ↦
    Sum.elim (fun _ ↦ ![0, 556002 / 556055, 53 / 556055] j)
      (fun _ ↦ ![450108 / 556055, 0, 105947 / 556055] j) r

/-- The 3-sided H-representation polyhedron `hRepSet dcMotorNominal3H` is a C-set. -/
theorem isCSet_hRepSet_dcMotorNominal3H : IsCSet (hRepSet dcMotorNominal3H) := by
  refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_hRepSet dcMotorNominal3H,
    isBounded_iff_forall_norm_le.mpr ⟨10, fun x hx ↦ ?_⟩⟩,
    convex_hRepSet dcMotorNominal3H, zero_mem_interior_hRepSet dcMotorNominal3H⟩
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  simp only [dcMotorNominal3H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.one_apply]
    at h0 h1 h2
  norm_num at h0 h1 h2
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, abs_le] <;>
    constructor <;> linarith

/-- Explicit Theorem 2 (`IsLinftyGainFeasible`) certificate for the 3-sided nominal DC motor set. -/
theorem dcMotorNominal3_isLinftyGainFeasible :
    IsLinftyGainFeasible (fun _ : Unit ↦ dcMotorNominalA) dcMotorSpeedB dcMotorSpeedC
      dcMotorNominal3H dcMotorNominal3EtaZ dcMotorNominal3EtaW dcMotorNominal3P
      (fun _ : Unit ↦ dcMotorNominal3M) := by
  refine ⟨⟨by norm_num [dcMotorNominal3EtaW], fun _ ↦ ⟨fun i j hij ↦ ?_, ?_, ?_⟩⟩,
    ⟨fun r j ↦ ?_, ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [dcMotorNominal3M]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [dcMotorNominal3H, dcMotorNominalA_eq, dcMotorNominal3M, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  · ext i; fin_cases i <;>
      simp [dcMotorNominal3EtaW, linftyInputFacetNorms_apply, dcMotorSpeedB, dcMotorNominal3H,
        dcMotorNominal3M, vecL1Norm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_three] <;> norm_num
  · cases r with
    | inl r =>
        fin_cases r; fin_cases j <;> simp [dcMotorNominal3P] <;> norm_num
    | inr r =>
        fin_cases r; fin_cases j <;> simp [dcMotorNominal3P] <;> norm_num
  · ext r j
    cases r with
    | inl r =>
        fin_cases r; fin_cases j <;>
          simp [vStack_apply_inl, dcMotorSpeedC, dcMotorNominal3P, dcMotorNominal3H,
            Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    | inr r =>
        fin_cases r; fin_cases j <;>
          simp [vStack_apply_inr, dcMotorSpeedC, dcMotorNominal3P, dcMotorNominal3H,
            Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext r
    cases r with
    | inl r =>
        fin_cases r
        simp [dcMotorNominal3EtaZ, dcMotorNominal3P, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        norm_num
    | inr r =>
        fin_cases r
        simp [dcMotorNominal3EtaZ, dcMotorNominal3P, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        norm_num

/-- Certified `ℒ_∞` incremental gain upper bound from the 3-sided nominal DC motor certificate. -/
theorem dcMotorNominal3_linftyIncrGainRel_le :
    linftyIncrGainRel (openStateSpaceRel (fun x ↦ dcMotorNominalA *ᵥ x)
      dcMotorSpeedB dcMotorSpeedC) ≤
      ENNReal.ofReal (dcMotorNominal3EtaZ / dcMotorNominal3EtaW) :=
  linftyIncrGainRel_le_of_isLinftyGainFeasible
    (hasDiffPolyhedralRelaxation_mulVec dcMotorNominalA) dcMotorNominal3_isLinftyGainFeasible

/-- Explicit 3-sided numerical `ℒ_∞` gain bound `≤ 0.083` for the nominal DC motor (lines
1416–1420). -/
theorem dcMotorNominal3_linftyIncrGainRel_le_eightythree_thousandths :
    linftyIncrGainRel (openStateSpaceRel (fun x ↦ dcMotorNominalA *ᵥ x)
      dcMotorSpeedB dcMotorSpeedC) ≤ ENNReal.ofReal (83 / 1000) :=
  dcMotorNominal3_linftyIncrGainRel_le.trans
    (ENNReal.ofReal_le_ofReal (by norm_num [dcMotorNominal3EtaZ, dcMotorNominal3EtaW]))

/-- Parameter uncertainty box (Eq. (35)) for DC motor speed (`δ_s = 8`). -/
@[expose] def InMotorSpeedParamBox (J b E : ℝ) : Prop :=
  J ∈ Set.Icc (dcMotorJ0 / 8) (8 * dcMotorJ0) ∧
    b ∈ Set.Icc (dcMotorB0 / 8) (8 * dcMotorB0) ∧
    E ∈ Set.Icc (dcMotorE0 / 8) (8 * dcMotorE0)

private def speedBoxMatrix (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x, y; z, -2]

/-- The 8 `(1 / J, b, E)` trilinear interval-box vertex matrices for Eqs. (34)–(35). -/
@[expose] def dcMotorSpeedUncertainVertices (idx : Fin 8) : Matrix (Fin 2) (Fin 2) ℝ :=
  spdCertA idx

/-- Every parameter triple in `InMotorSpeedParamBox` lies in the convex hull of the 8 vertices. -/
theorem dcMotorSpeedA_mem_convexHull_uncertainVertices {J b E : ℝ}
    (hJBE : InMotorSpeedParamBox J b E) :
    dcMotorSpeedA J b E dcMotorR0 dcMotorL0 ∈
      convexHull ℝ (Set.range dcMotorSpeedUncertainVertices) := by
  obtain ⟨⟨hJ_lo, hJ_hi⟩, ⟨hb_lo, hb_hi⟩, ⟨hE_lo, hE_hi⟩⟩ := hJBE
  have hJ_pos : 0 < J := by norm_num [dcMotorJ0] at hJ_lo; linarith
  let M : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u' b' E' ↦
    speedBoxMatrix (b' * u') (-E' * u') (-E' / dcMotorL0)
  have hA_eq : dcMotorSpeedA J b E dcMotorR0 dcMotorL0 = M (-J⁻¹) b E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, dcMotorSpeedA, speedBoxMatrix, dcMotorR0, dcMotorL0] <;> ring
  rw [hA_eq]
  refine mem_convexHull_box3 (-800) (-(25 / 2)) (1 / 80) (8 / 10) (1 / 800) (8 / 100)
    (by norm_num) (by norm_num) (by norm_num) M (fun a b' c' x y z ↦ ?_)
    dcMotorSpeedUncertainVertices (fun i j k ↦ ?_) ?_ ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [M, speedBoxMatrix, dcMotorL0] <;> ring
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [dcMotorSpeedUncertainVertices, spdCertA_apply, box3Equiv, finProdFinEquiv, M,
        speedBoxMatrix, dcMotorL0] <;> norm_num
  · norm_num [dcMotorJ0] at hJ_lo hJ_hi
    refine ⟨?_, ?_⟩
    · rw [neg_le, neg_neg]; exact inv_le_of_inv_le₀ (by positivity) (by linarith)
    · rw [le_neg, neg_neg]; exact le_inv_of_le_inv₀ (by positivity) (by linarith)
  · norm_num [dcMotorB0] at hb_lo hb_hi ⊢; exact ⟨hb_lo, hb_hi⟩
  · norm_num [dcMotorE0] at hE_lo hE_hi ⊢; exact ⟨hE_lo, hE_hi⟩

/-- Worst-case vertex matrix `(J₀ / 8, b₀ / 8, 8 * E₀)` of the uncertain speed box (line 1458). -/
@[expose] def dcMotorSpeedWorstA : Matrix (Fin 2) (Fin 2) ℝ :=
  dcMotorSpeedA (dcMotorJ0 / 8) (dcMotorB0 / 8) (8 * dcMotorE0) dcMotorR0 dcMotorL0

theorem dcMotorSpeedWorstA_eq : dcMotorSpeedWorstA = !![-10, 64; -(4 / 25), -2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dcMotorSpeedWorstA, dcMotorSpeedA, dcMotorJ0, dcMotorB0, dcMotorE0, dcMotorR0,
      dcMotorL0] <;> norm_num

/-- Exact analytical impulse response at the worst-case vertex `(J₀ / 8, b₀ / 8, 8 * E₀)`. -/
@[expose] def dcMotorWorstImpulse (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![(40 / 3) * (Real.exp (-(18 / 5) * t) - Real.exp (-(42 / 5) * t))]

/-- Two-state impulse response trajectory at `dcMotorSpeedWorstA`. -/
@[expose] def dcMotorWorstStateImpulse (t : ℝ) : Fin 2 → ℝ :=
  ![(40 / 3) * (Real.exp (-(18 / 5) * t) - Real.exp (-(42 / 5) * t)),
    (4 / 3) * Real.exp (-(18 / 5) * t) - (1 / 3) * Real.exp (-(42 / 5) * t)]

/-- Initial condition `x(0) = [0, 1]ᵀ = B` for `dcMotorWorstStateImpulse`. -/
theorem dcMotorWorstStateImpulse_zero : dcMotorWorstStateImpulse 0 = ![0, 1] := by
  ext i; fin_cases i <;> simp [dcMotorWorstStateImpulse]; norm_num

/-- Output identity `C x(t) = h(t)` for `dcMotorWorstStateImpulse`. -/
theorem dcMotorSpeedC_mulVec_worstStateImpulse (t : ℝ) :
    dcMotorSpeedC *ᵥ dcMotorWorstStateImpulse t = fun _ ↦ dcMotorWorstImpulse t 0 0 := by
  ext i; fin_cases i
  simp [dcMotorSpeedC, dcMotorWorstStateImpulse, dcMotorWorstImpulse, Matrix.mulVec, dotProduct]

/-- Exact linear ODE `x'(t) = dcMotorSpeedWorstA *ᵥ x(t)` for `dcMotorWorstStateImpulse`. -/
theorem hasDerivAt_dcMotorWorstStateImpulse (t : ℝ) :
    HasDerivAt dcMotorWorstStateImpulse (dcMotorSpeedWorstA *ᵥ dcMotorWorstStateImpulse t) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(18 / 5) * s))
      (-(18 / 5) * Real.exp (-(18 / 5) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(18 / 5 : ℝ))).exp
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(42 / 5) * s))
      (-(42 / 5) * Real.exp (-(42 / 5) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(42 / 5 : ℝ))).exp
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_pi_nhds]; intro i
  simp only [Pi.smul_apply, Pi.sub_apply]
  refine (hasDerivAt_iff_tendsto_slope_zero (f := fun s ↦ dcMotorWorstStateImpulse s i)).mp ?_
  fin_cases i
  · have hc : (fun s ↦ dcMotorWorstStateImpulse s 0) =
        fun s ↦ (40 / 3 : ℝ) * (Real.exp (-(18 / 5) * s) - Real.exp (-(42 / 5) * s)) := rfl
    change HasDerivAt (fun s ↦ dcMotorWorstStateImpulse s 0)
      ((dcMotorSpeedWorstA *ᵥ dcMotorWorstStateImpulse t) 0) t
    rw [hc]
    refine ((hd1.sub hd2).const_mul (40 / 3)).congr_deriv ?_
    simp [dcMotorSpeedWorstA_eq, dcMotorWorstStateImpulse, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  · have hc : (fun s ↦ dcMotorWorstStateImpulse s 1) =
        fun s ↦ (4 / 3 : ℝ) * Real.exp (-(18 / 5) * s) -
          (1 / 3 : ℝ) * Real.exp (-(42 / 5) * s) := rfl
    change HasDerivAt (fun s ↦ dcMotorWorstStateImpulse s 1)
      ((dcMotorSpeedWorstA *ᵥ dcMotorWorstStateImpulse t) 1) t
    rw [hc]
    refine ((hd1.const_mul (4 / 3)).sub (hd2.const_mul (1 / 3))).congr_deriv ?_
    simp [dcMotorSpeedWorstA_eq, dcMotorWorstStateImpulse, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring

/-- Positivity of `dcMotorWorstImpulse t` for all `t ≥ 0`. -/
theorem isEntrywiseNonneg_dcMotorWorstImpulse {t : ℝ} (ht : 0 ≤ t) :
    IsEntrywiseNonneg (dcMotorWorstImpulse t) := by
  intro i j; fin_cases i; fin_cases j
  simp only [dcMotorWorstImpulse]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))

/-- Exact analytical `ℒ_∞` gain `400 / 189 ≈ 2.12` at the worst-case vertex (line 1459). -/
theorem impulseLinftyFormula_dcMotorWorstImpulse :
    impulseLinftyFormula dcMotorWorstImpulse = ENNReal.ofReal (400 / 189) := by
  have hint : ∀ i j, IntegrableOn (fun t ↦ dcMotorWorstImpulse t i j) (Set.Ici 0) := by
    intro i j; fin_cases i; fin_cases j
    simpa [dcMotorWorstImpulse] using
      integrableOn_exp_diff_Ici (c := (40 / 3 : ℝ)) (a₁ := -(18 / 5 : ℝ)) (a₂ := -(42 / 5 : ℝ))
        (ha₁ := by norm_num) (ha₂ := by norm_num)
  rw [impulseLinftyFormula_eq_ofReal_sup' hint]
  congr 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton,
    Finset.sum_singleton, integral_abs_eq_integral_of_nonneg
      (fun _ ht ↦ isEntrywiseNonneg_dcMotorWorstImpulse ht)]
  rw [show (fun t ↦ dcMotorWorstImpulse t 0 0) =
      fun t ↦ (40 / 3 : ℝ) * (Real.exp (-(18 / 5) * t) - Real.exp (-(42 / 5) * t)) from rfl,
    integral_exp_diff_Ici_zero (c := (40 / 3 : ℝ)) (a₁ := -(18 / 5 : ℝ)) (a₂ := -(42 / 5 : ℝ))
      (by norm_num) (by norm_num)]
  norm_num

/-- Certified `ℒ_∞` gain lower bound `400 / 189` on the worst-case speed vertex state-space
system via an explicit bounded trajectory. -/
theorem dcMotorSpeedWorst_linftyIncrGainRel_ge :
    ENNReal.ofReal (400 / 189) ≤
      linftyIncrGainRel (openStateSpaceRel (fun x ↦ dcMotorSpeedWorstA *ᵥ x)
        dcMotorSpeedB dcMotorSpeedC) := by
  let rates : Fin 3 → ℝ := ![0, 2, 4]
  let us : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ -(128 / 189), fun _ ↦ -(11 / 189)]
  let vs : Fin 3 → Fin 2 → ℝ :=
    ![![400 / 189, 125 / 378], ![-(800 / 189), -(100 / 189)], ![400 / 189, 25 / 126]]
  refine linftyIncrGainRel_ge_of_expSum dcMotorSpeedWorstA dcMotorSpeedB dcMotorSpeedC
    rates vs us (by simp [rates]) (fun k hk ↦ by fin_cases k <;> simp_all [rates])
    (fun k ↦ ?_) ?_ (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_ (400 / 189) ?_
  · fin_cases k <;> ext i <;> fin_cases i <;>
      simp only [rates, us, vs, dcMotorSpeedWorstA_eq, dcMotorSpeedB, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, Matrix.of_apply] <;>
      norm_num
  · ext i; fin_cases i <;> simp [vs, Fin.sum_univ_three] <;> norm_num
  · have h1 : Real.exp (-(2 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : Real.exp (-(4 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [expSum, Fin.sum_univ_three, rates, us, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_zero,
      zero_mul, Real.exp_zero, one_mul]
    linarith
  · have h1 : 0 < Real.exp (-(2 : ℝ) * t) := Real.exp_pos _
    have h2 : 0 < Real.exp (-(4 : ℝ) * t) := Real.exp_pos _
    simp only [expSum, Fin.sum_univ_three, rates, us, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_zero,
      zero_mul, Real.exp_zero, one_mul]
    linarith
  · simp [expSum, Fin.sum_univ_three, us]; norm_num
  · simp [dcMotorSpeedC, vs, Matrix.mulVec, dotProduct]; norm_num

private lemma speedCert_eq :
    spdCertA = dcMotorSpeedUncertainVertices ∧
      spdCertB = dcMotorSpeedB ∧ spdCertC = dcMotorSpeedC := by
  refine ⟨?_, ?_, ?_⟩
  · ext i r c; fin_cases i <;> fin_cases r <;> fin_cases c <;>
      simp [spdCertA_apply, dcMotorSpeedUncertainVertices]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [spdCertB_eq, dcMotorSpeedB]
  · ext i j; fin_cases i; fin_cases j <;>
      simp [spdCertC_eq, dcMotorSpeedC]

/-- Uncertain DC motor speed 4-sided polyhedral `ℒ_∞` gain bound `≤ 6.6` (lines 1461–1464). -/
theorem dcMotorSpeed_linftyIncrGainRel_le_m4 {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f dcMotorSpeedUncertainVertices) :
    linftyIncrGainRel (openStateSpaceRel f dcMotorSpeedB dcMotorSpeedC) ≤
      ENNReal.ofReal (66 / 10) := by
  obtain ⟨hA, hB, hC⟩ := speedCert_eq
  rw [← hB, ← hC]
  exact (linftyIncrGainRel_le_of_isLinftyGainFeasible (by rwa [hA])
    spdM4_isLinftyGainFeasible).trans (ENNReal.ofReal_le_ofReal spdM4_gain_le)

/-- Uncertain DC motor speed 6-sided polyhedral `ℒ_∞` gain bound `≤ 5.23` (cf. `5.2`, lines
1461–1464). -/
theorem dcMotorSpeed_linftyIncrGainRel_le_m6 {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f dcMotorSpeedUncertainVertices) :
    linftyIncrGainRel (openStateSpaceRel f dcMotorSpeedB dcMotorSpeedC) ≤
      ENNReal.ofReal (523 / 100) := by
  obtain ⟨hA, hB, hC⟩ := speedCert_eq
  rw [← hB, ← hC]
  exact (linftyIncrGainRel_le_of_isLinftyGainFeasible (by rwa [hA])
    spdM6_isLinftyGainFeasible).trans (ENNReal.ofReal_le_ofReal spdM6_gain_le)

/-- Uncertain DC motor speed 8-sided polyhedral `ℒ_∞` gain bound `≤ 4.8` (lines 1461–1464). -/
theorem dcMotorSpeed_linftyIncrGainRel_le_m8 {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f dcMotorSpeedUncertainVertices) :
    linftyIncrGainRel (openStateSpaceRel f dcMotorSpeedB dcMotorSpeedC) ≤
      ENNReal.ofReal (48 / 10) := by
  obtain ⟨hA, hB, hC⟩ := speedCert_eq
  rw [← hB, ← hC]
  exact (linftyIncrGainRel_le_of_isLinftyGainFeasible (by rwa [hA])
    spdM8_isLinftyGainFeasible).trans (ENNReal.ofReal_le_ofReal spdM8_gain_le)

/-- Uncertain DC motor speed 10-sided polyhedral `ℒ_∞` gain bound `≤ 4.43` (cf. `4.4`, lines
1461–1464). -/
theorem dcMotorSpeed_linftyIncrGainRel_le_m10 {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f dcMotorSpeedUncertainVertices) :
    linftyIncrGainRel (openStateSpaceRel f dcMotorSpeedB dcMotorSpeedC) ≤
      ENNReal.ofReal (443 / 100) := by
  obtain ⟨hA, hB, hC⟩ := speedCert_eq
  rw [← hB, ← hC]
  exact (linftyIncrGainRel_le_of_isLinftyGainFeasible (by rwa [hA])
    spdM10_isLinftyGainFeasible).trans (ENNReal.ofReal_le_ofReal spdM10_gain_le)

end DCMotorSpeed

/-! ### 4. Section 5.1: DC Motor Position Control Synthesis -/

section DCMotorPosition

/-- Open-loop state matrix of the DC motor position dynamics (Eq. (42)). -/
@[expose] def dcMotorPosA (J b E R L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, -b / J, E / J; 0, -E / L, -R / L]

/-- Control input matrix of the DC motor position dynamics (Eq. (42)). -/
@[expose] def dcMotorPosBu (L : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1 / L]

/-- Disturbance input matrix of the DC motor position dynamics (Eq. (42)). -/
@[expose] def dcMotorPosBw : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]

/-- Regulated position output matrix (Eq. (43)). -/
@[expose] def dcMotorPosCz : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]

/-- Full-state measurement matrix `y_s = -I x` (Eq. (45)). -/
@[expose] def dcMotorPosCyFull : Matrix (Fin 3) (Fin 3) ℝ := -1

/-- Position-and-current measurement matrix (Eq. (46)). -/
@[expose] def dcMotorPosCyNoSpeed : Matrix (Fin 2) (Fin 3) ℝ := !![-1, 0, 0; 0, 0, -1]

/-- Parametric uncertainty box (Eq. (44), `δ_p = 1.4 = 7 / 5`). -/
@[expose] def InMotorPosParamBox (J E : ℝ) : Prop :=
  J ∈ Set.Icc (dcMotorJ0 / (7 / 5)) ((7 / 5) * dcMotorJ0) ∧
    E ∈ Set.Icc (dcMotorE0 / (7 / 5)) ((7 / 5) * dcMotorE0)

private def posBoxParamMatrix (u E : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, (1 / 10) * u, -u * E; 0, -2 * E, -2]

/-- The 4 bilinear-box vertex matrices in `(1 / J, E)` for
Eqs. (42) and (44) (`δ_p = 7 / 5`). -/
@[expose] def dcMotorPosUncertainVertices : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 1, 0; 0, -14, 1; 0, -(1 / 70), -2],
    !![0, 1, 0; 0, -14, 49 / 25; 0, -(7 / 250), -2],
    !![0, 1, 0; 0, -(50 / 7), 25 / 49; 0, -(1 / 70), -2],
    !![0, 1, 0; 0, -(50 / 7), 1; 0, -(7 / 250), -2]]

/-- Every parameter pair in `InMotorPosParamBox` lies in the convex hull of the 4 `(1 / J, E)`
box vertices. -/
theorem dcMotorPosA_mem_convexHull_uncertainVertices {J E : ℝ} (hJE : InMotorPosParamBox J E) :
    dcMotorPosA J dcMotorB0 E dcMotorR0 dcMotorL0 ∈
      convexHull ℝ (Set.range dcMotorPosUncertainVertices) := by
  obtain ⟨⟨hJ_lo, hJ_hi⟩, ⟨hE_lo, hE_hi⟩⟩ := hJE
  have hJ0_pos : (0 : ℝ) < dcMotorJ0 := by norm_num [dcMotorJ0]
  have hJ_pos : 0 < J := lt_of_lt_of_le (by positivity) hJ_lo
  have hA_eq : dcMotorPosA J dcMotorB0 E dcMotorR0 dcMotorL0 = posBoxParamMatrix (-J⁻¹) E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dcMotorPosA, posBoxParamMatrix, dcMotorB0, dcMotorR0, dcMotorL0] <;> ring
  rw [hA_eq]
  refine mem_convexHull_box2 (-140) (-(500 / 7)) (1 / 140) (7 / 500) (by norm_num) (by norm_num)
    posBoxParamMatrix (fun a b x y z ↦ ?_) dcMotorPosUncertainVertices (fun i j ↦ ?_) ?_ ?_
  · refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [posBoxParamMatrix] <;> ring
  · fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [dcMotorPosUncertainVertices, posBoxParamMatrix, box2Equiv, finProdFinEquiv,
        Fin.divNat, Fin.modNat] <;> norm_num
  · norm_num [dcMotorJ0] at hJ_lo hJ_hi
    refine ⟨?_, ?_⟩
    · rw [neg_le, neg_neg]; exact inv_le_of_inv_le₀ (by positivity) (by linarith)
    · rw [le_neg, neg_neg]; exact le_inv_of_le_inv₀ (by positivity) (by linarith)
  · norm_num [dcMotorE0] at hE_lo hE_hi ⊢; exact ⟨hE_lo, hE_hi⟩

/-- Synthesized state-feedback gain `K_s = [27.5, 3.04, 1.41]` (Eq. (47)). -/
@[expose] def dcMotorPosKFull : Matrix (Fin 1) (Fin 3) ℝ := !![275 / 10, 304 / 100, 141 / 100]

/-- Synthesized output-feedback gain `K_o = [21.8, 1.74]` (Eq. (48)). -/
@[expose] def dcMotorPosKNoSpeed : Matrix (Fin 1) (Fin 2) ℝ := !![218 / 10, 174 / 100]

/-- Closed-loop state matrix under full-state feedback `u = K_s y_s`. -/
@[expose] def dcMotorPosClosedLoopFull (J b E R L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dcMotorPosA J b E R L + dcMotorPosBu L * dcMotorPosKFull * dcMotorPosCyFull

/-- Closed-loop state matrix under position-and-current output feedback `u = K_o y_o`. -/
@[expose] def dcMotorPosClosedLoopNoSpeed (J b E R L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dcMotorPosA J b E R L + dcMotorPosBu L * dcMotorPosKNoSpeed * dcMotorPosCyNoSpeed

private lemma posClosedLoop_mem_convexHull (D : Matrix (Fin 3) (Fin 3) ℝ)
    (verts : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ)
    (hv : ∀ i : Fin 4, verts i = dcMotorPosUncertainVertices i + D)
    {J E : ℝ} (hJE : InMotorPosParamBox J E) :
    dcMotorPosA J dcMotorB0 E dcMotorR0 dcMotorL0 + D ∈ convexHull ℝ (Set.range verts) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ →ᵃ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := fun M ↦ M + D
      linear := LinearMap.id
      map_vadd' := fun M v ↦ by simp [add_assoc, add_left_comm] }
  have himg : Set.range verts = L '' Set.range dcMotorPosUncertainVertices := by
    ext M; simp only [Set.mem_range, Set.mem_image, L, AffineMap.coe_mk]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨dcMotorPosUncertainVertices i, ⟨i, rfl⟩, by rw [← hv i, hi]⟩,
      fun ⟨_, ⟨i, rfl⟩, hM⟩ ↦ ⟨i, by rw [hv i, hM]⟩⟩
  rw [himg, ← AffineMap.image_convexHull]
  exact ⟨_, dcMotorPosA_mem_convexHull_uncertainVertices hJE, rfl⟩

/-- Every uncertain closed-loop matrix under `K_s` lies in the convex hull of `posFullCertA`. -/
theorem dcMotorPosClosedLoopFull_mem_convexHull {J E : ℝ} (hJE : InMotorPosParamBox J E) :
    dcMotorPosClosedLoopFull J dcMotorB0 E dcMotorR0 dcMotorL0 ∈
      convexHull ℝ (Set.range posFullCertA) := by
  refine posClosedLoop_mem_convexHull (dcMotorPosBu dcMotorL0 * dcMotorPosKFull * dcMotorPosCyFull)
    posFullCertA (fun i ↦ ?_) hJE
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [posFullCertA_apply, dcMotorPosUncertainVertices, dcMotorPosBu, dcMotorPosKFull,
      dcMotorPosCyFull, dcMotorL0] <;> norm_num

/-- Every uncertain closed-loop matrix under `K_o` lies in the convex hull of `posNoSpeedCertA`. -/
theorem dcMotorPosClosedLoopNoSpeed_mem_convexHull {J E : ℝ} (hJE : InMotorPosParamBox J E) :
    dcMotorPosClosedLoopNoSpeed J dcMotorB0 E dcMotorR0 dcMotorL0 ∈
      convexHull ℝ (Set.range posNoSpeedCertA) := by
  refine posClosedLoop_mem_convexHull
    (dcMotorPosBu dcMotorL0 * dcMotorPosKNoSpeed * dcMotorPosCyNoSpeed)
    posNoSpeedCertA (fun i ↦ ?_) hJE
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [posNoSpeedCertA_apply, dcMotorPosUncertainVertices, dcMotorPosBu, dcMotorPosKNoSpeed,
      dcMotorPosCyNoSpeed, dcMotorL0] <;> norm_num

private lemma posCertBC_eq : posCertB = dcMotorPosBw ∧ posCertC = dcMotorPosCz := by
  constructor <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [posCertB_eq, posCertC_eq, dcMotorPosBw, dcMotorPosCz]

/-- Output-feedback (`K_o`) closed-loop 12-sided polyhedral `ℒ_∞` gain bound `≤ 0.26`
(lines 1561–1570). -/
theorem dcMotorPosKNoSpeed_linftyIncrGainRel_le {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f posNoSpeedCertA) :
    linftyIncrGainRel (openStateSpaceRel f dcMotorPosBw dcMotorPosCz) ≤
      ENNReal.ofReal (26 / 100) := by
  obtain ⟨hB, hC⟩ := posCertBC_eq
  rw [← hB, ← hC]
  exact (linftyIncrGainRel_le_of_isLinftyGainFeasible hf
    posNoSpeed_isLinftyGainFeasible).trans (ENNReal.ofReal_le_ofReal posNoSpeed_gain_le)

/-- Full-state feedback (`K_s`) closed-loop 12-sided polyhedral `ℒ_∞` gain bound `≤ 0.18`
(cf. `0.17` in lines 1551–1560). -/
theorem dcMotorPosKFull_linftyIncrGainRel_le {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : HasDiffPolyhedralRelaxation f posFullCertA) :
    linftyIncrGainRel (openStateSpaceRel f dcMotorPosBw dcMotorPosCz) ≤
      ENNReal.ofReal (18 / 100) := by
  obtain ⟨hB, hC⟩ := posCertBC_eq
  rw [← hB, ← hC]
  exact (linftyIncrGainRel_le_of_isLinftyGainFeasible hf
    posFull_isLinftyGainFeasible).trans (ENNReal.ofReal_le_ofReal posFull_gain_le)

/-- Worst-case closed-loop vertex `(J, E) = (1.4 J₀, E₀ / 1.4)` for `K_s`. -/
@[expose] def dcMotorPosKFullWorstA : Matrix (Fin 3) (Fin 3) ℝ :=
  dcMotorPosClosedLoopFull ((7 / 5) * dcMotorJ0) dcMotorB0 (dcMotorE0 / (7 / 5))
    dcMotorR0 dcMotorL0

theorem dcMotorPosKFullWorstA_eq : dcMotorPosKFullWorstA = posFullCertA 2 := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [dcMotorPosKFullWorstA, dcMotorPosClosedLoopFull, dcMotorPosA, dcMotorPosBu,
      dcMotorPosKFull, dcMotorPosCyFull, dcMotorJ0, dcMotorB0, dcMotorE0, dcMotorR0, dcMotorL0,
      posFullCertA_apply] <;>
    norm_num

/-- The worst-case `K_s` vertex gain `11809 / 68750 ≈ 0.171767` strictly exceeds `0.17`. -/
theorem lt_dcMotorPosKFull_worst_gain : (17 / 100 : ℝ) < 11809 / 68750 := by norm_num

/-- Certified `ℒ_∞` gain lower bound `11809 / 68750 > 0.17` at the worst-case vertex of `K_s`. -/
theorem dcMotorPosKFull_worst_linftyIncrGainRel_ge :
    ENNReal.ofReal (11809 / 68750) ≤
      linftyIncrGainRel (openStateSpaceRel (fun x ↦ dcMotorPosKFullWorstA *ᵥ x)
        dcMotorPosBw dcMotorPosCz) := by
  let rates : Fin 4 → ℝ := ![0, 1, 2, 4]
  let us : Fin 4 → Fin 1 → ℝ :=
    ![fun _ ↦ 1, fun _ ↦ -(33984 / 240625), fun _ ↦ -(11168 / 21875), fun _ ↦ -(15193 / 240625)]
  let vs : Fin 4 → Fin 3 → ℝ :=
    ![![11809 / 68750, 0, -(49 / 25)],
      ![-(37436 / 103125), 37436 / 103125, 479276 / 103125],
      ![6909 / 34375, -(13818 / 34375), -(104888 / 34375)],
      ![-(2009 / 206250), 4018 / 103125, 37513 / 103125]]
  refine linftyIncrGainRel_ge_of_expSum dcMotorPosKFullWorstA dcMotorPosBw dcMotorPosCz
    rates vs us (by simp [rates]) (fun k hk ↦ by fin_cases k <;> simp_all [rates])
    (fun k ↦ ?_) ?_ (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_ (11809 / 68750) ?_
  · fin_cases k <;> ext i <;> fin_cases i <;>
      simp only [rates, us, vs, dcMotorPosKFullWorstA_eq, posFullCertA_apply, dcMotorPosBw,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.of_apply] <;>
      norm_num
  · ext i; fin_cases i <;> simp [vs, Fin.sum_univ_four] <;> norm_num
  · have h1 : Real.exp (-(1 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : Real.exp (-(2 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : Real.exp (-(4 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [expSum, Fin.sum_univ_four, rates, us, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, neg_zero, zero_mul, Real.exp_zero, one_mul]
    linarith
  · have h1 : 0 < Real.exp (-(1 : ℝ) * t) := Real.exp_pos _
    have h2 : 0 < Real.exp (-(2 : ℝ) * t) := Real.exp_pos _
    have h3 : 0 < Real.exp (-(4 : ℝ) * t) := Real.exp_pos _
    simp only [expSum, Fin.sum_univ_four, rates, us, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, neg_zero, zero_mul, Real.exp_zero, one_mul]
    linarith
  · simp [expSum, Fin.sum_univ_four, us]; norm_num
  · simp [dcMotorPosCz, vs, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num

end DCMotorPosition


end
end Papers.arxiv_2207_04334
