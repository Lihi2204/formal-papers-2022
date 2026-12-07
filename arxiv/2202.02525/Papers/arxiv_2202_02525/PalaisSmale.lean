module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to a
   generalized self-dual Chern-Simons equation on finite graphs", arXiv:2202.02525v3,
   https://arxiv.org/abs/2202.02525v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02525.VariationalFunctional
public import PaperLib.Analysis.Variational.Ekeland

/-!
# Palais–Smale Condition for $I_\lambda$ (Lemma 3.6) and Large-Constant Energy Decay

This module verifies the global Palais–Smale condition (`TauCeti.IsPalaisSmale`) for the
variational energy functional `energyFunctionalH1 G w μ u₀ N lam` on `GraphSobolevSpace G w μ`
(Lemma 3.6, `\label{p}`, `main.tex:342-422`), together with the large negative-constant decay
estimate `\eqref{ss}` (`main.tex:426-431`) used in the mountain pass argument:

- **Elementary polynomial & discrete Hölder bounds**: `csNonlinearity_add_sixth_bound`,
  `pow_five_mul_le_young_six`, and `graphIntegral_pow_five_mul_le`.
- **Lemma 3.6 (`\label{p}`)**: `palaisSmale_energyFunctionalH1`, proving
  `TauCeti.IsPalaisSmale (energyFunctionalH1 G w μ u₀ N lam)` whenever `lam > 0` and `N > 0`.
- **Large negative-constant energy decay (`\eqref{ss}`)**: `energyFunctionalH1_sub_const_le` and
  `exists_sub_const_energyFunctionalH1_lt`.

## Main declarations

- `constOneSobolev`
- `palaisSmale_energyFunctionalH1`
- `energyFunctionalH1_sub_const_le`, `exists_sub_const_energyFunctionalH1_lt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02525v3`):
- Section 3, Lemma 3.6 (`\label{p}`, `main.tex:342-422`): `palaisSmale_energyFunctionalH1`
- Section 3, `\eqref{ss}` (`main.tex:426-431`):
  `energyFunctionalH1_sub_const_le`, `exists_sub_const_energyFunctionalH1_lt`
-/

@[expose] public section

open Finset Filter Topology

namespace Papers.arxiv_2202_02525

/-! ### 1. Constant Function in $W^{1,2}(V)$ and Elementary Estimates -/

section Helpers

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

/-- The constant function `1` in `GraphSobolevSpace G w μ`. -/
def constOneSobolev (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) :
    GraphSobolevSpace G w μ :=
  ⟨fun _ ↦ 1⟩

@[simp] theorem constOneSobolev_toFun (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (x : V) :
    (constOneSobolev G w μ).toFun x = 1 := rfl

/-- Norm of `constOneSobolev G w μ` in `GraphSobolevSpace G w μ` equals `√(Vol(V))`. -/
theorem norm_constOneSobolev [hG : Fact (IsPositiveWeightedGraph G w μ)] :
    ‖constOneSobolev G w μ‖ = Real.sqrt (graphVol μ) := by
  classical
  rw [GraphSobolevSpace.norm_eq_sobolevNorm, sobolevNorm_def]
  congr 1
  simp only [graphIntegral_def, gradNorm_sq hG.out, carreDuChamp_def, constOneSobolev_toFun,
    graphVol_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hzero :
      (∑ y : V, if decide (G.Adj x y) = true then w x y * (1 - 1 : ℝ) * (1 - 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs <;> ring
  rw [hzero]
  ring

private lemma poly_five_abs_le {a : ℝ} (ha : 0 < a) :
    |-5 * a ^ 5 + 10 * a ^ 4 - 10 * a ^ 3 + 5 * a ^ 2 - a| ≤ 36 * (a ^ 5 + 1) := by
  have h1 : |-5 * a ^ 5 + 10 * a ^ 4 - 10 * a ^ 3 + 5 * a ^ 2 - a| ≤
      5 * a ^ 5 + 10 * a ^ 4 + 10 * a ^ 3 + 5 * a ^ 2 + a := by
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg ha.le 2, pow_nonneg ha.le 3,
      pow_nonneg ha.le 4, pow_nonneg ha.le 5]
  have h2 : 5 * a ^ 5 + 10 * a ^ 4 + 10 * a ^ 3 + 5 * a ^ 2 + a ≤ 36 * (a ^ 5 + 1) := by
    rcases le_or_gt a 1 with ha1 | ha1
    · have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
      have ha3 : a ^ 3 ≤ 1 := pow_le_one₀ ha.le ha1
      have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ ha.le ha1
      have ha5 : a ^ 5 ≤ 1 := pow_le_one₀ ha.le ha1
      have ha5_nn : 0 ≤ a ^ 5 := pow_nonneg ha.le 5
      linarith
    · have ha2 : a ≤ a ^ 2 := by nlinarith
      have ha3 : a ^ 2 ≤ a ^ 3 := by nlinarith
      have ha4 : a ^ 3 ≤ a ^ 4 := by nlinarith
      have ha5 : a ^ 4 ≤ a ^ 5 := by nlinarith
      have h1_le : 1 ≤ a ^ 5 := by linarith
      linarith
  exact h1.trans h2

private lemma csNonlinearity_add_sixth_bound (y : ℝ) :
    (1 / 6 : ℝ) * (Real.exp y - 1) ^ 6 - 1 / 6 ≤ csNonlinearity y := by
  rw [csNonlinearity_def]
  set t : ℝ := Real.exp y - 1
  have hexp : Real.exp y = t + 1 := by ring
  rw [hexp]
  have hid : 6 * ((t + 1) * t ^ 5 - ((1 / 6 : ℝ) * t ^ 6 - 1 / 6)) =
      (t + 1) ^ 2 * ((2 * t ^ 2 - t) ^ 2 + t ^ 4 + t ^ 2 + (t - 1) ^ 2) := by
    ring
  have hpos : 0 ≤ (t + 1) ^ 2 * ((2 * t ^ 2 - t) ^ 2 + t ^ 4 + t ^ 2 + (t - 1) ^ 2) := by
    positivity
  linarith

private lemma add_pow_six_le (a b : ℝ) : (a + b) ^ 6 ≤ 64 * (a ^ 6 + b ^ 6) := by
  have ha6 : 0 ≤ a ^ 6 := (even_two.mul_right 3).pow_nonneg a
  have hb6 : 0 ≤ b ^ 6 := (even_two.mul_right 3).pow_nonneg b
  have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h1 : (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 := by ring
  rw [h1]
  have h2 : ((a + b) ^ 2) ^ 3 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg _) hsq 3
  have h3 : (a ^ 2 + b ^ 2) ^ 3 ≤ 8 * (a ^ 6 + b ^ 6) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), mul_nonneg (sq_nonneg a) (sq_nonneg b),
      sq_nonneg (a ^ 2 + b ^ 2)]
  nlinarith

private lemma pow_five_mul_le_young_six {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 5 * b ≤ (5 / 6 : ℝ) * a ^ 6 + (1 / 6 : ℝ) * b ^ 6 := by
  have hid : 5 * a ^ 6 + b ^ 6 - 6 * (a ^ 5 * b) =
      (a - b) ^ 2 * (5 * a ^ 4 + 4 * a ^ 3 * b + 3 * a ^ 2 * b ^ 2 +
        2 * a * b ^ 3 + b ^ 4) := by
    ring
  have hpos : 0 ≤ (a - b) ^ 2 * (5 * a ^ 4 + 4 * a ^ 3 * b + 3 * a ^ 2 * b ^ 2 +
      2 * a * b ^ 3 + b ^ 4) := by
    positivity
  linarith

private lemma eq_zero_of_pow_six_eq_zero {x : ℝ} (hx : x ^ 6 = 0) : x = 0 := by
  by_contra hne
  exact pow_ne_zero 6 hne hx

private lemma graphIntegral_pow_five_mul_le (hG : IsPositiveWeightedGraph G w μ)
    {a b : V → ℝ} (ha : ∀ x : V, 0 ≤ a x) (hb : ∀ x : V, 0 ≤ b x) :
    graphIntegral μ (fun x ↦ a x ^ 5 * b x) ≤
      (graphIntegral μ (fun x ↦ a x ^ 6)) ^ (5 / 6 : ℝ) * lpNorm μ 6 b := by
  let Ia : ℝ := graphIntegral μ (fun x ↦ a x ^ 6)
  let Ib : ℝ := graphIntegral μ (fun x ↦ b x ^ 6)
  have hIa0 : 0 ≤ Ia := graphIntegral_nonneg hG fun x ↦ pow_nonneg (ha x) 6
  have hIb0 : 0 ≤ Ib := graphIntegral_nonneg hG fun x ↦ pow_nonneg (hb x) 6
  have hlp_eq : lpNorm μ 6 b = Ib ^ (1 / 6 : ℝ) := by
    rw [lpNorm_def]
    congr 1
    simp only [graphIntegral_def, Ib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_of_nonneg (hb x)]
    norm_cast
  rw [hlp_eq]
  rcases hIa0.eq_or_lt with hIa_zero | hIa_pos
  · have hzero : ∀ x : V, a x = 0 := by
      intro x
      have hle : μ x * a x ^ 6 ≤ Ia := by
        rw [show Ia = graphIntegral μ (fun z ↦ a z ^ 6) from rfl, graphIntegral_def]
        exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hG.2.2.2 z).le (pow_nonneg (ha z) 6))
          (Finset.mem_univ x)
      have hnonneg : 0 ≤ μ x * a x ^ 6 := mul_nonneg (hG.2.2.2 x).le (pow_nonneg (ha x) 6)
      have hmul0 : μ x * a x ^ 6 = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with hμx | hax
      · exact absurd hμx (hG.2.2.2 x).ne'
      · exact eq_zero_of_pow_six_eq_zero hax
    have hint0 : graphIntegral μ (fun x ↦ a x ^ 5 * b x) = 0 := by
      simp [graphIntegral_def, hzero]
    rw [hint0]
    exact mul_nonneg (Real.rpow_nonneg hIa0 _) (Real.rpow_nonneg hIb0 _)
  · rcases hIb0.eq_or_lt with hIb_zero | hIb_pos
    · have hzero : ∀ x : V, b x = 0 := by
        intro x
        have hle : μ x * b x ^ 6 ≤ Ib := by
          rw [show Ib = graphIntegral μ (fun z ↦ b z ^ 6) from rfl, graphIntegral_def]
          exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hG.2.2.2 z).le (pow_nonneg (hb z) 6))
            (Finset.mem_univ x)
        have hnonneg : 0 ≤ μ x * b x ^ 6 := mul_nonneg (hG.2.2.2 x).le (pow_nonneg (hb x) 6)
        have hmul0 : μ x * b x ^ 6 = 0 := by linarith
        rcases mul_eq_zero.mp hmul0 with hμx | hbx
        · exact absurd hμx (hG.2.2.2 x).ne'
        · exact eq_zero_of_pow_six_eq_zero hbx
      have hint0 : graphIntegral μ (fun x ↦ a x ^ 5 * b x) = 0 := by
        simp [graphIntegral_def, hzero]
      rw [hint0]
      exact mul_nonneg (Real.rpow_nonneg hIa0 _) (Real.rpow_nonneg hIb0 _)
    · let A : ℝ := Ia ^ (1 / 6 : ℝ)
      let B : ℝ := Ib ^ (1 / 6 : ℝ)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hIa_pos _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hIb_pos _
      have hA6 : A ^ 6 = Ia := by
        dsimp only [A]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hIa0]
        norm_num
      have hA5 : A ^ 5 = Ia ^ (5 / 6 : ℝ) := by
        dsimp only [A]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hIa0]
        norm_num
      have hB6 : B ^ 6 = Ib := by
        dsimp only [B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hIb0]
        norm_num
      have hpt : ∀ x : V, a x ^ 5 * b x ≤
          (5 / 6 : ℝ) * (B / A) * a x ^ 6 + (1 / 6 : ℝ) * (A ^ 5 / B ^ 5) * b x ^ 6 := by
        intro x
        have hy := pow_five_mul_le_young_six
          (div_nonneg (ha x) hA_pos.le) (div_nonneg (hb x) hB_pos.le)
        rw [div_pow, div_pow, div_pow] at hy
        have hmul := mul_le_mul_of_nonneg_left hy (mul_nonneg (pow_nonneg hA_pos.le 5) hB_pos.le)
        have h1 : A ^ 5 * B * (a x ^ 5 / A ^ 5 * (b x / B)) = a x ^ 5 * b x := by
          field_simp
        have h2 : A ^ 5 * B * (5 / 6 * (a x ^ 6 / A ^ 6) + 1 / 6 * (b x ^ 6 / B ^ 6)) =
            5 / 6 * (B / A) * a x ^ 6 + 1 / 6 * (A ^ 5 / B ^ 5) * b x ^ 6 := by
          field_simp
        linarith
      have hsum : graphIntegral μ (fun x ↦ a x ^ 5 * b x) ≤
          (5 / 6 : ℝ) * (B / A) * Ia + (1 / 6 : ℝ) * (A ^ 5 / B ^ 5) * Ib := by
        have hle : graphIntegral μ (fun x ↦ a x ^ 5 * b x) ≤
            graphIntegral μ (fun x ↦
              (5 / 6 : ℝ) * (B / A) * a x ^ 6 + (1 / 6 : ℝ) * (A ^ 5 / B ^ 5) * b x ^ 6) := by
          simp only [graphIntegral_def]
          exact Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hpt x) (hG.2.2.2 x).le
        have hrhs : graphIntegral μ (fun x ↦
              (5 / 6 : ℝ) * (B / A) * a x ^ 6 + (1 / 6 : ℝ) * (A ^ 5 / B ^ 5) * b x ^ 6) =
            (5 / 6 : ℝ) * (B / A) * Ia + (1 / 6 : ℝ) * (A ^ 5 / B ^ 5) * Ib := by
          simp only [graphIntegral_def, Ia, Ib, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        linarith
      rw [← hA6, ← hB6] at hsum
      have hid : (5 / 6 : ℝ) * (B / A) * A ^ 6 + (1 / 6 : ℝ) * (A ^ 5 / B ^ 5) * B ^ 6 =
          A ^ 5 * B := by
        field_simp
        ring
      rw [hid, hA5] at hsum
      exact hsum

private lemma tendsto_abs_bdd {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |f n| ≤ M := by
  have h1 : ∀ᶠ n in atTop, |f n - a| < 1 := by
    have hball := hf.eventually (Metric.ball_mem_nhds a zero_lt_one)
    filter_upwards [hball] with n hn
    rwa [Real.dist_eq] at hn
  rw [Filter.eventually_atTop] at h1
  obtain ⟨N₀, hN₀⟩ := h1
  have hne : (Finset.range (N₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
  let Mpre : ℝ := (Finset.range (N₀ + 1)).sup' hne (fun n ↦ |f n|)
  refine ⟨max (|a| + 1) Mpre, le_trans (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  rcases le_or_gt N₀ n with hn | hn
  · have hlt : |f n - a| < 1 := hN₀ n hn
    have htri : |f n| ≤ |f n - a| + |a| := by
      simpa using abs_add_le (f n - a) a
    exact (by linarith : |f n| ≤ |a| + 1).trans (le_max_left _ _)
  · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.le_sup' (fun k ↦ |f k|) hmem).trans (le_max_right _ _)

private lemma graphIntegral_abs_le_sqrt_mul (hG : IsPositiveWeightedGraph G w μ) (u : V → ℝ) :
    graphIntegral μ (fun x ↦ |u x|) ≤
      Real.sqrt (graphVol μ) * Real.sqrt (graphIntegral μ (fun x ↦ u x ^ 2)) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : V ↦ Real.sqrt (μ x)) (fun x : V ↦ Real.sqrt (μ x) * |u x|)
  have hleft : (∑ x : V, Real.sqrt (μ x) * (Real.sqrt (μ x) * |u x|)) ^ 2 =
      graphIntegral μ (fun x ↦ |u x|) ^ 2 := by
    rw [graphIntegral_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hG.2.2.2 x).le]
  have hr1 : ∑ x : V, Real.sqrt (μ x) ^ 2 = graphVol μ := by
    rw [graphVol_def]
    refine Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (hG.2.2.2 x).le
  have hr2 : ∑ x : V, (Real.sqrt (μ x) * |u x|) ^ 2 = graphIntegral μ (fun x ↦ u x ^ 2) := by
    rw [graphIntegral_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hG.2.2.2 x).le, sq_abs]
  rw [hleft, hr1, hr2] at h1
  have hvol_nn : 0 ≤ graphVol μ := (graphVol_pos hG).le
  have hu_nn : 0 ≤ graphIntegral μ (fun x ↦ u x ^ 2) :=
    graphIntegral_nonneg hG fun x ↦ sq_nonneg _
  have hsq : graphIntegral μ (fun x ↦ |u x|) ^ 2 ≤
      (Real.sqrt (graphVol μ) * Real.sqrt (graphIntegral μ (fun x ↦ u x ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hvol_nn, Real.sq_sqrt hu_nn]
    exact h1
  have hl_nn : 0 ≤ graphIntegral μ (fun x ↦ |u x|) :=
    graphIntegral_nonneg hG fun x ↦ abs_nonneg _
  have hr_nn : 0 ≤ Real.sqrt (graphVol μ) * Real.sqrt (graphIntegral μ (fun x ↦ u x ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

end Helpers

/-! ### 2. Palais–Smale Condition for $I_\lambda$ (Lemma 3.6, `\label{p}`) -/

section PalaisSmale

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

/-- **Lemma 3.6 (`\label{p}`, `main.tex:342-422`) — Palais–Smale Condition for $I_\lambda$.**
For `lam > 0` and `N > 0` on a connected positive-weighted finite graph, the functional
`energyFunctionalH1 G w μ u₀ N lam` satisfies the global Palais–Smale condition
`TauCeti.IsPalaisSmale` on `GraphSobolevSpace G w μ`. -/
theorem palaisSmale_energyFunctionalH1 [hG : Fact (IsPositiveWeightedGraph G w μ)]
    (u₀ : V → ℝ) {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.IsPalaisSmale (energyFunctionalH1 G w μ u₀ N lam) := by
  rw [TauCeti.isPalaisSmale_iff]
  intro α
  rw [TauCeti.isPalaisSmaleAt_iff]
  intro v hv_ps
  obtain ⟨hv_val, hv_df⟩ := TauCeti.isPalaisSmaleSeqAt_iff.mp hv_ps
  obtain ⟨M_I, hM_I_nn, hM_I⟩ := tendsto_abs_bdd hv_val
  obtain ⟨M_df, hM_df_nn, hM_df⟩ := tendsto_abs_bdd hv_df
  have hvol_pos : 0 < graphVol μ := graphVol_pos hG.out
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h4piN_pos : 0 < 4 * Real.pi * N := by positivity
  -- Step 1: Test I'_λ(v_n) at φ = 1 to bound ∫ (e^{u₀ + v_n} - 1)^6 dμ and ∫ e^{6(u₀ + v_n)} dμ
  let φ₁ : GraphSobolevSpace G w μ := constOneSobolev G w μ
  have hφ₁_norm : ‖φ₁‖ = Real.sqrt (graphVol μ) := norm_constOneSobolev
  have hdf_one : ∀ n : ℕ,
      fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n) φ₁ =
        lam * graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + (v n).toFun x)) +
          4 * Real.pi * N := by
    intro n
    rw [fderiv_energyFunctionalH1_apply]
    have hcarre : carreDuChamp G w μ (v n).toFun φ₁.toFun = 0 := by
      ext x
      simp [carreDuChamp_def, φ₁]
    have hlin : (4 * Real.pi * N / graphVol μ) * graphIntegral μ φ₁.toFun = 4 * Real.pi * N := by
      have h1 : graphIntegral μ φ₁.toFun = graphVol μ := by
        have hfun : φ₁.toFun = fun _ : V ↦ (1 : ℝ) := rfl
        rw [hfun, graphIntegral_const, one_mul]
      rw [h1]
      field_simp
    have hint1 : graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + (v n).toFun x) * φ₁.toFun x) =
        graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + (v n).toFun x)) := by
      simp [φ₁]
    rw [hcarre, hint1, hlin]
    simp [graphIntegral_def]
  have hF_le : ∀ n : ℕ,
      lam * graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + (v n).toFun x)) + 4 * Real.pi * N ≤
        M_df * Real.sqrt (graphVol μ) := by
    intro n
    have h1 : |fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n) φ₁| ≤
        ‖fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n)‖ * ‖φ₁‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n)‖ ≤ M_df := by
      simpa using hM_df n
    have h3 : ‖fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n)‖ * ‖φ₁‖ ≤
        M_df * Real.sqrt (graphVol μ) := by
      rw [hφ₁_norm]
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have h4 := (abs_le.mp (h1.trans h3)).2
    linarith [hdf_one n]
  let C₁ : ℝ := 6 * ((M_df * Real.sqrt (graphVol μ) - 4 * Real.pi * N) / lam +
      (1 / 6 : ℝ) * graphVol μ)
  have hsixth_le : ∀ n : ℕ,
      graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6) ≤ C₁ := by
    intro n
    have hlow : (1 / 6 : ℝ) *
        graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6) -
        (1 / 6 : ℝ) * graphVol μ ≤
        graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + (v n).toFun x)) := by
      have hsum : graphIntegral μ (fun x ↦
            (1 / 6 : ℝ) * (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6 - 1 / 6) ≤
          graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + (v n).toFun x)) := by
        simp only [graphIntegral_def]
        exact Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (csNonlinearity_add_sixth_bound _) (hG.out.2.2.2 x).le
      have hid : graphIntegral μ (fun x ↦
            (1 / 6 : ℝ) * (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6 - 1 / 6) =
          (1 / 6 : ℝ) * graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6) -
            (1 / 6 : ℝ) * graphVol μ := by
        simp only [graphIntegral_def, graphVol_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    have hdiv : graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + (v n).toFun x)) ≤
        (M_df * Real.sqrt (graphVol μ) - 4 * Real.pi * N) / lam := by
      rw [le_div_iff₀ hlam]
      linarith [hF_le n]
    dsimp only [C₁]
    linarith
  have hC₁_nn : 0 ≤ C₁ :=
    (graphIntegral_nonneg hG.out fun _ ↦ (even_two.mul_right 3).pow_nonneg _).trans (hsixth_le 0)
  let C₂ : ℝ := 64 * (C₁ + graphVol μ)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hexp6_le : ∀ n : ℕ,
      graphIntegral μ (fun x ↦ Real.exp (u₀ x + (v n).toFun x) ^ 6) ≤ C₂ := by
    intro n
    have hsum : graphIntegral μ (fun x ↦ Real.exp (u₀ x + (v n).toFun x) ^ 6) ≤
        64 * (graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6) +
          graphVol μ) := by
      have hle : graphIntegral μ (fun x ↦ Real.exp (u₀ x + (v n).toFun x) ^ 6) ≤
          graphIntegral μ (fun x ↦
            64 * ((Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6 + 1 ^ 6)) := by
        simp only [graphIntegral_def]
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hG.out.2.2.2 x).le
        have h := add_pow_six_le (Real.exp (u₀ x + (v n).toFun x) - 1) 1
        simpa [sub_add_cancel] using h
      have hid : graphIntegral μ (fun x ↦
            64 * ((Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6 + 1 ^ 6)) =
          64 * (graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6) +
            graphVol μ) := by
        simp only [graphIntegral_def, graphVol_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    dsimp only [C₂]
    linarith [hsixth_le n]
  -- Step 2: Mean decomposition v_n = v'_n + c_n and upper bound on c_n
  let c : ℕ → ℝ := fun n ↦ graphIntegral μ (v n).toFun / graphVol μ
  let v' : ℕ → GraphSobolevSpace G w μ := fun n ↦ ⟨fun x ↦ (v n).toFun x - c n⟩
  have hv'_int0 : ∀ n : ℕ, graphIntegral μ (v' n).toFun = 0 := by
    intro n
    have heq : (v' n).toFun = (v n).toFun - fun _ ↦ c n := rfl
    rw [heq, graphIntegral_sub, graphIntegral_const]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hvol_pos.ne', sub_self]
  have hgrad_eq : ∀ n : ℕ,
      graphIntegral μ (fun x ↦ gradNorm G w μ (v n).toFun x ^ 2) =
        graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) := by
    intro n
    classical
    simp only [graphIntegral_def, gradNorm_sq hG.out, carreDuChamp_def, Finset.sum_filter,
      decide_eq_true_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsum :
        (∑ y : V, if G.Adj x y then
            w x y * ((v n).toFun y - (v n).toFun x) * ((v n).toFun y - (v n).toFun x)
          else 0) =
          ∑ y : V, if G.Adj x y then
            w x y * ((v' n).toFun y - (v' n).toFun x) * ((v' n).toFun y - (v' n).toFun x)
          else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hadj : G.Adj x y
      · simp only [hadj, ↓reduceIte, v']
        ring
      · simp [hadj]
    rw [hsum]
  have hI_decomp : ∀ n : ℕ,
      energyFunctionalH1 G w μ u₀ N lam (v n) =
        (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) +
          (lam / 6 : ℝ) * graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6) +
          4 * Real.pi * N * c n := by
    intro n
    rw [energyFunctionalH1_def, energyFunctional_def, hgrad_eq n]
    have hlin : (4 * Real.pi * N / graphVol μ) * graphIntegral μ (v n).toFun =
        4 * Real.pi * N * c n := by
      dsimp only [c]
      field_simp
    rw [hlin]
  let C_above : ℝ := M_I / (4 * Real.pi * N)
  have hc_above : ∀ n : ℕ, c n ≤ C_above := by
    intro n
    have hgrad_nn : 0 ≤ (1 / 2 : ℝ) *
        graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) :=
      mul_nonneg (by positivity) (graphIntegral_nonneg hG.out fun _ ↦ sq_nonneg _)
    have hnonlin_nn : 0 ≤ (lam / 6 : ℝ) *
        graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6) :=
      mul_nonneg (by positivity)
        (graphIntegral_nonneg hG.out fun _ ↦ (even_two.mul_right 3).pow_nonneg _)
    have hI_up : energyFunctionalH1 G w μ u₀ N lam (v n) ≤ M_I := (abs_le.mp (hM_I n)).2
    have hmul : 4 * Real.pi * N * c n ≤ M_I := by linarith [hI_decomp n]
    dsimp only [C_above]
    rwa [le_div_iff₀' h4piN_pos]
  -- Step 3: Bound ‖∇ v'_n‖₂ using Poincaré, L^6 Sobolev embedding, and I'_λ(v_n)(v'_n)
  obtain ⟨Cp, hCp_pos, hpoin⟩ := poincare_inequality hG.out
  obtain ⟨Clp6, hClp6_pos, hlp6⟩ := lpNorm_le_gradNorm hG.out (p := 6) (by norm_num)
  have hV_ne : Nonempty V := hG.out.1.nonempty
  obtain ⟨x_u0, _, hx_u0⟩ := Finset.exists_max_image Finset.univ u₀ Finset.univ_nonempty
  let M_exp6 : ℝ := Real.exp (6 * (u₀ x_u0 + C_above))
  have hM_exp6_pos : 0 < M_exp6 := Real.exp_pos _
  let K_grad : ℝ := M_df * Real.sqrt (1 + Cp) +
      lam * M_exp6 * Real.sqrt (graphVol μ) * Real.sqrt Cp +
      36 * lam * (C₂ ^ (5 / 6 : ℝ) * Clp6 + Real.sqrt (graphVol μ) * Real.sqrt Cp)
  have hK_grad_nn : 0 ≤ K_grad := by
    have h1 := Real.sqrt_nonneg (1 + Cp)
    have h2 := Real.sqrt_nonneg (graphVol μ)
    have h3 := Real.sqrt_nonneg Cp
    have h4 := Real.rpow_nonneg hC₂_nn (5 / 6 : ℝ)
    positivity
  have hgrad_bound : ∀ n : ℕ,
      Real.sqrt (graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2)) ≤ K_grad := by
    intro n
    set Gnorm : ℝ := Real.sqrt (graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2))
    have hGint_nn : 0 ≤ graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) :=
      graphIntegral_nonneg hG.out fun _ ↦ sq_nonneg _
    have hGnorm_nn : 0 ≤ Gnorm := Real.sqrt_nonneg _
    have hGnorm_sq : Gnorm ^ 2 =
        graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) :=
      Real.sq_sqrt hGint_nn
    have hv'_norm_le : ‖v' n‖ ≤ Real.sqrt (1 + Cp) * Gnorm := by
      rw [GraphSobolevSpace.norm_eq_sobolevNorm, sobolevNorm_def]
      have hsplit : graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2 +
            (v' n).toFun x ^ 2) =
          graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) +
            graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2) := by
        simp only [graphIntegral_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      have hpoin_n : graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2) ≤ Cp * Gnorm ^ 2 := by
        rw [hGnorm_sq]
        exact hpoin (v' n).toFun (hv'_int0 n)
      have htot : graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2 +
            (v' n).toFun x ^ 2) ≤ (1 + Cp) * Gnorm ^ 2 := by
        rw [hsplit, ← hGnorm_sq]
        linarith
      have hsqrt := Real.sqrt_le_sqrt htot
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hGnorm_nn] at hsqrt
      exact hsqrt
    have hdf_upper : |fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n) (v' n)| ≤
        M_df * Real.sqrt (1 + Cp) * Gnorm := by
      have h1 : |fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n) (v' n)| ≤
          ‖fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n)‖ * ‖v' n‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n)‖ ≤ M_df := by
        simpa using hM_df n
      have h3 : ‖fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n)‖ * ‖v' n‖ ≤
          M_df * (Real.sqrt (1 + Cp) * Gnorm) :=
        mul_le_mul h2 hv'_norm_le (norm_nonneg _) hM_df_nn
      linarith
    have hdf_eq : fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n) (v' n) =
        Gnorm ^ 2 + lam * graphIntegral μ (fun x ↦
          csNonlinearity (u₀ x + (v n).toFun x) * (v' n).toFun x) := by
      rw [fderiv_energyFunctionalH1_apply, hv'_int0 n, mul_zero, add_zero]
      congr 1
      rw [hGnorm_sq]
      classical
      simp only [graphIntegral_def, gradNorm_sq hG.out, carreDuChamp_def, Finset.sum_filter,
        decide_eq_true_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsum :
          (∑ y : V, if G.Adj x y then
              w x y * ((v n).toFun y - (v n).toFun x) * ((v' n).toFun y - (v' n).toFun x)
            else 0) =
            ∑ y : V, if G.Adj x y then
              w x y * ((v' n).toFun y - (v' n).toFun x) * ((v' n).toFun y - (v' n).toFun x)
            else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hadj : G.Adj x y
        · simp only [hadj, ↓reduceIte, v']
          ring
        · simp [hadj]
      rw [hsum]
    have hmono_nn : 0 ≤ lam * graphIntegral μ (fun x ↦
        Real.exp (6 * (u₀ x + c n)) * (Real.exp (6 * (v' n).toFun x) - 1) *
          (v' n).toFun x) := by
      refine mul_nonneg hlam.le (graphIntegral_nonneg hG.out fun x ↦ ?_)
      have hexp_pos : 0 ≤ Real.exp (6 * (u₀ x + c n)) := (Real.exp_pos _).le
      have hprod_nn : 0 ≤ (Real.exp (6 * (v' n).toFun x) - 1) * (v' n).toFun x := by
        by_cases hy : 0 ≤ (v' n).toFun x
        · have h1 : 1 ≤ Real.exp (6 * (v' n).toFun x) := Real.one_le_exp (by linarith)
          exact mul_nonneg (by linarith) hy
        · push Not at hy
          have h1 : Real.exp (6 * (v' n).toFun x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hy.le
      rw [mul_assoc]
      exact mul_nonneg hexp_pos hprod_nn
    have hsplit_nonlin :
        graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + (v n).toFun x) * (v' n).toFun x) =
          graphIntegral μ (fun x ↦
            Real.exp (6 * (u₀ x + c n)) * (Real.exp (6 * (v' n).toFun x) - 1) *
              (v' n).toFun x) +
          graphIntegral μ (fun x ↦ Real.exp (6 * (u₀ x + c n)) * (v' n).toFun x) +
          graphIntegral μ (fun x ↦
            (-5 * Real.exp (u₀ x + (v n).toFun x) ^ 5 +
              10 * Real.exp (u₀ x + (v n).toFun x) ^ 4 -
              10 * Real.exp (u₀ x + (v n).toFun x) ^ 3 +
              5 * Real.exp (u₀ x + (v n).toFun x) ^ 2 -
              Real.exp (u₀ x + (v n).toFun x)) * (v' n).toFun x) := by
      simp only [graphIntegral_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hexp6 : Real.exp (u₀ x + (v n).toFun x) ^ 6 =
          Real.exp (6 * (u₀ x + c n)) * Real.exp (6 * (v' n).toFun x) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        dsimp only [v']
        ring
      rw [csNonlinearity_def]
      have hpoly : Real.exp (u₀ x + (v n).toFun x) * (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 5 =
          Real.exp (u₀ x + (v n).toFun x) ^ 6 +
            (-5 * Real.exp (u₀ x + (v n).toFun x) ^ 5 +
              10 * Real.exp (u₀ x + (v n).toFun x) ^ 4 -
              10 * Real.exp (u₀ x + (v n).toFun x) ^ 3 +
              5 * Real.exp (u₀ x + (v n).toFun x) ^ 2 -
              Real.exp (u₀ x + (v n).toFun x)) := by
        ring
      rw [hpoly, hexp6]
      ring
    have hv'_abs_bound : graphIntegral μ (fun x ↦ |(v' n).toFun x|) ≤
        Real.sqrt (graphVol μ) * Real.sqrt Cp * Gnorm := by
      have h1 := graphIntegral_abs_le_sqrt_mul hG.out (v' n).toFun
      have h2 : Real.sqrt (graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2)) ≤
          Real.sqrt Cp * Gnorm := by
        have hpoin_n : graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2) ≤ Cp * Gnorm ^ 2 := by
          rw [hGnorm_sq]
          exact hpoin (v' n).toFun (hv'_int0 n)
        have hs := Real.sqrt_le_sqrt hpoin_n
        rwa [Real.sqrt_mul hCp_pos.le, Real.sqrt_sq hGnorm_nn] at hs
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (graphVol μ))
      linarith
    have hterm1 : -graphIntegral μ (fun x ↦ Real.exp (6 * (u₀ x + c n)) * (v' n).toFun x) ≤
        M_exp6 * Real.sqrt (graphVol μ) * Real.sqrt Cp * Gnorm := by
      have hpt : ∀ x : V, -(Real.exp (6 * (u₀ x + c n)) * (v' n).toFun x) ≤
          M_exp6 * |(v' n).toFun x| := by
        intro x
        have hexp_le : Real.exp (6 * (u₀ x + c n)) ≤ M_exp6 := by
          rw [Real.exp_le_exp]
          linarith [hx_u0 x (Finset.mem_univ x), hc_above n]
        have h1 : -(Real.exp (6 * (u₀ x + c n)) * (v' n).toFun x) ≤
            Real.exp (6 * (u₀ x + c n)) * |(v' n).toFun x| := by
          have hneg : -(v' n).toFun x ≤ |(v' n).toFun x| := neg_le_abs _
          have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (6 * (u₀ x + c n))).le
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _))
      have hsum : -graphIntegral μ (fun x ↦ Real.exp (6 * (u₀ x + c n)) * (v' n).toFun x) ≤
          M_exp6 * graphIntegral μ (fun x ↦ |(v' n).toFun x|) := by
        simp only [graphIntegral_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun x _ ↦ by
          have := mul_le_mul_of_nonneg_left (hpt x) (hG.out.2.2.2 x).le
          linarith
      have hmul : M_exp6 * graphIntegral μ (fun x ↦ |(v' n).toFun x|) ≤
          M_exp6 * (Real.sqrt (graphVol μ) * Real.sqrt Cp * Gnorm) :=
        mul_le_mul_of_nonneg_left hv'_abs_bound hM_exp6_pos.le
      linarith
    have hterm2 : -graphIntegral μ (fun x ↦
          (-5 * Real.exp (u₀ x + (v n).toFun x) ^ 5 +
            10 * Real.exp (u₀ x + (v n).toFun x) ^ 4 -
            10 * Real.exp (u₀ x + (v n).toFun x) ^ 3 +
            5 * Real.exp (u₀ x + (v n).toFun x) ^ 2 -
            Real.exp (u₀ x + (v n).toFun x)) * (v' n).toFun x) ≤
        36 * (C₂ ^ (5 / 6 : ℝ) * Clp6 + Real.sqrt (graphVol μ) * Real.sqrt Cp) * Gnorm := by
      have hpt : ∀ x : V, -((-5 * Real.exp (u₀ x + (v n).toFun x) ^ 5 +
            10 * Real.exp (u₀ x + (v n).toFun x) ^ 4 -
            10 * Real.exp (u₀ x + (v n).toFun x) ^ 3 +
            5 * Real.exp (u₀ x + (v n).toFun x) ^ 2 -
            Real.exp (u₀ x + (v n).toFun x)) * (v' n).toFun x) ≤
          36 * (Real.exp (u₀ x + (v n).toFun x) ^ 5 * |(v' n).toFun x| + |(v' n).toFun x|) := by
        intro x
        set a : ℝ := Real.exp (u₀ x + (v n).toFun x)
        have hpoly : |-5 * a ^ 5 + 10 * a ^ 4 - 10 * a ^ 3 + 5 * a ^ 2 - a| ≤
            36 * (a ^ 5 + 1) :=
          poly_five_abs_le (Real.exp_pos _)
        have hmul_abs : -((-5 * a ^ 5 + 10 * a ^ 4 - 10 * a ^ 3 + 5 * a ^ 2 - a) *
              (v' n).toFun x) ≤
            |-5 * a ^ 5 + 10 * a ^ 4 - 10 * a ^ 3 + 5 * a ^ 2 - a| * |(v' n).toFun x| := by
          rw [← abs_mul, neg_mul]
          exact neg_le_abs _
        calc -((-5 * a ^ 5 + 10 * a ^ 4 - 10 * a ^ 3 + 5 * a ^ 2 - a) * (v' n).toFun x)
            ≤ |-5 * a ^ 5 + 10 * a ^ 4 - 10 * a ^ 3 + 5 * a ^ 2 - a| * |(v' n).toFun x| :=
              hmul_abs
          _ ≤ 36 * (a ^ 5 + 1) * |(v' n).toFun x| :=
              mul_le_mul_of_nonneg_right hpoly (abs_nonneg _)
          _ = 36 * (a ^ 5 * |(v' n).toFun x| + |(v' n).toFun x|) := by ring
      have hsum : -graphIntegral μ (fun x ↦
            (-5 * Real.exp (u₀ x + (v n).toFun x) ^ 5 +
              10 * Real.exp (u₀ x + (v n).toFun x) ^ 4 -
              10 * Real.exp (u₀ x + (v n).toFun x) ^ 3 +
              5 * Real.exp (u₀ x + (v n).toFun x) ^ 2 -
              Real.exp (u₀ x + (v n).toFun x)) * (v' n).toFun x) ≤
          36 * (graphIntegral μ (fun x ↦ Real.exp (u₀ x + (v n).toFun x) ^ 5 * |(v' n).toFun x|) +
            graphIntegral μ (fun x ↦ |(v' n).toFun x|)) := by
        simp only [graphIntegral_def, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun x _ ↦ by
          have := mul_le_mul_of_nonneg_left (hpt x) (hG.out.2.2.2 x).le
          linarith
      have hholder :
          graphIntegral μ (fun x ↦ Real.exp (u₀ x + (v n).toFun x) ^ 5 * |(v' n).toFun x|) ≤
            C₂ ^ (5 / 6 : ℝ) * Clp6 * Gnorm := by
        have h1 := graphIntegral_pow_five_mul_le hG.out
          (a := fun x ↦ Real.exp (u₀ x + (v n).toFun x))
          (b := fun x ↦ |(v' n).toFun x|)
          (fun x ↦ (Real.exp_pos (u₀ x + (v n).toFun x)).le)
          (fun x ↦ abs_nonneg ((v' n).toFun x))
        have h2 : (graphIntegral μ (fun x ↦ Real.exp (u₀ x + (v n).toFun x) ^ 6)) ^ (5 / 6 : ℝ) ≤
            C₂ ^ (5 / 6 : ℝ) :=
          Real.rpow_le_rpow (graphIntegral_nonneg hG.out fun x ↦ pow_nonneg (Real.exp_pos _).le 6)
            (hexp6_le n) (by norm_num)
        have h3 : lpNorm μ 6 (fun x ↦ |(v' n).toFun x|) ≤ Clp6 * Gnorm := by
          have hlp := hlp6 (v' n).toFun (hv'_int0 n)
          have heq : lpNorm μ 6 (fun x ↦ |(v' n).toFun x|) = lpNorm μ 6 (v' n).toFun := by
            simp [lpNorm_def]
          rwa [heq]
        have h4 : (graphIntegral μ (fun x ↦ Real.exp (u₀ x + (v n).toFun x) ^ 6)) ^ (5 / 6 : ℝ) *
              lpNorm μ 6 (fun x ↦ |(v' n).toFun x|) ≤
            C₂ ^ (5 / 6 : ℝ) * (Clp6 * Gnorm) :=
          mul_le_mul h2 h3
            (Real.rpow_nonneg
              (graphIntegral_nonneg hG.out fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
            (Real.rpow_nonneg hC₂_nn _)
        linarith
      nlinarith
    have hsq_le : Gnorm ^ 2 ≤ K_grad * Gnorm := by
      have hdf_up : fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) (v n) (v' n) ≤
          M_df * Real.sqrt (1 + Cp) * Gnorm :=
        (abs_le.mp hdf_upper).2
      rw [hdf_eq, hsplit_nonlin] at hdf_up
      have hterm1' : -(lam * graphIntegral μ (fun x ↦
            Real.exp (6 * (u₀ x + c n)) * (v' n).toFun x)) ≤
          lam * M_exp6 * Real.sqrt (graphVol μ) * Real.sqrt Cp * Gnorm := by
        nlinarith [hterm1, hlam]
      have hterm2' : -(lam * graphIntegral μ (fun x ↦
            (-5 * Real.exp (u₀ x + (v n).toFun x) ^ 5 +
              10 * Real.exp (u₀ x + (v n).toFun x) ^ 4 -
              10 * Real.exp (u₀ x + (v n).toFun x) ^ 3 +
              5 * Real.exp (u₀ x + (v n).toFun x) ^ 2 -
              Real.exp (u₀ x + (v n).toFun x)) * (v' n).toFun x)) ≤
          36 * lam * (C₂ ^ (5 / 6 : ℝ) * Clp6 + Real.sqrt (graphVol μ) * Real.sqrt Cp) * Gnorm := by
        nlinarith [hterm2, hlam]
      dsimp only [K_grad]
      linarith
    rcases hGnorm_nn.eq_or_lt with h0 | hpos
    · linarith
    · exact (mul_le_mul_iff_left₀ hpos).mp (by linarith)
  -- Step 4: Lower bound on c_n, uniform norm bound on v_n, and precompactness (Lemma 2.1)
  let C_below : ℝ :=
    (-M_I - (lam / 6 : ℝ) * C₁ - (1 / 2 : ℝ) * K_grad ^ 2) / (4 * Real.pi * N)
  have hc_below : ∀ n : ℕ, C_below ≤ c n := by
    intro n
    have hI_low : -M_I ≤ energyFunctionalH1 G w μ u₀ N lam (v n) := (abs_le.mp (hM_I n)).1
    have hgrad_le : graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) ≤ K_grad ^ 2 := by
      have h1 := hgrad_bound n
      have h2 := Real.sqrt_nonneg (graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2))
      have h3 := pow_le_pow_left₀ h2 h1 2
      rwa [Real.sq_sqrt (graphIntegral_nonneg hG.out fun _ ↦ sq_nonneg _)] at h3
    have hnonlin_le : (lam / 6 : ℝ) *
        graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v n).toFun x) - 1) ^ 6) ≤
        (lam / 6 : ℝ) * C₁ :=
      mul_le_mul_of_nonneg_left (hsixth_le n) (by positivity)
    have hgrad_nn : 0 ≤ graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) :=
      graphIntegral_nonneg hG.out fun _ ↦ sq_nonneg _
    have h4pi : -M_I - (lam / 6 : ℝ) * C₁ - (1 / 2 : ℝ) * K_grad ^ 2 ≤ 4 * Real.pi * N * c n := by
      linarith [hI_decomp n]
    dsimp only [C_below]
    rwa [div_le_iff₀' h4piN_pos]
  let R_c : ℝ := max (|C_above|) (|C_below|)
  let M_tot : ℝ := Real.sqrt ((1 + Cp) * K_grad ^ 2 + R_c ^ 2 * graphVol μ)
  have hbdd : ∀ n : ℕ, ‖v n‖ ≤ M_tot := by
    intro n
    rw [GraphSobolevSpace.norm_eq_sobolevNorm, sobolevNorm_def]
    have hc_abs : |c n| ≤ R_c := by
      rw [abs_le]
      have h1 : -R_c ≤ C_below := by
        have := neg_abs_le C_below
        have := le_max_right (|C_above|) (|C_below|)
        linarith
      have h2 : C_above ≤ R_c :=
        (le_abs_self C_above).trans (le_max_left _ _)
      exact ⟨by linarith [hc_below n], (hc_above n).trans h2⟩
    have hc_sq : c n ^ 2 ≤ R_c ^ 2 := by
      have h1 := abs_le.mp hc_abs
      nlinarith [abs_nonneg (c n)]
    have hgrad_le : graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2) ≤ K_grad ^ 2 := by
      have h1 := hgrad_bound n
      have h2 := Real.sqrt_nonneg (graphIntegral μ (fun x ↦ gradNorm G w μ (v' n).toFun x ^ 2))
      have h3 := pow_le_pow_left₀ h2 h1 2
      rwa [Real.sq_sqrt (graphIntegral_nonneg hG.out fun _ ↦ sq_nonneg _)] at h3
    have hv_sq : graphIntegral μ (fun x ↦ (v n).toFun x ^ 2) =
        graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2) + c n ^ 2 * graphVol μ := by
      have h1 : graphIntegral μ (fun x ↦ (v n).toFun x ^ 2) =
          graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2 + 2 * c n * (v' n).toFun x + c n ^ 2) := by
        simp only [graphIntegral_def]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [v']
        ring
      have h2 : graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2 +
            2 * c n * (v' n).toFun x + c n ^ 2) =
          graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2) +
            (2 * c n) * graphIntegral μ (v' n).toFun + graphIntegral μ (fun _ ↦ c n ^ 2) := by
        simp only [graphIntegral_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, h2, hv'_int0 n, graphIntegral_const]
      ring
    have hv'_sq : graphIntegral μ (fun x ↦ (v' n).toFun x ^ 2) ≤ Cp * K_grad ^ 2 :=
      (hpoin (v' n).toFun (hv'_int0 n)).trans (mul_le_mul_of_nonneg_left hgrad_le hCp_pos.le)
    have htot : graphIntegral μ (fun x ↦ gradNorm G w μ (v n).toFun x ^ 2 + (v n).toFun x ^ 2) ≤
        (1 + Cp) * K_grad ^ 2 + R_c ^ 2 * graphVol μ := by
      have hsplit : graphIntegral μ (fun x ↦
            gradNorm G w μ (v n).toFun x ^ 2 + (v n).toFun x ^ 2) =
          graphIntegral μ (fun x ↦ gradNorm G w μ (v n).toFun x ^ 2) +
            graphIntegral μ (fun x ↦ (v n).toFun x ^ 2) := by
        simp only [graphIntegral_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsplit, hgrad_eq n, hv_sq]
      nlinarith [hvol_pos.le]
    exact Real.sqrt_le_sqrt htot
  exact sobolevSpace_precompact hbdd

end PalaisSmale

/-! ### 3. Large Negative-Constant Energy Decay (`\eqref{ss}`) -/

section EnergyDecay

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

/-- **Equation (`\eqref{ss}`, `main.tex:426-431`)**:
Shifting `v` downward by a constant `c ≥ 0` decreases the energy linearly at rate `4π N c` up to
a uniform constant bound on the nonlinear term. -/
theorem energyFunctionalH1_sub_const_le (hG : IsPositiveWeightedGraph G w μ)
    (u₀ : V → ℝ) (N : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (v : GraphSobolevSpace G w μ) {c : ℝ} (hc : 0 ≤ c) :
    energyFunctionalH1 G w μ u₀ N lam (v - c • constOneSobolev G w μ) -
        energyFunctionalH1 G w μ u₀ N lam v ≤
      (lam / 6 : ℝ) * graphIntegral μ (fun x ↦ (1 + Real.exp (u₀ x + v.toFun x)) ^ 6) -
        4 * Real.pi * N * c := by
  have hvol_pos : 0 < graphVol μ := graphVol_pos hG
  have hgrad_eq :
      graphIntegral μ (fun x ↦
        gradNorm G w μ (v - c • constOneSobolev G w μ).toFun x ^ 2) =
        graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2) := by
    classical
    simp only [graphIntegral_def, gradNorm_sq hG, carreDuChamp_def, Finset.sum_filter,
      decide_eq_true_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsum :
        (∑ y : V, if G.Adj x y then
            w x y * ((v - c • constOneSobolev G w μ).toFun y -
              (v - c • constOneSobolev G w μ).toFun x) *
              ((v - c • constOneSobolev G w μ).toFun y -
                (v - c • constOneSobolev G w μ).toFun x) else 0) =
          ∑ y : V, if G.Adj x y then
            w x y * (v.toFun y - v.toFun x) * (v.toFun y - v.toFun x) else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hadj : G.Adj x y
      · simp only [hadj, ↓reduceIte, GraphSobolevSpace.sub_toFun, GraphSobolevSpace.smul_toFun,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, constOneSobolev_toFun]
        ring
      · simp [hadj]
    rw [hsum]
  have hnonlin_le :
      graphIntegral μ (fun x ↦
        (Real.exp (u₀ x + (v - c • constOneSobolev G w μ).toFun x) - 1) ^ 6) ≤
        graphIntegral μ (fun x ↦ (1 + Real.exp (u₀ x + v.toFun x)) ^ 6) := by
    simp only [graphIntegral_def]
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hG.2.2.2 x).le
    have hval : (v - c • constOneSobolev G w μ).toFun x = v.toFun x - c := by
      simp [GraphSobolevSpace.sub_toFun, GraphSobolevSpace.smul_toFun]
    rw [hval]
    have hexp_pos : 0 < Real.exp (u₀ x + (v.toFun x - c)) := Real.exp_pos _
    have hexp_le : Real.exp (u₀ x + (v.toFun x - c)) ≤ Real.exp (u₀ x + v.toFun x) := by
      rw [Real.exp_le_exp]
      linarith
    have habs : |Real.exp (u₀ x + (v.toFun x - c)) - 1| ≤ 1 + Real.exp (u₀ x + v.toFun x) := by
      rw [abs_le]
      constructor <;> linarith
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 6
    have habs6 : (Real.exp (u₀ x + (v.toFun x - c)) - 1) ^ 6 =
        |Real.exp (u₀ x + (v.toFun x - c)) - 1| ^ 6 := by
      have hsq : (Real.exp (u₀ x + (v.toFun x - c)) - 1) ^ 2 =
          |Real.exp (u₀ x + (v.toFun x - c)) - 1| ^ 2 := (sq_abs _).symm
      calc (Real.exp (u₀ x + (v.toFun x - c)) - 1) ^ 6
          = ((Real.exp (u₀ x + (v.toFun x - c)) - 1) ^ 2) ^ 3 := by ring
        _ = (|Real.exp (u₀ x + (v.toFun x - c)) - 1| ^ 2) ^ 3 := by rw [hsq]
        _ = |Real.exp (u₀ x + (v.toFun x - c)) - 1| ^ 6 := by ring
    linarith
  have hnonlin_v_nn : 0 ≤ (lam / 6 : ℝ) *
      graphIntegral μ (fun x ↦ (Real.exp (u₀ x + v.toFun x) - 1) ^ 6) :=
    mul_nonneg (by positivity)
      (graphIntegral_nonneg hG fun _ ↦ (even_two.mul_right 3).pow_nonneg _)
  have hlin_sub :
      (4 * Real.pi * N / graphVol μ) * graphIntegral μ (v - c • constOneSobolev G w μ).toFun =
        (4 * Real.pi * N / graphVol μ) * graphIntegral μ v.toFun - 4 * Real.pi * N * c := by
    have heq : (v - c • constOneSobolev G w μ).toFun = v.toFun - fun _ ↦ c := by
      ext x
      simp [GraphSobolevSpace.sub_toFun, GraphSobolevSpace.smul_toFun]
    rw [heq, graphIntegral_sub, graphIntegral_const, mul_sub]
    have hcancel : (4 * Real.pi * N / graphVol μ) * (c * graphVol μ) = 4 * Real.pi * N * c := by
      field_simp
    rw [hcancel]
  rw [energyFunctionalH1_def, energyFunctional_def, energyFunctionalH1_def, energyFunctional_def,
    hgrad_eq, hlin_sub]
  nlinarith

/-- For any `R : ℝ` and `N > 0`, `lam > 0`, there exists `c₀ > R` (`c₀ > 0`) such that
`energyFunctionalH1 G w μ u₀ N lam (v - c₀ • constOneSobolev G w μ) ≤
  energyFunctionalH1 G w μ u₀ N lam v - 1`. -/
theorem exists_sub_const_energyFunctionalH1_lt (hG : IsPositiveWeightedGraph G w μ)
    (u₀ : V → ℝ) {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    (v : GraphSobolevSpace G w μ) (R : ℝ) :
    ∃ c₀ : ℝ, R < c₀ ∧ 0 < c₀ ∧
      energyFunctionalH1 G w μ u₀ N lam (v - c₀ • constOneSobolev G w μ) ≤
        energyFunctionalH1 G w μ u₀ N lam v - 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h4piN_pos : 0 < 4 * Real.pi * N := by positivity
  let C13 : ℝ := (lam / 6 : ℝ) * graphIntegral μ (fun x ↦ (1 + Real.exp (u₀ x + v.toFun x)) ^ 6)
  let c₀ : ℝ := max (R + 1) ((C13 + 2) / (4 * Real.pi * N) + 1)
  have hc₀_gt_R : R < c₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hc₀_pos : 0 < c₀ := by
    have hC13_nn : 0 ≤ C13 := by
      dsimp only [C13]
      exact mul_nonneg (by positivity)
        (graphIntegral_nonneg hG fun _ ↦ pow_nonneg (by positivity) 6)
    have h2 : 0 < (C13 + 2) / (4 * Real.pi * N) + 1 := by positivity
    exact h2.trans_le (le_max_right _ _)
  have hdiv_step : (C13 + 1) / (4 * Real.pi * N) ≤ (C13 + 2) / (4 * Real.pi * N) :=
    div_le_div_of_nonneg_right (by linarith) h4piN_pos.le
  have hc₀_ge : (C13 + 1) / (4 * Real.pi * N) ≤ c₀ :=
    (by linarith : (C13 + 1) / (4 * Real.pi * N) ≤ (C13 + 2) / (4 * Real.pi * N) + 1).trans
      (le_max_right _ _)
  have hmul : C13 + 1 ≤ 4 * Real.pi * N * c₀ := by
    rwa [div_le_iff₀' h4piN_pos] at hc₀_ge
  have hdecay := energyFunctionalH1_sub_const_le hG u₀ N hlam v hc₀_pos.le
  refine ⟨c₀, hc₀_gt_R, hc₀_pos, ?_⟩
  dsimp only [C13] at hmul
  linarith

end EnergyDecay

end Papers.arxiv_2202_02525
