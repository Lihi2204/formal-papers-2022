module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rationalized Radical Taylor Bounds and Disk Bounded-Lipschitz Combinators

Provides explicit rationalized Taylor remainder factorizations for $(1 + x)^{-1/2}$ and
$(1 + x)^{-3/2}$ on $|x| \le 3 / 4$ together with a composable algebra `IsDiskBoundLip` of uniform
pointwise bounds and $\ell^1$-Lipschitz constants on the closed disk $u^2 + v^2 \le 4$, used to
establish uniform $(n, \mu)$-independent perturbation bounds in Section 7 and Appendix B of
`arXiv:2203.02950v1`.

## Main declarations

- `Papers.arxiv_2203_02950.inv_sqrt_one_add_approx`,
  `Papers.arxiv_2203_02950.rpow_neg_half_one_add_approx`,
  `Papers.arxiv_2203_02950.inv_sqrt_cube_one_add_approx`,
  `Papers.arxiv_2203_02950.rpow_neg_three_halves_one_add_approx`.
- `Papers.arxiv_2203_02950.IsDiskBoundLip`, `Papers.arxiv_2203_02950.isDiskBoundLip_diff_sq`,
  `Papers.arxiv_2203_02950.isDiskBoundLip_sum_sq`,
  `Papers.arxiv_2203_02950.isDiskBoundLip_sum_sq_pow_two`,
  `Papers.arxiv_2203_02950.lip_combine_six_eight`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Equation `\eqref{eq:F1}` (`main.tex:2140–2148`) and Lemma 10 (,
  `main.tex:2395–2497`): rationalized Taylor remainders and disk Lipschitz combinators.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

noncomputable section

/-! ### Elementary rationalized Taylor remainders -/

/-- First-order rationalized Taylor remainder factor for `(√(1 + x))⁻¹`. -/
@[expose] def phi1Aux (x : ℝ) : ℝ :=
  (3 / 4 - x / 4) / (√(1 + x) * (1 + (1 - x / 2) * √(1 + x)))

theorem phi1Aux_def (x : ℝ) :
    phi1Aux x = (3 / 4 - x / 4) / (√(1 + x) * (1 + (1 - x / 2) * √(1 + x))) := rfl

/-- Second-order rationalized Taylor remainder factor for `(√(1 + x))⁻¹`. -/
@[expose] def phi2Aux (x : ℝ) : ℝ :=
  (5 / 8 - 15 / 64 * x + 9 / 64 * x ^ 2) /
    (√(1 + x) * (1 + (1 - x / 2 + 3 / 8 * x ^ 2) * √(1 + x)))

theorem phi2Aux_def (x : ℝ) : phi2Aux x = (5 / 8 - 15 / 64 * x + 9 / 64 * x ^ 2) /
    (√(1 + x) * (1 + (1 - x / 2 + 3 / 8 * x ^ 2) * √(1 + x))) := rfl

/-- First-order rationalized Taylor remainder factor for `((√(1 + x))⁻¹) ^ 3`. -/
@[expose] def psi2Aux (x : ℝ) : ℝ :=
  3 / 4 - x / 8 + 3 * (1 - x / 2) ^ 2 * phi1Aux x +
    3 * (1 - x / 2) * x ^ 2 * (phi1Aux x) ^ 2 + x ^ 4 * (phi1Aux x) ^ 3

theorem psi2Aux_def (x : ℝ) : psi2Aux x = 3 / 4 - x / 8 + 3 * (1 - x / 2) ^ 2 * phi1Aux x +
    3 * (1 - x / 2) * x ^ 2 * (phi1Aux x) ^ 2 + x ^ 4 * (phi1Aux x) ^ 3 := rfl

private lemma inv_sqrt_sub_poly_eq {x P : ℝ} (hx : -1 < x) (hP : 0 < P) :
    (√(1 + x))⁻¹ - P = (1 - P ^ 2 * (1 + x)) / (√(1 + x) * (1 + P * √(1 + x))) := by
  have h1x : 0 < 1 + x := by linarith
  have hsqrt : 0 < √(1 + x) := Real.sqrt_pos.mpr h1x
  have hden : 0 < 1 + P * √(1 + x) := by positivity
  field_simp [hsqrt.ne', hden.ne']
  calc (1 - √(1 + x) * P) * (1 + √(1 + x) * P) = 1 - √(1 + x) ^ 2 * P ^ 2 := by ring
    _ = 1 - (1 + x) * P ^ 2 := by rw [Real.sq_sqrt h1x.le]

lemma inv_sqrt_sub_quad_eq {x : ℝ} (hx : -1 < x) :
    (√(1 + x))⁻¹ - (1 - x / 2 + 3 / 8 * x ^ 2) = -x ^ 3 * phi2Aux x := by
  rw [inv_sqrt_sub_poly_eq hx (by nlinarith [sq_nonneg (x - 2 / 3)]), phi2Aux]; ring

lemma inv_sqrt_cube_sub_linear_eq {x : ℝ} (hx : -1 < x) (hx2 : x < 2) :
    ((√(1 + x))⁻¹) ^ 3 - (1 - 3 / 2 * x) = x ^ 2 * psi2Aux x := by
  have hlin : (√(1 + x))⁻¹ - (1 - x / 2) = x ^ 2 * phi1Aux x := by
    rw [inv_sqrt_sub_poly_eq hx (by linarith), phi1Aux]; ring
  rw [show (√(1 + x))⁻¹ = 1 - x / 2 + x ^ 2 * phi1Aux x by linarith, psi2Aux]; ring

private lemma abs_div_sqrt_le_two {x P num : ℝ} (hx : |x| ≤ 3 / 4) (hP : 1 / 2 ≤ P)
    (hnum : |num| ≤ 1) : |num / (√(1 + x) * (1 + P * √(1 + x)))| ≤ 2 := by
  have hx_b := abs_le.mp hx
  have hsqrt : 1 / 2 ≤ √(1 + x) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hden : 1 / 2 ≤ √(1 + x) * (1 + P * √(1 + x)) := by
    nlinarith [show 1 / 4 ≤ P * √(1 + x) by nlinarith]
  rw [abs_div, abs_of_pos (show 0 < √(1 + x) * (1 + P * √(1 + x)) by linarith),
    div_le_iff₀ (by linarith)]
  linarith [(abs_le.mp hnum).1, (abs_le.mp hnum).2]

private lemma abs_phi2Aux_le {x : ℝ} (hx : |x| ≤ 3 / 4) : |phi2Aux x| ≤ 2 := by
  have hx_b := abs_le.mp hx; have hx2 : x ^ 2 ≤ 9 / 16 := by nlinarith
  exact abs_div_sqrt_le_two hx (by nlinarith [sq_nonneg (x - 2 / 3)])
    (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x])

private lemma abs_psi2Aux_le {x : ℝ} (hx : |x| ≤ 3 / 4) : |psi2Aux x| ≤ 24 := by
  have hx_b := abs_le.mp hx
  have hphi : |phi1Aux x| ≤ 2 :=
    abs_div_sqrt_le_two hx (by linarith) (by rw [abs_le]; constructor <;> linarith)
  have homh : |1 - x / 2| ≤ 11 / 8 := by rw [abs_le]; constructor <;> linarith
  have h1 : |3 / 4 - x / 8| ≤ 27 / 32 := by rw [abs_le]; constructor <;> linarith
  have h2 : |3 * (1 - x / 2) ^ 2 * phi1Aux x| ≤ 363 / 32 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
    exact (by gcongr : 3 * |1 - x / 2| ^ 2 * |phi1Aux x| ≤ 3 * (11 / 8) ^ 2 * 2).trans_eq
      (by norm_num)
  have h3 : |3 * (1 - x / 2) * x ^ 2 * (phi1Aux x) ^ 2| ≤ 297 / 32 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_pow]
    exact (by gcongr : 3 * |1 - x / 2| * |x| ^ 2 * |phi1Aux x| ^ 2 ≤
      3 * (11 / 8) * (3 / 4) ^ 2 * 2 ^ 2).trans_eq (by norm_num)
  have h4 : |x ^ 4 * (phi1Aux x) ^ 3| ≤ 81 / 32 := by
    rw [abs_mul, abs_pow, abs_pow]
    exact (by gcongr : |x| ^ 4 * |phi1Aux x| ^ 3 ≤ (3 / 4) ^ 4 * 2 ^ 3).trans_eq (by norm_num)
  rw [psi2Aux]
  exact ((abs_add_le _ _).trans <| add_le_add ((abs_add_le _ _).trans <| add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) h3) h4).trans_eq (by norm_num)

/-- Rationalized quadratic Taylor remainder bound for `(√(1 + x))⁻¹` on `|x| ≤ 3 / 4`. -/
theorem inv_sqrt_one_add_approx {x : ℝ} (hx : |x| ≤ 3 / 4) :
    |(√(1 + x))⁻¹ - (1 - x / 2 + 3 / 8 * x ^ 2)| ≤ 2 * |x| ^ 3 := by
  rw [inv_sqrt_sub_quad_eq (by linarith [(abs_le.mp hx).1]), abs_mul, abs_neg, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_phi2Aux_le hx) (by positivity)

/-- Rationalized quadratic Taylor remainder bound for `(1 + x) ^ (-1 / 2 : ℝ)` on `|x| ≤ 3 / 4`. -/
theorem rpow_neg_half_one_add_approx {x : ℝ} (hx : |x| ≤ 3 / 4) :
    |(1 + x) ^ (-(1 / 2 : ℝ)) - (1 - x / 2 + 3 / 8 * x ^ 2)| ≤ 2 * |x| ^ 3 := by
  rw [Real.rpow_neg (by linarith [(abs_le.mp hx).1]), ← Real.sqrt_eq_rpow]
  exact inv_sqrt_one_add_approx hx

/-- Rationalized linear Taylor remainder bound for `((√(1 + x))⁻¹) ^ 3` on `|x| ≤ 3 / 4`. -/
theorem inv_sqrt_cube_one_add_approx {x : ℝ} (hx : |x| ≤ 3 / 4) :
    |((√(1 + x))⁻¹) ^ 3 - (1 - 3 / 2 * x)| ≤ 24 * x ^ 2 := by
  have hx_b := abs_le.mp hx
  rw [inv_sqrt_cube_sub_linear_eq (by linarith) (by linarith), abs_mul, abs_of_nonneg (sq_nonneg x),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_psi2Aux_le hx) (sq_nonneg x)

/-- Rationalized linear Taylor remainder bound for `(1 + x) ^ (-3 / 2 : ℝ)` on `|x| ≤ 3 / 4`. -/
theorem rpow_neg_three_halves_one_add_approx {x : ℝ} (hx : |x| ≤ 3 / 4) :
    |(1 + x) ^ (-(3 / 2 : ℝ)) - (1 - 3 / 2 * x)| ≤ 24 * x ^ 2 := by
  have h1x : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have heq : (1 + x) ^ (-(3 / 2 : ℝ)) = ((√(1 + x))⁻¹) ^ 3 := by
    rw [Real.rpow_neg h1x, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul h1x,
      Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast ((1 + x) ^ (1 / 2 : ℝ)) 3]; norm_num
  rw [heq]; exact inv_sqrt_cube_one_add_approx hx

/-! ### Bounded-Lipschitz algebra on the disk `u ^ 2 + v ^ 2 ≤ 4` -/

/-- Pointwise bound `B` and $\ell^1$-Lipschitz constant `L` on the closed disk `u^2 + v^2 ≤ 4`. -/
structure IsDiskBoundLip (B L : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  /-- Nonnegativity of the uniform bound `B`. -/
  nonneg_B : 0 ≤ B
  /-- Nonnegativity of the Lipschitz constant `L`. -/
  nonneg_L : 0 ≤ L
  /-- Uniform bound on `u^2 + v^2 ≤ 4`. -/
  bound : ∀ {u v : ℝ}, u ^ 2 + v ^ 2 ≤ 4 → |f u v| ≤ B
  /-- $\ell^1$-Lipschitz bound on `u^2 + v^2 ≤ 4`. -/
  lip : ∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ ^ 2 + v₁ ^ 2 ≤ 4 → u₂ ^ 2 + v₂ ^ 2 ≤ 4 →
    |f u₁ v₁ - f u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|)

lemma IsDiskBoundLip.congr {B₁ L₁ B₂ L₂ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : IsDiskBoundLip B₁ L₁ f) (hB : B₁ ≤ B₂) (hL : L₁ ≤ L₂) (hfg : ∀ u v, f u v = g u v) :
    IsDiskBoundLip B₂ L₂ g :=
  ⟨hf.nonneg_B.trans hB, hf.nonneg_L.trans hL, fun huv ↦ (hfg _ _ ▸ hf.bound huv).trans hB,
    fun h1 h2 ↦ (hfg _ _ ▸ hfg _ _ ▸ hf.lip h1 h2).trans
      (mul_le_mul_of_nonneg_right hL (by positivity))⟩

lemma IsDiskBoundLip.mono {B₁ L₁ B₂ L₂ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsDiskBoundLip B₁ L₁ f) (hB : B₁ ≤ B₂) (hL : L₁ ≤ L₂) : IsDiskBoundLip B₂ L₂ f :=
  hf.congr hB hL (fun _ _ ↦ rfl)

lemma IsDiskBoundLip.swap {B L : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsDiskBoundLip B L f) :
    IsDiskBoundLip B L (fun u v ↦ f v u) :=
  ⟨hf.nonneg_B, hf.nonneg_L, fun huv ↦ hf.bound (by linarith),
    fun h1 h2 ↦ (hf.lip (by linarith) (by linarith)).trans_eq (by ring)⟩

lemma IsDiskBoundLip.const (c : ℝ) : IsDiskBoundLip |c| 0 (fun _ _ ↦ c) :=
  ⟨abs_nonneg c, le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩

lemma IsDiskBoundLip.coord_u : IsDiskBoundLip 2 1 (fun u _ ↦ u) :=
  ⟨by norm_num, by norm_num,
    fun {u v} huv ↦ by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v],
    fun {u₁ v₁ u₂ v₂} _ _ ↦ by linarith [abs_nonneg (v₁ - v₂)]⟩

lemma IsDiskBoundLip.add {B₁ L₁ B₂ L₂ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : IsDiskBoundLip B₁ L₁ f) (hg : IsDiskBoundLip B₂ L₂ g) :
    IsDiskBoundLip (B₁ + B₂) (L₁ + L₂) (fun u v ↦ f u v + g u v) :=
  ⟨add_nonneg hf.nonneg_B hg.nonneg_B, add_nonneg hf.nonneg_L hg.nonneg_L,
    fun huv ↦ (abs_add_le _ _).trans (add_le_add (hf.bound huv) (hg.bound huv)),
    fun {u₁ v₁ u₂ v₂} h1 h2 ↦
      ((sub_add_sub_comm (f u₁ v₁) (f u₂ v₂) (g u₁ v₁) (g u₂ v₂)).symm ▸
        abs_add_le (f u₁ v₁ - f u₂ v₂) (g u₁ v₁ - g u₂ v₂)).trans
        (by linarith [hf.lip h1 h2, hg.lip h1 h2])⟩

lemma IsDiskBoundLip.neg {B L : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsDiskBoundLip B L f) :
    IsDiskBoundLip B L (fun u v ↦ -f u v) :=
  ⟨hf.nonneg_B, hf.nonneg_L, fun huv ↦ by simpa using hf.bound huv,
    fun {u₁ v₁ u₂ v₂} h1 h2 ↦ by
      rw [show -f u₁ v₁ - -f u₂ v₂ = -(f u₁ v₁ - f u₂ v₂) by ring, abs_neg]; exact hf.lip h1 h2⟩

lemma IsDiskBoundLip.sub {B₁ L₁ B₂ L₂ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : IsDiskBoundLip B₁ L₁ f) (hg : IsDiskBoundLip B₂ L₂ g) :
    IsDiskBoundLip (B₁ + B₂) (L₁ + L₂) (fun u v ↦ f u v - g u v) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsDiskBoundLip.const_mul (c : ℝ) {B L : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsDiskBoundLip B L f) : IsDiskBoundLip (|c| * B) (|c| * L) (fun u v ↦ c * f u v) :=
  ⟨mul_nonneg (abs_nonneg c) hf.nonneg_B, mul_nonneg (abs_nonneg c) hf.nonneg_L,
    fun huv ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.bound huv) (abs_nonneg c),
    fun h1 h2 ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.lip h1 h2) (abs_nonneg c)⟩

lemma IsDiskBoundLip.mul {B₁ L₁ B₂ L₂ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : IsDiskBoundLip B₁ L₁ f) (hg : IsDiskBoundLip B₂ L₂ g) :
    IsDiskBoundLip (B₁ * B₂) (B₁ * L₂ + L₁ * B₂) (fun u v ↦ f u v * g u v) :=
  ⟨mul_nonneg hf.nonneg_B hg.nonneg_B,
    by positivity [hf.nonneg_B, hf.nonneg_L, hg.nonneg_B, hg.nonneg_L],
    fun huv ↦ by
      rw [abs_mul]; exact mul_le_mul (hf.bound huv) (hg.bound huv) (abs_nonneg _) hf.nonneg_B,
    fun {u₁ v₁ u₂ v₂} h1 h2 ↦ by
      have ht := abs_add_le (f u₁ v₁ * (g u₁ v₁ - g u₂ v₂)) ((f u₁ v₁ - f u₂ v₂) * g u₂ v₂)
      rw [show f u₁ v₁ * (g u₁ v₁ - g u₂ v₂) + (f u₁ v₁ - f u₂ v₂) * g u₂ v₂ =
        f u₁ v₁ * g u₁ v₁ - f u₂ v₂ * g u₂ v₂ by ring, abs_mul, abs_mul] at ht
      exact ht.trans ((add_le_add (mul_le_mul (hf.bound h1) (hg.lip h1 h2) (abs_nonneg _)
        hf.nonneg_B) (mul_le_mul (hf.lip h1 h2) (hg.bound h2) (abs_nonneg _)
        (mul_nonneg hf.nonneg_L (by positivity)))).trans_eq (by ring))⟩

lemma IsDiskBoundLip.sqrt {c s B L : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsDiskBoundLip B L f) (hc : 0 < c) (hs : s ^ 2 = c) (hs_pos : 0 < s)
    (hlo : ∀ {u v : ℝ}, u ^ 2 + v ^ 2 ≤ 4 → c ≤ f u v) :
    IsDiskBoundLip (√B) (L / (2 * s)) (fun u v ↦ √(f u v)) :=
  ⟨Real.sqrt_nonneg B, div_nonneg hf.nonneg_L (by positivity),
    fun huv ↦ (abs_of_nonneg (Real.sqrt_nonneg _)).symm ▸
      Real.sqrt_le_sqrt ((le_abs_self _).trans (hf.bound huv)),
    fun {u₁ v₁ u₂ v₂} h1 h2 ↦ by
      have hf1 := hlo h1; have hf2 := hlo h2
      have hs1 : s ≤ √(f u₁ v₁) := by rw [Real.le_sqrt hs_pos.le (hc.le.trans hf1)]; linarith
      have hs2 : s ≤ √(f u₂ v₂) := by rw [Real.le_sqrt hs_pos.le (hc.le.trans hf2)]; linarith
      have hprod : (√(f u₁ v₁) - √(f u₂ v₂)) * (√(f u₁ v₁) + √(f u₂ v₂)) = f u₁ v₁ - f u₂ v₂ := by
        nlinarith [Real.sq_sqrt (hc.le.trans hf1), Real.sq_sqrt (hc.le.trans hf2)]
      have hsum : 2 * s ≤ √(f u₁ v₁) + √(f u₂ v₂) := by linarith
      have habs : |√(f u₁ v₁) - √(f u₂ v₂)| * (2 * s) ≤ |f u₁ v₁ - f u₂ v₂| :=
        (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq <| by
          rw [← abs_of_pos (show 0 < √(f u₁ v₁) + √(f u₂ v₂) by linarith), ← abs_mul, hprod]
      exact ((le_div_iff₀ (by positivity)).mpr habs).trans
        ((div_le_div_of_nonneg_right (hf.lip h1 h2) (by positivity)).trans_eq (by ring))⟩

lemma IsDiskBoundLip.inv {c B L : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsDiskBoundLip B L f) (hc : 0 < c) (hlo : ∀ {u v : ℝ}, u ^ 2 + v ^ 2 ≤ 4 → c ≤ f u v) :
    IsDiskBoundLip c⁻¹ (L / c ^ 2) (fun u v ↦ (f u v)⁻¹) :=
  ⟨by positivity, div_nonneg hf.nonneg_L (by positivity),
    fun huv ↦ (abs_of_pos (inv_pos.mpr (hc.trans_le (hlo huv)))).symm ▸ inv_anti₀ hc (hlo huv),
    fun {u₁ v₁ u₂ v₂} h1 h2 ↦ by
      have hp1 := hc.trans_le (hlo h1); have hp2 := hc.trans_le (hlo h2)
      rw [show (f u₁ v₁)⁻¹ - (f u₂ v₂)⁻¹ = -(f u₁ v₁ - f u₂ v₂) / (f u₁ v₁ * f u₂ v₂) by
        field_simp [hp1.ne', hp2.ne']; ring, abs_div, abs_neg, abs_of_pos (mul_pos hp1 hp2)]
      calc |f u₁ v₁ - f u₂ v₂| / (f u₁ v₁ * f u₂ v₂) ≤ |f u₁ v₁ - f u₂ v₂| / c ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [hlo h1, hlo h2])
        _ ≤ L * (|u₁ - u₂| + |v₁ - v₂|) / c ^ 2 :=
            div_le_div_of_nonneg_right (hf.lip h1 h2) (by positivity)
        _ = L / c ^ 2 * (|u₁ - u₂| + |v₁ - v₂|) := by ring⟩

private lemma isDiskBoundLip_quad (s : ℝ) (hs : |s| = 1) :
    IsDiskBoundLip 4 4 (fun u v ↦ u ^ 2 + s * v ^ 2) :=
  ⟨by norm_num, by norm_num,
    fun {u v} huv ↦ (abs_add_le (u ^ 2) (s * v ^ 2)).trans <| by
      rw [abs_of_nonneg (sq_nonneg u), abs_mul, hs, one_mul, abs_of_nonneg (sq_nonneg v)]
      exact huv,
    fun {u₁ v₁ u₂ v₂} h1 h2 ↦ by
      have hsu : |u₁ + u₂| ≤ 4 := (abs_add_le _ _).trans <| by
        linarith [IsDiskBoundLip.coord_u.bound h1, IsDiskBoundLip.coord_u.bound h2]
      have hsv : |v₁ + v₂| ≤ 4 := (abs_add_le _ _).trans <| by
        linarith [IsDiskBoundLip.coord_u.swap.bound h1, IsDiskBoundLip.coord_u.swap.bound h2]
      have ht := abs_add_le ((u₁ + u₂) * (u₁ - u₂)) (s * ((v₁ + v₂) * (v₁ - v₂)))
      rw [show (u₁ + u₂) * (u₁ - u₂) + s * ((v₁ + v₂) * (v₁ - v₂)) =
        (u₁ ^ 2 + s * v₁ ^ 2) - (u₂ ^ 2 + s * v₂ ^ 2) by ring, abs_mul, abs_mul, abs_mul, hs,
        one_mul] at ht
      linarith [mul_le_mul_of_nonneg_right hsu (abs_nonneg (u₁ - u₂)),
        mul_le_mul_of_nonneg_right hsv (abs_nonneg (v₁ - v₂))]⟩

lemma isDiskBoundLip_diff_sq : IsDiskBoundLip 4 4 (fun u v ↦ u ^ 2 - v ^ 2) :=
  (isDiskBoundLip_quad (-1) (by norm_num)).congr le_rfl le_rfl (fun _ _ ↦ by ring)

lemma isDiskBoundLip_sum_sq : IsDiskBoundLip 4 4 (fun u v ↦ u ^ 2 + v ^ 2) :=
  (isDiskBoundLip_quad 1 (by norm_num)).congr le_rfl le_rfl (fun _ _ ↦ by ring)

lemma isDiskBoundLip_sum_sq_pow_two : IsDiskBoundLip 16 32 (fun u v ↦ (u ^ 2 + v ^ 2) ^ 2) :=
  (isDiskBoundLip_sum_sq.mul isDiskBoundLip_sum_sq).congr (by norm_num) (by norm_num)
    (fun _ _ ↦ by ring)

/-- Helper combining `O(|ξ|^6)` and `O(|ξ|^8)` Lipschitz bounds on `|ξ| ≤ 1 / 5`. -/
lemma lip_combine_six_eight {a b L₁ L₂ L : ℝ} (ξ u₁ v₁ u₂ v₂ : ℝ) (hξ : |ξ| ≤ 1 / 5)
    (hL2 : 0 ≤ L₂) (ha : |a| ≤ L₁ * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|))
    (hb : |b| ≤ L₂ * |ξ| ^ 8 * (|u₁ - u₂| + |v₁ - v₂|)) (hL : L₁ + L₂ / 25 ≤ L) :
    |a + b| ≤ L * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
  have hξ8 : |ξ| ^ 8 ≤ (1 / 25) * |ξ| ^ 6 := by
    calc |ξ| ^ 8 = |ξ| ^ 2 * |ξ| ^ 6 := by ring
      _ ≤ (1 / 25) * |ξ| ^ 6 :=
          mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg ξ]) (by positivity)
  have h0 : 0 ≤ |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hξ8 (show 0 ≤ |u₁ - u₂| + |v₁ - v₂| by positivity)
  have hb6 : L₂ * |ξ| ^ 8 * (|u₁ - u₂| + |v₁ - v₂|) ≤
      (L₂ / 25) * |ξ| ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
    linarith [mul_le_mul_of_nonneg_left hmul hL2]
  have hL' := mul_le_mul_of_nonneg_right hL h0
  linarith [abs_add_le a b]

end

end Papers.arxiv_2203_02950
