module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Sirendaoreji, "A method for constructing
   Weierstrass elliptic function solutions and their degenerated solutions of the mKdV
   equation", arXiv:2210.03302 (v1), https://arxiv.org/abs/2210.03302. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03302.WeierstrassODE

/-!
# Projective Riccati Weierstrass Solution Families (Families 1 and 2)

This module formalizes the first two Weierstrass-type solution families
(–) of the projective Riccati system from
Section 2 of `arXiv:2210.03302v1`, together with their quadratic first integrals.

## Main declarations

- `riccatiSol1_F`, `riccatiSol1_G`, `riccatiSol1_isProjectiveRiccati`, `riccatiSol1_quad`: first
  Weierstrass solution family.
- `riccatiSol2_F`, `riccatiSol2_G`, `riccatiSol2_isProjectiveRiccati`, `riccatiSol2_quad`: second
  Weierstrass solution family.

## Source correspondence

- , : `riccatiSol1_F`, `riccatiSol1_G`,
  `riccatiSol1_isProjectiveRiccati`, `riccatiSol1_quad`.
- , : `riccatiSol2_F`, `riccatiSol2_G`,
  `riccatiSol2_isProjectiveRiccati`, `riccatiSol2_quad`.

## Formalization notes

None in Families 1 and 2 (–).
-/

public section

namespace Papers.arxiv_2210_03302

private lemma weierstrass_cubic_factor (p q x : ℝ) :
    4 * x ^ 3 - (p ^ 2 * q ^ 2 / 12) * x - p ^ 3 * q ^ 3 / 216 =
      (p * q + 12 * x) ^ 2 * (12 * x - 2 * p * q) / 432 := by
  ring

private lemma hasDerivAt_weierstrass_pair {g₂ g₃ : ℝ} {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE g₂ g₃ w s) {ξ : ℝ} (hξ : ξ ∈ s) :
    HasDerivAt w (deriv w ξ) ξ ∧ HasDerivAt (deriv w) (deriv (deriv w) ξ) ξ :=
  ⟨(hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt,
   (hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)).hasDerivAt⟩

/-! ### Family 1 (–) -/

/-- First family `F(ξ)` component. -/
noncomputable def riccatiSol1_F (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  q / (6 * r) + 2 / (p * r) * w ξ

/-- First family `G(ξ)` component. -/
noncomputable def riccatiSol1_G (p q : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  12 * deriv w ξ / (p * (p * q + 12 * w ξ))

@[simp]
lemma riccatiSol1_F_apply (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiSol1_F p q r w ξ = q / (6 * r) + 2 / (p * r) * w ξ := by
  unfold riccatiSol1_F; rfl

@[simp]
lemma riccatiSol1_G_apply (p q : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiSol1_G p q w ξ = 12 * deriv w ξ / (p * (p * q + 12 * w ξ)) := by
  unfold riccatiSol1_G; rfl

private lemma riccatiSol1_F_eq (p q r : ℝ) (w : ℝ → ℝ) :
    riccatiSol1_F p q r w = fun ξ ↦ q / (6 * r) + 2 / (p * r) * w ξ := by
  ext ξ; simp

private lemma riccatiSol1_G_eq (p q : ℝ) (w : ℝ → ℝ) :
    riccatiSol1_G p q w = fun ξ ↦ 12 * deriv w ξ / (p * (p * q + 12 * w ξ)) := by
  ext ξ; simp

/-- First Weierstrass solution family solves the projective Riccati system on any open set `s`
where `p * q + 12 * w ξ ≠ 0`. -/
theorem riccatiSol1_isProjectiveRiccati {p q r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hden : ∀ ξ ∈ s, p * q + 12 * w ξ ≠ 0) :
    IsProjectiveRiccati p q r (riccatiSol1_F p q r w) (riccatiSol1_G p q w) s where
  differentiableOn_F ξ hξ := by
    rw [riccatiSol1_F_eq]
    have hwξ : DifferentiableAt ℝ w ξ := hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)
    exact ((hwξ.const_mul (2 / (p * r))).const_add (q / (6 * r))).differentiableWithinAt
  differentiableOn_G ξ hξ := by
    rw [riccatiSol1_G_eq]
    have hwξ : DifferentiableAt ℝ w ξ := hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)
    have hwpξ : DifferentiableAt ℝ (deriv w) ξ :=
      hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)
    have hd0 : p * (p * q + 12 * w ξ) ≠ 0 := mul_ne_zero hp (hden ξ hξ)
    exact ((hwpξ.const_mul 12).div
      (((hwξ.const_mul 12).const_add (p * q)).const_mul p) hd0).differentiableWithinAt
  deriv_F ξ hξ := by
    have hwξ : HasDerivAt w (deriv w ξ) ξ :=
      (hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hF : HasDerivAt (riccatiSol1_F p q r w) (2 / (p * r) * deriv w ξ) ξ := by
      rw [riccatiSol1_F_eq]
      exact (hwξ.const_mul (2 / (p * r))).const_add (q / (6 * r))
    rw [hF.deriv]
    have hd0 := hden ξ hξ
    simp only [riccatiSol1_F_apply, riccatiSol1_G_apply]
    set A : ℝ := p * q + 12 * w ξ
    change 2 / (p * r) * deriv w ξ =
      p * (q / (6 * r) + 2 / (p * r) * w ξ) * (12 * deriv w ξ / (p * A))
    have hAw : 12 * w ξ = A - p * q := by dsimp [A]; ring
    field_simp [hp, hr, hd0]
    linear_combination 2 * deriv w ξ * hAw
  deriv_G ξ hξ := by
    obtain ⟨hwξ, hwpξ⟩ := hasDerivAt_weierstrass_pair hs hw hξ
    have hD : HasDerivAt (fun x ↦ p * (p * q + 12 * w x)) (p * (12 * deriv w ξ)) ξ :=
      ((hwξ.const_mul 12).const_add (p * q)).const_mul p
    have hd0 : p * (p * q + 12 * w ξ) ≠ 0 := mul_ne_zero hp (hden ξ hξ)
    have hG : HasDerivAt (riccatiSol1_G p q w)
        ((12 * deriv (deriv w) ξ * (p * (p * q + 12 * w ξ)) -
          12 * deriv w ξ * (p * (12 * deriv w ξ))) / (p * (p * q + 12 * w ξ)) ^ 2) ξ := by
      rw [riccatiSol1_G_eq]
      exact (hwpξ.const_mul 12).div hD hd0
    have h2 := hw.ode_second ξ hξ
    have h1 := hw.ode_sq ξ hξ
    have hdenξ := hden ξ hξ
    rw [hG.deriv]
    simp only [riccatiSol1_F_apply, riccatiSol1_G_apply]
    set A : ℝ := p * q + 12 * w ξ
    have h6w : 6 * w ξ ^ 2 - p ^ 2 * q ^ 2 / 12 / 2 = A * (A - 2 * p * q) / 24 := by
      dsimp [A]; ring
    have hAB_cubic : 4 * w ξ ^ 3 - p ^ 2 * q ^ 2 / 12 * w ξ - p ^ 3 * q ^ 3 / 216 =
        A ^ 2 * (A - 3 * p * q) / 432 := by
      have hc := weierstrass_cubic_factor p q (w ξ)
      rw [show 12 * w ξ - 2 * p * q = A - 3 * p * q by dsimp [A]; ring] at hc
      simpa [A] using hc
    have hw_eq : w ξ = (A - p * q) / 12 := by dsimp [A]; ring
    change (12 * deriv (deriv w) ξ * (p * A) - 12 * deriv w ξ * (p * (12 * deriv w ξ))) /
        (p * A) ^ 2 =
      q + p * (12 * deriv w ξ / (p * A)) ^ 2 - r * (q / (6 * r) + 2 / (p * r) * w ξ)
    have hpow : (p * A) ^ 2 = p ^ 2 * A ^ 2 := by ring
    have hG2 : (12 * deriv w ξ / (p * A)) ^ 2 = 144 * deriv w ξ ^ 2 / (p ^ 2 * A ^ 2) := by
      rw [div_pow]; ring
    have hdw_mul : 12 * deriv w ξ * (p * (12 * deriv w ξ)) = 144 * p * deriv w ξ ^ 2 := by ring
    rw [hpow, hG2, hdw_mul, h1, h2]
    simp only [weierstrassG₂_def, weierstrassG₃_def]
    rw [h6w, hAB_cubic, hw_eq]
    field_simp [hp, hr, hdenξ]
    ring

/-- Quadratic first integral for the first Weierstrass solution family. -/
theorem riccatiSol1_quad {p q r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {s : Set ℝ}
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hden : ∀ ξ ∈ s, p * q + 12 * w ξ ≠ 0) :
    ∀ ξ ∈ s, riccatiSol1_G p q w ξ ^ 2 = -q / p + 2 * r / p * riccatiSol1_F p q r w ξ := by
  intro ξ hξ
  have hdenξ := hden ξ hξ
  simp only [riccatiSol1_F_apply, riccatiSol1_G_apply]
  set A : ℝ := p * q + 12 * w ξ
  have hAB_cubic : 4 * w ξ ^ 3 - p ^ 2 * q ^ 2 / 12 * w ξ - p ^ 3 * q ^ 3 / 216 =
      A ^ 2 * (A - 3 * p * q) / 432 := by
    have hc := weierstrass_cubic_factor p q (w ξ)
    rw [show 12 * w ξ - 2 * p * q = A - 3 * p * q by dsimp [A]; ring] at hc
    simpa [A] using hc
  have hw_eq : w ξ = (A - p * q) / 12 := by dsimp [A]; ring
  change (12 * deriv w ξ / (p * A)) ^ 2 = -q / p + 2 * r / p * (q / (6 * r) + 2 / (p * r) * w ξ)
  have hG2 : (12 * deriv w ξ / (p * A)) ^ 2 = 144 * deriv w ξ ^ 2 / (p ^ 2 * A ^ 2) := by
    rw [div_pow]; ring
  rw [hG2, hw.ode_sq ξ hξ]
  simp only [weierstrassG₂_def, weierstrassG₃_def]
  rw [hAB_cubic, hw_eq]
  field_simp [hp, hr, hdenξ]
  ring

/-! ### Family 2 (–) -/

/-- Second family `F(ξ)` component. -/
noncomputable def riccatiSol2_F (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ)

/-- Second family `G(ξ)` component. -/
noncomputable def riccatiSol2_G (p q : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -q * deriv w ξ / ((q * p + 12 * w ξ) * w ξ)

@[simp]
lemma riccatiSol2_F_apply (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiSol2_F p q r w ξ = 5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ) := by
  unfold riccatiSol2_F; rfl

@[simp]
lemma riccatiSol2_G_apply (p q : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiSol2_G p q w ξ = -q * deriv w ξ / ((q * p + 12 * w ξ) * w ξ) := by
  unfold riccatiSol2_G; rfl

private lemma riccatiSol2_F_eq (p q r : ℝ) (w : ℝ → ℝ) :
    riccatiSol2_F p q r w = fun ξ ↦ 5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ) := by
  ext ξ; simp

private lemma riccatiSol2_G_eq (p q : ℝ) (w : ℝ → ℝ) :
    riccatiSol2_G p q w = fun ξ ↦ -q * deriv w ξ / ((q * p + 12 * w ξ) * w ξ) := by
  ext ξ; simp

/-- Second Weierstrass solution family solves the projective Riccati system on any open set `s`
where `w ξ ≠ 0` and `q * p + 12 * w ξ ≠ 0`. -/
theorem riccatiSol2_isProjectiveRiccati {p q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hw0 : ∀ ξ ∈ s, w ξ ≠ 0) (hden : ∀ ξ ∈ s, q * p + 12 * w ξ ≠ 0) :
    IsProjectiveRiccati p q r (riccatiSol2_F p q r w) (riccatiSol2_G p q w) s where
  differentiableOn_F ξ hξ := by
    rw [riccatiSol2_F_eq]
    have hwξ : DifferentiableAt ℝ w ξ := hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)
    have h72 : 72 * r * w ξ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hr) (hw0 ξ hξ)
    exact (((differentiableAt_const _).div (hwξ.const_mul (72 * r)) h72).const_add
      (5 * q / (6 * r))).differentiableWithinAt
  differentiableOn_G ξ hξ := by
    rw [riccatiSol2_G_eq]
    have hwξ : DifferentiableAt ℝ w ξ := hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)
    have hwpξ : DifferentiableAt ℝ (deriv w) ξ :=
      hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)
    have hd0 : (q * p + 12 * w ξ) * w ξ ≠ 0 := mul_ne_zero (hden ξ hξ) (hw0 ξ hξ)
    exact ((hwpξ.const_mul (-q)).div
      (((hwξ.const_mul 12).const_add (q * p)).mul hwξ) hd0).differentiableWithinAt
  deriv_F ξ hξ := by
    have hwξ : HasDerivAt w (deriv w ξ) ξ :=
      (hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have h72 : 72 * r * w ξ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hr) (hw0 ξ hξ)
    have hF : HasDerivAt (riccatiSol2_F p q r w)
        ((0 * (72 * r * w ξ) - 5 * q ^ 2 * p * (72 * r * deriv w ξ)) / (72 * r * w ξ) ^ 2) ξ := by
      rw [riccatiSol2_F_eq]
      exact ((hasDerivAt_const ξ (5 * q ^ 2 * p)).div (hwξ.const_mul (72 * r)) h72).const_add
        (5 * q / (6 * r))
    rw [hF.deriv]
    have hwξ0 := hw0 ξ hξ
    have hd0 := hden ξ hξ
    simp only [riccatiSol2_F_apply, riccatiSol2_G_apply]
    set C : ℝ := q * p + 12 * w ξ
    set W : ℝ := w ξ
    have hCW : 12 * W = C - q * p := by dsimp [C, W]; ring
    change (0 * (72 * r * W) - 5 * q ^ 2 * p * (72 * r * deriv w ξ)) / (72 * r * W) ^ 2 =
      p * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * W)) * (-q * deriv w ξ / (C * W))
    have hpow : (72 * r * W) ^ 2 = 5184 * r ^ 2 * W ^ 2 := by ring
    rw [hpow]
    field_simp [hq, hr, hwξ0, hd0]
    linear_combination -5 * q ^ 2 * p * deriv w ξ * hCW
  deriv_G ξ hξ := by
    obtain ⟨hwξ, hwpξ⟩ := hasDerivAt_weierstrass_pair hs hw hξ
    have hD : HasDerivAt (fun x ↦ (q * p + 12 * w x) * w x)
        (12 * deriv w ξ * w ξ + (q * p + 12 * w ξ) * deriv w ξ) ξ :=
      ((hwξ.const_mul 12).const_add (q * p)).mul hwξ
    have hd0 : (q * p + 12 * w ξ) * w ξ ≠ 0 := mul_ne_zero (hden ξ hξ) (hw0 ξ hξ)
    have hG : HasDerivAt (riccatiSol2_G p q w)
        ((-q * deriv (deriv w) ξ * ((q * p + 12 * w ξ) * w ξ) -
          -q * deriv w ξ * (12 * deriv w ξ * w ξ + (q * p + 12 * w ξ) * deriv w ξ)) /
          ((q * p + 12 * w ξ) * w ξ) ^ 2) ξ := by
      rw [riccatiSol2_G_eq]
      exact (hwpξ.const_mul (-q)).div hD hd0
    have h2 := hw.ode_second ξ hξ
    have h1 := hw.ode_sq ξ hξ
    have hwξ0 := hw0 ξ hξ
    have hdenξ := hden ξ hξ
    have hsq : deriv w ξ * deriv w ξ =
        4 * w ξ ^ 3 - weierstrassG₂ p q * w ξ - weierstrassG₃ p q := by
      rw [← sq]
      exact h1
    rw [hG.deriv]
    simp only [riccatiSol2_F_apply, riccatiSol2_G_apply]
    set C : ℝ := q * p + 12 * w ξ
    set W : ℝ := w ξ
    change (-q * deriv (deriv w) ξ * (C * W) -
        -q * deriv w ξ * (12 * deriv w ξ * W + C * deriv w ξ)) / (C * W) ^ 2 =
      q + p * (-q * deriv w ξ / (C * W)) ^ 2 - r * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * W))
    have hdpow : (C * W) ^ 2 = C ^ 2 * W ^ 2 := by ring
    have hG2 : (-q * deriv w ξ / (C * W)) ^ 2 = q ^ 2 * deriv w ξ ^ 2 / (C ^ 2 * W ^ 2) := by
      rw [div_pow]; ring
    have hCW : 12 * W = C - q * p := by dsimp [C, W]; ring
    rw [hdpow, hG2, h2, h1]
    simp only [weierstrassG₂_def, weierstrassG₃_def] at hsq ⊢
    have hAB_cubic :
        4 * W ^ 3 - p ^ 2 * q ^ 2 / 12 * W - p ^ 3 * q ^ 3 / 216 =
          C ^ 2 * (12 * W - 2 * p * q) / 432 := by
      have hc := weierstrass_cubic_factor p q W
      simpa [C, mul_comm] using hc
    have hW12 : 12 * W - 2 * p * q = C - 3 * q * p := by
      linear_combination hCW
    have h6W : 6 * W ^ 2 - p ^ 2 * q ^ 2 / 12 / 2 = C * (C - 2 * q * p) / 24 := by
      dsimp [C, W]; ring
    calc
      (-q * (6 * W ^ 2 - p ^ 2 * q ^ 2 / 12 / 2) * (C * W) -
          -q * deriv w ξ * (12 * deriv w ξ * W + C * deriv w ξ)) / (C ^ 2 * W ^ 2)
        = (-q * (C * (C - 2 * q * p) / 24) * (C * W) +
            q * (C + 12 * W) * (deriv w ξ * deriv w ξ)) / (C ^ 2 * W ^ 2) := by
          rw [h6W]
          ring
      _ = (-q * (C * (C - 2 * q * p) / 24) * (C * W) +
            q * (2 * C - q * p) * (C ^ 2 * (C - 3 * q * p) / 432)) / (C ^ 2 * W ^ 2) := by
          rw [hsq, hAB_cubic, hW12, hCW]
          ring
      _ = (-q * (C - 2 * q * p) * W / 24 + q * (2 * C - q * p) * (C - 3 * q * p) / 432) /
            W ^ 2 := by
          field_simp [hwξ0, hdenξ]
      _ = q + p * (q ^ 2 * (C ^ 2 * (C - 3 * q * p) / 432) / (C ^ 2 * W ^ 2)) -
            r * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * W)) := by
          have h1 : q ^ 2 * (C ^ 2 * (C - 3 * q * p) / 432) / (C ^ 2 * W ^ 2) =
              q ^ 2 * (C - 3 * q * p) / (432 * W ^ 2) := by
            field_simp [hwξ0, hdenξ]
          rw [h1]
          have hW' : W = (C - q * p) / 12 := by linear_combination hCW / 12
          field_simp [hq, hr, hwξ0]
          rw [hW']
          ring
      _ = q + p * (q ^ 2 * (4 * W ^ 3 - p ^ 2 * q ^ 2 / 12 * W - p ^ 3 * q ^ 3 / 216) /
            (C ^ 2 * W ^ 2)) -
            r * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * W)) := by
          rw [hAB_cubic, hW12]

/-- Quadratic first integral for the second Weierstrass solution family. -/
theorem riccatiSol2_quad {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {s : Set ℝ}
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hw0 : ∀ ξ ∈ s, w ξ ≠ 0) (hden : ∀ ξ ∈ s, q * p + 12 * w ξ ≠ 0) :
    ∀ ξ ∈ s, riccatiSol2_G p q w ξ ^ 2 =
      -q / p + 2 * r / p * riccatiSol2_F p q r w ξ -
        24 * r ^ 2 / (25 * p * q) * riccatiSol2_F p q r w ξ ^ 2 := by
  intro ξ hξ
  have hwξ0 := hw0 ξ hξ
  have hdenξ := hden ξ hξ
  simp only [riccatiSol2_F_apply, riccatiSol2_G_apply]
  set C : ℝ := q * p + 12 * w ξ
  set W : ℝ := w ξ
  change (-q * deriv w ξ / (C * W)) ^ 2 =
    -q / p + 2 * r / p * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * W)) -
      24 * r ^ 2 / (25 * p * q) * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * W)) ^ 2
  have hG2 : (-q * deriv w ξ / (C * W)) ^ 2 = q ^ 2 * deriv w ξ ^ 2 / (C ^ 2 * W ^ 2) := by
    rw [div_pow]; ring
  rw [hG2, hw.ode_sq ξ hξ]
  simp only [weierstrassG₂_def, weierstrassG₃_def]
  have hAB : 4 * W ^ 3 - p ^ 2 * q ^ 2 / 12 * W - p ^ 3 * q ^ 3 / 216 =
      C ^ 2 * (C - 3 * q * p) / 432 := by
    have hc := weierstrass_cubic_factor p q W
    have h12 : 12 * W - 2 * p * q = C - 3 * q * p := by dsimp [C, W]; ring
    rw [h12] at hc
    simpa [C, mul_comm] using hc
  have hCW : W = (C - q * p) / 12 := by dsimp [C, W]; ring
  rw [hAB]
  have hmain : q ^ 2 * (C ^ 2 * (C - 3 * q * p) / 432) / (C ^ 2 * W ^ 2) =
      q ^ 2 * (C - 3 * q * p) / (432 * W ^ 2) := by
    field_simp [hdenξ, hwξ0]
  rw [hmain]
  field_simp [hp, hq, hr, hwξ0]
  rw [hCW]
  ring

end Papers.arxiv_2210_03302
