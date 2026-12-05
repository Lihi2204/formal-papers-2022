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

public import Papers.arxiv_2210_03302.ProjectiveRiccati

/-!
# Projective Riccati Weierstrass Solution Families (Families 3 and 4)

This module formalizes the two new Weierstrass-type solution families
(–) of the projective Riccati system from
Section 2 of `arXiv:2210.03302v1`, together with their quadratic first integrals.

## Main declarations

- `riccatiSol3_F`, `riccatiSol3_G`, `riccatiSol3_isProjectiveRiccati`, `riccatiSol3_quad`: third
  Weierstrass solution family.
- `riccatiSol4_F`, `riccatiSol4_G`, `riccatiSol4_isProjectiveRiccati`, `riccatiSol4_quad`: fourth
  Weierstrass solution family and repaired quadratic identity.

## Source correspondence

- , : `riccatiSol3_F`, `riccatiSol3_G`,
  `riccatiSol3_isProjectiveRiccati`, `riccatiSol3_quad`.
- , : `riccatiSol4_F`, `riccatiSol4_G`,
  `riccatiSol4_isProjectiveRiccati`, `riccatiSol4_quad`.

## Formalization notes

- In  (`SD40.tex:165`), the denominator of the quadratic term in `F(ξ)` is printed
  as `q(p+2)^2`; the algebraic identity satisfied by  has `q(p^2+2)^2` (matching
  Section 3 Case (4), `SD40.tex:447-460`). `riccatiSol4_quad` proves the repaired identity; a
  compiling counterexample to the printed formula is in `DegenerateWeierstrass.lean`.
-/

public section

namespace Papers.arxiv_2210_03302

private lemma weierstrass_cubic_factor_ext (p q x : ℝ) :
    4 * x ^ 3 - (p ^ 2 * q ^ 2 / 12) * x - p ^ 3 * q ^ 3 / 216 =
      (p * q + 12 * x) ^ 2 * (12 * x - 2 * p * q) / 432 := by
  ring

private lemma hasDerivAt_sq_local {f : ℝ → ℝ} {f' ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun x ↦ f x ^ 2) (2 * f ξ * f') ξ := by
  have hm := hf.mul hf
  convert hm using 1
  · ext x; simp only [Pi.mul_apply]; ring
  · ring

private lemma differentiableAt_sq_sub {f : ℝ → ℝ} {ξ : ℝ} (c : ℝ) (hf : DifferentiableAt ℝ f ξ) :
    DifferentiableAt ℝ (fun x ↦ f x ^ 2 - c) ξ :=
  (hasDerivAt_sq_local hf.hasDerivAt).differentiableAt.sub_const c

private lemma hasDerivAt_weierstrass_pair_ext {g₂ g₃ : ℝ} {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE g₂ g₃ w s) {ξ : ℝ} (hξ : ξ ∈ s) :
    HasDerivAt w (deriv w ξ) ξ ∧ HasDerivAt (deriv w) (deriv (deriv w) ξ) ξ :=
  ⟨(hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt,
   (hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)).hasDerivAt⟩

/-! ### Family 3 (–) -/

/-- Third family `F(ξ)` component. -/
noncomputable def riccatiSol3_F (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ))

/-- Third family `G(ξ)` component. -/
noncomputable def riccatiSol3_G (p q : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  deriv w ξ / ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4)

@[simp]
lemma riccatiSol3_F_apply (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiSol3_F p q r w ξ =
      (2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ)) := by
  unfold riccatiSol3_F; rfl

@[simp]
lemma riccatiSol3_G_apply (p q : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiSol3_G p q w ξ =
      deriv w ξ / ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) := by
  unfold riccatiSol3_G; rfl

private lemma riccatiSol3_F_eq (p q r : ℝ) (w : ℝ → ℝ) :
    riccatiSol3_F p q r w =
      fun ξ ↦ (2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ)) := by
  ext ξ; simp

private lemma riccatiSol3_G_eq (p q : ℝ) (w : ℝ → ℝ) :
    riccatiSol3_G p q w =
      fun ξ ↦ deriv w ξ / ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) := by
  ext ξ; simp

private lemma riccatiSol3_denom_factor (p q x : ℝ) :
    (x + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4 =
      (p * q + 12 * x) * (12 * p + p * q + 12 * x) / 144 := by
  ring

/-- Third Weierstrass solution family solves the projective Riccati system on any open set `s` where
`(p * q + 12 * w ξ) * (12 * p + p * q + 12 * w ξ) ≠ 0`. -/
theorem riccatiSol3_isProjectiveRiccati {p q r : ℝ} (hr : r ≠ 0)
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hden : ∀ ξ ∈ s, (p * q + 12 * w ξ) * (12 * p + p * q + 12 * w ξ) ≠ 0) :
    IsProjectiveRiccati p q r (riccatiSol3_F p q r w) (riccatiSol3_G p q w) s where
  differentiableOn_F ξ hξ := by
    rw [riccatiSol3_F_eq]
    have hwξ : DifferentiableAt ℝ w ξ := hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)
    have hd2 : 12 * p + p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
    have hd0 : r * (12 * p + p * q + 12 * w ξ) ≠ 0 := mul_ne_zero hr hd2
    exact ((((hwξ.const_mul 12).const_add (p * q)).const_mul (2 + q)).div
      (((hwξ.const_mul 12).const_add (12 * p + p * q)).const_mul r) hd0).differentiableWithinAt
  differentiableOn_G ξ hξ := by
    rw [riccatiSol3_G_eq]
    have hwξ : DifferentiableAt ℝ w ξ := hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)
    have hwpξ : DifferentiableAt ℝ (deriv w) ξ :=
      hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)
    have hd0 : (w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4 ≠ 0 := by
      rw [riccatiSol3_denom_factor]
      exact div_ne_zero (hden ξ hξ) (by norm_num)
    have hlin : DifferentiableAt ℝ (fun x ↦ w x + p / 2 + p * q / 12) ξ :=
      (hwξ.add_const (p / 2)).add_const (p * q / 12)
    have hsq := differentiableAt_sq_sub (p ^ 2 / 4) hlin
    exact (hwpξ.div hsq hd0).differentiableWithinAt
  deriv_F ξ hξ := by
    have hwξ : HasDerivAt w (deriv w ξ) ξ :=
      (hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hd1 : p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).1
    have hd2 : 12 * p + p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
    have hd0 : r * (12 * p + p * q + 12 * w ξ) ≠ 0 := mul_ne_zero hr hd2
    have hN : HasDerivAt (fun x ↦ (2 + q) * (p * q + 12 * w x))
        ((2 + q) * (12 * deriv w ξ)) ξ :=
      ((hwξ.const_mul 12).const_add (p * q)).const_mul (2 + q)
    have hD : HasDerivAt (fun x ↦ r * (12 * p + p * q + 12 * w x))
        (r * (12 * deriv w ξ)) ξ :=
      ((hwξ.const_mul 12).const_add (12 * p + p * q)).const_mul r
    have hF : HasDerivAt (riccatiSol3_F p q r w)
        (((2 + q) * (12 * deriv w ξ) * (r * (12 * p + p * q + 12 * w ξ)) -
          (2 + q) * (p * q + 12 * w ξ) * (r * (12 * deriv w ξ))) /
          (r * (12 * p + p * q + 12 * w ξ)) ^ 2) ξ := by
      rw [riccatiSol3_F_eq]
      exact hN.div hD hd0
    rw [hF.deriv]
    simp only [riccatiSol3_F_apply, riccatiSol3_G_apply, riccatiSol3_denom_factor]
    set A : ℝ := p * q + 12 * w ξ
    set B : ℝ := 12 * p + p * q + 12 * w ξ
    change ((2 + q) * (12 * deriv w ξ) * (r * B) -
        (2 + q) * A * (r * (12 * deriv w ξ))) / (r * B) ^ 2 =
      p * ((2 + q) * A / (r * B)) * (deriv w ξ / (A * B / 144))
    have hAB : B = A + 12 * p := by dsimp [A, B]; ring
    have hpow : (r * B) ^ 2 = r ^ 2 * B ^ 2 := by ring
    rw [hpow, hAB]
    have hd2' : A + 12 * p ≠ 0 := by simpa [hAB] using hd2
    field_simp [hr, hd1, hd2']
    ring
  deriv_G ξ hξ := by
    obtain ⟨hwξ, hwpξ⟩ := hasDerivAt_weierstrass_pair_ext hs hw hξ
    have hd1 : p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).1
    have hd2 : 12 * p + p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
    have hd0 : (w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4 ≠ 0 := by
      rw [riccatiSol3_denom_factor]
      exact div_ne_zero (hden ξ hξ) (by norm_num)
    have hE : HasDerivAt (fun x ↦ (w x + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4)
        (2 * (w ξ + p / 2 + p * q / 12) * deriv w ξ) ξ :=
      (hasDerivAt_sq_local ((hwξ.add_const (p / 2)).add_const (p * q / 12))).sub_const
        (p ^ 2 / 4)
    have hG : HasDerivAt (riccatiSol3_G p q w)
        ((deriv (deriv w) ξ * ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) -
          deriv w ξ * (2 * (w ξ + p / 2 + p * q / 12) * deriv w ξ)) /
          ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) ^ 2) ξ := by
      rw [riccatiSol3_G_eq]
      exact hwpξ.div hE hd0
    have h2 := hw.ode_second ξ hξ
    have h1 := hw.ode_sq ξ hξ
    have hsq : deriv w ξ * deriv w ξ =
        4 * w ξ ^ 3 - weierstrassG₂ p q * w ξ - weierstrassG₃ p q := by
      rw [← sq]
      exact h1
    rw [hG.deriv]
    simp only [riccatiSol3_F_apply, riccatiSol3_G_apply]
    set A : ℝ := p * q + 12 * w ξ
    set B : ℝ := 12 * p + p * q + 12 * w ξ
    have hD3 : (w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4 = A * B / 144 := by
      simpa [A, B] using riccatiSol3_denom_factor p q (w ξ)
    have hlin : w ξ + p / 2 + p * q / 12 = (A + 6 * p) / 12 := by dsimp [A]; ring
    have h6w : 6 * w ξ ^ 2 - p ^ 2 * q ^ 2 / 12 / 2 = A * (A - 2 * p * q) / 24 := by
      dsimp [A]; ring
    have hAB_cubic : 4 * w ξ ^ 3 - p ^ 2 * q ^ 2 / 12 * w ξ - p ^ 3 * q ^ 3 / 216 =
        A ^ 2 * (A - 3 * p * q) / 432 := by
      have hc := weierstrass_cubic_factor_ext p q (w ξ)
      rw [show 12 * w ξ - 2 * p * q = A - 3 * p * q by dsimp [A]; ring] at hc
      simpa [A] using hc
    have hBA : B = A + 12 * p := by dsimp [A, B]; ring
    have hden_sq : (A * B / 144) ^ 2 = A ^ 2 * B ^ 2 / 20736 := by ring
    change (deriv (deriv w) ξ * ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) -
        deriv w ξ * (2 * (w ξ + p / 2 + p * q / 12) * deriv w ξ)) /
        ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) ^ 2 =
      q + p * (deriv w ξ / ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4)) ^ 2 -
        r * ((2 + q) * A / (r * B))
    rw [hD3, hden_sq, div_pow, hden_sq, h1]
    simp only [weierstrassG₂_def, weierstrassG₃_def]
    rw [hAB_cubic]
    calc
      (deriv (deriv w) ξ * (A * B / 144) -
          deriv w ξ * (2 * (w ξ + p / 2 + p * q / 12) * deriv w ξ)) /
          (A ^ 2 * B ^ 2 / 20736)
        = ((A * (A - 2 * p * q) / 24) * (A * B / 144) -
            2 * ((A + 6 * p) / 12) * (deriv w ξ * deriv w ξ)) /
            (A ^ 2 * B ^ 2 / 20736) := by
          rw [h2]
          simp only [weierstrassG₂_def]
          rw [h6w, hlin]
          ring
      _ = ((A * (A - 2 * p * q) / 24) * (A * B / 144) -
            2 * ((A + 6 * p) / 12) * (A ^ 2 * (A - 3 * p * q) / 432)) /
            (A ^ 2 * B ^ 2 / 20736) := by
          rw [hsq]
          simp only [weierstrassG₂_def, weierstrassG₃_def]
          rw [hAB_cubic]
      _ = (6 * (A - 2 * p * q) * B - 8 * (A + 6 * p) * (A - 3 * p * q)) / B ^ 2 := by
          have hdenAB : A ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)
          field_simp [hd1, hd2, hdenAB]
          ring
      _ = q + p * (A ^ 2 * (A - 3 * p * q) / 432 / (A ^ 2 * B ^ 2 / 20736)) -
            r * ((2 + q) * A / (r * B)) := by
          have hR : A ^ 2 * (A - 3 * p * q) / 432 / (A ^ 2 * B ^ 2 / 20736) =
              48 * (A - 3 * p * q) / B ^ 2 := by
            have hdenAB : A ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)
            field_simp [hd1, hd2, hdenAB]
            ring
          rw [hR]
          have hd2sq : B ^ 2 ≠ 0 := pow_ne_zero 2 hd2
          field_simp [hr, hd2, hd2sq]
          rw [hBA]
          ring

/-- Quadratic first integral for the third Weierstrass solution family. -/
theorem riccatiSol3_quad {p q r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) (hq2 : q + 2 ≠ 0)
    {w : ℝ → ℝ} {s : Set ℝ}
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hden : ∀ ξ ∈ s, (p * q + 12 * w ξ) * (12 * p + p * q + 12 * w ξ) ≠ 0) :
    ∀ ξ ∈ s, riccatiSol3_G p q w ξ ^ 2 =
      -q / p + 2 * r / p * riccatiSol3_F p q r w ξ -
        r ^ 2 * (q + 4) / (p * (q + 2) ^ 2) * riccatiSol3_F p q r w ξ ^ 2 := by
  intro ξ hξ
  have hd1 : p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).1
  have hd2 : 12 * p + p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
  simp only [riccatiSol3_F_apply, riccatiSol3_G_apply, riccatiSol3_denom_factor]
  set A : ℝ := p * q + 12 * w ξ
  set B : ℝ := 12 * p + p * q + 12 * w ξ
  have hpow1 : (A * B / 144) ^ 2 = A ^ 2 * B ^ 2 / 20736 := by ring
  have hpow2 : (r * B) ^ 2 = r ^ 2 * B ^ 2 := by ring
  have hnum : ((2 + q) * A) ^ 2 = (q + 2) ^ 2 * A ^ 2 := by ring
  change (deriv w ξ / (A * B / 144)) ^ 2 =
    -q / p + 2 * r / p * ((2 + q) * A / (r * B)) -
      r ^ 2 * (q + 4) / (p * (q + 2) ^ 2) * ((2 + q) * A / (r * B)) ^ 2
  rw [div_pow, hpow1, div_pow, hpow2, hnum, hw.ode_sq ξ hξ]
  simp only [weierstrassG₂_def, weierstrassG₃_def]
  have hAB : 4 * w ξ ^ 3 - p ^ 2 * q ^ 2 / 12 * w ξ - p ^ 3 * q ^ 3 / 216 =
      A ^ 2 * (A - 3 * p * q) / 432 := by
    have hc := weierstrass_cubic_factor_ext p q (w ξ)
    rw [show 12 * w ξ - 2 * p * q = A - 3 * p * q by dsimp [A]; ring] at hc
    simpa [A] using hc
  have hBA : B = A + 12 * p := by dsimp [A, B]; ring
  rw [hAB]
  have hd_big : A ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)
  have hden2 : r ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hd2)
  have hden3 : p * (q + 2) ^ 2 ≠ 0 := mul_ne_zero hp (pow_ne_zero 2 hq2)
  field_simp [hp, hr, hq2, hd1, hd2, hd_big, hden2, hden3]
  rw [hBA]
  ring

/-! ### Family 4 (–) -/

/-- Fourth family `F(ξ)` component. -/
noncomputable def riccatiSol4_F (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  q * (p ^ 2 + 2) * (p * q + 12 * w ξ) /
    (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ))

/-- Fourth family `G(ξ)` component. -/
noncomputable def riccatiSol4_G (p q : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  q * deriv w ξ / ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4)

@[simp]
lemma riccatiSol4_F_apply (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiSol4_F p q r w ξ =
      q * (p ^ 2 + 2) * (p * q + 12 * w ξ) /
        (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)) := by
  unfold riccatiSol4_F; rfl

@[simp]
lemma riccatiSol4_G_apply (p q : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiSol4_G p q w ξ =
      q * deriv w ξ / ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) := by
  unfold riccatiSol4_G; rfl

private lemma riccatiSol4_F_eq (p q r : ℝ) (w : ℝ → ℝ) :
    riccatiSol4_F p q r w =
      fun ξ ↦ q * (p ^ 2 + 2) * (p * q + 12 * w ξ) /
        (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)) := by
  ext ξ; simp

private lemma riccatiSol4_G_eq (p q : ℝ) (w : ℝ → ℝ) :
    riccatiSol4_G p q w =
      fun ξ ↦ q * deriv w ξ / ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) := by
  ext ξ; simp

private lemma riccatiSol4_denom_factor (p q x : ℝ) :
    (p * x + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4 =
      p * (p * q + 12 * x) * (12 * q + p ^ 2 * q + 12 * p * x) / 144 := by
  ring

/-- Fourth Weierstrass solution family solves the projective Riccati system on any open set `s`
where
`(p * q + 12 * w ξ) * (12 * q + p ^ 2 * q + 12 * p * w ξ) ≠ 0`. -/
theorem riccatiSol4_isProjectiveRiccati {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hden : ∀ ξ ∈ s, (p * q + 12 * w ξ) * (12 * q + p ^ 2 * q + 12 * p * w ξ) ≠ 0) :
    IsProjectiveRiccati p q r (riccatiSol4_F p q r w) (riccatiSol4_G p q w) s where
  differentiableOn_F ξ hξ := by
    rw [riccatiSol4_F_eq]
    have hwξ : DifferentiableAt ℝ w ξ := hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)
    have hd2 : 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
    have hd0 : p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hp hr) hd2
    exact ((((hwξ.const_mul 12).const_add (p * q)).const_mul (q * (p ^ 2 + 2))).div
      (((hwξ.const_mul (12 * p)).const_add (12 * q + p ^ 2 * q)).const_mul (p * r))
      hd0).differentiableWithinAt
  differentiableOn_G ξ hξ := by
    rw [riccatiSol4_G_eq]
    have hwξ : DifferentiableAt ℝ w ξ := hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)
    have hwpξ : DifferentiableAt ℝ (deriv w) ξ :=
      hw.differentiableOn_deriv.differentiableAt (hs.mem_nhds hξ)
    have hd1 : p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).1
    have hd2 : 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
    have hd0 : (p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4 ≠ 0 := by
      rw [riccatiSol4_denom_factor]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hp hd1) hd2) (by norm_num)
    have hlin : DifferentiableAt ℝ (fun x ↦ p * w x + q / 2 + p ^ 2 * q / 12) ξ :=
      ((hwξ.const_mul p).add_const (q / 2)).add_const (p ^ 2 * q / 12)
    have hsq := differentiableAt_sq_sub (q ^ 2 / 4) hlin
    exact ((hwpξ.const_mul q).div hsq hd0).differentiableWithinAt
  deriv_F ξ hξ := by
    have hwξ : HasDerivAt w (deriv w ξ) ξ :=
      (hw.differentiableOn.differentiableAt (hs.mem_nhds hξ)).hasDerivAt
    have hd1 : p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).1
    have hd2 : 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
    have hd0 : p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hp hr) hd2
    have hN : HasDerivAt (fun x ↦ q * (p ^ 2 + 2) * (p * q + 12 * w x))
        (q * (p ^ 2 + 2) * (12 * deriv w ξ)) ξ :=
      ((hwξ.const_mul 12).const_add (p * q)).const_mul (q * (p ^ 2 + 2))
    have hD : HasDerivAt (fun x ↦ p * r * (12 * q + p ^ 2 * q + 12 * p * w x))
        (p * r * (12 * p * deriv w ξ)) ξ :=
      ((hwξ.const_mul (12 * p)).const_add (12 * q + p ^ 2 * q)).const_mul (p * r)
    have hF : HasDerivAt (riccatiSol4_F p q r w)
        ((q * (p ^ 2 + 2) * (12 * deriv w ξ) * (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)) -
          q * (p ^ 2 + 2) * (p * q + 12 * w ξ) * (p * r * (12 * p * deriv w ξ))) /
          (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)) ^ 2) ξ := by
      rw [riccatiSol4_F_eq]
      exact hN.div hD hd0
    rw [hF.deriv]
    simp only [riccatiSol4_F_apply, riccatiSol4_G_apply, riccatiSol4_denom_factor]
    set A : ℝ := p * q + 12 * w ξ
    set B : ℝ := 12 * q + p ^ 2 * q + 12 * p * w ξ
    change (q * (p ^ 2 + 2) * (12 * deriv w ξ) * (p * r * B) -
        q * (p ^ 2 + 2) * A * (p * r * (12 * p * deriv w ξ))) / (p * r * B) ^ 2 =
      p * (q * (p ^ 2 + 2) * A / (p * r * B)) * (q * deriv w ξ / (p * A * B / 144))
    have hBA : B = p * A + 12 * q := by dsimp [A, B]; ring
    have hpow : (p * r * B) ^ 2 = p ^ 2 * r ^ 2 * B ^ 2 := by ring
    rw [hpow]
    field_simp [hp, hq, hr, hd1, hd2]
    linear_combination -12 * q ^ 2 * (p ^ 2 + 2) * A * deriv w ξ * hBA
  deriv_G ξ hξ := by
    obtain ⟨hwξ, hwpξ⟩ := hasDerivAt_weierstrass_pair_ext hs hw hξ
    have hd1 : p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).1
    have hd2 : 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
    have hd0 : (p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4 ≠ 0 := by
      rw [riccatiSol4_denom_factor]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hp hd1) hd2) (by norm_num)
    have hE : HasDerivAt (fun x ↦ (p * w x + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4)
        (2 * (p * w ξ + q / 2 + p ^ 2 * q / 12) * (p * deriv w ξ)) ξ :=
      (hasDerivAt_sq_local
        (((hwξ.const_mul p).add_const (q / 2)).add_const (p ^ 2 * q / 12))).sub_const (q ^ 2 / 4)
    have hG : HasDerivAt (riccatiSol4_G p q w)
        ((q * deriv (deriv w) ξ * ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) -
          q * deriv w ξ * (2 * (p * w ξ + q / 2 + p ^ 2 * q / 12) * (p * deriv w ξ))) /
          ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) ^ 2) ξ := by
      rw [riccatiSol4_G_eq]
      exact (hwpξ.const_mul q).div hE hd0
    have h2 := hw.ode_second ξ hξ
    have h1 := hw.ode_sq ξ hξ
    have hsq : deriv w ξ * deriv w ξ =
        4 * w ξ ^ 3 - weierstrassG₂ p q * w ξ - weierstrassG₃ p q := by
      rw [← sq]
      exact h1
    rw [hG.deriv]
    set A : ℝ := p * q + 12 * w ξ
    set B : ℝ := 12 * q + p ^ 2 * q + 12 * p * w ξ
    have hAB_cubic :
        4 * w ξ ^ 3 - p ^ 2 * q ^ 2 / 12 * w ξ - p ^ 3 * q ^ 3 / 216 =
          A ^ 2 * (12 * w ξ - 2 * p * q) / 432 := by
      simpa [A] using weierstrass_cubic_factor_ext p q (w ξ)
    have h12w : 12 * w ξ - 2 * p * q = A - 3 * p * q := by dsimp [A]; ring
    have hBA : B = p * A + 12 * q := by dsimp [A, B]; ring
    have hD2 : ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) =
        p * A * B / 144 := by
      simpa [A, B] using riccatiSol4_denom_factor p q (w ξ)
    have hlin : p * w ξ + q / 2 + p ^ 2 * q / 12 = (p * A + 6 * q) / 12 := by
      dsimp [A]; ring
    have h6w : 6 * w ξ ^ 2 - p ^ 2 * q ^ 2 / 12 / 2 = A * (A - 2 * p * q) / 24 := by
      dsimp [A]; ring
    have hden_pAB : p ^ 2 * A ^ 2 * B ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hd1)) (pow_ne_zero 2 hd2)
    have hG2_simp : riccatiSol4_G p q w ξ ^ 2 =
        48 * q ^ 2 * (A - 3 * p * q) / (p ^ 2 * B ^ 2) := by
      simp only [riccatiSol4_G_apply]
      rw [hD2, div_pow, mul_pow, h1]
      simp only [weierstrassG₂_def, weierstrassG₃_def]
      rw [hAB_cubic, h12w]
      have hden_sq : (p * A * B / 144) ^ 2 = p ^ 2 * A ^ 2 * B ^ 2 / 20736 := by ring
      rw [hden_sq]
      field_simp [hp, hd1, hd2, hden_pAB]
      ring
    have hLHS :
        (q * deriv (deriv w) ξ * ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) -
          q * deriv w ξ * (2 * (p * w ξ + q / 2 + p ^ 2 * q / 12) * (p * deriv w ξ))) /
          ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) ^ 2 =
          q * (6 * (A - 2 * p * q) * B -
            8 * (p * A + 6 * q) * (A - 3 * p * q)) / (p * B ^ 2) := by
      calc
        (q * deriv (deriv w) ξ * ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) -
            q * deriv w ξ * (2 * (p * w ξ + q / 2 + p ^ 2 * q / 12) * (p * deriv w ξ))) /
            ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) ^ 2
          = (q * (A * (A - 2 * p * q) / 24) * (p * A * B / 144) -
              2 * q * p * ((p * A + 6 * q) / 12) * (deriv w ξ * deriv w ξ)) /
              (p ^ 2 * A ^ 2 * B ^ 2 / 20736) := by
            rw [h2]
            simp only [weierstrassG₂_def]
            rw [h6w, hD2, hlin]
            have hden_sq : (p * A * B / 144) ^ 2 = p ^ 2 * A ^ 2 * B ^ 2 / 20736 := by ring
            rw [hden_sq]
            ring
        _ = (q * (A * (A - 2 * p * q) / 24) * (p * A * B / 144) -
              2 * q * p * ((p * A + 6 * q) / 12) *
                (A ^ 2 * (A - 3 * p * q) / 432)) /
              (p ^ 2 * A ^ 2 * B ^ 2 / 20736) := by
            rw [hsq]
            simp only [weierstrassG₂_def, weierstrassG₃_def]
            rw [hAB_cubic, h12w]
        _ = q * (6 * (A - 2 * p * q) * B -
              8 * (p * A + 6 * q) * (A - 3 * p * q)) / (p * B ^ 2) := by
            field_simp [hp, hd1, hd2, hden_pAB]
            ring
    rw [hLHS, hG2_simp]
    simp only [riccatiSol4_F_apply]
    change q * (6 * (A - 2 * p * q) * B - 8 * (p * A + 6 * q) * (A - 3 * p * q)) /
        (p * B ^ 2) =
      q + p * (48 * q ^ 2 * (A - 3 * p * q) / (p ^ 2 * B ^ 2)) -
        r * (q * (p ^ 2 + 2) * A / (p * r * B))
    have hden_pB2 : p ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hd2)
    field_simp [hp, hr, hd2, hden_pB2]
    rw [hBA]
    ring

/-- Repaired quadratic first integral for the fourth Weierstrass solution
family, with denominator `q * (p ^ 2 + 2) ^ 2` in place of the misprinted `q * (p + 2) ^ 2`. -/
theorem riccatiSol4_quad {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {s : Set ℝ}
    (hw : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s)
    (hden : ∀ ξ ∈ s, (p * q + 12 * w ξ) * (12 * q + p ^ 2 * q + 12 * p * w ξ) ≠ 0) :
    ∀ ξ ∈ s, riccatiSol4_G p q w ξ ^ 2 =
      -q / p + 2 * r / p * riccatiSol4_F p q r w ξ -
        p * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2) * riccatiSol4_F p q r w ξ ^ 2 := by
  intro ξ hξ
  have hp2 : p ^ 2 + 2 ≠ 0 := by positivity
  have hd1 : p * q + 12 * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).1
  have hd2 : 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0 := (mul_ne_zero_iff.mp (hden ξ hξ)).2
  simp only [riccatiSol4_F_apply, riccatiSol4_G_apply, riccatiSol4_denom_factor]
  set A : ℝ := p * q + 12 * w ξ
  set B : ℝ := 12 * q + p ^ 2 * q + 12 * p * w ξ
  change (q * deriv w ξ / (p * A * B / 144)) ^ 2 =
    -q / p + 2 * r / p * (q * (p ^ 2 + 2) * A / (p * r * B)) -
      p * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2) *
        (q * (p ^ 2 + 2) * A / (p * r * B)) ^ 2
  have hpow1 : (p * A * B / 144) ^ 2 = p ^ 2 * A ^ 2 * B ^ 2 / 20736 := by ring
  have hpow2 : (p * r * B) ^ 2 = p ^ 2 * r ^ 2 * B ^ 2 := by ring
  have hnum : (q * (p ^ 2 + 2) * A) ^ 2 = q ^ 2 * (p ^ 2 + 2) ^ 2 * A ^ 2 := by ring
  rw [div_pow, mul_pow, hpow1, div_pow, hpow2, hnum, hw.ode_sq ξ hξ]
  simp only [weierstrassG₂_def, weierstrassG₃_def]
  have hAB : 4 * w ξ ^ 3 - p ^ 2 * q ^ 2 / 12 * w ξ - p ^ 3 * q ^ 3 / 216 =
      A ^ 2 * (A - 3 * p * q) / 432 := by
    have hc := weierstrass_cubic_factor_ext p q (w ξ)
    rw [show 12 * w ξ - 2 * p * q = A - 3 * p * q by dsimp [A]; ring] at hc
    simpa [A] using hc
  have hBA : B = p * A + 12 * q := by dsimp [A, B]; ring
  rw [hAB]
  have hden1 : p ^ 2 * A ^ 2 * B ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hd1)) (pow_ne_zero 2 hd2)
  have hden2 : p ^ 2 * r ^ 2 * B ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hr)) (pow_ne_zero 2 hd2)
  have hden3 : q * (p ^ 2 + 2) ^ 2 ≠ 0 := mul_ne_zero hq (pow_ne_zero 2 hp2)
  field_simp [hp, hq, hr, hp2, hd1, hd2, hden1, hden2, hden3]
  rw [hBA]
  ring

end Papers.arxiv_2210_03302
