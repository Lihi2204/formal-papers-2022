module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu
   Prakash, Seshasainath Ch., D. Surabhi Pandey, "A Mathematical Modeling Study of COVID-19 With
   Reference to Immigration from Urban to Rural Population", arXiv:2205.05618,
   https://arxiv.org/abs/2205.05618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hurwitz Criterion for the Coupled `5 × 5` Variable-Population Endemic Polynomial

Proves unconditionally that every root of the `5 × 5` characteristic polynomial arising from the
coupled `(R_r = N, Q_r, I_u, E_u, S_u)` Jacobian block at `endemicEquilibrium params` has
strictly negative real part whenever `R0u params > 1`, without any decoupling assumption
`(d₁ - μc) * (p * m) = 0`.
-/

public section

namespace Papers.arxiv_2205_05618

open Polynomial

private lemma poly1_im_pos {x y e a c : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (he : 0 < e) (ha : 0 < a) (hc : 0 < c) :
    0 < ((⟨x, y⟩ : ℂ) * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ *
      star (⟨x + c, y⟩ * ⟨x + a, y⟩)).im := by
  let Y := y ^ 2
  have hY : 0 < Y := sq_pos_of_pos hy
  have hid : ((⟨x, y⟩ : ℂ) * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ *
      star (⟨x + c, y⟩ * ⟨x + a, y⟩)).im =
      y * ((x ^ 2 + Y) ^ 2 + 2 * (a + c) * x * (x ^ 2 + Y) +
        (c ^ 2 + a * c + a ^ 2) * Y + (c ^ 2 + 5 * a * c + a ^ 2) * x ^ 2 +
        2 * a * c * (a + c + e) * x + e * a * c * (a + c)) := by
    simp only [star_mul, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    dsimp only [Y]; ring
  rw [hid]
  have hterm : 0 < (x ^ 2 + Y) ^ 2 := by positivity
  nlinarith [mul_pos hY (by positivity : 0 < c ^ 2 + a * c + a ^ 2),
    mul_nonneg (by positivity : 0 ≤ 2 * (a + c) * x) (by positivity : 0 ≤ x ^ 2 + Y),
    mul_nonneg (by positivity : 0 ≤ c ^ 2 + 5 * a * c + a ^ 2) (sq_nonneg x),
    mul_nonneg (by positivity : 0 ≤ 2 * a * c * (a + c + e)) hx,
    mul_pos (mul_pos (mul_pos he ha) hc) (add_pos ha hc)]

private lemma normSq_W_eq (x y muc d₁ : ℝ) :
    let Y := y ^ 2
    let w01 := muc ^ 2 + d₁ ^ 2
    let w11 := 2 * (muc + d₁)
    let w00 := muc ^ 2 * d₁ ^ 2
    let w10 := 2 * muc * d₁ * (muc + d₁)
    let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2
    let w30 := 2 * (muc + d₁)
    let W_y0 := x ^ 4 + w30 * x ^ 3 + w20 * x ^ 2 + w10 * x + w00
    Complex.normSq ((⟨x + muc, y⟩ : ℂ) * ⟨x + d₁, y⟩) =
      W_y0 + (2 * x ^ 2 + w11 * x + w01) * Y + Y ^ 2 := by
  simp only [Complex.normSq_mul, Complex.normSq_mk]
  ring

private lemma P1_im_eq (x y e a c : ℝ) :
    let Y := y ^ 2
    let P1_01 := c ^ 2 + a * c + a ^ 2
    let P1_11 := 2 * (a + c)
    let P1_00 := e * a * c * (a + c)
    let P1_10 := 2 * a * c * (a + c + e)
    let P1_20 := c ^ 2 + 5 * a * c + a ^ 2
    let P1_30 := 2 * (a + c)
    let P1_y0 := x ^ 4 + P1_30 * x ^ 3 + P1_20 * x ^ 2 + P1_10 * x + P1_00
    ((⟨x, y⟩ : ℂ) * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * star (⟨x + c, y⟩ * ⟨x + a, y⟩)).im =
      y * (P1_y0 + (2 * x ^ 2 + P1_11 * x + P1_01) * Y + Y ^ 2) := by
  simp only [star_mul, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma star_ofReal_eq (t : ℝ) : star (t : ℂ) = (t : ℂ) := by apply Complex.ext <;> simp

private lemma im_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private def QPos (x Y e a c muc d₁ : ℝ) : ℝ :=
  4 * x ^ 5 + (8 * c + 3 * (a + e + d₁ + muc)) * x ^ 4 +
    (4 * c ^ 2 + 4 * a * c + 6 * (e + d₁ + muc) * c +
      2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁)) * x ^ 3 +
    (3 * (e + d₁ + muc) * (c ^ 2 + a * c) + 4 * (d₁ * e + muc * e + muc * d₁) * c +
      (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e)) * x ^ 2 +
    (2 * (d₁ * e + muc * e + muc * d₁) * (c ^ 2 + a * c) + 2 * muc * d₁ * e * c) * x +
    muc * d₁ * e * c * (c + a) + 2 * (a + e + d₁ + muc) * x ^ 2 * Y +
    2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁) * x * Y +
    (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e) * Y

private def QNeg (x Y e a c muc d₁ : ℝ) : ℝ :=
  4 * x * Y ^ 2 + (a + e + d₁ + muc) * Y ^ 2 + 8 * c * x ^ 2 * Y +
    (4 * c ^ 2 + 4 * a * c + 2 * (e + d₁ + muc) * c) * x * Y +
    (e + d₁ + muc) * (c ^ 2 + a * c) * Y

private lemma QPos_nonneg {x Y e a c muc d₁ : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) (he : 0 ≤ e)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hμ : 0 ≤ muc) (hd₁ : 0 ≤ d₁) : 0 ≤ QPos x Y e a c muc d₁ := by
  dsimp only [QPos]; positivity

private lemma QNeg_nonneg {x Y e a c muc d₁ : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) (he : 0 ≤ e)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hμ : 0 ≤ muc) (hd₁ : 0 ≤ d₁) : 0 ≤ QNeg x Y e a c muc d₁ := by
  dsimp only [QNeg]; positivity

private lemma Q_im_eq (x y e a c muc d₁ : ℝ) :
    ((⟨x, y⟩ : ℂ) * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * ⟨x + muc, y⟩ * ⟨x + d₁, y⟩ *
      star ⟨x + c, y⟩).im =
      y * (QPos x (y ^ 2) e a c muc d₁ - QNeg x (y ^ 2) e a c muc d₁) := by
  let U : ℂ := ⟨x, y⟩ * ⟨x + e, y⟩
  let V : ℂ := ⟨x + (a + c), y⟩ * star ⟨x + c, y⟩
  let W : ℂ := ⟨x + muc, y⟩ * ⟨x + d₁, y⟩
  have hrew : (⟨x, y⟩ : ℂ) * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * ⟨x + muc, y⟩ * ⟨x + d₁, y⟩ *
      star ⟨x + c, y⟩ = (U * V) * W := by dsimp [U, V, W]; ring
  have hUre : U.re = x * (x + e) - y ^ 2 := by dsimp [U]; simp only [Complex.mul_re]; ring
  have hUim : U.im = y * (2 * x + e) := by dsimp [U]; simp only [Complex.mul_im]; ring
  have hVre : V.re = (x + (a + c)) * (x + c) + y ^ 2 := by
    dsimp [V]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hVim : V.im = y * (-a) := by
    dsimp [V]; simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hWre : W.re = (x + muc) * (x + d₁) - y ^ 2 := by
    dsimp [W]; simp only [Complex.mul_re]; ring
  have hWim : W.im = y * (2 * x + muc + d₁) := by
    dsimp [W]; simp only [Complex.mul_im]; ring
  have hUVre : (U * V).re = U.re * V.re - U.im * V.im := Complex.mul_re U V
  have hUVim : (U * V).im = U.re * V.im + U.im * V.re := Complex.mul_im U V
  rw [hrew, Complex.mul_im, hUVre, hUVim, hUre, hUim, hVre, hVim, hWre, hWim]
  dsimp only [QPos, QNeg]; ring

private lemma d1_ge_muc_setup {muc δ q r k γ : ℝ}
    (hμ : 0 < muc) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ) :
    let d₁ := muc + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    0 < d₁ ∧ 0 < e ∧ 0 < a ∧ 0 < c ∧ δ ≤ d₁ ∧ k ≤ a ∧ q ≤ e := by
  intro d₁ e a c
  exact ⟨by dsimp [d₁]; linarith, by dsimp [e]; linarith, by dsimp [a, e]; linarith,
    by dsimp [c]; linarith, by dsimp [d₁]; linarith, by dsimp [a, e]; linarith,
    by dsimp [e]; linarith⟩

private lemma d1_ge_muc_slots_top {muc δ q r k γ : ℝ}
    (hμ : 0 < muc) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ) :
    let d₁ := muc + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let P1_00 := e * a * c * (a + c)
    let P1_10 := 2 * a * c * (a + c + e)
    let P1_20 := c ^ 2 + 5 * a * c + a ^ 2
    let P1_01 := c ^ 2 + a * c + a ^ 2
    let P1_11 := 2 * (a + c)
    let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2
    let w01 := muc ^ 2 + d₁ ^ 2
    let w11 := 2 * (muc + d₁)
    let α := k * d₁ * q * δ
    4 * α ≤ (d₁ + q) * (P1_01 * w11 + P1_11 * w01) ∧
    α * (a + e + d₁ + muc) ≤ (d₁ + q) * (P1_00 + P1_01 * w01) ∧
    8 * c * α ≤ (d₁ + q) * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) := by
  intro d₁ e a c P1_00 P1_10 P1_20 P1_01 P1_11 w20 w01 w11 α
  obtain ⟨hd₁, he, ha, hc, hdel, hk_le_a, hq_le_e⟩ := d1_ge_muc_setup hμ hδ hq hr hk hγ
  change 0 < d₁ at hd₁; change 0 < e at he; change 0 < a at ha; change 0 < c at hc
  change δ ≤ d₁ at hdel; change k ≤ a at hk_le_a; change q ≤ e at hq_le_e
  have hkq_a : k + q ≤ a := by dsimp [a, e]; linarith only [hμ, hr]
  have hp01_1 : a ^ 2 ≤ P1_01 := by dsimp [P1_01]; exact le_add_of_nonneg_left (by positivity)
  have hw11_1 : 2 * d₁ ≤ w11 := by dsimp [w11]; linarith only [hμ]
  have hp11_1 : 2 * a ≤ P1_11 := by dsimp [P1_11]; linarith only [hc]
  have hw01_1 : d₁ ^ 2 ≤ w01 := by dsimp [w01]; exact le_add_of_nonneg_left (sq_nonneg muc)
  have ha2_ke : k * (a + e) ≤ a ^ 2 := by dsimp [a]; nlinarith only [sq_nonneg e]
  have hkq_a2 : 2 * k * q ≤ a ^ 2 := by nlinarith only [sq_nonneg (k - q), hkq_a, hk.le, hq]
  have hdm_2d : d₁ + muc ≤ 2 * d₁ := by dsimp [d₁]; linarith only [hδ]
  have hw20_ge : d₁ ^ 2 ≤ w20 := by dsimp [w20]; exact le_add_of_nonneg_left (by positivity)
  have hw11_ge : d₁ ≤ w11 := by dsimp [w11]; linarith only [hμ.le, hd₁.le]
  have hp20_ge : 5 * a * c ≤ P1_20 := by dsimp [P1_20]; linarith only [sq_nonneg c, sq_nonneg a]
  have hp01_ge : a * c ≤ P1_01 := by dsimp [P1_01]; linarith only [sq_nonneg c, sq_nonneg a]
  have hp10_ge : 4 * a * c * e ≤ P1_10 := by
    dsimp [P1_10]
    have ha_ge : e ≤ a := by dsimp [a]; linarith only [hk.le]
    have hnn : 0 ≤ 2 * a * c * (a + c - e) :=
      mul_nonneg (mul_nonneg (by positivity) hc.le) (by linarith only [ha_ge, hc.le])
    linarith only [hnn, show 2 * a * c * (a + c + e) = 4 * a * c * e + 2 * a * c * (a + c - e)
      by ring]
  have hα_def : α = k * d₁ * q * δ := rfl
  have ⟨hα_nn, hP00, hP01_nn, hP20_nn, hP10_nn, hP11_nn, hw01_nn, hw11_nn, hw20_nn⟩ :
      0 ≤ α ∧ 0 ≤ P1_00 ∧ 0 ≤ P1_01 ∧ 0 ≤ P1_20 ∧ 0 ≤ P1_10 ∧ 0 ≤ P1_11 ∧
      0 ≤ w01 ∧ 0 ≤ w11 ∧ 0 ≤ w20 := by
    dsimp [α, P1_00, P1_01, P1_20, P1_10, P1_11, w01, w11, w20]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  clear_value d₁ e a c P1_00 P1_10 P1_20 P1_01 P1_11 w20 w01 w11 α
  have h_12 : 4 * α ≤ (d₁ + q) * (P1_01 * w11 + P1_11 * w01) := by
    have hlow1 : 2 * (d₁ + q) * (k + q) * d₁ * (k + q + d₁) ≤
        2 * (d₁ + q) * (a ^ 2 * d₁ + a * d₁ ^ 2) := by
      have hsub1 : (k + q) * (k + q + d₁) ≤ a * (a + d₁) :=
        mul_le_mul hkq_a (add_le_add hkq_a le_rfl) (by positivity) ha.le
      have hsub : (k + q) * (k + q + d₁) * d₁ ≤ a ^ 2 * d₁ + a * d₁ ^ 2 :=
        (mul_le_mul_of_nonneg_right hsub1 hd₁.le).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * (d₁ + q))).trans_eq' (by ring)
    have hlow2 : 4 * α ≤ 2 * (d₁ + q) * (k + q) * d₁ * (k + q + d₁) := by
      have hkq_id : 2 * (d₁ + q) * (k + q) * d₁ * (k + q + d₁) - 4 * (k * d₁ * q * d₁) =
          2 * d₁ * (d₁ * (k ^ 2 + q ^ 2) + q * (k + q) ^ 2 + d₁ ^ 2 * (k + q) +
            q * d₁ * (k + q)) := by ring
      have hpos : 0 ≤ 2 * d₁ * (d₁ * (k ^ 2 + q ^ 2) + q * (k + q) ^ 2 + d₁ ^ 2 * (k + q) +
          q * d₁ * (k + q)) := by positivity
      have h1_ : 4 * α ≤ 4 * (k * d₁ * q * d₁) := by
        rw [hα_def]
        exact (mul_le_mul_of_nonneg_left hdel (by positivity : 0 ≤ 4 * (k * d₁ * q))).trans_eq'
          (by ring) |>.trans_eq (by ring)
      linarith only [hkq_id, hpos, h1_]
    have h_ge : 2 * (d₁ + q) * (a ^ 2 * d₁ + a * d₁ ^ 2) ≤
        (d₁ + q) * (P1_01 * w11 + P1_11 * w01) := by
      have h_1 : 2 * a ^ 2 * d₁ ≤ P1_01 * w11 :=
        (mul_le_mul hp01_1 hw11_1 (by positivity) hP01_nn).trans_eq' (by ring)
      have h_2 : 2 * a * d₁ ^ 2 ≤ P1_11 * w01 :=
        (mul_le_mul hp11_1 hw01_1 (sq_nonneg d₁) hP11_nn).trans_eq' (by ring)
      have hcore : 2 * (a ^ 2 * d₁ + a * d₁ ^ 2) ≤ P1_01 * w11 + P1_11 * w01 := by
        linarith only [h_1, h_2]
      exact (mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ d₁ + q)).trans_eq' (by ring)
    linarith only [hlow2, hlow1, h_ge]
  have h_02 : α * (a + e + d₁ + muc) ≤ (d₁ + q) * (P1_00 + P1_01 * w01) := by
    have h1 : α * (a + e) ≤ q * a ^ 2 * d₁ ^ 2 := by
      have hs1 : α * (a + e) ≤ k * d₁ * q * d₁ * (a + e) := by
        rw [hα_def]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdel (by positivity : 0 ≤ k * d₁ * q)) (by positivity)
      have hs2 : q * (k * (a + e)) * d₁ ^ 2 ≤ q * a ^ 2 * d₁ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_ke hq) (sq_nonneg d₁)
      linarith only [hs1, hs2, show k * d₁ * q * d₁ * (a + e) = q * (k * (a + e)) * d₁ ^ 2 by ring]
    have h2 : α * (d₁ + muc) ≤ d₁ * a ^ 2 * d₁ ^ 2 := by
      have hs1 : α * (d₁ + muc) ≤ k * d₁ * q * d₁ * (2 * d₁) := by
        rw [hα_def]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hdel (by positivity : 0 ≤ k * d₁ * q))
          hdm_2d (by positivity) (by positivity)
      have hs2 : (2 * k * q) * d₁ ^ 3 ≤ a ^ 2 * d₁ ^ 3 :=
        mul_le_mul_of_nonneg_right hkq_a2 (pow_nonneg hd₁.le 3)
      linarith only [hs1, hs2, show k * d₁ * q * d₁ * (2 * d₁) = (2 * k * q) * d₁ ^ 3 by ring,
        show a ^ 2 * d₁ ^ 3 = d₁ * a ^ 2 * d₁ ^ 2 by ring]
    have hsub : a ^ 2 * d₁ ^ 2 ≤ P1_00 + P1_01 * w01 :=
      (mul_le_mul hp01_1 hw01_1 (sq_nonneg d₁) hP01_nn).trans (le_add_of_nonneg_left hP00)
    have h3 : (d₁ + q) * a ^ 2 * d₁ ^ 2 ≤ (d₁ + q) * (P1_00 + P1_01 * w01) :=
      (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ d₁ + q)).trans_eq' (by ring)
    linarith only [h1, h2, h3, show α * (a + e + d₁ + muc) = α * (a + e) + α * (d₁ + muc) by ring,
      show q * a ^ 2 * d₁ ^ 2 + d₁ * a ^ 2 * d₁ ^ 2 = (d₁ + q) * a ^ 2 * d₁ ^ 2 by ring]
  have h_21 : 8 * c * α ≤ (d₁ + q) * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) := by
    have h12 : k * d₁ * q * δ ≤ a * d₁ * q * d₁ :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right hk_le_a (by positivity : 0 ≤ d₁ * q))
        hdel hδ (by positivity) |>.trans_eq' (by ring) |>.trans_eq (by ring)
    have h1 : 5 * c * α ≤ q * (5 * a * c * d₁ ^ 2) := by
      rw [hα_def]
      exact (mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 5 * c)).trans_eq (by ring)
    have h2 : c * α ≤ q * (a * c * d₁ ^ 2) := by
      rw [hα_def]
      exact (mul_le_mul_of_nonneg_left h12 hc.le).trans_eq (by ring)
    have h3 : 4 * c * α ≤ d₁ * (4 * a * c * e * d₁) := by
      have h13 : a * d₁ * q * d₁ ≤ a * d₁ * e * d₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_e (by positivity)) hd₁.le
      rw [hα_def]
      exact (mul_le_mul_of_nonneg_left (h12.trans h13) (by positivity : 0 ≤ 4 * c)).trans_eq
        (by ring)
    have hp20 : 5 * a * c * d₁ ^ 2 ≤ P1_20 * w01 :=
      mul_le_mul hp20_ge hw01_1 (sq_nonneg d₁) hP20_nn
    have hp01 : a * c * d₁ ^ 2 ≤ P1_01 * w20 :=
      mul_le_mul hp01_ge hw20_ge (sq_nonneg d₁) hP01_nn
    have hp10 : 4 * a * c * e * d₁ ≤ P1_10 * w11 :=
      mul_le_mul hp10_ge hw11_ge hd₁.le hP10_nn
    have hsum_q : q * (5 * a * c * d₁ ^ 2 + a * c * d₁ ^ 2) ≤
        q * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) :=
      mul_le_mul_of_nonneg_left
        (le_trans (add_le_add hp20 hp01) (le_add_of_nonneg_right (mul_nonneg hP10_nn hw11_nn))) hq
    have hsum_d : d₁ * (4 * a * c * e * d₁) ≤
        d₁ * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) :=
      mul_le_mul_of_nonneg_left
        (le_trans hp10 (le_add_of_nonneg_left
          (add_nonneg (mul_nonneg hP20_nn hw01_nn) (mul_nonneg hP01_nn hw20_nn)))) hd₁.le
    have h4 : q * (5 * a * c * d₁ ^ 2 + a * c * d₁ ^ 2) + d₁ * (4 * a * c * e * d₁) ≤
        (d₁ + q) * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) := by
      linarith only [hsum_q, hsum_d, show (d₁ + q) * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) =
        q * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) +
        d₁ * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) by ring]
    linarith only [h1, h2, h3, h4, mul_nonneg hc.le hα_nn,
      show q * (5 * a * c * d₁ ^ 2 + a * c * d₁ ^ 2) =
        q * (5 * a * c * d₁ ^ 2) + q * (a * c * d₁ ^ 2) by ring]
  exact ⟨h_12, h_02, h_21⟩

private lemma d1_ge_muc_slots_low {muc δ q r k γ : ℝ}
    (hμ : 0 < muc) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ) :
    let d₁ := muc + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let w01 := muc ^ 2 + d₁ ^ 2
    let w11 := 2 * (muc + d₁)
    let P1_00 := e * a * c * (a + c)
    let P1_10 := 2 * a * c * (a + c + e)
    let α := k * d₁ * q * δ
    α * (4 * c ^ 2 + 4 * a * c + 2 * (e + d₁ + muc) * c) ≤
      (d₁ + q) * (P1_10 * w01 + P1_00 * w11) ∧
    α * (e + d₁ + muc) * (c ^ 2 + a * c) ≤ (d₁ + q) * (P1_00 * w01) := by
  intro d₁ e a c w01 w11 P1_00 P1_10 α
  obtain ⟨hd₁, he, ha, hc, hdel, hk_le_a, hq_le_e⟩ := d1_ge_muc_setup hμ hδ hq hr hk hγ
  change 0 < d₁ at hd₁; change 0 < e at he; change 0 < a at ha; change 0 < c at hc
  change δ ≤ d₁ at hdel; change k ≤ a at hk_le_a; change q ≤ e at hq_le_e
  have hdm : δ * (d₁ + muc) ≤ d₁ ^ 2 := by
    rw [show d₁ ^ 2 = δ * (d₁ + muc) + muc ^ 2 by dsimp [d₁]; ring]
    exact le_add_of_nonneg_right (sq_nonneg muc)
  have hw01_ge : d₁ ^ 2 ≤ w01 := by dsimp [w01]; exact le_add_of_nonneg_left (sq_nonneg muc)
  have hw11_ge : 2 * d₁ ≤ w11 := by dsimp [w11]; linarith only [hμ]
  have hw11_nn : 0 ≤ w11 := by dsimp [w11]; positivity
  have hP00_def : P1_00 = e * a * c * (a + c) := rfl; have hα_def : α = k * d₁ * q * δ := rfl
  have hP10_def : P1_10 = 2 * a * c * (a + c + e) := rfl
  clear_value d₁ e a c w01 w11 P1_00 P1_10 α
  have h_11 : α * (4 * c ^ 2 + 4 * a * c + 2 * (e + d₁ + muc) * c) ≤
      (d₁ + q) * (P1_10 * w01 + P1_00 * w11) := by
    have hkd : k * d₁ * q * δ ≤ a * d₁ * q * d₁ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk_le_a (by positivity : 0 ≤ d₁ * q))
        hdel hδ (by positivity) |>.trans_eq' (by ring) |>.trans_eq (by ring)
    have hkd_e : k * d₁ * q * δ ≤ a * d₁ * e * d₁ :=
      hkd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_le_e (by positivity)) hd₁.le)
    have h1 : α * (2 * c ^ 2 + 2 * a * c + 2 * e * c) ≤ q * (2 * a * c * (a + c + e) * d₁ ^ 2) := by
      rw [hα_def, show 2 * c ^ 2 + 2 * a * c + 2 * e * c = 2 * c * (a + c + e) by ring]
      exact (mul_le_mul_of_nonneg_right hkd (by positivity : 0 ≤ 2 * c * (a + c + e))).trans_eq
        (by ring)
    have h2 : α * (2 * c ^ 2 + 2 * a * c) ≤ d₁ * (2 * e * a * c * (a + c) * d₁) := by
      rw [hα_def, show 2 * c ^ 2 + 2 * a * c = 2 * c * (a + c) by ring]
      exact (mul_le_mul_of_nonneg_right hkd_e (by positivity : 0 ≤ 2 * c * (a + c))).trans_eq
        (by ring)
    have h3 : α * (2 * (d₁ + muc) * c) ≤ d₁ * (2 * a * c * e * d₁ ^ 2) := by
      have hka_qe : k * q ≤ a * e := mul_le_mul hk_le_a hq_le_e hq ha.le
      have hs := mul_le_mul hka_qe hdm (by positivity) (by positivity)
      rw [hα_def]
      exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2 * c * d₁)).trans_eq'
        (by ring) |>.trans_eq (by ring)
    have ha1 : 2 * a * c * (a + c + e) * d₁ ^ 2 ≤ P1_10 * w01 := by
      rw [hP10_def]
      exact mul_le_mul_of_nonneg_left hw01_ge (by positivity)
    have ha2 : 2 * a * c * e * d₁ ^ 2 ≤ P1_10 * w01 := by
      rw [hP10_def]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
        hw01_ge (sq_nonneg d₁) (by positivity)
    have hb1 : 2 * e * a * c * (a + c) * d₁ ≤ P1_00 * w11 := by
      rw [hP00_def]
      exact (mul_le_mul_of_nonneg_left hw11_ge (by positivity : 0 ≤ e * a * c * (a + c))).trans_eq'
        (by ring)
    have h4 : q * (2 * a * c * (a + c + e) * d₁ ^ 2) +
          d₁ * (2 * e * a * c * (a + c) * d₁ + 2 * a * c * e * d₁ ^ 2) ≤
        (d₁ + q) * (P1_10 * w01 + P1_00 * w11) := by
      have hq1 := mul_le_mul_of_nonneg_left ha1 hq
      have hd_1 := mul_le_mul_of_nonneg_left ha2 hd₁.le
      have hd_2 := mul_le_mul_of_nonneg_left hb1 hd₁.le
      have hq_extra : 0 ≤ q * (P1_00 * w11) := by rw [hP00_def]; positivity
      linarith only [hq1, hd_1, hd_2, hq_extra,
        show (d₁ + q) * (P1_10 * w01 + P1_00 * w11) =
          q * (P1_10 * w01) + d₁ * (P1_10 * w01) + d₁ * (P1_00 * w11) + q * (P1_00 * w11) by ring]
    linarith only [h1, h2, h3, h4,
      show α * (4 * c ^ 2 + 4 * a * c + 2 * (e + d₁ + muc) * c) =
        α * (2 * c ^ 2 + 2 * a * c + 2 * e * c) + α * (2 * c ^ 2 + 2 * a * c) +
          α * (2 * (d₁ + muc) * c) by ring]
  have h_01 : α * (e + d₁ + muc) * (c ^ 2 + a * c) ≤ (d₁ + q) * (P1_00 * w01) := by
    have h1 : α * e * (c ^ 2 + a * c) ≤ q * (e * a * c * (a + c) * d₁ ^ 2) := by
      have hs := mul_le_mul_of_nonneg_right hk_le_a
        (by positivity : 0 ≤ d₁ * q * d₁ * e * (c * (a + c)))
      have hs0 : k * d₁ * q * δ ≤ k * d₁ * q * d₁ :=
        mul_le_mul_of_nonneg_left hdel (by positivity : 0 ≤ k * d₁ * q)
      rw [hα_def, show c ^ 2 + a * c = c * (a + c) by ring]
      have h1a := mul_le_mul_of_nonneg_right hs0 (by positivity : 0 ≤ e * (c * (a + c)))
      linarith only [h1a, hs,
        show α * e * (c * (a + c)) = (k * d₁ * q * δ) * (e * (c * (a + c))) by
          rw [hα_def]; ring,
        show (k * d₁ * q * d₁) * (e * (c * (a + c))) =
          k * (d₁ * q * d₁ * e * (c * (a + c))) by ring,
        show a * (d₁ * q * d₁ * e * (c * (a + c))) =
          q * (e * a * c * (a + c) * d₁ ^ 2) by ring]
    have h2 : α * (d₁ + muc) * (c ^ 2 + a * c) ≤ d₁ * (e * a * c * (a + c) * d₁ ^ 2) := by
      have hka_qe : k * q ≤ a * e := mul_le_mul hk_le_a hq_le_e hq ha.le
      have hs := mul_le_mul hka_qe hdm (by positivity) (by positivity)
      rw [hα_def, show c ^ 2 + a * c = c * (a + c) by ring]
      exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ d₁ * (c * (a + c)))).trans_eq'
        (by ring) |>.trans_eq (by ring)
    have h3 : (d₁ + q) * (e * a * c * (a + c) * d₁ ^ 2) ≤ (d₁ + q) * (P1_00 * w01) := by
      rw [hP00_def]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw01_ge (by positivity))
        (by positivity)
    linarith only [h1, h2, h3,
      show α * (e + d₁ + muc) * (c ^ 2 + a * c) =
        α * e * (c ^ 2 + a * c) + α * (d₁ + muc) * (c ^ 2 + a * c) by ring,
      show q * (e * a * c * (a + c) * d₁ ^ 2) + d₁ * (e * a * c * (a + c) * d₁ ^ 2) =
        (d₁ + q) * (e * a * c * (a + c) * d₁ ^ 2) by ring]
  exact ⟨h_11, h_01⟩

private lemma wp_ineq_d1 {x Y w00 w10 w20 w30 w01 w11 P1_00 P1_10 P1_20 P1_01 P1_11 : ℝ}
    (hx : 0 ≤ x) (hY : 0 ≤ Y) (hw00 : 0 ≤ w00) (hw10 : 0 ≤ w10) (hw20 : 0 ≤ w20)
    (hw30 : 0 ≤ w30) (hw01 : 0 ≤ w01) (hw11 : 0 ≤ w11) (hP00 : 0 ≤ P1_00)
    (hP10 : 0 ≤ P1_10) (hP20 : 0 ≤ P1_20) (hP01 : 0 ≤ P1_01) (hP11 : 0 ≤ P1_11) :
    let W_y0 := x ^ 4 + w30 * x ^ 3 + w20 * x ^ 2 + w10 * x + w00
    let P1_y0 := x ^ 4 + P1_11 * x ^ 3 + P1_20 * x ^ 2 + P1_10 * x + P1_00
    (P1_01 * w11 + P1_11 * w01) * x * Y ^ 2 +
    (P1_00 + P1_01 * w01) * Y ^ 2 +
    (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) * x ^ 2 * Y +
    (P1_10 * w01 + P1_00 * w11) * x * Y +
    (P1_00 * w01) * Y ≤
    (W_y0 + (2 * x ^ 2 + w11 * x + w01) * Y + Y ^ 2) *
      (P1_y0 + (2 * x ^ 2 + P1_11 * x + P1_01) * Y + Y ^ 2) := by
  intro W_y0 P1_y0
  let W_val := W_y0 + (2 * x ^ 2 + w11 * x + w01) * Y + Y ^ 2
  let P_used := P1_20 * x ^ 2 + P1_10 * x + P1_00 + (P1_11 * x + P1_01) * Y
  have hPu_nn : 0 ≤ P_used := by dsimp [P_used]; positivity
  have hP_le : P_used ≤ P1_y0 + (2 * x ^ 2 + P1_11 * x + P1_01) * Y + Y ^ 2 := by
    have hrem : 0 ≤ x ^ 4 + P1_11 * x ^ 3 + 2 * x ^ 2 * Y + Y ^ 2 := by positivity
    dsimp [P1_y0, P_used]; linarith only [hrem]
  have hW_le : w20 * x ^ 2 + w11 * x * Y + w01 * Y + Y ^ 2 ≤ W_val := by
    have hrem : 0 ≤ x ^ 4 + w30 * x ^ 3 + w10 * x + w00 + 2 * x ^ 2 * Y := by positivity
    dsimp [W_val, W_y0]; linarith only [hrem]
  have hw2 : (w20 * x ^ 2) * (P1_01 * Y) ≤ (w20 * x ^ 2) * P_used :=
    mul_le_mul_of_nonneg_left (by
      have h0 : 0 ≤ P1_20 * x ^ 2 + P1_10 * x + P1_00 + P1_11 * x * Y := by positivity
      dsimp [P_used]; linarith only [h0]) (by positivity)
  have hw1 : (w11 * x * Y) * (P1_10 * x + P1_00 + P1_01 * Y) ≤ (w11 * x * Y) * P_used :=
    mul_le_mul_of_nonneg_left (by
      have h0 : 0 ≤ P1_20 * x ^ 2 + P1_11 * x * Y := by positivity
      dsimp [P_used]; linarith only [h0]) (by positivity)
  have hy2 : Y ^ 2 * P1_00 ≤ Y ^ 2 * P_used :=
    mul_le_mul_of_nonneg_left (by
      have h0 : 0 ≤ P1_20 * x ^ 2 + P1_10 * x + (P1_11 * x + P1_01) * Y := by positivity
      dsimp [P_used]; linarith only [h0]) (sq_nonneg Y)
  have hW_nn : 0 ≤ W_val := by dsimp [W_val, W_y0]; positivity
  have hWP : (w20 * x ^ 2 + w11 * x * Y + w01 * Y + Y ^ 2) * P_used ≤
      W_val * (P1_y0 + (2 * x ^ 2 + P1_11 * x + P1_01) * Y + Y ^ 2) :=
    mul_le_mul hW_le hP_le (by positivity) hW_nn
  have hlhs : (P1_01 * w11 + P1_11 * w01) * x * Y ^ 2 +
      (P1_00 + P1_01 * w01) * Y ^ 2 +
      (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) * x ^ 2 * Y +
      (P1_10 * w01 + P1_00 * w11) * x * Y + (P1_00 * w01) * Y =
      (w20 * x ^ 2) * (P1_01 * Y) + (w11 * x * Y) * (P1_10 * x + P1_00 + P1_01 * Y) +
      (w01 * Y) * P_used + Y ^ 2 * P1_00 := by
    dsimp only [P_used]; ring
  linarith only [hlhs, hw2, hw1, hy2, hWP,
    show (w20 * x ^ 2 + w11 * x * Y + w01 * Y + Y ^ 2) * P_used =
      (w20 * x ^ 2) * P_used + (w11 * x * Y) * P_used + (w01 * Y) * P_used +
      Y ^ 2 * P_used by ring]

private lemma coupled_im_pos_of_d1_ge_muc {x y muc δ q r k γ : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hμ : 0 < muc) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hk : 0 < k) (hγ : 0 < γ) :
    let d₁ := muc + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let A : ℂ := ⟨x, y⟩ * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * ⟨x + muc, y⟩ * ⟨x + d₁, y⟩
    let B : ℂ := ⟨x + c, y⟩ *
      (⟨x + muc, y⟩ * ⟨x + d₁, y⟩ * ⟨x + a, y⟩ * (d₁ + q : ℝ) +
        ((k * d₁ * q * δ : ℝ) : ℂ))
    0 ≤ (A * star B).im := by
  intro d₁ e a c A B
  let Y := y ^ 2
  have hY : 0 < Y := sq_pos_of_pos hy
  obtain ⟨hd₁, he, ha, hc, _, _, _⟩ := d1_ge_muc_setup hμ hδ hq hr hk hγ
  let w00 := muc ^ 2 * d₁ ^ 2; let w10 := 2 * muc * d₁ * (muc + d₁)
  let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2; let w30 := 2 * (muc + d₁)
  let w01 := muc ^ 2 + d₁ ^ 2; let w11 := 2 * (muc + d₁)
  let P1_00 := e * a * c * (a + c); let P1_10 := 2 * a * c * (a + c + e)
  let P1_20 := c ^ 2 + 5 * a * c + a ^ 2; let P1_01 := c ^ 2 + a * c + a ^ 2
  let P1_11 := 2 * (a + c); let α := k * d₁ * q * δ
  obtain ⟨h_12, h_02, h_21⟩ := d1_ge_muc_slots_top hμ hδ hq hr hk hγ
  obtain ⟨h_11, h_01⟩ := d1_ge_muc_slots_low hμ hδ hq hr hk hγ
  let P1_y0 := x ^ 4 + P1_11 * x ^ 3 + P1_20 * x ^ 2 + P1_10 * x + P1_00
  let W_y0 := x ^ 4 + w30 * x ^ 3 + w20 * x ^ 2 + w10 * x + w00
  let W : ℂ := ⟨x + muc, y⟩ * ⟨x + d₁, y⟩
  let P1 : ℂ := ⟨x, y⟩ * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * star (⟨x + c, y⟩ * ⟨x + a, y⟩)
  let Q : ℂ := ⟨x, y⟩ * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * ⟨x + muc, y⟩ * ⟨x + d₁, y⟩ *
    star ⟨x + c, y⟩
  have hAB : (A * star B).im = (d₁ + q) * Complex.normSq W * P1.im + α * Q.im := by
    have hmul : A * star B = ((d₁ + q : ℝ) : ℂ) * ((W * star W) * P1) + ((α : ℝ) : ℂ) * Q := by
      dsimp only [A, B, W, P1, Q, α]; simp only [star_mul, star_add, star_ofReal_eq]; ring
    rw [hmul, Complex.add_im, im_ofReal_mul, im_ofReal_mul, Complex.star_def, Complex.mul_conj,
      im_ofReal_mul, ← mul_assoc]
  let W_val := W_y0 + (2 * x ^ 2 + w11 * x + w01) * Y + Y ^ 2
  let P_val := P1_y0 + (2 * x ^ 2 + P1_11 * x + P1_01) * Y + Y ^ 2
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have ⟨hw00, hw10, hw20, hw30, hw01, hw11⟩ :
      0 ≤ w00 ∧ 0 ≤ w10 ∧ 0 ≤ w20 ∧ 0 ≤ w30 ∧ 0 ≤ w01 ∧ 0 ≤ w11 := by
    dsimp [w00, w10, w20, w30, w01, w11]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have ⟨hP00, hP10, hP20, hP01, hP11⟩ :
      0 ≤ P1_00 ∧ 0 ≤ P1_10 ∧ 0 ≤ P1_20 ∧ 0 ≤ P1_01 ∧ 0 ≤ P1_11 := by
    dsimp [P1_00, P1_10, P1_20, P1_01, P1_11]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  let S := (P1_01 * w11 + P1_11 * w01) * x * Y ^ 2 + (P1_00 + P1_01 * w01) * Y ^ 2 +
    (P1_20 * w01 + P1_01 * w20 + P1_10 * w11) * x ^ 2 * Y +
    (P1_10 * w01 + P1_00 * w11) * x * Y + (P1_00 * w01) * Y
  have hW_norm : Complex.normSq W = W_val := normSq_W_eq x y muc d₁
  have hP1_im : P1.im = y * P_val := P1_im_eq x y e a c
  have hQ_im : Q.im = y * (QPos x Y e a c muc d₁ - QNeg x Y e a c muc d₁) :=
    Q_im_eq x y e a c muc d₁
  have h_wp : S ≤ W_val * P_val :=
    wp_ineq_d1 hx hY.le hw00 hw10 hw20 hw30 hw01 hw11 hP00 hP10 hP20 hP01 hP11
  have hS_eq : (d₁ + q) * S = ((d₁ + q) * (P1_01 * w11 + P1_11 * w01)) * x * Y ^ 2 +
      ((d₁ + q) * (P1_00 + P1_01 * w01)) * Y ^ 2 +
      ((d₁ + q) * (P1_20 * w01 + P1_01 * w20 + P1_10 * w11)) * x ^ 2 * Y +
      ((d₁ + q) * (P1_10 * w01 + P1_00 * w11)) * x * Y +
      ((d₁ + q) * (P1_00 * w01)) * Y := by dsimp only [S]; ring
  have hQ_eq : α * QNeg x Y e a c muc d₁ = (4 * α) * x * Y ^ 2 +
      (α * (a + e + d₁ + muc)) * Y ^ 2 + (8 * c * α) * x ^ 2 * Y +
      (α * (4 * c ^ 2 + 4 * a * c + 2 * (e + d₁ + muc) * c)) * x * Y +
      (α * (e + d₁ + muc) * (c ^ 2 + a * c)) * Y := by dsimp only [QNeg]; ring
  have hQpos_nn : 0 ≤ QPos x Y e a c muc d₁ :=
    QPos_nonneg hx hY.le he.le ha.le hc.le hμ.le hd₁.le
  clear_value Y P1_y0 W_y0 W_val P_val S W P1 Q
  have hslot_le : α * QNeg x Y e a c muc d₁ ≤ (d₁ + q) * S := by
    rw [hS_eq, hQ_eq]
    iterate 4 apply add_le_add
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_12 hx) (sq_nonneg Y)
    · exact mul_le_mul_of_nonneg_right h_02 (sq_nonneg Y)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_21 (sq_nonneg x)) hY.le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_11 hx) hY.le
    · exact mul_le_mul_of_nonneg_right h_01 hY.le
  have hdiff : 0 ≤ (d₁ + q) * W_val * P_val - α * QNeg x Y e a c muc d₁ :=
    sub_nonneg.mpr (le_trans hslot_le
      ((mul_le_mul_of_nonneg_left h_wp (add_nonneg hd₁.le hq)).trans_eq (mul_assoc _ _ _).symm))
  clear_value d₁ e a c w00 w10 w20 w30 w01 w11 P1_00 P1_10 P1_20 P1_01 P1_11 α
  rw [hAB, hW_norm, hP1_im, hQ_im]
  have hid_y : (d₁ + q) * W_val * (y * P_val) +
      α * (y * (QPos x Y e a c muc d₁ - QNeg x Y e a c muc d₁)) =
      y * (((d₁ + q) * W_val * P_val - α * QNeg x Y e a c muc d₁) +
        α * QPos x Y e a c muc d₁) := by ring
  rw [hid_y]; exact mul_nonneg hy.le (add_nonneg hdiff (mul_nonneg hα_nn hQpos_nn))

private lemma muc_ge_d1_setup {d₁ δ q r k γ : ℝ}
    (hd₁ : 0 < d₁) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ) :
    let muc := d₁ + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2
    let α := k * d₁ * q * δ
    0 < muc ∧ 0 < e ∧ 0 < a ∧ 0 < c ∧ k ≤ a ∧ d₁ ≤ muc ∧ muc ≤ c ∧ d₁ ≤ c ∧
      k * (a + e) ≤ a ^ 2 ∧ 4 * α ≤ q * k * muc ^ 2 ∧ α ≤ q * k * d₁ * muc ∧
      α ≤ q * a * d₁ * muc ∧ muc ^ 2 ≤ w20 := by
  intro muc e a c w20 α
  have hμ : 0 < muc := by dsimp [muc]; linarith only [hd₁, hδ]
  have he : 0 < e := by dsimp [e]; linarith only [hμ, hq, hr]
  have ha : 0 < a := by dsimp [a]; linarith only [hk, he]
  have hc : 0 < c := by dsimp [c]; linarith only [hγ, hμ]
  have hk_le_a : k ≤ a := by dsimp [a, e]; linarith only [hμ, hq, hr]
  have hd_le_μ : d₁ ≤ muc := by dsimp [muc]; linarith only [hδ]
  have hδ_le_μ : δ ≤ muc := by dsimp [muc]; linarith only [hd₁]
  have hμ_le_c : muc ≤ c := by dsimp [c]; linarith only [hγ]
  have hd_le_c : d₁ ≤ c := le_trans hd_le_μ hμ_le_c
  have h4dδ : 4 * d₁ * δ ≤ muc ^ 2 := by
    rw [show muc ^ 2 = 4 * d₁ * δ + (d₁ - δ) ^ 2 by dsimp [muc]; ring]
    exact le_add_of_nonneg_right (sq_nonneg (d₁ - δ))
  have hkae : k * (a + e) ≤ a ^ 2 := by dsimp [a]; nlinarith only [sq_nonneg e]
  have h4α : 4 * α ≤ q * k * muc ^ 2 := by
    dsimp [α]
    exact (mul_le_mul_of_nonneg_left h4dδ (mul_nonneg hq hk.le)).trans_eq' (by ring) |>.trans_eq
      (by ring)
  have hα_dm : α ≤ q * k * d₁ * muc := by
    dsimp [α]
    exact (mul_le_mul_of_nonneg_left hδ_le_μ
      (mul_nonneg (mul_nonneg hk.le hd₁.le) hq)).trans_eq (by ring)
  have hα_am : α ≤ q * a * d₁ * muc := le_trans hα_dm (by gcongr)
  have hw20_ge : muc ^ 2 ≤ w20 := by
    dsimp [w20]; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  exact ⟨hμ, he, ha, hc, hk_le_a, hd_le_μ, hμ_le_c, hd_le_c, hkae, h4α, hα_dm, hα_am, hw20_ge⟩

private lemma muc_ge_d1_slots_543 {d₁ δ q r k γ : ℝ}
    (hd₁ : 0 < d₁) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ) :
    let muc := d₁ + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let P1_00 := e * a * c * (a + c)
    let P1_10 := 2 * a * c * (a + c + e)
    let P1_20 := c ^ 2 + 5 * a * c + a ^ 2
    let P1_30 := 2 * (a + c)
    let w10 := 2 * muc * d₁ * (muc + d₁)
    let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2
    let w30 := 2 * (muc + d₁)
    let α := k * d₁ * q * δ
    4 * α ≤ q * (w20 * P1_30) ∧
    α * (8 * c + 3 * (a + e + d₁ + muc)) ≤ q * (w20 * P1_20) ∧
    α * (4 * c ^ 2 + 4 * a * c + 6 * (e + d₁ + muc) * c +
      2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁)) ≤
      q * (w30 * P1_00 + w20 * P1_10 + w10 * P1_20) := by
  intro muc e a c P1_00 P1_10 P1_20 P1_30 w10 w20 w30 α
  obtain ⟨hμ, he, ha, hc, hk_le_a, _, hμ_le_c, hd_le_c, hkae, h4α, _, hα_am, hw20_ge⟩ :=
    muc_ge_d1_setup hd₁ hδ hq hr hk hγ
  change 0 < muc at hμ; change 0 < e at he; change 0 < a at ha; change 0 < c at hc
  change k ≤ a at hk_le_a; change muc ≤ c at hμ_le_c; change d₁ ≤ c at hd_le_c
  change k * (a + e) ≤ a ^ 2 at hkae; change 4 * α ≤ q * k * muc ^ 2 at h4α
  change α ≤ q * a * d₁ * muc at hα_am; change muc ^ 2 ≤ w20 at hw20_ge
  have hdm2c : d₁ + muc ≤ 2 * c := by linarith only [hd_le_c, hμ_le_c]
  have hp3 : k ≤ P1_30 := by dsimp [P1_30]; linarith only [hk_le_a, hc, ha]
  have hp2 : 14 * a * c + 3 * a ^ 2 ≤ 4 * P1_20 := by
    dsimp [P1_20]; nlinarith only [sq_nonneg c, mul_nonneg ha.le hc.le, sq_nonneg a]
  have hP20_ge : 3 * a * c + a * c ≤ P1_20 := by
    dsimp only [P1_20]; nlinarith only [sq_nonneg c, mul_nonneg ha.le hc.le, sq_nonneg a]
  have hae : a * c * (a + c) + a * c * (a + e) ≤ P1_10 := by
    dsimp only [P1_10]; nlinarith only [mul_nonneg ha.le (sq_nonneg c),
      mul_nonneg (mul_nonneg ha.le hc.le) he.le]
  have hw20_sub : muc ^ 2 + 4 * muc * d₁ ≤ w20 := by
    dsimp only [w20]; exact le_add_of_nonneg_right (sq_nonneg d₁)
  have hP10_def : P1_10 = 2 * a * c * (a + c + e) := rfl
  have hw10_def : w10 = 2 * muc * d₁ * (muc + d₁) := rfl
  have hP00_def : P1_00 = e * a * c * (a + c) := rfl; have hw30_def : w30 = 2 * (muc + d₁) := rfl
  have ⟨hα_nn, hw10_nn, hw20_nn, hP10_nn, hP20_nn, hP30_nn⟩ :
      0 ≤ α ∧ 0 ≤ w10 ∧ 0 ≤ w20 ∧ 0 ≤ P1_10 ∧ 0 ≤ P1_20 ∧ 0 ≤ P1_30 := by
    dsimp only [α, w10, w20, P1_10, P1_20, P1_30]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  clear_value muc e a c P1_00 P1_10 P1_20 P1_30 w10 w20 w30 α
  -- Slot (5, 0):
  have h_50 : 4 * α ≤ q * (w20 * P1_30) := by
    have hkm : k * muc ^ 2 ≤ w20 * P1_30 :=
      (mul_le_mul hp3 hw20_ge (sq_nonneg muc) hP30_nn).trans_eq (mul_comm _ _)
    exact h4α.trans ((mul_le_mul_of_nonneg_left hkm hq).trans_eq' (mul_assoc q k (muc ^ 2)).symm)
  -- Slot (4, 0):
  have h_40 : α * (8 * c + 3 * (a + e + d₁ + muc)) ≤ q * (w20 * P1_20) := by
    have h1 : 4 * (α * (8 * c)) ≤ q * muc ^ 2 * (8 * a * c) := by
      have hs1 := mul_le_mul_of_nonneg_left h4α (by positivity : 0 ≤ 8 * c)
      have hs2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le_a hq) (sq_nonneg muc)
      have hs3 := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 8 * c)
      linarith only [hs1, hs3,
        show 4 * (α * (8 * c)) = 8 * c * (4 * α) by ring,
        show 8 * c * (q * a * muc ^ 2) = q * muc ^ 2 * (8 * a * c) by ring]
    have h2 : 4 * (α * (3 * (a + e))) ≤ q * muc ^ 2 * (3 * a ^ 2) := by
      have hs1 := mul_le_mul_of_nonneg_left h4α (by positivity : 0 ≤ 3 * (a + e))
      have hs2 := mul_le_mul_of_nonneg_left hkae (by positivity : 0 ≤ 3 * q * muc ^ 2)
      linarith only [hs1, hs2,
        show 4 * (α * (3 * (a + e))) = 3 * (a + e) * (4 * α) by ring,
        show 3 * (a + e) * (q * k * muc ^ 2) = 3 * q * muc ^ 2 * (k * (a + e)) by ring,
        show 3 * q * muc ^ 2 * a ^ 2 = q * muc ^ 2 * (3 * a ^ 2) by ring]
    have h3 : 4 * (α * (3 * (d₁ + muc))) ≤ q * muc ^ 2 * (6 * a * c) := by
      have hs1 := mul_le_mul (mul_le_mul_of_nonneg_left hdm2c (by norm_num : (0 : ℝ) ≤ 3))
        h4α (mul_nonneg (by norm_num) hα_nn) (by positivity : 0 ≤ 3 * (2 * c))
      have hs2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_a hq) (sq_nonneg muc))
        (by positivity : 0 ≤ 3 * (2 * c))
      linarith only [hs1, hs2,
        show 4 * (α * (3 * (d₁ + muc))) = 3 * (d₁ + muc) * (4 * α) by ring,
        show 3 * (2 * c) * (q * a * muc ^ 2) = q * muc ^ 2 * (6 * a * c) by ring]
    have h5 : q * muc ^ 2 * (14 * a * c + 3 * a ^ 2) ≤ 4 * (q * (w20 * P1_20)) := by
      have hs := mul_le_mul hw20_ge hp2 (by positivity : 0 ≤ 14 * a * c + 3 * a ^ 2) hw20_nn
      have h5a := mul_le_mul_of_nonneg_left hs hq
      linarith only [h5a,
        show q * muc ^ 2 * (14 * a * c + 3 * a ^ 2) = q * (muc ^ 2 * (14 * a * c + 3 * a ^ 2))
          by ring]
    linarith only [h1, h2, h3, h5,
      show 4 * (α * (8 * c + 3 * (a + e + d₁ + muc))) =
        4 * (α * (8 * c)) + 4 * (α * (3 * (a + e))) + 4 * (α * (3 * (d₁ + muc))) by ring,
      show q * muc ^ 2 * (8 * a * c) + q * muc ^ 2 * (3 * a ^ 2) +
          q * muc ^ 2 * (6 * a * c) =
        q * muc ^ 2 * (14 * a * c + 3 * a ^ 2) by ring]
  -- Slot (3, 0):
  have h_30 : α * (4 * c ^ 2 + 4 * a * c + 6 * (e + d₁ + muc) * c +
      2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁)) ≤
      q * (w30 * P1_00 + w20 * P1_10 + w10 * P1_20) := by
    have h1 : α * (4 * c ^ 2 + 4 * a * c) ≤ q * (muc ^ 2 * (a * c * (a + c))) := by
      have hs1 := mul_le_mul_of_nonneg_left h4α (by positivity : 0 ≤ c ^ 2 + a * c)
      have hs2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_a hq) (sq_nonneg muc))
        (by positivity : 0 ≤ c ^ 2 + a * c)
      linarith only [hs1, hs2,
        show α * (4 * c ^ 2 + 4 * a * c) = (c ^ 2 + a * c) * (4 * α) by ring,
        show (c ^ 2 + a * c) * (q * a * muc ^ 2) = q * (muc ^ 2 * (a * c * (a + c))) by ring]
    have h2 : α * (2 * (d₁ * a + d₁ * e + muc * a + muc * e)) ≤
        q * (muc ^ 2 * (a * c * (a + e))) := by
      have hs1 := mul_le_mul (mul_le_mul_of_nonneg_right hdm2c (by positivity : 0 ≤ a + e))
        h4α (mul_nonneg (by norm_num) hα_nn) (by positivity : 0 ≤ 2 * c * (a + e))
      have hs2 := mul_le_mul_of_nonneg_left hkae (by positivity : 0 ≤ 2 * q * muc ^ 2 * c)
      have hpos_ae : 0 ≤ 2 * q * muc ^ 2 * c * (a * e) := by positivity
      have h2le : 2 * (α * (2 * (d₁ * a + d₁ * e + muc * a + muc * e))) ≤
          2 * (q * (muc ^ 2 * (a * c * (a + e)))) := by
        linarith only [hs1, hs2, hpos_ae,
          show 2 * (α * (2 * (d₁ * a + d₁ * e + muc * a + muc * e))) =
            (d₁ + muc) * (a + e) * (4 * α) by ring,
          show 2 * c * (a + e) * (q * k * muc ^ 2) =
            2 * q * muc ^ 2 * c * (k * (a + e)) by ring,
          show 2 * (q * (muc ^ 2 * (a * c * (a + e)))) =
            2 * q * muc ^ 2 * c * a ^ 2 + 2 * q * muc ^ 2 * c * (a * e) by ring]
      linarith only [h2le]
    have h3 : α * (6 * e * c) ≤ q * ((4 * muc * d₁) * P1_10) := by
      have hsub : 3 * (a * c * e) ≤ 4 * (a * c * (a + c + e)) := by
        linarith only [show 0 ≤ 4 * a * c * (a + c) + a * c * e by positivity]
      have hs1 := mul_le_mul_of_nonneg_right hα_am (by positivity : 0 ≤ 6 * e * c)
      have hs2 := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ q * (4 * muc * d₁))
      have h2le : 2 * (α * (6 * e * c)) ≤ 2 * (q * ((4 * muc * d₁) * P1_10)) := by
        rw [hP10_def]
        linarith only [hs1, hs2,
          show 2 * (q * a * d₁ * muc * (6 * e * c)) =
            q * (4 * muc * d₁) * (3 * (a * c * e)) by ring,
          show 2 * (q * ((4 * muc * d₁) * (2 * a * c * (a + c + e)))) =
            q * (4 * muc * d₁) * (4 * (a * c * (a + c + e))) by ring]
      linarith only [h2le]
    have h4 : α * (6 * (d₁ + muc) * c + 2 * muc * d₁) ≤ q * (w10 * P1_20) := by
      have h4a : α * (6 * (d₁ + muc) * c) ≤ q * (w10 * (3 * a * c)) :=
        (mul_le_mul_of_nonneg_right hα_am (by positivity)).trans_eq (by rw [hw10_def]; ring)
      have h4b : α * (2 * muc * d₁) ≤ q * (w10 * (a * c)) := by
        have hmd_le : muc * d₁ ≤ (muc + d₁) * c :=
          mul_le_mul (le_add_of_nonneg_right hd₁.le) hd_le_c hd₁.le (by positivity)
        have hs1 : α * (2 * muc * d₁) ≤ q * a * d₁ * muc * (2 * muc * d₁) :=
          mul_le_mul_of_nonneg_right hα_am (by positivity)
        have hs2 : q * a * d₁ * muc * (2 * (muc * d₁)) ≤
            q * a * d₁ * muc * (2 * ((muc + d₁) * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmd_le (by norm_num : (0 : ℝ) ≤ 2))
            (by positivity : 0 ≤ q * a * d₁ * muc)
        linarith only [hs1, hs2,
          show q * a * d₁ * muc * (2 * (muc * d₁)) = q * a * d₁ * muc * (2 * muc * d₁) by ring,
          show q * a * d₁ * muc * (2 * ((muc + d₁) * c)) = q * (w10 * (a * c)) by
            rw [hw10_def]; ring]
      have h4c : w10 * (3 * a * c) + w10 * (a * c) ≤ w10 * P1_20 := by
        have h4c0 := mul_le_mul_of_nonneg_left hP20_ge hw10_nn
        linarith only [h4c0,
          show w10 * (3 * a * c + a * c) = w10 * (3 * a * c) + w10 * (a * c) by ring]
      linarith only [h4a, h4b, mul_le_mul_of_nonneg_left h4c hq,
        show α * (6 * (d₁ + muc) * c + 2 * muc * d₁) =
          α * (6 * (d₁ + muc) * c) + α * (2 * muc * d₁) by ring,
        show q * (w10 * (3 * a * c)) + q * (w10 * (a * c)) =
          q * (w10 * (3 * a * c) + w10 * (a * c)) by ring]
    have h5 : α * (2 * e * a) ≤ q * (w30 * P1_00) := by
      have h_core : 2 * e * a * a * c * muc ≤ w30 * P1_00 := by
        have hsub : a ≤ a + c := le_add_of_nonneg_right hc.le
        have h2m : 2 * muc ≤ 2 * (muc + d₁) := by linarith only [hd₁]
        rw [hw30_def, hP00_def]
        exact (mul_le_mul h2m
          (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ e * a * c))
          (by positivity : 0 ≤ e * a * c * a) (by positivity)).trans_eq' (by ring)
      have hs1 := mul_le_mul_of_nonneg_right hα_am (by positivity : 0 ≤ 2 * e * a)
      have hs2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd_le_c (by positivity : 0 ≤ q * a))
        (by positivity : 0 ≤ muc * (2 * e * a))
      have hs3 := mul_le_mul_of_nonneg_left h_core hq
      linarith only [hs1, hs2, hs3,
        show q * a * d₁ * muc * (2 * e * a) = q * a * d₁ * (muc * (2 * e * a)) by ring,
        show q * a * c * (muc * (2 * e * a)) = q * (2 * e * a * a * c * muc) by ring]
    have h12 : muc ^ 2 * (a * c * (a + c)) + muc ^ 2 * (a * c * (a + e)) +
        (4 * muc * d₁) * P1_10 ≤ w20 * P1_10 := by
      have hs1 := mul_le_mul_of_nonneg_left hae (sq_nonneg muc)
      have hs2 := mul_le_mul_of_nonneg_right hw20_sub hP10_nn
      linarith only [hs1, hs2,
        show muc ^ 2 * (a * c * (a + c)) + muc ^ 2 * (a * c * (a + e)) =
          muc ^ 2 * (a * c * (a + c) + a * c * (a + e)) by ring,
        show (muc ^ 2 + 4 * muc * d₁) * P1_10 =
          muc ^ 2 * P1_10 + (4 * muc * d₁) * P1_10 by ring]
    linarith only [h1, h2, h3, h4, h5, mul_le_mul_of_nonneg_left h12 hq,
      show α * (4 * c ^ 2 + 4 * a * c + 6 * (e + d₁ + muc) * c +
          2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁)) =
        α * (4 * c ^ 2 + 4 * a * c) + α * (2 * (d₁ * a + d₁ * e + muc * a + muc * e)) +
          α * (6 * e * c) + α * (6 * (d₁ + muc) * c + 2 * muc * d₁) + α * (2 * e * a) by ring,
      show q * (muc ^ 2 * (a * c * (a + c))) + q * (muc ^ 2 * (a * c * (a + e))) +
          q * ((4 * muc * d₁) * P1_10) =
        q * (muc ^ 2 * (a * c * (a + c)) + muc ^ 2 * (a * c * (a + e)) +
          (4 * muc * d₁) * P1_10) by ring,
      show q * (w30 * P1_00 + w20 * P1_10 + w10 * P1_20) =
        q * (w20 * P1_10) + q * (w10 * P1_20) + q * (w30 * P1_00) by ring]
  exact ⟨h_50, h_40, h_30⟩

private lemma muc_ge_d1_slot_20 {d₁ δ q r k γ : ℝ}
    (hd₁ : 0 < d₁) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ) :
    let muc := d₁ + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let α := k * d₁ * q * δ
    let P1_20 := c ^ 2 + 5 * a * c + a ^ 2
    let P1_10 := 2 * a * c * (a + c + e)
    let P1_00 := e * a * c * (a + c)
    let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2
    let w10 := 2 * muc * d₁ * (muc + d₁)
    let w00 := muc ^ 2 * d₁ ^ 2
    α * (3 * (e + d₁ + muc) * (c ^ 2 + a * c) +
      4 * (d₁ * e + muc * e + muc * d₁) * c +
      (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e)) ≤
      q * (w20 * P1_00 + w10 * P1_10 + w00 * P1_20) := by
  intro muc e a c α P1_20 P1_10 P1_00 w20 w10 w00
  obtain ⟨hμ, he, ha, hc, hk_le_a, hd_le_μ, hμ_le_c, _, hkae, h4α, hα_dm, hα_am, _⟩ :=
    muc_ge_d1_setup hd₁ hδ hq hr hk hγ
  change 0 < muc at hμ; change 0 < e at he; change 0 < a at ha; change 0 < c at hc
  change k ≤ a at hk_le_a; change d₁ ≤ muc at hd_le_μ; change muc ≤ c at hμ_le_c
  change k * (a + e) ≤ a ^ 2 at hkae; change 4 * α ≤ q * k * muc ^ 2 at h4α
  change α ≤ q * k * d₁ * muc at hα_dm; change α ≤ q * a * d₁ * muc at hα_am
  have hdm2μ : d₁ + muc ≤ 2 * muc := by linarith only [hd_le_μ]
  have hid_cc : c ^ 2 + a * c = c * (a + c) := by ring
  have hP20_ge : 4 * a * c + a ^ 2 ≤ P1_20 := by
    dsimp only [P1_20]; nlinarith only [sq_nonneg c, mul_nonneg ha.le hc.le]
  have hw20_sub : muc ^ 2 + 4 * muc * d₁ ≤ w20 := by
    dsimp only [w20]; exact le_add_of_nonneg_right (sq_nonneg d₁)
  have ha_ac : a ≤ a + c := le_add_of_nonneg_right hc.le
  have hP00_def : P1_00 = e * a * c * (a + c) := rfl
  have hP10_def : P1_10 = 2 * a * c * (a + c + e) := rfl
  have hw10_def : w10 = 2 * muc * d₁ * (muc + d₁) := rfl
  have hw00_def : w00 = muc ^ 2 * d₁ ^ 2 := rfl
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hw00_nn : 0 ≤ w00 := by dsimp only [w00]; positivity
  have hP00_nn : 0 ≤ P1_00 := by dsimp only [P1_00]; positivity
  clear_value muc e a c α P1_20 P1_10 P1_00 w20 w10 w00
  have h1 : α * (3 * e * (c ^ 2 + a * c)) ≤ q * ((4 * muc * d₁) * P1_00) := by
    rw [hid_cc, hP00_def]
    have hs1 := mul_le_mul_of_nonneg_right hα_am (by positivity : 0 ≤ 3 * e * (c * (a + c)))
    have h34 : 3 * muc * d₁ ≤ 4 * muc * d₁ := by linarith only [mul_nonneg hμ.le hd₁.le]
    have hs2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h34 hq)
      (by positivity : 0 ≤ e * a * c * (a + c))
    linarith only [hs1, hs2,
      show q * a * d₁ * muc * (3 * e * (c * (a + c))) =
        q * (3 * muc * d₁) * (e * a * c * (a + c)) by ring]
  have h2 : α * (d₁ * e * a + muc * e * a) ≤ q * (muc ^ 2 * P1_00) := by
    have hcore1 : e * a * muc * a ≤ e * a * c * (a + c) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hμ_le_c (by positivity : 0 ≤ e * a))
        ha_ac ha.le (by positivity : 0 ≤ e * a * c)
    have hcore : e * a * muc * a ≤ 2 * (e * a * c * (a + c)) := by
      linarith only [hcore1, show 0 ≤ e * a * c * (a + c) by positivity]
    have h4α_am : 4 * α ≤ q * a * muc ^ 2 :=
      h4α.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_a hq) (sq_nonneg muc))
    have hs1 := mul_le_mul (mul_le_mul_of_nonneg_right hdm2μ (by positivity : 0 ≤ e * a))
      h4α_am (mul_nonneg (by norm_num) hα_nn) (by positivity : 0 ≤ 2 * muc * (e * a))
    have hs2 := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ 2 * q * muc ^ 2)
    have h4le : 4 * (α * (d₁ * e * a + muc * e * a)) ≤ 4 * (q * (muc ^ 2 * P1_00)) := by
      rw [hP00_def]
      linarith only [hs1, hs2,
        show 4 * (α * (d₁ * e * a + muc * e * a)) = (d₁ + muc) * (e * a) * (4 * α) by ring,
        show 2 * muc * (e * a) * (q * a * muc ^ 2) =
          2 * q * muc ^ 2 * (e * a * muc * a) by ring,
        show 2 * q * muc ^ 2 * (2 * (e * a * c * (a + c))) =
          4 * (q * (muc ^ 2 * (e * a * c * (a + c)))) by ring]
    linarith only [h4le]
  have h3 : α * (3 * (d₁ + muc) * (c ^ 2 + a * c) + 4 * (d₁ * e + muc * e) * c) ≤
      q * (w10 * P1_10) := by
    have h3a : α * (3 * (d₁ + muc) * (c ^ 2 + a * c)) ≤
        q * (2 * muc * d₁ * (muc + d₁) * (2 * a * c * (a + c))) := by
      rw [hid_cc]
      have h34 : 3 * ((d₁ + muc) * (c * (a + c))) ≤ 4 * ((d₁ + muc) * (c * (a + c))) := by
        linarith only [show 0 ≤ (d₁ + muc) * (c * (a + c)) by positivity]
      have hs1 := mul_le_mul_of_nonneg_right hα_am
        (by positivity : 0 ≤ 3 * ((d₁ + muc) * (c * (a + c))))
      have hs2 := mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ q * a * d₁ * muc)
      linarith only [hs1, hs2,
        show α * (3 * (d₁ + muc) * (c * (a + c))) =
          α * (3 * ((d₁ + muc) * (c * (a + c)))) by ring,
        show q * a * d₁ * muc * (4 * ((d₁ + muc) * (c * (a + c)))) =
          q * (2 * muc * d₁ * (muc + d₁) * (2 * a * c * (a + c))) by ring]
    have h3b : α * (4 * (d₁ * e + muc * e) * c) ≤
        q * (2 * muc * d₁ * (muc + d₁) * (2 * a * c * e)) := by
      have hid_de : 4 * (d₁ * e + muc * e) * c = 4 * (d₁ + muc) * e * c := by ring
      rw [hid_de]
      exact (mul_le_mul_of_nonneg_right hα_am (by positivity)).trans_eq (by ring)
    rw [hw10_def, hP10_def]
    linarith only [h3a, h3b,
      show α * (3 * (d₁ + muc) * (c ^ 2 + a * c) + 4 * (d₁ * e + muc * e) * c) =
        α * (3 * (d₁ + muc) * (c ^ 2 + a * c)) + α * (4 * (d₁ * e + muc * e) * c) by ring,
      show q * (2 * muc * d₁ * (muc + d₁) * (2 * a * c * (a + c + e))) =
        q * (2 * muc * d₁ * (muc + d₁) * (2 * a * c * (a + c))) +
          q * (2 * muc * d₁ * (muc + d₁) * (2 * a * c * e)) by ring]
  have h4 : α * (4 * muc * d₁ * c + (muc * d₁ * a + muc * d₁ * e)) ≤ q * (w00 * P1_20) := by
    have h4a : α * (4 * muc * d₁ * c) ≤ q * (w00 * (4 * a * c)) :=
      (mul_le_mul_of_nonneg_right hα_am (by positivity)).trans_eq (by rw [hw00_def]; ring)
    have h4b : α * (muc * d₁ * a + muc * d₁ * e) ≤ q * (w00 * a ^ 2) := by
      have hs1 : α * (muc * d₁ * (a + e)) ≤ q * w00 * (k * (a + e)) :=
        (mul_le_mul_of_nonneg_right hα_dm
          (by positivity : 0 ≤ muc * d₁ * (a + e))).trans_eq (by rw [hw00_def]; ring)
      have hs2 := mul_le_mul_of_nonneg_left hkae (by positivity : 0 ≤ q * w00)
      linarith only [hs1, hs2,
        show muc * d₁ * a + muc * d₁ * e = muc * d₁ * (a + e) by ring]
    have h4c : w00 * (4 * a * c) + w00 * a ^ 2 ≤ w00 * P1_20 :=
      (mul_le_mul_of_nonneg_left hP20_ge hw00_nn).trans_eq' (mul_add _ _ _)
    linarith only [h4a, h4b, mul_le_mul_of_nonneg_left h4c hq,
      show α * (4 * muc * d₁ * c + (muc * d₁ * a + muc * d₁ * e)) =
        α * (4 * muc * d₁ * c) + α * (muc * d₁ * a + muc * d₁ * e) by ring,
      show q * (w00 * (4 * a * c)) + q * (w00 * a ^ 2) =
        q * (w00 * (4 * a * c) + w00 * a ^ 2) by ring]
  have hw20 : muc ^ 2 * P1_00 + (4 * muc * d₁) * P1_00 ≤ w20 * P1_00 :=
    (mul_le_mul_of_nonneg_right hw20_sub hP00_nn).trans_eq' (add_mul _ _ _)
  linarith only [h1, h2, h3, h4, mul_le_mul_of_nonneg_left hw20 hq,
    show α * (3 * (e + d₁ + muc) * (c ^ 2 + a * c) +
        4 * (d₁ * e + muc * e + muc * d₁) * c +
        (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e)) =
      α * (3 * e * (c ^ 2 + a * c)) + α * (d₁ * e * a + muc * e * a) +
        α * (3 * (d₁ + muc) * (c ^ 2 + a * c) + 4 * (d₁ * e + muc * e) * c) +
        α * (4 * muc * d₁ * c + (muc * d₁ * a + muc * d₁ * e)) by ring,
    show q * ((4 * muc * d₁) * P1_00) + q * (muc ^ 2 * P1_00) =
      q * (muc ^ 2 * P1_00 + (4 * muc * d₁) * P1_00) by ring,
    show q * (w20 * P1_00 + w10 * P1_10 + w00 * P1_20) =
      q * (w20 * P1_00) + q * (w10 * P1_10) + q * (w00 * P1_20) by ring]

private lemma muc_ge_d1_slots_210 {d₁ δ q r k γ : ℝ}
    (hd₁ : 0 < d₁) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ) :
    let muc := d₁ + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let w00 := muc ^ 2 * d₁ ^ 2
    let w10 := 2 * muc * d₁ * (muc + d₁)
    let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2
    let P1_00 := e * a * c * (a + c)
    let P1_10 := 2 * a * c * (a + c + e)
    let P1_20 := c ^ 2 + 5 * a * c + a ^ 2
    let α := k * d₁ * q * δ
    α * (3 * (e + d₁ + muc) * (c ^ 2 + a * c) +
      4 * (d₁ * e + muc * e + muc * d₁) * c +
      (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e)) ≤
      q * (w20 * P1_00 + w10 * P1_10 + w00 * P1_20) ∧
    α * (2 * (d₁ * e + muc * e + muc * d₁) * (c ^ 2 + a * c) + 2 * muc * d₁ * e * c) ≤
      q * (w10 * P1_00 + w00 * P1_10) ∧
    α * (muc * d₁ * e * c * (c + a)) ≤ q * (w00 * P1_00) := by
  intro muc e a c w00 w10 w20 P1_00 P1_10 P1_20 α
  obtain ⟨hμ, he, ha, hc, _, _, _, _, _, _, _, hα_am, _⟩ :=
    muc_ge_d1_setup hd₁ hδ hq hr hk hγ
  have h_20 := muc_ge_d1_slot_20 hd₁ hδ hq hr hk hγ
  -- Slot (1, 0):
  have h_10 : α * (2 * (d₁ * e + muc * e + muc * d₁) * (c ^ 2 + a * c) + 2 * muc * d₁ * e * c) ≤
      q * (w10 * P1_00 + w00 * P1_10) := by
    have h1 : α * (2 * (d₁ * e + muc * e) * (c ^ 2 + a * c)) ≤ q * (w10 * P1_00) := by
      rw [show 2 * (d₁ * e + muc * e) * (c ^ 2 + a * c) = 2 * (d₁ + muc) * e * (c * (c + a))
        by ring]
      exact (mul_le_mul_of_nonneg_right hα_am (by positivity)).trans_eq
        (by dsimp only [w10, P1_00, muc, e, a, c]; ring)
    have h2 : α * (2 * muc * d₁ * (c ^ 2 + a * c) + 2 * muc * d₁ * e * c) ≤ q * (w00 * P1_10) := by
      rw [show 2 * muc * d₁ * (c ^ 2 + a * c) + 2 * muc * d₁ * e * c =
        2 * muc * d₁ * c * (a + c + e) by ring]
      exact (mul_le_mul_of_nonneg_right hα_am (by positivity)).trans_eq
        (by dsimp only [w00, P1_10, muc, e, a, c]; ring)
    linarith only [h1, h2,
      show α * (2 * (d₁ * e + muc * e + muc * d₁) * (c ^ 2 + a * c) + 2 * muc * d₁ * e * c) =
        α * (2 * (d₁ * e + muc * e) * (c ^ 2 + a * c)) +
          α * (2 * muc * d₁ * (c ^ 2 + a * c) + 2 * muc * d₁ * e * c) by ring,
      show q * (w10 * P1_00 + w00 * P1_10) = q * (w10 * P1_00) + q * (w00 * P1_10) by ring]
  -- Slot (0, 0):
  have h_00 : α * (muc * d₁ * e * c * (c + a)) ≤ q * (w00 * P1_00) :=
    (mul_le_mul_of_nonneg_right hα_am (by positivity)).trans_eq
      (by dsimp only [w00, P1_00, muc, e, a, c]; ring)
  exact ⟨h_20, h_10, h_00⟩

private lemma muc_ge_d1_slots_y1 {d₁ δ q r k γ : ℝ}
    (hd₁ : 0 < d₁) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ) :
    let muc := d₁ + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let w01 := muc ^ 2 + d₁ ^ 2
    let w11 := 2 * (muc + d₁)
    let w00 := muc ^ 2 * d₁ ^ 2
    let w10 := 2 * muc * d₁ * (muc + d₁)
    let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2
    let P1_00 := e * a * c * (a + c)
    let P1_10 := 2 * a * c * (a + c + e)
    let P1_01 := c ^ 2 + a * c + a ^ 2
    let α := k * d₁ * q * δ
    α * (2 * (a + e + d₁ + muc)) ≤ q * (w20 * P1_01) ∧
    α * (2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁)) ≤
      q * (w11 * P1_00 + w10 * P1_01 + w01 * P1_10) ∧
    α * (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e) ≤
      q * (w01 * P1_00 + w00 * P1_01) := by
  intro muc e a c w01 w11 w00 w10 w20 P1_00 P1_10 P1_01 α
  obtain ⟨hμ, he, ha, hc, hk_le_a, hd_le_μ, hμ_le_c, hd_le_c, hkae, h4α, hα_dm, _, hw20_ge⟩ :=
    muc_ge_d1_setup hd₁ hδ hq hr hk hγ
  change 0 < muc at hμ; change 0 < e at he; change 0 < a at ha; change 0 < c at hc
  change k ≤ a at hk_le_a; change d₁ ≤ muc at hd_le_μ
  change muc ≤ c at hμ_le_c; change d₁ ≤ c at hd_le_c
  change k * (a + e) ≤ a ^ 2 at hkae; change 4 * α ≤ q * k * muc ^ 2 at h4α
  change α ≤ q * k * d₁ * muc at hα_dm; change muc ^ 2 ≤ w20 at hw20_ge
  have hdm2c : d₁ + muc ≤ 2 * c := by linarith only [hd_le_c, hμ_le_c]
  have hdm2μ : d₁ + muc ≤ 2 * muc := by linarith only [hd_le_μ]
  have hp1_01 : 2 * a ^ 2 + 4 * a * c ≤ 4 * P1_01 := by
    dsimp [P1_01]; nlinarith only [sq_nonneg c, sq_nonneg a]
  have hw11_ge : 2 * d₁ ≤ w11 := by dsimp [w11]; linarith only [hμ]
  have hp0 : e * a * c * a ≤ P1_00 := by
    dsimp [P1_00]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le) (by positivity)
  have hw01_ge : muc ^ 2 ≤ w01 := by dsimp [w01]; exact le_add_of_nonneg_right (sq_nonneg d₁)
  have hac_p01 : a * c ≤ P1_01 := by dsimp [P1_01]; nlinarith only [sq_nonneg c, sq_nonneg a]
  have ha2_p01 : a ^ 2 ≤ P1_01 := by dsimp [P1_01]; exact le_add_of_nonneg_left (by positivity)
  have hmc : muc ≤ muc + d₁ := le_add_of_nonneg_right hd₁.le
  have hw10_def : w10 = 2 * muc * d₁ * (muc + d₁) := rfl
  have hw00_def : w00 = muc ^ 2 * d₁ ^ 2 := rfl
  have hP10_def : P1_10 = 2 * a * c * (a + c + e) := rfl
  have hP00_def : P1_00 = e * a * c * (a + c) := rfl
  have ⟨hα_nn, hw20_nn, hw00_nn, hw10_nn, hw01_nn, hw11_nn, hP00_nn, hP01_nn⟩ :
      0 ≤ α ∧ 0 ≤ w20 ∧ 0 ≤ w00 ∧ 0 ≤ w10 ∧ 0 ≤ w01 ∧ 0 ≤ w11 ∧ 0 ≤ P1_00 ∧ 0 ≤ P1_01 := by
    dsimp [α, w20, w00, w10, w01, w11, P1_00, P1_01]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  clear_value muc e a c w01 w11 w00 w10 w20 P1_00 P1_10 P1_01 α
  -- Slot (2, 1):
  have h_21 : α * (2 * (a + e + d₁ + muc)) ≤ q * (w20 * P1_01) := by
    have h1 : 4 * (α * (2 * (a + e))) ≤ q * muc ^ 2 * (2 * a ^ 2) := by
      have hs1 := mul_le_mul_of_nonneg_left h4α (by positivity : 0 ≤ 2 * (a + e))
      have hs2 := mul_le_mul_of_nonneg_left hkae (by positivity : 0 ≤ 2 * q * muc ^ 2)
      linarith only [hs1, hs2,
        show 4 * (α * (2 * (a + e))) = 2 * (a + e) * (4 * α) by ring,
        show 2 * (a + e) * (q * k * muc ^ 2) = 2 * q * muc ^ 2 * (k * (a + e)) by ring,
        show 2 * q * muc ^ 2 * a ^ 2 = q * muc ^ 2 * (2 * a ^ 2) by ring]
    have h2 : 4 * (α * (2 * (d₁ + muc))) ≤ q * muc ^ 2 * (4 * a * c) := by
      have hs1 := mul_le_mul (mul_le_mul_of_nonneg_left hdm2c (by norm_num : (0 : ℝ) ≤ 2))
        h4α (mul_nonneg (by norm_num) hα_nn) (by positivity : 0 ≤ 2 * (2 * c))
      have hs2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_a hq) (sq_nonneg muc))
        (by positivity : 0 ≤ 2 * (2 * c))
      linarith only [hs1, hs2,
        show 4 * (α * (2 * (d₁ + muc))) = 2 * (d₁ + muc) * (4 * α) by ring,
        show 2 * (2 * c) * (q * a * muc ^ 2) = q * muc ^ 2 * (4 * a * c) by ring]
    have h3 : muc ^ 2 * (2 * a ^ 2 + 4 * a * c) ≤ 4 * (w20 * P1_01) :=
      (mul_le_mul hw20_ge hp1_01 (by positivity : 0 ≤ 2 * a ^ 2 + 4 * a * c) hw20_nn).trans_eq
        (by ring)
    have h4 : q * muc ^ 2 * (2 * a ^ 2 + 4 * a * c) ≤ 4 * (q * (w20 * P1_01)) := by
      have h4a := mul_le_mul_of_nonneg_left h3 hq
      linarith only [h4a,
        show q * muc ^ 2 * (2 * a ^ 2 + 4 * a * c) = q * (muc ^ 2 * (2 * a ^ 2 + 4 * a * c))
          by ring]
    linarith only [h1, h2, h4,
      show 4 * (α * (2 * (a + e + d₁ + muc))) =
        4 * (α * (2 * (a + e))) + 4 * (α * (2 * (d₁ + muc))) by ring,
      show q * muc ^ 2 * (2 * a ^ 2) + q * muc ^ 2 * (4 * a * c) =
        q * muc ^ 2 * (2 * a ^ 2 + 4 * a * c) by ring]
  -- Slot (1, 1):
  have h_11 : α * (2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁)) ≤
      q * (w11 * P1_00 + w10 * P1_01 + w01 * P1_10) := by
    have h1 : α * (2 * (e * a)) ≤ q * (w11 * P1_00) := by
      have hs1 := mul_le_mul_of_nonneg_right hα_dm (by positivity : 0 ≤ 2 * (e * a))
      have hs2 := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hk_le_a hq) hμ_le_c hμ.le
          (by positivity : 0 ≤ q * a))
        (by positivity : 0 ≤ d₁ * (2 * (e * a)))
      have hs3 := mul_le_mul_of_nonneg_left (mul_le_mul hw11_ge hp0 (by positivity) hw11_nn) hq
      linarith only [hs1, hs2, hs3,
        show q * k * d₁ * muc * (2 * (e * a)) = q * k * muc * (d₁ * (2 * (e * a))) by ring,
        show q * a * c * (d₁ * (2 * (e * a))) = q * ((2 * d₁) * (e * a * c * a)) by ring]
    have h2 : α * (2 * (d₁ * a + d₁ * e + muc * a + muc * e)) ≤ q * (w01 * P1_10) := by
      have hs1 := mul_le_mul_of_nonneg_left h4α (by positivity : 0 ≤ 2 * (d₁ + muc) * (a + e))
      have hs2 := mul_le_mul (mul_le_mul_of_nonneg_left hdm2c (by positivity : 0 ≤ 2 * q * muc ^ 2))
        hkae (by positivity : 0 ≤ k * (a + e)) (by positivity : 0 ≤ 2 * q * muc ^ 2 * (2 * c))
      have hp1 : 4 * c * a ^ 2 ≤ 8 * a * c * (a + c + e) := by
        linarith only [show 0 ≤ 4 * c * a ^ 2 + 8 * a * c ^ 2 + 8 * a * c * e by positivity]
      have hs3 := mul_le_mul_of_nonneg_left
        (mul_le_mul hw01_ge hp1 (by positivity : 0 ≤ 4 * c * a ^ 2) hw01_nn) hq
      have h2a : 4 * (α * (2 * (d₁ + muc) * (a + e))) ≤ 4 * (q * (w01 * P1_10)) := by
        rw [hP10_def]
        linarith only [hs1, hs2, hs3,
          show 4 * (α * (2 * (d₁ + muc) * (a + e))) = 2 * (d₁ + muc) * (a + e) * (4 * α) by ring,
          show 2 * (d₁ + muc) * (a + e) * (q * k * muc ^ 2) =
            2 * q * muc ^ 2 * (d₁ + muc) * (k * (a + e)) by ring,
          show 2 * q * muc ^ 2 * (2 * c) * a ^ 2 = q * muc ^ 2 * (4 * c * a ^ 2) by ring,
          show q * w01 * (8 * a * c * (a + c + e)) =
            4 * (q * (w01 * (2 * a * c * (a + c + e)))) by ring]
      linarith only [h2a,
        show 2 * (d₁ * a + d₁ * e + muc * a + muc * e) = 2 * (d₁ + muc) * (a + e) by ring]
    have h3 : α * (2 * muc * d₁) ≤ q * (w10 * P1_01) := by
      have hs1 := mul_le_mul_of_nonneg_right hα_dm (by positivity : 0 ≤ 2 * muc * d₁)
      have hs2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul hmc hd_le_c hd₁.le (by positivity))
          (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ q * k * d₁ * muc)
      have hs3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le_a hq) (by positivity : 0 ≤ d₁ * muc * (2 * (muc + d₁) * c))
      have hs4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hac_p01 hw10_nn) hq
      linarith only [hs1, hs2, hs3, hs4,
        show q * k * d₁ * muc * (2 * (muc + d₁) * c) =
          q * k * (d₁ * muc * (2 * (muc + d₁) * c)) by ring,
        show q * a * (d₁ * muc * (2 * (muc + d₁) * c)) =
          q * (w10 * (a * c)) by rw [hw10_def]; ring]
    linarith only [h1, h2, h3,
      show α * (2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁)) =
        α * (2 * (e * a)) + α * (2 * (d₁ * a + d₁ * e + muc * a + muc * e)) +
          α * (2 * muc * d₁) by ring,
      show q * (w11 * P1_00 + w10 * P1_01 + w01 * P1_10) =
        q * (w11 * P1_00) + q * (w01 * P1_10) + q * (w10 * P1_01) by ring]
  -- Slot (0, 1):
  have h_01 : α * (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e) ≤
      q * (w01 * P1_00 + w00 * P1_01) := by
    have h1 : α * (d₁ * e * a + muc * e * a) ≤ q * (w01 * P1_00) := by
      have hma : muc * a ≤ c * (a + c) :=
        mul_le_mul hμ_le_c (le_add_of_nonneg_right hc.le) ha.le hc.le
      have hp0' : 2 * muc * e * a * a ≤ 4 * e * a * c * (a + c) := by
        have hma2 := mul_le_mul_of_nonneg_left hma (by positivity : 0 ≤ 2 * e * a)
        linarith only [hma2, show 0 ≤ 2 * e * a * (c * (a + c)) by positivity,
          show 2 * e * a * (muc * a) = 2 * muc * e * a * a by ring,
          show 4 * e * a * c * (a + c) = 2 * e * a * (c * (a + c)) + 2 * e * a * (c * (a + c))
            by ring]
      have hs1 := mul_le_mul_of_nonneg_left h4α (by positivity : 0 ≤ (d₁ + muc) * e * a)
      have hs2 := mul_le_mul hdm2μ
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_a hq) (sq_nonneg muc))
        (by positivity : 0 ≤ q * k * muc ^ 2) (by positivity : 0 ≤ 2 * muc)
      have hs2' := mul_le_mul_of_nonneg_right hs2 (by positivity : 0 ≤ e * a)
      have hs3 := mul_le_mul_of_nonneg_left
        (mul_le_mul hw01_ge hp0' (by positivity : 0 ≤ 2 * muc * e * a * a) hw01_nn) hq
      have h1a : 4 * (α * ((d₁ + muc) * e * a)) ≤ 4 * (q * (w01 * P1_00)) := by
        rw [hP00_def]
        linarith only [hs1, hs2', hs3,
          show 4 * (α * ((d₁ + muc) * e * a)) = (d₁ + muc) * e * a * (4 * α) by ring,
          show (d₁ + muc) * e * a * (q * k * muc ^ 2) =
            (d₁ + muc) * (q * k * muc ^ 2) * (e * a) by ring,
          show 2 * muc * (q * a * muc ^ 2) * (e * a) =
            q * muc ^ 2 * (2 * muc * e * a * a) by ring,
          show q * w01 * (4 * e * a * c * (a + c)) = 4 * (q * (w01 * (e * a * c * (a + c))))
            by ring]
      linarith only [h1a, show d₁ * e * a + muc * e * a = (d₁ + muc) * e * a by ring]
    have h2 : α * (muc * d₁ * a + muc * d₁ * e) ≤ q * (w00 * P1_01) := by
      have hs1 : α * (muc * d₁ * (a + e)) ≤ q * w00 * (k * (a + e)) :=
        (mul_le_mul_of_nonneg_right hα_dm
          (by positivity : 0 ≤ muc * d₁ * (a + e))).trans_eq (by rw [hw00_def]; ring)
      have hs2 := mul_le_mul_of_nonneg_left hkae (by positivity : 0 ≤ q * w00)
      have hs3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2_p01 hw00_nn) hq
      linarith only [hs1, hs2, hs3,
        show muc * d₁ * a + muc * d₁ * e = muc * d₁ * (a + e) by ring]
    linarith only [h1, h2,
      show α * (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e) =
        α * (d₁ * e * a + muc * e * a) + α * (muc * d₁ * a + muc * d₁ * e) by ring]
  exact ⟨h_21, h_11, h_01⟩

private lemma wp_ineq_muc {x Y w00 w10 w20 w30 w01 w11 P1_00 P1_10 P1_20 P1_01 P1_11 : ℝ}
    (hx : 0 ≤ x) (hY : 0 ≤ Y) (hw00 : 0 ≤ w00) (hw10 : 0 ≤ w10) (hw20 : 0 ≤ w20)
    (hw30 : 0 ≤ w30) (hw01 : 0 ≤ w01) (hw11 : 0 ≤ w11) (hP00 : 0 ≤ P1_00)
    (hP10 : 0 ≤ P1_10) (hP20 : 0 ≤ P1_20) (hP01 : 0 ≤ P1_01) (hP11 : 0 ≤ P1_11) :
    let W_y0 := x ^ 4 + w30 * x ^ 3 + w20 * x ^ 2 + w10 * x + w00
    let P1_y0 := x ^ 4 + P1_11 * x ^ 3 + P1_20 * x ^ 2 + P1_10 * x + P1_00
    (w20 * P1_11) * x ^ 5 + (w20 * P1_20) * x ^ 4 +
    (w30 * P1_00 + w20 * P1_10 + w10 * P1_20) * x ^ 3 +
    (w20 * P1_00 + w10 * P1_10 + w00 * P1_20) * x ^ 2 +
    (w10 * P1_00 + w00 * P1_10) * x + (w00 * P1_00) +
    (w20 * P1_01) * x ^ 2 * Y +
    (w11 * P1_00 + w10 * P1_01 + w01 * P1_10) * x * Y +
    (w01 * P1_00 + w00 * P1_01) * Y ≤
    (W_y0 + (2 * x ^ 2 + w11 * x + w01) * Y + Y ^ 2) *
      (P1_y0 + (2 * x ^ 2 + P1_11 * x + P1_01) * Y + Y ^ 2) := by
  intro W_y0 P1_y0
  let W_val := W_y0 + (2 * x ^ 2 + w11 * x + w01) * Y + Y ^ 2
  let P_used := P1_11 * x ^ 3 + P1_20 * x ^ 2 + P1_10 * x + P1_00 + P1_01 * Y
  have hPu_nn : 0 ≤ P_used := by dsimp [P_used]; positivity
  have hP_le : P_used ≤ P1_y0 + (2 * x ^ 2 + P1_11 * x + P1_01) * Y + Y ^ 2 := by
    have hrem : 0 ≤ x ^ 4 + (2 * x ^ 2 + P1_11 * x) * Y + Y ^ 2 := by positivity
    dsimp [P1_y0, P_used]; linarith only [hrem]
  have hW_le : w30 * x ^ 3 + w20 * x ^ 2 + w10 * x + w00 + w11 * x * Y + w01 * Y ≤ W_val := by
    have hrem : 0 ≤ x ^ 4 + 2 * x ^ 2 * Y + Y ^ 2 := by positivity
    dsimp [W_val, W_y0]; linarith only [hrem]
  have hP00_le : P1_00 ≤ P_used := by
    dsimp [P_used]
    linarith only [show 0 ≤ P1_11 * x ^ 3 + P1_20 * x ^ 2 + P1_10 * x + P1_01 * Y by positivity]
  have hP2101_le : P1_20 * x ^ 2 + P1_10 * x + P1_00 + P1_01 * Y ≤ P_used := by
    dsimp [P_used]; linarith only [show 0 ≤ P1_11 * x ^ 3 by positivity]
  have h30 := mul_le_mul_of_nonneg_left hP00_le (by positivity : 0 ≤ w30 * x ^ 3)
  have h10 := mul_le_mul_of_nonneg_left hP2101_le (by positivity : 0 ≤ w10 * x)
  have h00 := mul_le_mul_of_nonneg_left hP2101_le hw00
  have h11 := mul_le_mul_of_nonneg_left hP00_le (by positivity : 0 ≤ w11 * x * Y)
  have h01 := mul_le_mul_of_nonneg_left (by
    have h0 : 0 ≤ P1_11 * x ^ 3 + P1_20 * x ^ 2 + P1_01 * Y := by positivity
    dsimp [P_used]; linarith only [h0] : P1_10 * x + P1_00 ≤ P_used) (by positivity : 0 ≤ w01 * Y)
  have hW_nn : 0 ≤ W_val := by dsimp [W_val, W_y0]; positivity
  have hWP := mul_le_mul hW_le hP_le (by positivity : 0 ≤ P_used) hW_nn
  have hlhs : (w20 * P1_11) * x ^ 5 + (w20 * P1_20) * x ^ 4 +
      (w30 * P1_00 + w20 * P1_10 + w10 * P1_20) * x ^ 3 +
      (w20 * P1_00 + w10 * P1_10 + w00 * P1_20) * x ^ 2 +
      (w10 * P1_00 + w00 * P1_10) * x + (w00 * P1_00) +
      (w20 * P1_01) * x ^ 2 * Y +
      (w11 * P1_00 + w10 * P1_01 + w01 * P1_10) * x * Y +
      (w01 * P1_00 + w00 * P1_01) * Y =
      (w30 * x ^ 3) * P1_00 + (w20 * x ^ 2) * P_used +
      (w10 * x) * (P1_20 * x ^ 2 + P1_10 * x + P1_00 + P1_01 * Y) +
      w00 * (P1_20 * x ^ 2 + P1_10 * x + P1_00 + P1_01 * Y) +
      (w11 * x * Y) * P1_00 + (w01 * Y) * (P1_10 * x + P1_00) := by
    dsimp only [P_used]; ring
  linarith only [hlhs, h30, h10, h00, h11, h01, hWP,
    show (w30 * x ^ 3 + w20 * x ^ 2 + w10 * x + w00 + w11 * x * Y + w01 * Y) * P_used =
      (w30 * x ^ 3) * P_used + (w20 * x ^ 2) * P_used + (w10 * x) * P_used +
      w00 * P_used + (w11 * x * Y) * P_used + (w01 * Y) * P_used by ring]

private lemma coupled_im_pos_of_muc_ge_d1 {x y d₁ δ q r k γ : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hd₁ : 0 < d₁) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hk : 0 < k) (hγ : 0 < γ) :
    let muc := d₁ + δ
    let e := muc + q + r
    let a := k + e
    let c := γ + muc
    let A : ℂ := ⟨x, y⟩ * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * ⟨x + muc, y⟩ * ⟨x + d₁, y⟩
    let B : ℂ := ⟨x + c, y⟩ *
      (⟨x + muc, y⟩ * ⟨x + d₁, y⟩ * ⟨x + a, y⟩ * (d₁ + q : ℝ) -
        ((k * d₁ * q * δ : ℝ) : ℂ))
    0 ≤ (A * star B).im := by
  intro muc e a c A B
  let Y := y ^ 2
  have hY : 0 < Y := sq_pos_of_pos hy
  obtain ⟨hμ, he, ha, hc, _, _, _, _, _, _, _, _, _⟩ :=
    muc_ge_d1_setup hd₁ hδ hq hr hk hγ
  let α := k * d₁ * q * δ; let P1_11 := 2 * (a + c)
  let P1_01 := c ^ 2 + a * c + a ^ 2; let P1_20 := c ^ 2 + 5 * a * c + a ^ 2
  let P1_10 := 2 * a * c * (a + c + e); let P1_00 := e * a * c * (a + c)
  let w11 := 2 * (muc + d₁); let w01 := muc ^ 2 + d₁ ^ 2
  let w30 := 2 * (muc + d₁); let w20 := muc ^ 2 + 4 * muc * d₁ + d₁ ^ 2
  let w10 := 2 * muc * d₁ * (muc + d₁); let w00 := muc ^ 2 * d₁ ^ 2
  obtain ⟨h_50, h_40, h_30⟩ := muc_ge_d1_slots_543 hd₁ hδ hq hr hk hγ
  obtain ⟨h_20, h_10, h_00⟩ := muc_ge_d1_slots_210 hd₁ hδ hq hr hk hγ
  obtain ⟨h_21, h_11, h_01⟩ := muc_ge_d1_slots_y1 hd₁ hδ hq hr hk hγ
  let P1_y0 := x ^ 4 + P1_11 * x ^ 3 + P1_20 * x ^ 2 + P1_10 * x + P1_00
  let W_y0 := x ^ 4 + w30 * x ^ 3 + w20 * x ^ 2 + w10 * x + w00
  let W : ℂ := ⟨x + muc, y⟩ * ⟨x + d₁, y⟩
  let P1 : ℂ := ⟨x, y⟩ * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * star (⟨x + c, y⟩ * ⟨x + a, y⟩)
  let Q : ℂ := ⟨x, y⟩ * ⟨x + e, y⟩ * ⟨x + (a + c), y⟩ * ⟨x + muc, y⟩ * ⟨x + d₁, y⟩ *
    star ⟨x + c, y⟩
  have hAB : (A * star B).im = (d₁ + q) * Complex.normSq W * P1.im - α * Q.im := by
    have hmul : A * star B = ((d₁ + q : ℝ) : ℂ) * ((W * star W) * P1) - ((α : ℝ) : ℂ) * Q := by
      dsimp only [A, B, W, P1, Q, α]
      simp only [star_mul, star_sub, star_ofReal_eq]
      ring
    rw [hmul, Complex.sub_im, im_ofReal_mul, im_ofReal_mul, Complex.star_def, Complex.mul_conj,
      im_ofReal_mul, ← mul_assoc]
  let W_val := W_y0 + (2 * x ^ 2 + w11 * x + w01) * Y + Y ^ 2
  let P_val := P1_y0 + (2 * x ^ 2 + P1_11 * x + P1_01) * Y + Y ^ 2
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have ⟨hw00, hw10, hw20, hw30, hw01, hw11⟩ :
      0 ≤ w00 ∧ 0 ≤ w10 ∧ 0 ≤ w20 ∧ 0 ≤ w30 ∧ 0 ≤ w01 ∧ 0 ≤ w11 := by
    dsimp [w00, w10, w20, w30, w01, w11]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have ⟨hP00, hP10, hP20, hP01, hP11⟩ :
      0 ≤ P1_00 ∧ 0 ≤ P1_10 ∧ 0 ≤ P1_20 ∧ 0 ≤ P1_01 ∧ 0 ≤ P1_11 := by
    dsimp [P1_00, P1_10, P1_20, P1_01, P1_11]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  let S := (w20 * P1_11) * x ^ 5 + (w20 * P1_20) * x ^ 4 +
    (w30 * P1_00 + w20 * P1_10 + w10 * P1_20) * x ^ 3 +
    (w20 * P1_00 + w10 * P1_10 + w00 * P1_20) * x ^ 2 +
    (w10 * P1_00 + w00 * P1_10) * x + (w00 * P1_00) +
    (w20 * P1_01) * x ^ 2 * Y + (w11 * P1_00 + w10 * P1_01 + w01 * P1_10) * x * Y +
    (w01 * P1_00 + w00 * P1_01) * Y
  have hW_norm : Complex.normSq W = W_val := normSq_W_eq x y muc d₁
  have hP1_im : P1.im = y * P_val := P1_im_eq x y e a c
  have hQ_im : Q.im = y * (QPos x Y e a c muc d₁ - QNeg x Y e a c muc d₁) :=
    Q_im_eq x y e a c muc d₁
  have h_wp : S ≤ W_val * P_val :=
    wp_ineq_muc hx hY.le hw00 hw10 hw20 hw30 hw01 hw11 hP00 hP10 hP20 hP01 hP11
  have hWval : 0 ≤ W_val := by
    have : 0 ≤ W_y0 := by dsimp [W_y0]; positivity
    dsimp [W_val]; positivity
  have hPval : 0 ≤ P_val := by
    have : 0 ≤ P1_y0 := by dsimp [P1_y0]; positivity
    dsimp [P_val]; positivity
  have hQneg_nn : 0 ≤ QNeg x Y e a c muc d₁ :=
    QNeg_nonneg hx hY.le he.le ha.le hc.le hμ.le hd₁.le
  have hS_eq : q * S = (q * (w20 * P1_11)) * x ^ 5 + (q * (w20 * P1_20)) * x ^ 4 +
      (q * (w30 * P1_00 + w20 * P1_10 + w10 * P1_20)) * x ^ 3 +
      (q * (w20 * P1_00 + w10 * P1_10 + w00 * P1_20)) * x ^ 2 +
      (q * (w10 * P1_00 + w00 * P1_10)) * x + q * (w00 * P1_00) +
      (q * (w20 * P1_01)) * x ^ 2 * Y +
      (q * (w11 * P1_00 + w10 * P1_01 + w01 * P1_10)) * x * Y +
      (q * (w01 * P1_00 + w00 * P1_01)) * Y := by dsimp only [S]; ring
  have hQ_eq : α * QPos x Y e a c muc d₁ = (4 * α) * x ^ 5 +
      (α * (8 * c + 3 * (a + e + d₁ + muc))) * x ^ 4 +
      (α * (4 * c ^ 2 + 4 * a * c + 6 * (e + d₁ + muc) * c +
        2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁))) * x ^ 3 +
      (α * (3 * (e + d₁ + muc) * (c ^ 2 + a * c) + 4 * (d₁ * e + muc * e + muc * d₁) * c +
        (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e))) * x ^ 2 +
      (α * (2 * (d₁ * e + muc * e + muc * d₁) * (c ^ 2 + a * c) + 2 * muc * d₁ * e * c)) * x +
      α * (muc * d₁ * e * c * (c + a)) +
      (α * (2 * (a + e + d₁ + muc))) * x ^ 2 * Y +
      (α * (2 * (e * a + d₁ * a + d₁ * e + muc * a + muc * e + muc * d₁))) * x * Y +
      (α * (d₁ * e * a + muc * e * a + muc * d₁ * a + muc * d₁ * e)) * Y := by
    dsimp only [QPos]; ring
  have h_50' : 4 * α ≤ q * (w20 * P1_11) := h_50
  clear_value Y P1_y0 W_y0 W_val P_val S W P1 Q
  have hslot_le : α * QPos x Y e a c muc d₁ ≤ q * S := by
    rw [hS_eq, hQ_eq]
    iterate 8 apply add_le_add
    · exact mul_le_mul_of_nonneg_right h_50' (pow_nonneg hx 5)
    · exact mul_le_mul_of_nonneg_right h_40 (pow_nonneg hx 4)
    · exact mul_le_mul_of_nonneg_right h_30 (pow_nonneg hx 3)
    · exact mul_le_mul_of_nonneg_right h_20 (sq_nonneg x)
    · exact mul_le_mul_of_nonneg_right h_10 hx
    · exact h_00
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_21 (sq_nonneg x)) hY.le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_11 hx) hY.le
    · exact mul_le_mul_of_nonneg_right h_01 hY.le
  have hdiff : 0 ≤ (d₁ + q) * W_val * P_val - α * QPos x Y e a c muc d₁ := by
    have hq_le := mul_le_mul_of_nonneg_left h_wp hq
    have hd_nn : 0 ≤ d₁ * W_val * P_val := mul_nonneg (mul_nonneg hd₁.le hWval) hPval
    have hsplit : (d₁ + q) * W_val * P_val = d₁ * W_val * P_val + q * (W_val * P_val) := by ring
    exact sub_nonneg.mpr (hsplit ▸ le_add_of_nonneg_of_le hd_nn (le_trans hslot_le hq_le))
  clear_value muc e a c α P1_11 P1_01 P1_20 P1_10 P1_00 w11 w01 w30 w20 w10 w00
  rw [hAB, hW_norm, hP1_im, hQ_im]
  have hid_y : (d₁ + q) * W_val * (y * P_val) -
      α * (y * (QPos x Y e a c muc d₁ - QNeg x Y e a c muc d₁)) =
      y * (((d₁ + q) * W_val * P_val - α * QPos x Y e a c muc d₁) +
        α * QNeg x Y e a c muc d₁) := by ring
  rw [hid_y]; exact mul_nonneg hy.le (add_nonneg hdiff (mul_nonneg hα_nn hQneg_nn))

private lemma coupledFivePoly_ne_zero_upper {β lam muc d₁ q r k γ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hμ : 0 < muc) (hd : 0 < d₁)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ)
    (h_ac_lt : (k + (muc + q + r)) * (γ + muc) / β < k * d₁ / (d₁ + q))
    {z : ℂ} (hre : 0 ≤ z.re) (him : 0 ≤ z.im) :
    aeval z
      (let e := muc + q + r
       let a := k + e
       let c := γ + muc
       let α := (a * c / β) * (d₁ - muc) * q
       X * (X + C e) * (X + C (a + c)) * (X + C muc) * (X + C d₁) +
         C lam * (X + C c) * (X + C muc) * (X + C d₁) * (X + C a) +
         C (lam * α) * (X + C c)) ≠ 0 := by
  let e := muc + q + r
  let a := k + e
  let c := γ + muc
  let α := (a * c / β) * (d₁ - muc) * q
  have he : 0 < e := by dsimp [e]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have h_dq_pos : 0 < d₁ + q := by linarith
  have h_ac_lt' : a * c / β < k * d₁ / (d₁ + q) := h_ac_lt
  intro hz
  rcases eq_or_lt_of_le him with hy0 | hy
  · let x := z.re
    have hz_eq : z = ((x : ℝ) : ℂ) := Complex.ext rfl hy0.symm
    have heval : x * (x + e) * (x + (a + c)) * (x + muc) * (x + d₁) +
        lam * (x + c) * ((x + muc) * (x + d₁) * (x + a) + α) = 0 := by
      have hz' : (((x * (x + e) * (x + (a + c)) * (x + muc) * (x + d₁) +
          lam * (x + c) * ((x + muc) * (x + d₁) * (x + a) + α) : ℝ) : ℂ)) = 0 := by
        rw [← hz, hz_eq]
        simp only [map_add, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
        norm_cast; dsimp only [e, a, c, α, x]; ring
      exact_mod_cast hz'
    have hpos_br : 0 < (x + muc) * (x + d₁) * (x + a) + α := by
      rcases le_or_gt muc d₁ with hμd | hdμ
      · have hα : 0 ≤ α := by
          dsimp [α]; exact mul_nonneg (mul_nonneg (by positivity) (by linarith only [hμd])) hq
        have : 0 < (x + muc) * (x + d₁) * (x + a) := by positivity
        linarith
      · have h1 : -α ≤ (a * c / β) * muc * q := by
          have hs := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hd] : muc - d₁ ≤ muc)
              (by positivity : 0 ≤ a * c / β)) hq
          linarith only [hs,
            show -α = a * c / β * (muc - d₁) * q by dsimp only [α]; ring]
        have h2 : (a * c / β) * q ≤ k * d₁ * (q / (d₁ + q)) :=
          (mul_le_mul_of_nonneg_right h_ac_lt'.le hq).trans_eq (by ring)
        have h3 : q / (d₁ + q) ≤ 1 := by rw [div_le_one h_dq_pos]; linarith only [hd]
        have h4 : (a * c / β) * muc * q < a * d₁ * muc := by
          have hk_lt_a : k < a := by dsimp [a]; linarith only [he]
          have h5 : (a * c / β) * q * muc ≤ k * d₁ * muc :=
            (mul_le_mul_of_nonneg_right
              (h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ k * d₁)).trans_eq
                (mul_one _))) hμ.le)
          have h6 : k * (d₁ * muc) < a * (d₁ * muc) :=
            mul_lt_mul_of_pos_right hk_lt_a (mul_pos hd hμ)
          linarith only [h5, h6,
            show (a * c / β) * muc * q = (a * c / β) * q * muc by ring,
            show k * (d₁ * muc) = k * d₁ * muc by ring,
            show a * (d₁ * muc) = a * d₁ * muc by ring]
        have h5 : a * d₁ * muc ≤ (x + muc) * (x + d₁) * (x + a) := by
          have h1' : muc * d₁ ≤ (x + muc) * (x + d₁) := by
            linarith only [show 0 ≤ x ^ 2 + (muc + d₁) * x by positivity]
          have hs := mul_le_mul h1' (by linarith only [hre] : a ≤ x + a) ha.le (by positivity)
          linarith only [hs, show a * d₁ * muc = (muc * d₁) * a by ring]
        linarith only [h1, h4, h5]
    have hterm1 : 0 ≤ x * (x + e) * (x + (a + c)) * (x + muc) * (x + d₁) := by positivity
    have hterm2 : 0 < lam * (x + c) * ((x + muc) * (x + d₁) * (x + a) + α) := by positivity
    linarith
  · let x := z.re
    let y := z.im
    have hz_mk : z = ⟨x, y⟩ := rfl
    have hadd_mk (r : ℝ) : z + (r : ℂ) = ⟨x + r, y⟩ := by apply Complex.ext <;> simp [x, y]
    have hstar_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    have hmul_conj (w : ℂ) : w * star w = (Complex.normSq w : ℂ) := Complex.mul_conj w
    have him_ofReal_mul (r : ℝ) (w : ℂ) : ((r : ℂ) * w).im = r * w.im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    let A : ℂ := z * (z + e) * (z + (a + c)) * (z + muc) * (z + d₁)
    let B : ℂ := (z + c) * ((z + muc) * (z + d₁) * (z + a) + (α : ℂ))
    have hAB_sum : A + (lam : ℂ) * B = 0 := by
      have hz' : aeval z
          (X * (X + C e) * (X + C (a + c)) * (X + C muc) * (X + C d₁) +
            C lam * (X + C c) * (X + C muc) * (X + C d₁) * (X + C a) +
            C (lam * α) * (X + C c)) = A + (lam : ℂ) * B := by
        simp only [map_add, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
        dsimp only [A, B]; ring
      rw [← hz']; exact hz
    have hAB_im : (A * star B).im = 0 := by
      have hA : A = -(lam : ℂ) * B := by linear_combination hAB_sum
      have hprod : A * star B = (-(lam : ℂ)) * (Complex.normSq B : ℂ) := by
        rw [hA, mul_assoc, hmul_conj]
      rw [hprod]
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, zero_mul, mul_zero, add_zero]
    let θ := (a * c / β) * (d₁ + q) / (k * d₁)
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt : θ < 1 := by
      dsimp [θ]
      rw [div_lt_one (mul_pos hk hd)]
      have : (a * c / β) * (d₁ + q) < (k * d₁ / (d₁ + q)) * (d₁ + q) := by gcongr
      rwa [div_mul_cancel₀ _ h_dq_pos.ne'] at this
    let B_base : ℂ := (z + c) * (z + muc) * (z + d₁) * (z + a) * ((d₁ + q : ℝ) : ℂ)
    let B_crit : ℂ := (z + c) *
      ((z + muc) * (z + d₁) * (z + a) * ((d₁ + q : ℝ) : ℂ) +
        ((k * d₁ * q * (d₁ - muc) : ℝ) : ℂ))
    have hB_mix : ((d₁ + q : ℝ) : ℂ) * B =
        ((1 - θ : ℝ) : ℂ) * B_base + ((θ : ℝ) : ℂ) * B_crit := by
      have hθ_α : (d₁ + q) * α = θ * (k * d₁ * q * (d₁ - muc)) := by
        dsimp [θ, α]; field_simp [hk.ne', hd.ne', h_dq_pos.ne']
      have hθ_αC : ((d₁ + q : ℝ) : ℂ) * (α : ℂ) =
          (θ : ℂ) * ((k * d₁ * q * (d₁ - muc) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hθ_α]
      have h1_θ : ((1 - θ : ℝ) : ℂ) + (θ : ℂ) = 1 := by rw [← Complex.ofReal_add]; norm_num
      dsimp only [B, B_base, B_crit]
      linear_combination (z + c) * hθ_αC -
        (z + c) * (z + muc) * (z + d₁) * (z + a) * ((d₁ + q : ℝ) : ℂ) * h1_θ
    have h_base_pos : 0 < (A * star B_base).im := by
      have hfac : A * star B_base =
          (((d₁ + q) * Complex.normSq ((z + muc) * (z + d₁)) : ℝ) : ℂ) *
            (z * (z + e) * (z + (a + c)) * star ((z + c) * (z + a))) := by
        have hc1 : (z + muc) * (z + d₁) * star ((z + muc) * (z + d₁)) =
            (Complex.normSq ((z + muc) * (z + d₁)) : ℂ) := hmul_conj _
        have hreord : A * star B_base =
            ((d₁ + q : ℝ) : ℂ) * ((z + muc) * (z + d₁) * star ((z + muc) * (z + d₁))) *
              (z * (z + e) * (z + (a + c)) * star ((z + c) * (z + a))) := by
          dsimp only [A, B_base]
          simp only [star_mul, hstar_ofReal]
          ring
        rw [hreord, hc1, Complex.ofReal_mul]
      rw [hfac, him_ofReal_mul]
      have hnorm : 0 < Complex.normSq ((z + muc) * (z + d₁)) := by
        rw [Complex.normSq_pos]; intro h0
        rcases mul_eq_zero.mp h0 with h1 | h2
        · have := congrArg Complex.im h1
          simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this; linarith
        · have := congrArg Complex.im h2
          simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this; linarith
      have hp1 : 0 < (z * (z + e) * (z + (a + c)) * star ((z + c) * (z + a))).im := by
        have hlem := poly1_im_pos hre hy he ha hc
        have hac_mk : z + (↑a + ↑c) = ⟨x + (a + c), y⟩ := by rw [← Complex.ofReal_add, hadd_mk]
        rwa [← hz_mk, ← hadd_mk e, ← hac_mk, ← hadd_mk c, ← hadd_mk a] at hlem
      exact mul_pos (mul_pos h_dq_pos hnorm) hp1
    have h_crit_nonneg : 0 ≤ (A * star B_crit).im := by
      have hac_mk : z + (↑a + ↑c) = ⟨x + (a + c), y⟩ := by rw [← Complex.ofReal_add, hadd_mk]
      rcases le_or_gt muc d₁ with hμd | hdμ
      · let δ := d₁ - muc
        have hδ : 0 ≤ δ := sub_nonneg.mpr hμd
        have hlem := coupled_im_pos_of_d1_ge_muc hre hy hμ hδ hq hr hk hγ
        change 0 ≤ _ at hlem; rw [show muc + δ = d₁ by dsimp [δ]; ring] at hlem
        dsimp only [A, B_crit]; rw [show d₁ - muc = δ from rfl]
        rw [← hz_mk, ← hadd_mk e, ← hac_mk, ← hadd_mk muc, ← hadd_mk d₁,
          ← hadd_mk c, ← hadd_mk a] at hlem
        exact hlem
      · let δ := muc - d₁
        have hδ : 0 ≤ δ := sub_nonneg.mpr hdμ.le
        have hlem := coupled_im_pos_of_muc_ge_d1 hre hy hd hδ hq hr hk hγ
        change 0 ≤ _ at hlem; rw [show d₁ + δ = muc by dsimp [δ]; ring] at hlem
        have h_of_sub : ((k * d₁ * q * (d₁ - muc) : ℝ) : ℂ) = -((k * d₁ * q * δ : ℝ) : ℂ) := by
          rw [show k * d₁ * q * (d₁ - muc) = -(k * d₁ * q * δ) by dsimp [δ]; ring,
            Complex.ofReal_neg]
        dsimp only [A, B_crit]
        rw [← hz_mk, ← hadd_mk e, ← hac_mk, ← hadd_mk muc, ← hadd_mk d₁,
          ← hadd_mk c, ← hadd_mk a] at hlem
        rw [h_of_sub, ← sub_eq_add_neg]; exact hlem
    have h_mix_im : (d₁ + q) * (A * star B).im =
        (1 - θ) * (A * star B_base).im + θ * (A * star B_crit).im := by
      have hmul : (((d₁ + q : ℝ) : ℂ) * (A * star B)) =
          ((1 - θ : ℝ) : ℂ) * (A * star B_base) + ((θ : ℝ) : ℂ) * (A * star B_crit) := by
        have hstar := congrArg star hB_mix
        simp only [star_add, star_mul, hstar_ofReal] at hstar; linear_combination A * hstar
      simpa only [him_ofReal_mul, Complex.add_im] using congrArg Complex.im hmul
    rw [hAB_im, mul_zero] at h_mix_im
    linarith [mul_pos (sub_pos.mpr hθ_lt) h_base_pos, mul_nonneg hθ_pos.le h_crit_nonneg]

/-- Hurwitz stability theorem for the coupled `5 × 5` variable-population endemic characteristic
polynomial under `a * c / β < k * d₁ / (d₁ + q)`. -/
theorem coupledFivePoly_roots_re_neg {β lam muc d₁ q r k γ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hμ : 0 < muc) (hd : 0 < d₁)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 < k) (hγ : 0 < γ)
    (h_ac_lt : (k + (muc + q + r)) * (γ + muc) / β < k * d₁ / (d₁ + q))
    {z : ℂ}
    (hz : aeval z
      (let e := muc + q + r
       let a := k + e
       let c := γ + muc
       let α := (a * c / β) * (d₁ - muc) * q
       X * (X + C e) * (X + C (a + c)) * (X + C muc) * (X + C d₁) +
         C lam * (X + C c) * (X + C muc) * (X + C d₁) * (X + C a) +
         C (lam * α) * (X + C c)) = 0) :
    z.re < 0 := by
  by_contra hnot
  push Not at hnot
  rcases le_or_gt 0 z.im with him | him
  · exact coupledFivePoly_ne_zero_upper hβ hlam hμ hd hq hr hk hγ h_ac_lt hnot him hz
  · have hz_conj := congrArg (starRingEnd ℂ) hz
    rw [← Polynomial.aeval_conj, map_zero] at hz_conj
    have hre_conj : 0 ≤ (star z).re := by simpa using hnot
    have him_conj : 0 ≤ (star z).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    exact coupledFivePoly_ne_zero_upper hβ hlam hμ hd hq hr hk hγ h_ac_lt hre_conj him_conj
      hz_conj

end Papers.arxiv_2205_05618
