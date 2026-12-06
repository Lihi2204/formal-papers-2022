module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, Serge Adonsou, "On
   Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci",
   arXiv:2207.11331, https://arxiv.org/abs/2207.11331v1, DOI:
   https://doi.org/10.26637/mjm1003/003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11331.PadovanFibonacci
public import Papers.arxiv_2207_11331.TranscendentalTools
public import Papers.arxiv_2207_11331.ConvergentBounds

import Papers.arxiv_2207_11331.AnalyticBound
import Mathlib.Tactic

/-!
# Baker–Davenport Reduction for Padovan–Fibonacci Pillai Equations

This module formalizes the Section 3.2 four-stage Baker–Davenport continued-fraction reduction for
Pagdame Tiebekabe and Serge Adonsou, *On Pillai's problem involving two linear recurrent sequences :
Padovan and Fibonacci* (`arXiv:2207.11331v1`), proving under standard Lean axioms that any
non-degenerate double representation $\mathcal{P}_m - F_n = \mathcal{P}_{m_1} - F_{n_1}$ with
$3 < m_1 < m$, $1 < n_1 < n$, and $n < 7 \cdot 10^{47}$ satisfies $n \le 317$.

## Main declarations

* `Papers.arxiv_2207_11331.pillai_bakerDavenport_reduction`: four-stage two-sided Baker–Davenport
  cascade on the 118th convergent `convP1 / convQ1` reducing `n < 7 * 10 ^ 47` to `n ≤ 317`.

## Source correspondence

* `main.tex`, Section 3.2 (lines 473–596): Binet linear-form
  inequalities and the four-step reduction cascade for $\Gamma, \Gamma_1, \Gamma_2, \Gamma_3$ via
  `bakerDavenport_abs_of_le_eps` on `convP1 / convQ1`.

## Formalization Notes

None (we use the 118th convergent `convQ1 > 6 · 7 · 10⁴⁷` matching the repaired analytic upper
bound $n < 7 \cdot 10^{47}$ from Section 3.1, reducing directly to $n \le 317$).
-/

public section

namespace Papers.arxiv_2207_11331

local notation "δR" => Real.goldenRatio
local notation "αP" => padovanAlpha
local notation "cA" => padovanCoeffA

/-! ## 1. Certified Grid Enclosures for All 817 Baker–Davenport Shifts -/

private def forceNatBD {α : Type} (n : ℕ) (x : α) : α :=
  if Nat.beq n 0 then x else x

private lemma forceNatBD_eq {α : Type} (n : ℕ) (x : α) : forceNatBD n x = x := by
  unfold forceNatBD; split_ifs <;> rfl

private def fibPow : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | d + 1, k =>
    if k = 0 then (1, 0) else
      let (a, b) := fibPow d (k / 2)
      let a2 := a * a + b * b; let b2 := 2 * a * b + b * b
      forceNatBD a2 (forceNatBD b2 (if k % 2 = 0 then (a2, b2) else (b2, a2 + b2)))

private lemma fibPow_eq (d k : ℕ) (hk : k < 2 ^ d) :
    δR ^ k = (fibPow d k).1 + (fibPow d k).2 * δR := by
  induction d generalizing k with
  | zero => obtain rfl : k = 0 := (by omega); simp [fibPow]
  | succ d ih =>
    simp only [fibPow, forceNatBD_eq]; rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · simp only [hk0, ↓reduceIte]; have hih := ih (k / 2) (by rw [pow_succ] at hk; omega)
      rcases h : fibPow d (k / 2) with ⟨a, b⟩; simp only [h] at hih ⊢
      have hk_eq : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      have hsq : δR ^ (2 * (k / 2)) = (a * a + b * b : ℕ) + (2 * a * b + b * b : ℕ) * δR := by
        rw [mul_comm, pow_mul, hih, sq]; push_cast
        linear_combination ((b : ℝ) ^ 2) * Real.goldenRatio_sq
      rcases Nat.mod_two_eq_zero_or_one k with hm0 | hm1
      · simp only [hm0, ↓reduceIte]; rw [hk_eq, hm0, add_zero, hsq]
      · simp only [hm1, one_ne_zero, ↓reduceIte]; rw [hk_eq, hm1, pow_add, pow_one, hsq]; push_cast
        linear_combination (2 * (a : ℝ) * b + (b : ℝ) ^ 2) * Real.goldenRatio_sq

private def padPow : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (1, 0, 0)
  | d + 1, l =>
    if l = 0 then (1, 0, 0) else
      let (p, q, r) := padPow d (l / 2)
      let p2 := p * p + 2 * q * r; let q2 := 2 * p * q + 2 * q * r + r * r
      let r2 := q * q + 2 * p * r + r * r
      forceNatBD p2 (forceNatBD q2 (forceNatBD r2
        (if l % 2 = 0 then (p2, q2, r2) else (r2, p2 + r2, q2))))

private lemma padPow_eq (d l : ℕ) (hl : l < 2 ^ d) :
    αP ^ l = (padPow d l).1 + (padPow d l).2.1 * αP + (padPow d l).2.2 * αP ^ 2 := by
  induction d generalizing l with
  | zero => obtain rfl : l = 0 := (by omega); simp [padPow]
  | succ d ih =>
    simp only [padPow, forceNatBD_eq]; rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · simp only [hl0, ↓reduceIte]; have hih := ih (l / 2) (by rw [pow_succ] at hl; omega)
      rcases h : padPow d (l / 2) with ⟨p, q, r⟩; simp only [h] at hih ⊢
      have hl_eq : l = 2 * (l / 2) + l % 2 := (Nat.div_add_mod l 2).symm
      have hsq : αP ^ (2 * (l / 2)) = ((p * p + 2 * q * r : ℕ) : ℝ) +
          ((2 * p * q + 2 * q * r + r * r : ℕ) : ℝ) * αP +
          ((q * q + 2 * p * r + r * r : ℕ) : ℝ) * αP ^ 2 := by
        rw [mul_comm, pow_mul, hih, sq]; push_cast
        linear_combination (2 * (q : ℝ) * r + (r : ℝ) ^ 2 * αP) * padovanAlpha_pow_three
      rcases Nat.mod_two_eq_zero_or_one l with hm0 | hm1
      · simp only [hm0, ↓reduceIte]; rw [hl_eq, hm0, add_zero, hsq]
      · simp only [hm1, one_ne_zero, ↓reduceIte]; rw [hl_eq, hm1, pow_add, pow_one, hsq]; push_cast
        linear_combination ((q : ℝ) ^ 2 + 2 * p * r + (r : ℝ) ^ 2) * padovanAlpha_pow_three

private lemma log_sub_one_corr_bounds {X : ℝ} {xLo xHi deg : ℕ}
    (hx_lo : (xLo : ℝ) ≤ (scale240 : ℝ) * X) (hx_hi : (scale240 : ℝ) * X ≤ (xHi : ℝ))
    (hgt : scale240 < xLo)
    (hw_lt : ((scaledRatio scale240 scale240 scale240
        (2 * xLo - scale240) (2 * xHi - scale240)).2 *
      (scaledRatio scale240 scale240 scale240
        (2 * xLo - scale240) (2 * xHi - scale240)).2) / scale240 + 1 < scale240) :
    let wP := scaledRatio scale240 scale240 scale240 (2 * xLo - scale240) (2 * xHi - scale240)
    1 < X ∧
      ((logRatioLo scale240 wP.1 deg * scaleShift : ℕ) : ℝ) ≤
        (scale448 : ℝ) * (Real.log X - Real.log (X - 1)) ∧
      (scale448 : ℝ) * (Real.log X - Real.log (X - 1)) ≤
        ((logRatioHi scale240 wP.2 deg * scaleShift : ℕ) : ℝ) := by
  have hS := scale240_pos; have hSR : (0 : ℝ) < scale240 := Nat.cast_pos.mpr hS
  have hgtR : (scale240 : ℝ) < xLo := Nat.cast_lt.mpr hgt; have hX1 : 1 < X := by nlinarith
  have hx_le : xLo ≤ xHi := by exact_mod_cast hx_lo.trans hx_hi
  have hden_lo : ((2 * xLo - scale240 : ℕ) : ℝ) ≤ 2 * ((scale240 : ℝ) * X) - scale240 := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hden_hi : 2 * ((scale240 : ℝ) * X) - scale240 ≤ ((2 * xHi - scale240 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  let w : ℝ := 1 / (2 * X - 1)
  have hw_eq : w = (scale240 : ℝ) / (2 * ((scale240 : ℝ) * X) - scale240) := by
    dsimp [w]; rw [← mul_div_mul_left (1 : ℝ) (2 * X - 1) hSR.ne']; ring
  have hwP := scaledRatio_sound (M := scale240) (by omega : 0 < 2 * xLo - scale240)
    hSR.le le_rfl le_rfl hden_lo hden_hi
  rw [← hw_eq] at hwP
  have hc := logRatioBounds_sound (d := deg) hS (div_nonneg zero_le_one (by linarith))
    hwP.1 hwP.2 hw_lt
  have h2x : 2 * X - 1 ≠ 0 := by linarith
  rw [show (1 + w) / (1 - w) = X / (X - 1) by
      rw [show 1 + w = 2 * X / (2 * X - 1) by dsimp [w]; rw [one_add_div h2x]; ring,
        show 1 - w = 2 * (X - 1) / (2 * X - 1) by dsimp [w]; rw [one_sub_div h2x]; ring,
        div_div_div_cancel_right₀ h2x]; field_simp [(by linarith : X - 1 ≠ 0)],
    Real.log_div (by linarith) (by linarith)] at hc
  have hmul : (scaleShift : ℝ) * scale240 = scale448 := by exact_mod_cast scaleShift_mul_scale240
  have hsh_nn : (0 : ℝ) ≤ scaleShift := Nat.cast_nonneg _
  exact ⟨hX1, by push_cast; nlinarith [mul_le_mul_of_nonneg_right hc.1 hsh_nn],
    by push_cast; nlinarith [mul_le_mul_of_nonneg_right hc.2 hsh_nn]⟩

private noncomputable def uReal (k : ℕ) : ℝ := Real.log (δR ^ k - 1) / Real.log αP

private noncomputable def vReal (l : ℕ) : ℝ :=
  if l = 0 then Real.log (Real.sqrt 5 * cA) / Real.log αP
  else Real.log (Real.sqrt 5 * cA * (αP ^ l - 1)) / Real.log αP

private def uDepth (k : ℕ) : ℕ :=
  if 106 ≤ k then 0 else if 63 ≤ k then 1 else if 34 ≤ k then 2
  else if 18 ≤ k then 3 else if 9 ≤ k then 4 else if 4 ≤ k then 5 else 6

private def vDepth (l : ℕ) : ℕ :=
  if 181 ≤ l then 0 else if 107 ≤ l then 1 else if 58 ≤ l then 2
  else if 30 ≤ l then 3 else if 14 ≤ l then 4 else if 7 ≤ l then 5 else 6

private def uBoundsAt (k : ℕ) : Bool × (ℤ × ℤ) :=
  if k = 1 then (true, (-(u2GridLit.2 : ℤ), -(u2GridLit.1 : ℤ)))
  else if k = 2 then (true, ((u2GridLit.1 : ℤ), (u2GridLit.2 : ℤ)))
  else
    let (a, b) := fibPow 9 k
    let dkLo := a * scale240 + b * delta240Lit.1
    let dkHi := a * scale240 + b * delta240Lit.2
    let w := scaledRatio scale240 scale240 scale240 (2 * dkLo - scale240) (2 * dkHi - scale240)
    let w1 := w.1; let w2 := w.2; let d := uDepth k
    forceNatBD w1 (forceNatBD w2 (
      let cLo := logRatioLo scale240 w1 d
      let cHi := logRatioHi scale240 w2 d
      forceNatBD cLo (forceNatBD cHi (
        let ok := decide (scale240 < dkLo) && decide ((w2 * w2) / scale240 + 1 < scale240) &&
          decide (cHi * scaleShift ≤ k * logDeltaLit.1)
        let gp := scaledRatio gridGQ (k * logDeltaLit.1 - cHi * scaleShift)
          (k * logDeltaLit.2 - cLo * scaleShift) logAlphaLit.1 logAlphaLit.2
        forceNatBD gp.1 (forceNatBD gp.2 (ok, ((gp.1 : ℤ), (gp.2 : ℤ))))))))

private def vBoundsAt (l : ℕ) : Bool × (ℤ × ℤ) :=
  if l = 0 then (true, ((v0GridLit.1 : ℤ), (v0GridLit.2 : ℤ)))
  else if l = 1 then
    (true, ((v0GridLit.1 : ℤ) - 4 * (gridGQ : ℤ), (v0GridLit.2 : ℤ) - 4 * (gridGQ : ℤ)))
  else if l = 2 then
    (true, ((v0GridLit.1 : ℤ) - (gridGQ : ℤ), (v0GridLit.2 : ℤ) - (gridGQ : ℤ)))
  else if l = 3 then
    (true, ((v0GridLit.1 : ℤ) + (gridGQ : ℤ), (v0GridLit.2 : ℤ) + (gridGQ : ℤ)))
  else
    let (p, q, r) := padPow 10 l
    let alLo := p * scale240 + q * alpha240Lit.1 + r * alphaSq240Lit.1
    let alHi := p * scale240 + q * alpha240Lit.2 + r * alphaSq240Lit.2
    let w := scaledRatio scale240 scale240 scale240 (2 * alLo - scale240) (2 * alHi - scale240)
    let w1 := w.1; let w2 := w.2; let d := vDepth l
    forceNatBD w1 (forceNatBD w2 (
      let cLo := logRatioLo scale240 w1 d
      let cHi := logRatioHi scale240 w2 d
      forceNatBD cLo (forceNatBD cHi (
        let ok := decide (scale240 < alLo) && decide ((w2 * w2) / scale240 + 1 < scale240) &&
          decide (cHi * scaleShift ≤ logGammaLit.1)
        let gp := scaledRatio gridGQ (logGammaLit.1 - cHi * scaleShift)
          (logGammaLit.2 - cLo * scaleShift) logAlphaLit.1 logAlphaLit.2
        forceNatBD gp.1 (forceNatBD gp.2
          (ok, ((l : ℤ) * (gridGQ : ℤ) + (gp.1 : ℤ), (l : ℤ) * (gridGQ : ℤ) + (gp.2 : ℤ))))))))

private inductive RemTrie where
  | leaf : List ℤ → RemTrie
  | fork : RemTrie → RemTrie → RemTrie

private def trieSingleton : ℕ → ℤ → ℤ → ℤ → RemTrie
  | 0, _, _, x => .leaf [x]
  | d + 1, lo, hi, x =>
    let mid := (lo + hi) / 2
    if x < mid then .fork (trieSingleton d lo mid x) (.leaf [])
    else .fork (.leaf []) (trieSingleton d mid hi x)

private def trieMerge : RemTrie → RemTrie → Option RemTrie
  | .leaf [], t => some t
  | t, .leaf [] => some t
  | .leaf xs, .leaf ys => some (.leaf (xs ++ ys))
  | .fork l₁ r₁, .fork l₂ r₂ =>
    match trieMerge l₁ l₂, trieMerge r₁ r₂ with
    | some l, some r => some (.fork l r)
    | _, _ => none
  | _, _ => none

private def trieFar (vr : ℤ) : ℤ → ℤ → RemTrie → Bool
  | _, _, .leaf xs => xs.all fun ur ↦
      let diff := (ur - vr) % (gridG : ℤ); decide (2500 ≤ diff ∧ diff ≤ (gridG : ℤ) - 2500)
  | lo, hi, .fork l r =>
    if (hi ≤ vr - 2500 ∧ vr + 2500 - (gridG : ℤ) ≤ lo) ∨
        (vr + 2500 ≤ lo ∧ hi ≤ vr + (gridG : ℤ) - 2500) then true
    else let mid := (lo + hi) / 2; trieFar vr lo mid l && trieFar vr mid hi r

private lemma gridG_eq : gridG = 10 ^ 9 := rfl

private lemma gridGQ_eq : gridGQ = gridG * convQ1 := rfl

private lemma trieFar_trieSingleton {d : ℕ} {lo hi vr x : ℤ}
    (hf : trieFar vr lo hi (trieSingleton d lo hi x) = true) (hlo : lo ≤ x) (hhi : x < hi) :
    2500 ≤ (x - vr) % (gridG : ℤ) ∧ (x - vr) % (gridG : ℤ) ≤ (gridG : ℤ) - 2500 := by
  induction d generalizing lo hi with
  | zero => simpa [trieSingleton, trieFar] using hf
  | succ d ih =>
    unfold trieSingleton at hf; dsimp only at hf; split_ifs at hf with hlt
    · simp only [trieFar] at hf; split_ifs at hf with hsafe
      · rw [gridG_eq] at hsafe ⊢; omega
      · simp only [Bool.and_eq_true] at hf; exact ih hf.1 hlo hlt
    · simp only [trieFar] at hf; split_ifs at hf with hsafe
      · rw [gridG_eq] at hsafe ⊢; omega
      · simp only [Bool.and_eq_true] at hf; exact ih hf.2 (not_lt.mp hlt) hhi

private lemma trieFar_trieMerge {t₁ t₂ t : RemTrie} {vr lo hi : ℤ}
    (hm : trieMerge t₁ t₂ = some t) (hf : trieFar vr lo hi t = true) :
    trieFar vr lo hi t₁ = true ∧ trieFar vr lo hi t₂ = true := by
  induction t₁ generalizing t₂ t lo hi with
  | leaf xs =>
    cases xs with
    | nil => simp only [trieMerge, Option.some.injEq] at hm; subst hm; exact ⟨rfl, hf⟩
    | cons x xs =>
      cases t₂ with
      | leaf ys =>
        cases ys with
        | nil => simp only [trieMerge, Option.some.injEq] at hm; subst hm; exact ⟨hf, rfl⟩
        | cons y ys =>
          simp only [trieMerge, Option.some.injEq] at hm; subst hm
          simp only [trieFar, List.all_append, Bool.and_eq_true] at hf ⊢; exact hf
      | fork _ _ => simp [trieMerge] at hm
  | fork l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf ys =>
      cases ys with
      | nil => simp only [trieMerge, Option.some.injEq] at hm; subst hm; exact ⟨hf, rfl⟩
      | cons _ _ => simp [trieMerge] at hm
    | fork l₂ r₂ =>
      simp only [trieMerge] at hm
      cases hml : trieMerge l₁ l₂ with
      | none => rw [hml] at hm; simp at hm
      | some l =>
        cases hmr : trieMerge r₁ r₂ with
        | none => rw [hml, hmr] at hm; simp at hm
        | some r =>
          rw [hml, hmr] at hm; simp only [Option.some.injEq] at hm; subst hm
          simp only [trieFar] at hf ⊢; split_ifs at hf ⊢ with hsafe
          · exact ⟨rfl, rfl⟩
          · simp only [Bool.and_eq_true] at hf ⊢
            exact ⟨⟨(ihl hml hf.1).1, (ihr hmr hf.2).1⟩, ⟨(ihl hml hf.1).2, (ihr hmr hf.2).2⟩⟩

private def collectUTrie (uStep : ℕ → Bool × (ℤ × ℤ)) : ℕ → ℕ → ℕ → Option RemTrie
  | 0, lo, hi =>
    if hi ≤ lo then some (.leaf [])
    else
      let s := uStep lo
      if s.1 then some (trieSingleton 8 0 (gridG : ℤ) (s.2.1 % (gridG : ℤ))) else none
  | d + 1, lo, hi =>
    if hi ≤ lo then some (.leaf [])
    else if hi ≤ lo + 1 then
      let s := uStep lo
      if s.1 then some (trieSingleton 8 0 (gridG : ℤ) (s.2.1 % (gridG : ℤ))) else none
    else
      let mid := (lo + hi) / 2
      match collectUTrie uStep d lo mid, collectUTrie uStep d mid hi with
      | some t₁, some t₂ => trieMerge t₁ t₂
      | _, _ => none

private lemma collectUTrie_sound {uStep : ℕ → Bool × (ℤ × ℤ)} {d lo hi : ℕ} {t : RemTrie}
    (hpow : hi ≤ lo + 2 ^ d) (hc : collectUTrie uStep d lo hi = some t) :
    ∀ j, lo ≤ j → j < hi → (uStep j).1 = true ∧
      ∀ vr, trieFar vr 0 (gridG : ℤ) t = true →
        2500 ≤ ((uStep j).2.1 % (gridG : ℤ) - vr) % (gridG : ℤ) ∧
          ((uStep j).2.1 % (gridG : ℤ) - vr) % (gridG : ℤ) ≤ (gridG : ℤ) - 2500 := by
  have hG0 : (0 : ℤ) < (gridG : ℤ) := by rw [gridG_eq]; decide
  induction d generalizing lo hi t with
  | zero =>
    intro j hj1 hj2; simp only [collectUTrie, show ¬ hi ≤ lo by omega, ↓reduceIte] at hc
    split_ifs at hc with hok
    simp only [Option.some.injEq] at hc; subst hc; obtain rfl : j = lo := by omega
    exact ⟨hok, fun vr hf ↦ trieFar_trieSingleton hf (Int.emod_nonneg _ hG0.ne')
      (Int.emod_lt_of_pos _ hG0)⟩
  | succ d ih =>
    intro j hj1 hj2; simp only [collectUTrie, show ¬ hi ≤ lo by omega, ↓reduceIte] at hc
    split_ifs at hc with h1 hok
    · simp only [Option.some.injEq] at hc; subst hc; obtain rfl : j = lo := by omega
      exact ⟨hok, fun vr hf ↦ trieFar_trieSingleton hf (Int.emod_nonneg _ hG0.ne')
        (Int.emod_lt_of_pos _ hG0)⟩
    · cases hL : collectUTrie uStep d lo ((lo + hi) / 2) with
      | none => rw [hL] at hc; simp at hc
      | some t₁ =>
        cases hR : collectUTrie uStep d ((lo + hi) / 2) hi with
        | none => rw [hL, hR] at hc; simp at hc
        | some t₂ =>
          rw [hL, hR] at hc
          rcases lt_or_ge j ((lo + hi) / 2) with hlt | hge
          · obtain ⟨hok, hfar⟩ := ih (by omega) hL j hj1 hlt
            exact ⟨hok, fun vr hf ↦ hfar vr (trieFar_trieMerge hc hf).1⟩
          · obtain ⟨hok, hfar⟩ := ih (by omega) hR j hge hj2
            exact ⟨hok, fun vr hf ↦ hfar vr (trieFar_trieMerge hc hf).2⟩

private def gridUStep (k : ℕ) : Bool × (ℤ × ℤ) :=
  let (ok, ub) := uBoundsAt k
  let lo := ub.1 - (v0GridLit.2 : ℤ); let hi := ub.2 - (v0GridLit.1 : ℤ); let r := lo % (gridG : ℤ)
  (ok && decide (ub.2 ≤ ub.1 + 2 ∧ 650000 ≤ r ∧ r + (hi - lo) ≤ (gridG : ℤ) - 650000), ub)

private def gridVCheck (uTrie : RemTrie) (l : ℕ) : Bool :=
  let (ok, vb) := vBoundsAt l
  let r := vb.1 % (gridG : ℤ)
  let s3 := decide (488 < l ∨ (3100000 ≤ r ∧ r + (vb.2 - vb.1) ≤ (gridG : ℤ) - 3100000))
  ok && decide (vb.2 ≤ vb.1 + 2) && s3 && trieFar r 0 (gridG : ℤ) uTrie

private def gridCheckAll : Bool :=
  match collectUTrie gridUStep 9 1 304 with
  | none => false
  | some uTrie => checkRange (gridVCheck uTrie) 10 1 514

private lemma cascade_scalars_ok :
    (let r1 := (v0GridLit.1 : ℤ) % (gridG : ℤ);
      310000000 ≤ r1 ∧ r1 + ((v0GridLit.2 : ℤ) - (v0GridLit.1 : ℤ)) ≤
        (gridG : ℤ) - 310000000) ∧
    281 * scale448 < 1000 * logAlphaLit.1 ∧
    (1700 * convQ1 < 3 * 2 ^ 202 ∧ 202 * log2HiLit < 291 * logDeltaLit.1) ∧
    (200 * convQ1 < 3 * 2 ^ 198 ∧ 198 * log2HiLit < 489 * logAlphaLit.1) ∧
    (130000 * convQ1 < 3 * 2 ^ 208 ∧ 208 * log2HiLit < 514 * logAlphaLit.1) ∧
    (830000 * convQ1 < 3 * 2 ^ 210 ∧ 210 * log2HiLit < 304 * logDeltaLit.1) ∧
    (337500000 * convQ1 < 3 * 2 ^ 219 ∧
      219 * log2HiLit + log3HiLit < 318 * logDeltaLit.1) := by decide

private lemma gridCheckAll_ok : gridCheckAll = true := by decide

private lemma gridGQ_mul_eq (y : ℝ) : (gridGQ : ℝ) * y = (gridG : ℝ) * (y * (convQ1 : ℝ)) := by
  rw [gridGQ_eq]; push_cast; ring

private lemma distInt_ge_of_grid {x : ℝ} {lo hi g : ℤ}
    (hlo : (lo : ℝ) ≤ (gridG : ℝ) * x) (hhi : (gridG : ℝ) * x ≤ (hi : ℝ))
    (hg1 : g ≤ lo % (gridG : ℤ)) (hg2 : lo % (gridG : ℤ) + (hi - lo) ≤ (gridG : ℤ) - g) :
    (g : ℝ) / gridG ≤ Real.distInt x ∧ (g : ℝ) / gridG ≤ Real.distInt (-x) := by
  have hG : (0 : ℝ) < gridG := by rw [gridG_eq]; positivity
  let z : ℤ := lo / (gridG : ℤ)
  have hdiv : (gridG : ℤ) * z + lo % (gridG : ℤ) = lo := Int.mul_ediv_add_emod lo (gridG : ℤ)
  have hdist : (gridG : ℤ) * (z + 1) = (gridG : ℤ) * z + (gridG : ℤ) := by ring
  have h1 : (((gridG : ℤ) * z + g : ℤ) : ℝ) ≤ (lo : ℝ) := Int.cast_le.mpr (by omega)
  have h2 : (hi : ℝ) ≤ (((gridG : ℤ) * (z + 1) - g : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
  push_cast at h1 h2
  have hx_lo : (z : ℝ) + (g : ℝ) / gridG ≤ x := by
    rw [add_div' _ _ _ hG.ne', div_le_iff₀ hG]; linarith
  have hx_hi : x ≤ (z : ℝ) + 1 - (g : ℝ) / gridG := by
    rw [← mul_le_mul_iff_left₀ hG]
    linarith [show (gridG : ℝ) * ((z : ℝ) + 1 - (g : ℝ) / gridG) = (gridG : ℝ) * (z + 1) - g by
      field_simp [hG.ne']]
  exact ⟨distInt_ge_of_int_bounds z hx_lo hx_hi,
    distInt_ge_of_int_bounds (-(z + 1)) (by push_cast; linarith) (by push_cast; linarith)⟩

private lemma distInt_diff_ge_of_circGap {u v : ℝ} {ulo uhi vlo vhi : ℤ}
    (hulo : (ulo : ℝ) ≤ (gridG : ℝ) * u) (huhi : (gridG : ℝ) * u ≤ (uhi : ℝ))
    (huw : uhi ≤ ulo + 2) (hvlo : (vlo : ℝ) ≤ (gridG : ℝ) * v)
    (hvhi : (gridG : ℝ) * v ≤ (vhi : ℝ)) (hvw : vhi ≤ vlo + 2)
    (hfar1 : 2500 ≤ (ulo % (gridG : ℤ) - vlo % (gridG : ℤ)) % (gridG : ℤ))
    (hfar2 : (ulo % (gridG : ℤ) - vlo % (gridG : ℤ)) % (gridG : ℤ) ≤ (gridG : ℤ) - 2500) :
    (2100 : ℝ) / gridG ≤ Real.distInt (u - v) := by
  have hule := Int.cast_le.mp (hulo.trans huhi); have hvle := Int.cast_le.mp (hvlo.trans hvhi)
  have hmod : 2100 ≤ (ulo - vhi) % (gridG : ℤ) ∧
      (ulo - vhi) % (gridG : ℤ) + ((uhi - vlo) - (ulo - vhi)) ≤ (gridG : ℤ) - 2100 := by
    rw [gridG_eq] at hfar1 hfar2 ⊢; omega
  exact (distInt_ge_of_grid (x := u - v) (lo := ulo - vhi) (hi := uhi - vlo) (g := 2100)
    (by push_cast; linarith) (by push_cast; linarith) hmod.1 hmod.2).1

private lemma sub_corr_grid_bounds {A_lo A_hi deg xLo xHi : ℕ} {A X : ℝ}
    (hA_lo : (A_lo : ℝ) ≤ (scale448 : ℝ) * A) (hA_hi : (scale448 : ℝ) * A ≤ (A_hi : ℝ))
    (hx_lo : (xLo : ℝ) ≤ (scale240 : ℝ) * X) (hx_hi : (scale240 : ℝ) * X ≤ (xHi : ℝ))
    (hgt : scale240 < xLo)
    (hw : ((scaledRatio scale240 scale240 scale240
        (2 * xLo - scale240) (2 * xHi - scale240)).2 *
      (scaledRatio scale240 scale240 scale240
        (2 * xLo - scale240) (2 * xHi - scale240)).2) / scale240 + 1 < scale240)
    (hc_le : logRatioHi scale240
      (scaledRatio scale240 scale240 scale240 (2 * xLo - scale240) (2 * xHi - scale240)).2
      deg * scaleShift ≤ A_lo) :
    let wP := scaledRatio scale240 scale240 scale240 (2 * xLo - scale240) (2 * xHi - scale240)
    let gp := scaledRatio gridGQ (A_lo - logRatioHi scale240 wP.2 deg * scaleShift)
      (A_hi - logRatioLo scale240 wP.1 deg * scaleShift) logAlphaLit.1 logAlphaLit.2
    1 < X ∧ (gp.1 : ℝ) ≤ (gridGQ : ℝ) * ((A - (Real.log X - Real.log (X - 1))) / Real.log αP) ∧
      (gridGQ : ℝ) * ((A - (Real.log X - Real.log (X - 1))) / Real.log αP) ≤ (gp.2 : ℝ) := by
  set wP := scaledRatio scale240 scale240 scale240 (2 * xLo - scale240) (2 * xHi - scale240)
  set cLo := logRatioLo scale240 wP.1 deg
  set cHi := logRatioHi scale240 wP.2 deg
  obtain ⟨hX1, hc1, hc2⟩ := log_sub_one_corr_bounds (deg := deg) hx_lo hx_hi hgt hw
  change ((cLo * scaleShift : ℕ) : ℝ) ≤ _ at hc1; change _ ≤ ((cHi * scaleShift : ℕ) : ℝ) at hc2
  change cHi * scaleShift ≤ A_lo at hc_le
  have ha := logAlpha_bounds_lit; have hS : (0 : ℝ) < scale448 := Nat.cast_pos.mpr scale448_pos
  have hc1_le : cLo * scaleShift ≤ A_hi :=
    (Nat.cast_le.mp (hc1.trans hc2)).trans (hc_le.trans (Nat.cast_le.mp (hA_lo.trans hA_hi)))
  let numR := A - (Real.log X - Real.log (X - 1))
  have hn_lo : ((A_lo - cHi * scaleShift : ℕ) : ℝ) ≤ (scale448 : ℝ) * numR := by
    rw [Nat.cast_sub hc_le]; dsimp [numR]; push_cast at hc2 ⊢; linarith [hA_lo, hc2]
  have hn_hi : (scale448 : ℝ) * numR ≤ ((A_hi - cLo * scaleShift : ℕ) : ℝ) := by
    rw [Nat.cast_sub hc1_le]; dsimp [numR]; push_cast at hc1 ⊢; linarith [hA_hi, hc1]
  have hgp := scaledRatio_sound (M := gridGQ) convQ1_pos_and_gt.2.2
    ((Nat.cast_nonneg _).trans hn_lo) hn_lo hn_hi ha.1 ha.2
  rw [mul_div_mul_left _ _ hS.ne'] at hgp; exact ⟨hX1, hgp⟩

private lemma uBounds_sound {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 303)
    (hok : (uBoundsAt k).1 = true) :
    let ub := (uBoundsAt k).2
    (ub.1 : ℝ) ≤ (gridG : ℝ) * (uReal k * (convQ1 : ℝ)) ∧
      (gridG : ℝ) * (uReal k * (convQ1 : ℝ)) ≤ (ub.2 : ℝ) := by
  have hu2 := u2_v0_grid_bounds.1; rw [← gridGQ_mul_eq]
  rcases eq_or_ne k 1 with rfl | hne1
  · have hd1 : δR ^ 1 - 1 = δR⁻¹ :=
      eq_inv_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)
    simp only [uBoundsAt, ↓reduceIte, show uReal 1 = -(Real.log δR / Real.log αP) by
      unfold uReal; rw [hd1, Real.log_inv, neg_div]]
    push_cast; exact ⟨by linarith, by linarith⟩
  · rcases eq_or_ne k 2 with rfl | hne2
    · simp only [uBoundsAt, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show uReal 2 = Real.log δR / Real.log αP by
          unfold uReal; rw [show δR ^ 2 - 1 = δR by linear_combination Real.goldenRatio_sq]]
      push_cast; exact hu2
    · simp only [uBoundsAt, forceNatBD_eq, hne1, hne2, ↓reduceIte] at hok ⊢
      rcases hfp : fibPow 9 k with ⟨a, b⟩
      simp only [hfp, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      rcases hok with ⟨⟨hgt, hw⟩, hc_le⟩
      have hfp_eq := fibPow_eq 9 k (by omega); rw [hfp] at hfp_eq
      have hd := logDelta_bounds_lit; have hd240 := base240_bounds_lit.1
      obtain ⟨_, hgp⟩ := sub_corr_grid_bounds (A_lo := k * logDeltaLit.1)
        (A_hi := k * logDeltaLit.2) (deg := uDepth k)
        (A := (k : ℝ) * Real.log δR) (X := δR ^ k)
        (by push_cast; nlinarith [hd.1]) (by push_cast; nlinarith [hd.2])
        (by rw [hfp_eq]; push_cast; nlinarith [hd240.1])
        (by rw [hfp_eq]; push_cast; nlinarith [hd240.2]) hgt hw hc_le
      rw [show (k : ℝ) * Real.log δR - (Real.log (δR ^ k) - Real.log (δR ^ k - 1)) =
        Real.log (δR ^ k - 1) by rw [Real.log_pow]; ring] at hgp
      push_cast; exact hgp

private lemma vReal_small {l : ℕ} {z : ℤ} (hl : l ≠ 0) (hz : αP ^ l - 1 = αP ^ z) :
    vReal l = vReal 0 + z := by
  have hγ0 : 0 < Real.sqrt 5 * cA := by positivity [padovanCoeffA_pos]
  unfold vReal; simp only [hl, ↓reduceIte, hz]
  rw [Real.log_mul hγ0.ne' (zpow_pos padovanAlpha_pos _).ne', Real.log_zpow]
  field_simp [(Real.log_pos one_lt_padovanAlpha).ne']

private lemma vBounds_sound {l : ℕ} (hl2 : l ≤ 513) (hok : (vBoundsAt l).1 = true) :
    let vb := (vBoundsAt l).2
    (vb.1 : ℝ) ≤ (gridG : ℝ) * (vReal l * (convQ1 : ℝ)) ∧
      (gridG : ℝ) * (vReal l * (convQ1 : ℝ)) ≤ (vb.2 : ℝ) := by
  have hv0 : (v0GridLit.1 : ℝ) ≤ (gridGQ : ℝ) * vReal 0 ∧
      (gridGQ : ℝ) * vReal 0 ≤ (v0GridLit.2 : ℝ) := by
    simpa [vReal] using u2_v0_grid_bounds.2
  have hγ0 : 0 < Real.sqrt 5 * cA := by positivity [padovanCoeffA_pos]
  have hlα_ne : Real.log αP ≠ 0 := (Real.log_pos one_lt_padovanAlpha).ne'
  rw [← gridGQ_mul_eq]
  rcases eq_or_ne l 0 with rfl | hne0
  · simp only [vBoundsAt, ↓reduceIte]; push_cast; exact hv0
  · rcases eq_or_ne l 1 with rfl | hne1
    · simp only [vBoundsAt, one_ne_zero, ↓reduceIte, vReal_small (l := 1) (z := -4) one_ne_zero
        (by rw [pow_one, padovanAlpha_sub_one_eq, zpow_neg, zpow_ofNat])]
      push_cast; exact ⟨by linarith, by linarith⟩
    · rcases eq_or_ne l 2 with rfl | hne2
      · simp only [vBoundsAt, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          vReal_small (l := 2) (z := -1) (by decide)
            (by rw [padovanAlpha_sq_sub_one_eq, zpow_neg_one])]
        push_cast; exact ⟨by linarith, by linarith⟩
      · rcases eq_or_ne l 3 with rfl | hne3
        · simp only [vBoundsAt, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
            vReal_small (l := 3) (z := 1) (by decide) (by simpa using padovanAlpha_cube_sub_one_eq)]
          push_cast; exact ⟨by linarith, by linarith⟩
        · simp only [vBoundsAt, forceNatBD_eq, hne0, hne1, hne2, hne3, ↓reduceIte] at hok ⊢
          rcases hpp : padPow 10 l with ⟨p, q, r⟩
          simp only [hpp, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
          rcases hok with ⟨⟨hgt, hw⟩, hc_le⟩
          have hpp_eq := padPow_eq 10 l (by omega); rw [hpp] at hpp_eq
          have hg := logGamma_bounds_lit
          have ha240 := base240_bounds_lit.2.1; have ha2_240 := base240_bounds_lit.2.2
          obtain ⟨hal1, hgp⟩ := sub_corr_grid_bounds (deg := vDepth l) (X := αP ^ l) hg.1 hg.2
            (by rw [hpp_eq]; push_cast; nlinarith [ha240.1, ha2_240.1])
            (by rw [hpp_eq]; push_cast; nlinarith [ha240.2, ha2_240.2]) hgt hw hc_le
          rw [show (Real.log (Real.sqrt 5 * cA) - (Real.log (αP ^ l) - Real.log (αP ^ l - 1))) /
              Real.log αP = vReal l - l by
            unfold vReal; simp only [hne0, ↓reduceIte]
            rw [Real.log_mul hγ0.ne' (by linarith), Real.log_pow]; field_simp [hlα_ne]; ring] at hgp
          push_cast; exact ⟨by linarith [hgp.1], by linarith [hgp.2]⟩

/-! ## 2. Four-Stage Baker–Davenport Cascade -/

private lemma bd_cascade_constants :
    (2.236 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.237) ∧ (1.618 < δR ∧ δR < 1.619) ∧
    (6.854 < δR ^ 4 ∧ δR ^ 4 < 6.857) ∧ δR ^ 6 < 17.953 ∧ (15000 : ℝ) < δR ^ 20 ∧
    (2.3247 < αP ^ 3 ∧ αP ^ 3 < 2.3248) ∧ 3.079 < αP ^ 4 ∧ (270 : ℝ) < αP ^ 20 := by
  have hs5 : 2.236 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.237 :=
    ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5],
     by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]⟩
  have hδ : 1.618 < δR ∧ δR < 1.619 := by rw [Real.goldenRatio]; exact ⟨by linarith, by linarith⟩
  have hδ4 : δR ^ 4 = 3 * δR + 2 := by linear_combination (δR ^ 2 + δR + 2) * Real.goldenRatio_sq
  have hδ6 : δR ^ 6 = 8 * δR + 5 := by
    linear_combination (δR ^ 4 + δR ^ 3 + 2 * δR ^ 2 + 3 * δR + 5) * Real.goldenRatio_sq
  have hδ4_b : 6.854 < δR ^ 4 ∧ δR ^ 4 < 6.857 := by rw [hδ4]; exact ⟨by linarith, by linarith⟩
  have hα_b := padovanAlpha_tight_bounds
  have hα4 : 3.079 < αP ^ 4 := by rw [pow_succ, padovanAlpha_pow_three]; nlinarith
  refine ⟨hs5, hδ, hδ4_b, by rw [hδ6]; linarith, ?_,
    by rw [padovanAlpha_pow_three]; exact ⟨by linarith, by linarith⟩, hα4, ?_⟩
  · rw [show 20 = 4 * 5 by rfl, pow_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hδ4_b.1.le 5)
  · rw [show 20 = 4 * 5 by rfl, pow_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hα4.le 5)

private lemma binet_main_diff_lt {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    |(δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5) - (cA * αP ^ m - cA * αP ^ m₁)| < 0.9 := by
  have hR : (Nat.fib n : ℝ) - Nat.fib n₁ = (padovan m : ℝ) - padovan m₁ := by
    have : (padovan m : ℝ) - Nat.fib n = (padovan m₁ : ℝ) - Nat.fib n₁ := by exact_mod_cast heq
    linarith
  have hs5 := bd_cascade_constants.1
  have hη : |Real.goldenConj| < 0.62 := by
    rw [Real.goldenConj, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hηn1 : |Real.goldenConj ^ n₁| ≤ 0.62 ^ 2 := by
    rw [abs_pow]; exact (pow_le_pow_of_le_one (abs_nonneg _) (by linarith) hn₁).trans
      (pow_le_pow_left₀ (abs_nonneg _) hη.le 2)
  have hηn : |Real.goldenConj ^ n| ≤ 0.62 ^ 3 := by
    rw [abs_pow]; exact (pow_le_pow_of_le_one (abs_nonneg _) (by linarith) (by omega : 3 ≤ n)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hη.le 3)
  have hfib_err : |(Nat.fib n : ℝ) - Nat.fib n₁ -
      (δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5)| < 0.29 := by
    rw [fib_binet n, fib_binet n₁,
      show (δR ^ n - Real.goldenConj ^ n) / Real.sqrt 5 -
          (δR ^ n₁ - Real.goldenConj ^ n₁) / Real.sqrt 5 -
          (δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5) =
        (Real.goldenConj ^ n₁ - Real.goldenConj ^ n) / Real.sqrt 5 by ring,
      abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt 5),
      div_lt_iff₀ (by linarith : (0 : ℝ) < Real.sqrt 5)]
    linarith [abs_sub (Real.goldenConj ^ n₁) (Real.goldenConj ^ n)]
  have hβ4 : ‖padovanBeta‖ ^ 4 < 0.58 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, norm_padovanBeta_sq, inv_pow,
      inv_lt_iff_one_lt_mul₀ (pow_pos padovanAlpha_pos 2)]
    nlinarith [padovanAlpha_tight_bounds.1]
  have hpad_k : ∀ k : ℕ, 4 ≤ k → |(padovan k : ℝ) - cA * αP ^ k| < 0.29 := by
    intro k hk; have hle := padovan_sub_main_abs_le k
    rw [← norm_padovanCoeffB_eq_norm_padovanCoeffC, ← norm_padovanBeta_eq_norm_padovanGamma] at hle
    have hpk := pow_le_pow_of_le_one (norm_nonneg padovanBeta)
      (by linarith [norm_padovanBeta_bounds.2]) hk
    nlinarith [norm_padovanCoeffB_bounds.2, pow_nonneg (norm_nonneg padovanBeta) k]
  have hm1_err := hpad_k m₁ (by omega); have hm_err := hpad_k m (by omega)
  rw [show (δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5) - (cA * αP ^ m - cA * αP ^ m₁) =
    -((Nat.fib n : ℝ) - Nat.fib n₁ - (δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5)) +
    ((padovan m : ℝ) - cA * αP ^ m) - ((padovan m₁ : ℝ) - cA * αP ^ m₁) by linarith]
  exact abs_lt.mpr ⟨by linarith [abs_lt.mp hfib_err, abs_lt.mp hm_err, abs_lt.mp hm1_err],
    by linarith [abs_lt.mp hfib_err, abs_lt.mp hm_err, abs_lt.mp hm1_err]⟩

private lemma log_quot_form {X Y : ℝ} (m_var n_var : ℕ) (hX : 0 < X) (hY : 0 < Y) :
    Real.log ((X * δR ^ m_var / Real.sqrt 5) / (Y * αP ^ n_var)) / Real.log αP =
      (m_var : ℝ) * (Real.log δR / Real.log αP) - ((n_var : ℤ) : ℝ) +
        (Real.log X / Real.log αP - Real.log (Real.sqrt 5 * Y) / Real.log αP) := by
  have hlα : Real.log αP ≠ 0 := (Real.log_pos one_lt_padovanAlpha).ne'
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [show (X * δR ^ m_var / Real.sqrt 5) / (Y * αP ^ n_var) =
      (X * δR ^ m_var) / ((Real.sqrt 5 * Y) * αP ^ n_var) by ring,
    Real.log_div (mul_pos hX (pow_pos Real.goldenRatio_pos m_var)).ne'
      (mul_pos (mul_pos h5 hY) (pow_pos padovanAlpha_pos n_var)).ne',
    Real.log_mul hX.ne' (pow_pos Real.goldenRatio_pos m_var).ne',
    Real.log_mul (mul_pos h5 hY).ne' (pow_pos padovanAlpha_pos n_var).ne',
    Real.log_pow, Real.log_pow]
  field_simp [hlα]; push_cast; ring

private lemma bd_quot_step {N D C μ A B ε₀ : ℝ} {m_var d K num den e f lb : ℕ} {n_var : ℤ}
    (hm_le : m_var ≤ 7 * 10 ^ 47) (hN : 0 < N) (hD : 0 < D) (hA : 0 < A) (hB : 1 < B)
    (hε₀ : 0 < ε₀) (hden : 0 < den)
    (hlog_eq : Real.log (N / D) / Real.log αP =
      (m_var : ℝ) * (Real.log δR / Real.log αP) - (n_var : ℝ) + μ)
    (hC_half : 2 * C ≤ B ^ d) (hdiff : |N - D| < C / B ^ d * D) (hC_A : 2 * C < A * Real.log αP)
    (hdist : ε₀ + (10 : ℝ) ^ (-10 : ℤ) ≤ Real.distInt (μ * (convQ1 : ℝ)))
    (hlb : (lb : ℝ) ≤ (scale448 : ℝ) * Real.log B)
    (hfrac : A * (convQ1 : ℝ) / ε₀ = (num : ℝ) * (convQ1 : ℝ) / (den : ℝ))
    (hpow_nat : num * convQ1 < den * 2 ^ e * 3 ^ f)
    (hexp : e * log2HiLit + f * log3HiLit < K * lb) : d ≤ K - 1 := by
  have hB0 : 0 < B := zero_lt_one.trans hB; have hBd_pos : 0 < B ^ d := pow_pos hB0 d
  have hlα : 0 < Real.log αP := Real.log_pos one_lt_padovanAlpha
  have hexp_lt : |Real.exp (Real.log (N / D)) - 1| < C / B ^ d := by
    rwa [Real.exp_log (div_pos hN hD), show N / D - 1 = (N - D) / D by field_simp [hD.ne'],
      abs_div, abs_of_pos hD, div_lt_iff₀ hD]
  have hineq : |(m_var : ℝ) * (Real.log δR / Real.log αP) - (n_var : ℝ) + μ| <
      A * B ^ (-((d : ℤ) : ℝ)) := by
    rw [← hlog_eq, abs_div, abs_of_pos hlα, div_lt_iff₀ hlα, Int.cast_natCast,
      Real.rpow_neg hB0.le, Real.rpow_natCast, ← div_eq_mul_inv, div_mul_eq_mul_div,
      lt_div_iff₀ hBd_pos]
    have h2 := abs_lt_two_mul_of_abs_exp_sub_one_lt (by rw [div_le_iff₀ hBd_pos]; linarith) hexp_lt
    rw [mul_div_assoc', lt_div_iff₀ hBd_pos] at h2; linarith
  obtain ⟨idx, _, hcv_den, _⟩ := tau_convergent_eq
  have hq6 := hcv_den ▸ convQ1_pos_and_gt.2.1
  have hbd := bakerDavenport_abs_of_le_eps irrat_log_goldenRatio_div_log_padovanAlpha
    (by positivity : 0 < 7 * 10 ^ 47) hq6 hA hB hε₀
    (by rw [hcv_den, le_sub_iff_add_le]; exact (add_le_add le_rfl tau_distInt_bound.le).trans hdist)
    hm_le n_var (d : ℤ) hineq
  rw [hcv_den, Int.cast_natCast, lt_div_iff₀ (Real.log_pos hB)] at hbd
  have hpow : A * (convQ1 : ℝ) / ε₀ < (2 : ℝ) ^ e * (3 : ℝ) ^ f := by
    rw [hfrac, div_lt_iff₀ (Nat.cast_pos.mpr hden)]
    have hR : ((num * convQ1 : ℕ) : ℝ) < ((den * 2 ^ e * 3 ^ f : ℕ) : ℝ) := Nat.cast_lt.mpr hpow_nat
    push_cast at hR; linarith
  have hlog_lt := Real.log_lt_log
    (div_pos (mul_pos hA (Nat.cast_pos.mpr convQ1_pos_and_gt.1)) hε₀) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_lt
  have hS : (0 : ℝ) < scale448 := Nat.cast_pos.mpr scale448_pos; have h23 := log23_bounds_lit
  have hexpR : (e : ℝ) * log2HiLit + (f : ℝ) * log3HiLit < (K : ℝ) * lb := by exact_mod_cast hexp
  have he2 := mul_le_mul_of_nonneg_left h23.1 (Nat.cast_nonneg e)
  have hf3 := mul_le_mul_of_nonneg_left h23.2 (Nat.cast_nonneg f)
  have hKl := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg K)
  have hd_log := mul_lt_mul_of_pos_left (hbd.trans hlog_lt) hS
  have hmul_lt : (scale448 : ℝ) * ((d : ℝ) * Real.log B) <
      (scale448 : ℝ) * ((K : ℝ) * Real.log B) := by linarith
  have hdK : d < K := Nat.cast_lt.mp
    (lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left hmul_lt hS.le) (Real.log_pos hB).le)
  omega

private lemma grid_extracted :
    0.281 < Real.log αP ∧
    (3 / 10 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤ Real.distInt ((-vReal 0) * (convQ1 : ℝ)) ∧
    (∀ k, 1 ≤ k → k ≤ 303 →
      (6 / 10000 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤ Real.distInt ((uReal k - vReal 0) * (convQ1 : ℝ))) ∧
    (∀ l, 1 ≤ l → l ≤ 488 →
      (3 / 1000 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤ Real.distInt ((-vReal l) * (convQ1 : ℝ))) ∧
    (∀ k l, 1 ≤ k → k ≤ 303 → 1 ≤ l → l ≤ 513 →
      (2 / 1000000 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤
        Real.distInt ((uReal k - vReal l) * (convQ1 : ℝ))) := by
  have hsc := cascade_scalars_ok; have hga := gridCheckAll_ok
  dsimp only [gridCheckAll] at hga
  cases hUT : collectUTrie gridUStep 9 1 304 with
  | none => rw [hUT] at hga; simp at hga
  | some uTrie =>
    rw [hUT] at hga
    have hvAll : ∀ l, 1 ≤ l → l ≤ 513 → gridVCheck uTrie l = true := fun l hl1 hl2 ↦
      checkRange_mem _ _ _ _ hga hl1 (by omega)
    have huAll := collectUTrie_sound (by decide) hUT
    have hG_eq : (gridG : ℝ) = 10 ^ 9 := by rw [gridG_eq]; norm_num
    have hlα_gt : 0.281 < Real.log αP := by
      have h1 : (281 : ℝ) * scale448 < 1000 * (logAlphaLit.1 : ℝ) := by exact_mod_cast hsc.2.1
      nlinarith [logAlpha_bounds_lit.1, Nat.cast_pos (α := ℝ).mpr scale448_pos]
    have hv0_bd : (v0GridLit.1 : ℝ) ≤ (gridG : ℝ) * (vReal 0 * (convQ1 : ℝ)) ∧
        (gridG : ℝ) * (vReal 0 * (convQ1 : ℝ)) ≤ (v0GridLit.2 : ℝ) := by
      have h := u2_v0_grid_bounds.2; rw [gridGQ_mul_eq] at h; simpa [vReal] using h
    have hstep1 : (3 / 10 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤
        Real.distInt ((-vReal 0) * (convQ1 : ℝ)) := by
      have hg := (distInt_ge_of_grid (lo := (v0GridLit.1 : ℤ)) (hi := (v0GridLit.2 : ℤ))
        (g := 310000000) (by exact_mod_cast hv0_bd.1) (by exact_mod_cast hv0_bd.2)
        hsc.1.1 hsc.1.2).2
      rw [hG_eq, show -(vReal 0 * (convQ1 : ℝ)) = (-vReal 0) * (convQ1 : ℝ) by ring] at hg
      linarith [show (3 / 10 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤ 310000000 / 10 ^ 9 by norm_num]
    refine ⟨hlα_gt, hstep1, ?_, ?_, ?_⟩
    · intro k hk1 hk2; obtain ⟨hu_ok, _⟩ := huAll k hk1 (by omega); unfold gridUStep at hu_ok
      rcases hub_eq : uBoundsAt k with ⟨ok, ub⟩
      rw [hub_eq] at hu_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_ok
      rcases hu_ok with ⟨hok, _, hr_lo, hr_hi⟩
      have hub := uBounds_sound hk1 hk2 (by rw [hub_eq]; exact hok); simp only [hub_eq] at hub
      have hg := (distInt_ge_of_grid (x := (uReal k - vReal 0) * (convQ1 : ℝ))
        (lo := ub.1 - (v0GridLit.2 : ℤ)) (hi := ub.2 - (v0GridLit.1 : ℤ)) (g := 650000)
        (by push_cast; linarith [hub.1, hv0_bd.2]) (by push_cast; linarith [hub.2, hv0_bd.1])
        hr_lo hr_hi).1
      rw [hG_eq] at hg
      linarith [show (6 / 10000 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤ 650000 / 10 ^ 9 by norm_num]
    · intro l hl1 hl488; have hvl := hvAll l hl1 (by omega); unfold gridVCheck at hvl
      rcases hvb_eq : vBoundsAt l with ⟨ok, vb⟩
      rw [hvb_eq] at hvl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvl
      rcases hvl with ⟨⟨⟨hok, _⟩, hgt | ⟨hr_lo, hr_hi⟩⟩, _⟩
      · omega
      · have hvb := vBounds_sound (by omega : l ≤ 513) (by rw [hvb_eq]; exact hok)
        simp only [hvb_eq] at hvb
        have hg := (distInt_ge_of_grid (x := vReal l * (convQ1 : ℝ)) (lo := vb.1) (hi := vb.2)
          (g := 3100000) hvb.1 hvb.2 hr_lo hr_hi).2
        rw [hG_eq, show -(vReal l * (convQ1 : ℝ)) = (-vReal l) * (convQ1 : ℝ) by ring] at hg
        linarith [show (3 / 1000 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤ 3100000 / 10 ^ 9 by norm_num]
    · intro k l hk1 hk2 hl1 hl2; obtain ⟨hu_ok, hu_far⟩ := huAll k hk1 (by omega)
      have hvl := hvAll l hl1 hl2; unfold gridUStep at hu_ok hu_far; unfold gridVCheck at hvl
      rcases hub_eq : uBoundsAt k with ⟨uok, ub⟩
      rcases hvb_eq : vBoundsAt l with ⟨vok, vb⟩
      rw [hub_eq] at hu_ok hu_far; rw [hvb_eq] at hvl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_ok hvl
      rcases hu_ok with ⟨huok, huw, _, _⟩; rcases hvl with ⟨⟨⟨hvok, hvw⟩, _⟩, htf⟩
      have hub := uBounds_sound hk1 hk2 (by rw [hub_eq]; exact huok); simp only [hub_eq] at hub
      have hvb := vBounds_sound hl2 (by rw [hvb_eq]; exact hvok); simp only [hvb_eq] at hvb
      obtain ⟨hf1, hf2⟩ := hu_far (vb.1 % (gridG : ℤ)) htf
      have hg := distInt_diff_ge_of_circGap hub.1 hub.2 huw hvb.1 hvb.2 hvw hf1 hf2
      rw [hG_eq, show uReal k * (convQ1 : ℝ) - vReal l * (convQ1 : ℝ) =
        (uReal k - vReal l) * (convQ1 : ℝ) by ring] at hg
      linarith [show (2 / 1000000 : ℝ) + (10 : ℝ) ^ (-10 : ℤ) ≤ 2100 / 10 ^ 9 by norm_num]

private lemma golden_div_sqrt5_le (n₁ : ℕ) : δR ^ n₁ / Real.sqrt 5 ≤ 0.448 * δR ^ n₁ := by
  have hs5 := bd_cascade_constants.1
  rw [div_le_iff₀ (by linarith only [hs5.1]), mul_comm (0.448 : ℝ), mul_assoc]
  exact le_mul_of_one_le_right (pow_nonneg Real.goldenRatio_pos.le n₁) (by linarith only [hs5.1])

private lemma golden_pow_div_mul_lt {a b d e : ℕ} {C c₀ Y : ℝ}
    (ha : a + b = d + e) (hC : 0 < C) (hc₀ : c₀ * δR ^ b < Y) :
    (C * c₀ * δR ^ e) * 1 < (C * δR ^ a) / δR ^ d * Y := by
  have h1 : δR ^ a * δR ^ b = δR ^ d * δR ^ e := by rw [← pow_add, ← pow_add, ha]
  have h2 : (C * δR ^ a) / δR ^ d * (c₀ * δR ^ b) = (C * c₀ * δR ^ e) * 1 := by
    rw [div_mul_eq_mul_div, div_eq_iff (pow_pos Real.goldenRatio_pos d).ne']
    linear_combination C * c₀ * h1
  rw [← h2]; exact mul_lt_mul_of_pos_left hc₀ (div_pos (mul_pos hC (pow_pos Real.goldenRatio_pos a))
    (pow_pos Real.goldenRatio_pos d))

private lemma bd_step1_bound {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n) (hn4 : 4 ≤ n)
    (hn_le : n ≤ 7 * 10 ^ 47)
    (herr : |(δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5) - (cA * αP ^ m - cA * αP ^ m₁)| < 0.9)
    (hpa : αP * δR ^ (n - 4) < αP ^ m) : n - n₁ ≤ 290 ∨ m - m₁ ≤ 488 := by
  by_cases hk20 : n - n₁ < 20
  · exact Or.inl (by omega)
  · by_cases hl20 : m - m₁ < 20
    · exact Or.inr (by omega)
    · push Not at hk20 hl20
      obtain ⟨hs5, hδ_b, _, hδ6_hi, hδ20_gt, hα3_b, hα4_gt, hα20_gt⟩ := bd_cascade_constants
      have hα_b := padovanAlpha_tight_bounds; have ha_b := padovanCoeffA_tight_bounds
      have hlα281 := grid_extracted.1; obtain ⟨herr1, herr2⟩ := abs_lt.mp herr
      have h5_pos : 0 < Real.sqrt 5 := by linarith only [hs5.1]
      have hαm1_gt := hα4_gt.trans_le (pow_le_pow_right₀ one_lt_padovanAlpha.le (by omega : 4 ≤ m₁))
      have hδ2 : (2.618 : ℝ) < δR ^ 2 := by rw [Real.goldenRatio_sq]; linarith only [hδ_b.1]
      have hδn1_gt := hδ2.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hn₁)
      have hlog₀' : Real.log ((δR ^ n / Real.sqrt 5) / (cA * αP ^ m)) / Real.log αP =
          (n : ℝ) * (Real.log δR / Real.log αP) - ((m : ℤ) : ℝ) + (-vReal 0) := by
        simpa [vReal] using log_quot_form n m zero_lt_one padovanCoeffA_pos
      have hdiff₀ : |(δR ^ n / Real.sqrt 5) - (cA * αP ^ m)| <
          δR ^ n₁ / Real.sqrt 5 + cA * αP ^ m₁ + 0.9 := by
        have hnn1 : 0 ≤ δR ^ n₁ / Real.sqrt 5 := by positivity
        have hnn2 := mul_nonneg padovanCoeffA_pos.le (pow_nonneg padovanAlpha_pos.le m₁)
        exact abs_lt.mpr
          ⟨by linarith only [herr1, hnn1, hnn2], by linarith only [herr2, hnn1, hnn2]⟩
      have hd_div := golden_div_sqrt5_le n₁
      rcases le_total (δR ^ n₁) (αP ^ m₁) with hle_m | hle_d
      · right
        have hαl_gt := hα20_gt.trans_le (pow_le_pow_right₀ one_lt_padovanAlpha.le hl20)
        have hMD : αP ^ 3 / αP ^ (m - m₁) * (cA * αP ^ m) = (cA * αP ^ 3) * αP ^ m₁ := by
          rw [show αP ^ m = αP ^ (m - m₁) * αP ^ m₁ by rw [← pow_add, Nat.sub_add_cancel hm.le]]
          field_simp [(pow_pos padovanAlpha_pos (m - m₁)).ne']
        have hlt_MD : |δR ^ n / Real.sqrt 5 - cA * αP ^ m| <
            αP ^ 3 / αP ^ (m - m₁) * (cA * αP ^ m) := by
          rw [hMD]; have hd_m := hd_div.trans (mul_le_mul_of_nonneg_left hle_m (by norm_num))
          have hmul := mul_lt_mul' ha_b.1.le hα3_b.1 (by norm_num) padovanCoeffA_pos
          have hc1 : 0.448 + cA + 0.3 < cA * αP ^ 3 := by linarith only [ha_b.2, hmul]
          have h09 : (0.9 : ℝ) < 0.3 * αP ^ m₁ := by linarith only [hαm1_gt]
          have hprod := mul_lt_mul_of_pos_right hc1 (pow_pos padovanAlpha_pos m₁)
          linarith only [hdiff₀, hd_m, h09, hprod]
        exact bd_quot_step (A := 20) (num := 200) (den := 3) (e := 198) (f := 0) hn_le
          (div_pos (pow_pos Real.goldenRatio_pos n) h5_pos)
          (mul_pos padovanCoeffA_pos (pow_pos padovanAlpha_pos m))
          (by norm_num) one_lt_padovanAlpha (by norm_num) (by decide) hlog₀'
          (by linarith only [hα3_b.2, hαl_gt]) hlt_MD (by linarith only [hα3_b.2, hlα281])
          grid_extracted.2.1 logAlpha_bounds_lit.1 (by ring)
          (by simpa using cascade_scalars_ok.2.2.2.1.1)
          (by simpa using cascade_scalars_ok.2.2.2.1.2)
      · left
        have hδk_gt := hδ20_gt.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hk20)
        have hMD_lo := golden_pow_div_mul_lt (a := 6) (b := n - 4) (d := n - n₁) (e := n₁ + 2)
          (C := 1) (c₀ := cA * αP) (Y := cA * αP ^ m) (by omega) zero_lt_one
          (by simpa [mul_assoc] using mul_lt_mul_of_pos_left hpa padovanCoeffA_pos)
        rw [one_mul, one_mul, mul_one, pow_add] at hMD_lo
        have hpa_lo : 0.956 < cA * αP := by
          have hmul := mul_lt_mul' ha_b.1.le hα_b.1 (by norm_num) padovanCoeffA_pos
          linarith only [hmul]
        have hcoef : 1.53 < cA * αP * δR ^ 2 := by
          rw [Real.goldenRatio_sq]; have hmul2 := mul_lt_mul' hpa_lo.le
            (by linarith only [hδ_b.1] : 2.618 < δR + 1) (by norm_num)
            (mul_pos padovanCoeffA_pos padovanAlpha_pos)
          linarith only [hmul2]
        have hlt_MD : |δR ^ n / Real.sqrt 5 - cA * αP ^ m| <
            δR ^ 6 / δR ^ (n - n₁) * (cA * αP ^ m) := by
          have hc2 : 0.448 + cA + 0.35 < cA * αP * δR ^ 2 := by linarith only [ha_b.2, hcoef]
          have h09 : (0.9 : ℝ) < 0.35 * δR ^ n₁ := by linarith only [hδn1_gt]
          have hprod := mul_lt_mul_of_pos_right hc2 (pow_pos Real.goldenRatio_pos n₁)
          have ha_le := mul_le_mul_of_nonneg_left hle_d padovanCoeffA_pos.le
          have hMD_lo' : (cA * αP * δR ^ 2) * δR ^ n₁ <
              δR ^ 6 / δR ^ (n - n₁) * (cA * αP ^ m) := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using hMD_lo
          linarith only [hdiff₀, hd_div, h09, hprod, ha_le, hMD_lo']
        exact bd_quot_step (A := 170) (num := 1700) (den := 3) (e := 202) (f := 0) hn_le
          (div_pos (pow_pos Real.goldenRatio_pos n) h5_pos)
          (mul_pos padovanCoeffA_pos (pow_pos padovanAlpha_pos m))
          (by norm_num) Real.one_lt_goldenRatio (by norm_num) (by decide) hlog₀'
          (by linarith only [hδ6_hi, hδk_gt]) hlt_MD (by linarith only [hδ6_hi, hlα281])
          grid_extracted.2.1 logDelta_bounds_lit.1 (by ring)
          (by simpa using cascade_scalars_ok.2.2.1.1)
          (by simpa using cascade_scalars_ok.2.2.1.2)

private lemma bd_step2_bound {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn : n₁ < n) (hn1_le : n₁ ≤ 7 * 10 ^ 47) (hk290 : n - n₁ ≤ 290)
    (herr : |(δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5) - (cA * αP ^ m - cA * αP ^ m₁)| < 0.9) :
    m - m₁ ≤ 513 := by
  by_cases hl20 : m - m₁ < 20
  · omega
  · push Not at hl20; obtain ⟨_, _, _, _, _, _, hα4_gt, hα20_gt⟩ := bd_cascade_constants
    have ha_b := padovanCoeffA_tight_bounds; have hlα281 := grid_extracted.1
    obtain ⟨herr1, herr2⟩ := abs_lt.mp herr
    have hαm1_gt := hα4_gt.trans_le (pow_le_pow_right₀ one_lt_padovanAlpha.le (by omega : 4 ≤ m₁))
    have hδk_pos := sub_pos.mpr (one_lt_pow₀ Real.one_lt_goldenRatio (by omega : n - n₁ ≠ 0))
    have hlog₁ : Real.log (((δR ^ (n - n₁) - 1) * δR ^ n₁ / Real.sqrt 5) / (cA * αP ^ m)) /
        Real.log αP = (n₁ : ℝ) * (Real.log δR / Real.log αP) - ((m : ℤ) : ℝ) +
          (uReal (n - n₁) - vReal 0) := by
      simpa [uReal, vReal] using log_quot_form n₁ m hδk_pos padovanCoeffA_pos
    have hαl_gt := hα20_gt.trans_le (pow_le_pow_right₀ one_lt_padovanAlpha.le hl20)
    have hMD : 3.65 / αP ^ (m - m₁) * (cA * αP ^ m) = (3.65 * cA) * αP ^ m₁ := by
      rw [show αP ^ m = αP ^ (m - m₁) * αP ^ m₁ by rw [← pow_add, Nat.sub_add_cancel hm.le]]
      field_simp [(pow_pos padovanAlpha_pos (m - m₁)).ne']
    have hlt_MD : |(δR ^ (n - n₁) - 1) * δR ^ n₁ / Real.sqrt 5 - cA * αP ^ m| <
        3.65 / αP ^ (m - m₁) * (cA * αP ^ m) := by
      rw [show (δR ^ (n - n₁) - 1) * δR ^ n₁ / Real.sqrt 5 =
          δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5 by
          rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hn.le, sub_div], hMD]
      have := mul_nonneg padovanCoeffA_pos.le (pow_nonneg padovanAlpha_pos.le m₁)
      have h1 : |δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5 - cA * αP ^ m| <
          cA * αP ^ m₁ + 0.9 := abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith [h1, ha_b.1, hαm1_gt]
    exact bd_quot_step (A := 26) (num := 130000) (den := 3) (e := 208) (f := 0) hn1_le
      (div_pos (mul_pos hδk_pos (pow_pos Real.goldenRatio_pos n₁))
        (Real.sqrt_pos.mpr (by norm_num)))
      (mul_pos padovanCoeffA_pos (pow_pos padovanAlpha_pos m))
      (by norm_num) one_lt_padovanAlpha (by norm_num) (by decide) hlog₁ (by linarith) hlt_MD
      (by linarith) (grid_extracted.2.2.1 (n - n₁) (by omega) (by omega)) logAlpha_bounds_lit.1
      (by ring) (by simpa using cascade_scalars_ok.2.2.2.2.1.1)
      (by simpa using cascade_scalars_ok.2.2.2.2.1.2)

private lemma bd_step3_bound {m m₁ n n₁ : ℕ}
    (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n) (hn4 : 4 ≤ n) (hn_le : n ≤ 7 * 10 ^ 47)
    (hl488 : m - m₁ ≤ 488)
    (herr : |(δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5) - (cA * αP ^ m - cA * αP ^ m₁)| < 0.9)
    (hpd : 0.234 * δR ^ (n - 4) < cA * (αP ^ (m - m₁) - 1) * αP ^ m₁) : n - n₁ ≤ 303 := by
  by_cases hk20 : n - n₁ < 20
  · omega
  · push Not at hk20; obtain ⟨hs5, hδ_b, hδ4_b, _, hδ20_gt, _, _, _⟩ := bd_cascade_constants
    have hlα281 := grid_extracted.1; obtain ⟨herr1, herr2⟩ := abs_lt.mp herr
    have hδ2 : (2.618 : ℝ) < δR ^ 2 := by rw [Real.goldenRatio_sq]; linarith [hδ_b.1]
    have hδn1_gt := hδ2.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hn₁)
    have hαl_pos := sub_pos.mpr (one_lt_pow₀ one_lt_padovanAlpha (by omega : m - m₁ ≠ 0))
    have hlog₂' : Real.log ((δR ^ n / Real.sqrt 5) / ((cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁)) /
        Real.log αP = (n : ℝ) * (Real.log δR / Real.log αP) - ((m₁ : ℤ) : ℝ) +
          (-vReal (m - m₁)) := by
      simpa [vReal, show m - m₁ ≠ 0 by omega, mul_assoc] using
        log_quot_form n m₁ zero_lt_one (mul_pos padovanCoeffA_pos hαl_pos)
    have hD₂_eq : (cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁ = cA * αP ^ m - cA * αP ^ m₁ := by
      have hpow : αP ^ (m - m₁) * αP ^ m₁ = αP ^ m := by rw [← pow_add, Nat.sub_add_cancel hm.le]
      linear_combination cA * hpow
    have hδk_gt := hδ20_gt.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hk20)
    have hMD_lo := golden_pow_div_mul_lt (a := 4) (b := n - 4) (d := n - n₁) (e := n₁)
      (C := 17) (c₀ := 0.234) (by omega) (by norm_num) hpd
    rw [mul_one] at hMD_lo; have hd_div := golden_div_sqrt5_le n₁
    have hlt_MD : |δR ^ n / Real.sqrt 5 - (cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁| <
        (17 * δR ^ 4) / δR ^ (n - n₁) * ((cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁) := by
      have : 0 ≤ δR ^ n₁ / Real.sqrt 5 := by positivity
      have h1 : |δR ^ n / Real.sqrt 5 - (cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁| <
          δR ^ n₁ / Real.sqrt 5 + 0.9 := by rw [hD₂_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    exact bd_quot_step (A := 830) (num := 830000) (den := 3) (e := 210) (f := 0) hn_le
      (div_pos (pow_pos Real.goldenRatio_pos n) (by linarith [hs5.1]))
      (mul_pos (mul_pos padovanCoeffA_pos hαl_pos) (pow_pos padovanAlpha_pos m₁))
      (by norm_num) Real.one_lt_goldenRatio (by norm_num) (by decide) hlog₂'
      (by linarith [hδ4_b.2]) hlt_MD (by linarith [hδ4_b.2])
      (grid_extracted.2.2.2.1 (m - m₁) (by omega) hl488) logDelta_bounds_lit.1 (by ring)
      (by simpa using cascade_scalars_ok.2.2.2.2.2.1.1)
      (by simpa using cascade_scalars_ok.2.2.2.2.2.1.2)

/-- Four-stage Baker–Davenport continued-fraction reduction: for any solution $(m, m_1, n, n_1)$ of
$\mathcal{P}_m - F_n = \mathcal{P}_{m_1} - F_{n_1}$ with $3 < m_1 < m$, $1 < n_1 < n$, and
$n < 7 \cdot 10^{47}$, one has $n \le 317$. -/
theorem pillai_bakerDavenport_reduction {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ))
    (hn_lt : n < 7 * 10 ^ 47) : n ≤ 317 := by
  have hn_le : n ≤ 7 * 10 ^ 47 := hn_lt.le; have hn1_le : n₁ ≤ 7 * 10 ^ 47 := hn.le.trans hn_le
  by_contra! hn318; have herr := binet_main_diff_lt hm₁ hm hn₁ hn heq
  have hfib_ge := fib_sub_ge_fib_sub_two (by omega : 2 ≤ n) hn
  have hlt_pm : Nat.fib (n - 2) < padovan m := by
    have := Nat.fib_mono hn.le; have := padovan_pos m₁; omega
  have hd_lt_am1 : δR ^ (n - 4) < αP ^ (m - 1) := by
    have hf := (fib_exp_bounds (k := n - 2) (by omega)).1
    rw [show ((n - 2 : ℕ) : ℤ) - 2 = ((n - 4 : ℕ) : ℤ) by omega, zpow_natCast] at hf
    exact hf.trans_lt ((Nat.cast_lt.mpr hlt_pm).trans_le (padovan_pow_bounds (by omega)).2)
  have hpa : αP * δR ^ (n - 4) < αP ^ m := by
    rw [show αP ^ m = αP * αP ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    exact mul_lt_mul_of_pos_left hd_lt_am1 padovanAlpha_pos
  have hD_eq : (cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁ = cA * αP ^ m - cA * αP ^ m₁ := by
    have hpow : αP ^ (m - m₁) * αP ^ m₁ = αP ^ m := by rw [← pow_add, Nat.sub_add_cancel hm.le]
    linear_combination cA * hpow
  have hpd : 0.234 * δR ^ (n - 4) < cA * (αP ^ (m - m₁) - 1) * αP ^ m₁ := by
    have hα_b := padovanAlpha_tight_bounds; have ha_b := padovanCoeffA_tight_bounds
    have hm1_le := pow_le_pow_right₀ one_lt_padovanAlpha.le (by omega : m₁ ≤ m - 1)
    have hm_eq : αP ^ m = αP * αP ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hsub_ge : 0.3247 * αP ^ (m - 1) ≤ αP ^ m - αP ^ m₁ := by
      nlinarith [pow_pos padovanAlpha_pos (m - 1)]
    rw [hD_eq]; nlinarith [padovanCoeffA_pos, pow_pos padovanAlpha_pos (m - 1)]
  have hstep23 : n - n₁ ≤ 303 ∧ m - m₁ ≤ 513 :=
    (bd_step1_bound hm₁ hm hn₁ hn (by omega) hn_le herr hpa).elim
      (fun hk290 ↦ ⟨by omega, bd_step2_bound hm₁ hm hn hn1_le hk290 herr⟩)
      (fun hl488 ↦ ⟨bd_step3_bound hm hn₁ hn (by omega) hn_le hl488 herr hpd, by omega⟩)
  obtain ⟨_, _, hδ4_b, _, hδ20_gt, _, _, _⟩ := bd_cascade_constants; have hlα281 := grid_extracted.1
  have hδk_pos := sub_pos.mpr (one_lt_pow₀ Real.one_lt_goldenRatio (by omega : n - n₁ ≠ 0))
  have hαl_pos := sub_pos.mpr (one_lt_pow₀ one_lt_padovanAlpha (by omega : m - m₁ ≠ 0))
  have hlog₃ : Real.log (((δR ^ (n - n₁) - 1) * δR ^ n₁ / Real.sqrt 5) /
      ((cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁)) / Real.log αP =
      (n₁ : ℝ) * (Real.log δR / Real.log αP) - ((m₁ : ℤ) : ℝ) +
        (uReal (n - n₁) - vReal (m - m₁)) := by
    simpa [uReal, vReal, show m - m₁ ≠ 0 by omega, mul_assoc] using
      log_quot_form n₁ m₁ hδk_pos (mul_pos padovanCoeffA_pos hαl_pos)
  have hδn_gt := hδ20_gt.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega : 20 ≤ n))
  have hMD_lo := golden_pow_div_mul_lt (a := 4) (b := n - 4) (d := n) (e := 0)
    (C := 13.8) (c₀ := 0.234) (by omega) (by norm_num) hpd
  rw [pow_zero, mul_one, mul_one] at hMD_lo
  have hlt_MD : |(δR ^ (n - n₁) - 1) * δR ^ n₁ / Real.sqrt 5 -
      (cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁| <
      (13.8 * δR ^ 4) / δR ^ n * ((cA * (αP ^ (m - m₁) - 1)) * αP ^ m₁) := by
    rw [show (δR ^ (n - n₁) - 1) * δR ^ n₁ / Real.sqrt 5 =
        δR ^ n / Real.sqrt 5 - δR ^ n₁ / Real.sqrt 5 by
        rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hn.le, sub_div], hD_eq] at *
    linarith [herr, hMD_lo]
  have hn_le317 := bd_quot_step (A := 675) (num := 337500000) (den := 1) (e := 219) (f := 1) hn1_le
    (div_pos (mul_pos hδk_pos (pow_pos Real.goldenRatio_pos n₁))
      (Real.sqrt_pos.mpr (by norm_num)))
    (mul_pos (mul_pos padovanCoeffA_pos hαl_pos) (pow_pos padovanAlpha_pos m₁))
    (by norm_num) Real.one_lt_goldenRatio (by norm_num) (by decide) hlog₃
    (by linarith [hδ4_b.2]) hlt_MD (by linarith [hδ4_b.2])
    (grid_extracted.2.2.2.2 (n - n₁) (m - m₁) (by omega) hstep23.1 (by omega) hstep23.2)
    logDelta_bounds_lit.1 (by ring)
    (by simpa [Nat.mul_comm] using cascade_scalars_ok.2.2.2.2.2.2.1)
    (by simpa using cascade_scalars_ok.2.2.2.2.2.2.2)
  omega

end Papers.arxiv_2207_11331
