module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Exponential
   automorphisms and a problem of Mycielski", arXiv:2209.01027,
   https://arxiv.org/abs/2209.01027. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Automorphisms of the Real and Complex Fields

This module formalizes Appendix A of Melvyn B. Nathanson, *Exponential automorphisms and a problem
of Mycielski* (`arXiv:2209.01027`, lines 453–558):

1. **Automorphisms of `ℝ`**: every unital ring endomorphism `σ : ℝ →+* ℝ` (and hence every ring
   automorphism `σ : ℝ ≃+* ℝ`) preserves positivity, is strictly monotone, and equals the identity
   by density of `ℚ` in `ℝ`.
2. **Automorphisms of `ℂ` preserving `ℝ`**: every unital ring endomorphism `σ : ℂ →+* ℂ` (and
   every `σ : ℂ ≃+* ℂ`) that maps `ℝ` into `ℝ` restricts to the identity on `ℝ` and maps
   `Complex.I` to `±Complex.I`, hence equals either the identity or complex conjugation.
3. **Continuous automorphisms of `ℂ`**: every continuous unital ring endomorphism `σ : ℂ →+* ℂ`
   (and every continuous `σ : ℂ ≃+* ℂ`) agrees with either the identity or complex conjugation on
   the Gaussian rationals `ℚ(i)`, hence on all of `ℂ` by sequential density of `ℚ(i)` in `ℂ`.

## Main declarations

- `Papers.arxiv_2209_01027.real_ringHom_eq_id`,
  `Papers.arxiv_2209_01027.real_ringEquiv_eq_refl`: uniqueness of the identity endomorphism and
  automorphism of `ℝ`.
- `Papers.arxiv_2209_01027.complex_ringHom_eq_id_or_conj_of_mapsTo_real`,
  `Papers.arxiv_2209_01027.complex_ringEquiv_eq_id_or_conj_of_mapsTo_real`: classification of
  endomorphisms and automorphisms of `ℂ` preserving `ℝ`.
- `Papers.arxiv_2209_01027.complex_ringHom_eq_id_or_conj_of_continuous`,
  `Papers.arxiv_2209_01027.complex_ringEquiv_eq_id_or_conj_of_continuous`: classification of
  continuous endomorphisms and automorphisms of `ℂ`.

## Source correspondence

- Theorem `\ref{Myc:theorem:R-auto}` (`main.tex:456-495`): `real_ringHom_map_pos`,
  `real_ringHom_strictMono`, `real_ringHom_eq_id`, `real_ringEquiv_eq_refl`.
- Theorem `\ref{Mycielski:theorem:C-auto}` (`main.tex:499-522`):
  `complex_ringHom_map_I_eq_I_or_neg_I`, `complex_ringHom_eq_id_or_conj_of_mapsTo_real`,
  `complex_ringEquiv_eq_id_or_conj_of_mapsTo_real`.
- Theorem `\ref{Mycielski:theorem:C-cont}` (`main.tex:528-558`):
  `complex_ringHom_eq_id_or_conj_of_continuous`,
  `complex_ringEquiv_eq_id_or_conj_of_continuous`.

## Formalization Notes

None (note that `main.tex:204` contains a typographical `+` in
`\sigma(z_1 z_2) = \sigma(z_1) + \sigma(z_2)` where multiplication `\sigma(z_1) \sigma(z_2)` is
intended and used throughout `main.tex:373, 467, 510, 513, 518`).
-/

public section

namespace Papers.arxiv_2209_01027

/-- Every unital ring endomorphism `σ : ℝ →+* ℝ` maps positive real numbers to positive real
numbers, because `x > 0` can be written as `x = (√x)^2` with `√x ≠ 0`. -/
theorem real_ringHom_map_pos (σ : ℝ →+* ℝ) {x : ℝ} (hx : 0 < x) : 0 < σ x := by
  have hy_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hσy_ne : σ (Real.sqrt x) ≠ 0 := (map_ne_zero σ).mpr hy_ne
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc
    0 < σ (Real.sqrt x) * σ (Real.sqrt x) := mul_self_pos.mpr hσy_ne
    _ = σ (Real.sqrt x * Real.sqrt x) := (map_mul σ _ _).symm
    _ = σ x := by rw [hsq]

/-- Every unital ring endomorphism `σ : ℝ →+* ℝ` is strictly order-preserving. -/
theorem real_ringHom_strictMono (σ : ℝ →+* ℝ) : StrictMono σ := by
  intro x y hxy
  have hpos : 0 < σ (y - x) := real_ringHom_map_pos σ (sub_pos.mpr hxy)
  rw [map_sub] at hpos
  exact sub_pos.mp hpos

/-- The only unital ring endomorphism of `ℝ` is the identity (`\ref{Myc:theorem:R-auto}`). -/
theorem real_ringHom_eq_id (σ : ℝ →+* ℝ) : σ = RingHom.id ℝ := by
  ext x
  have hmono : StrictMono σ := real_ringHom_strictMono σ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [RingHom.id_apply] at hlt
    obtain ⟨t, hσt, htx⟩ := exists_rat_btwn hlt
    have h1 : σ (t : ℝ) < σ x := hmono htx
    rw [map_ratCast] at h1
    exact lt_irrefl _ (hσt.trans h1)
  · simp only [RingHom.id_apply] at hgt
    obtain ⟨t, hxt, htσ⟩ := exists_rat_btwn hgt
    have h1 : σ x < σ (t : ℝ) := hmono hxt
    rw [map_ratCast] at h1
    exact lt_irrefl _ (h1.trans htσ)

/-- The only ring automorphism `σ : ℝ ≃+* ℝ` is the identity (`\ref{Myc:theorem:R-auto}`). -/
theorem real_ringEquiv_eq_refl (σ : ℝ ≃+* ℝ) : σ = RingEquiv.refl ℝ := by
  ext x
  exact DFunLike.congr_fun (real_ringHom_eq_id σ.toRingHom) x

/-- Every unital ring endomorphism `σ : ℂ →+* ℂ` maps `Complex.I` to `Complex.I` or
`-Complex.I`. -/
theorem complex_ringHom_map_I_eq_I_or_neg_I (σ : ℂ →+* ℂ) :
    σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
  have hsq : σ Complex.I * σ Complex.I = Complex.I * Complex.I := by
    calc
      σ Complex.I * σ Complex.I = σ (Complex.I * Complex.I) := (map_mul σ _ _).symm
      _ = σ (-1) := by rw [Complex.I_mul_I]
      _ = -1 := by rw [map_neg, map_one]
      _ = Complex.I * Complex.I := Complex.I_mul_I.symm
  exact mul_self_eq_mul_self_iff.mp hsq

/-- Every unital ring endomorphism `σ : ℂ →+* ℂ` mapping `ℝ` into `ℝ` is either the identity or
complex conjugation (`\ref{Mycielski:theorem:C-auto}`). -/
theorem complex_ringHom_eq_id_or_conj_of_mapsTo_real (σ : ℂ →+* ℂ)
    (hreal : ∀ x : ℝ, ∃ y : ℝ, σ x = y) :
    σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ := by
  choose f hf using hreal
  let τ : ℝ →+* ℝ :=
    { toFun := f
      map_one' := Complex.ofReal_injective <| by
        rw [← hf 1, Complex.ofReal_one, map_one]
      map_mul' := fun x y ↦ Complex.ofReal_injective <| by
        rw [← hf (x * y), Complex.ofReal_mul, map_mul, hf x, hf y, Complex.ofReal_mul]
      map_zero' := Complex.ofReal_injective <| by
        rw [← hf 0, Complex.ofReal_zero, map_zero]
      map_add' := fun x y ↦ Complex.ofReal_injective <| by
        rw [← hf (x + y), Complex.ofReal_add, map_add, hf x, hf y, Complex.ofReal_add] }
  have hτ : τ = RingHom.id ℝ := real_ringHom_eq_id τ
  have hσ_real : ∀ x : ℝ, σ x = x := by
    intro x
    have hx : f x = x := DFunLike.congr_fun hτ x
    rw [hf x, hx]
  rcases complex_ringHom_map_I_eq_I_or_neg_I σ with hI | hI
  · left
    ext z
    calc
      σ z = σ ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by rw [Complex.re_add_im]
      _ = σ z.re + σ z.im * σ Complex.I := by rw [map_add, map_mul]
      _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by rw [hσ_real z.re, hσ_real z.im, hI]
      _ = z := Complex.re_add_im z
  · right
    ext z
    calc
      σ z = σ ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by rw [Complex.re_add_im]
      _ = σ z.re + σ z.im * σ Complex.I := by rw [map_add, map_mul]
      _ = (z.re : ℂ) + (z.im : ℂ) * (-Complex.I) := by rw [hσ_real z.re, hσ_real z.im, hI]
      _ = starRingEnd ℂ z := by
        apply Complex.ext <;> simp

/-- Every ring automorphism `σ : ℂ ≃+* ℂ` mapping `ℝ` into `ℝ` is either the identity or complex
conjugation (`\ref{Mycielski:theorem:C-auto}`). -/
theorem complex_ringEquiv_eq_id_or_conj_of_mapsTo_real (σ : ℂ ≃+* ℂ)
    (hreal : ∀ x : ℝ, ∃ y : ℝ, σ x = y) :
    σ = RingEquiv.refl ℂ ∨ σ = Complex.conjAe.toRingEquiv := by
  rcases complex_ringHom_eq_id_or_conj_of_mapsTo_real σ.toRingHom hreal with hid | hconj
  · left
    ext z
    exact DFunLike.congr_fun hid z
  · right
    ext z
    exact DFunLike.congr_fun hconj z

private lemma exists_seq_gaussianRat_tendsto (z : ℂ) :
    ∃ q₁ q₂ : ℕ → ℚ,
      Filter.Tendsto (fun n ↦ ((q₁ n : ℚ) : ℂ) + ((q₂ n : ℚ) : ℂ) * Complex.I)
        Filter.atTop (nhds z) := by
  have hre : ∀ n : ℕ, ∃ q : ℚ, z.re - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < z.re := by
    intro n
    apply exists_rat_btwn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have him : ∀ n : ℕ, ∃ q : ℚ, z.im - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < z.im := by
    intro n
    apply exists_rat_btwn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose q₁ hq₁_lo hq₁_hi using hre
  choose q₂ hq₂_lo hq₂_hi using him
  refine ⟨q₁, q₂, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : |(q₁ n : ℝ) - z.re| < 1 / ((n : ℝ) + 1) := by
    rw [abs_lt]
    constructor <;> linarith [hq₁_lo n, hq₁_hi n]
  have h2 : |(q₂ n : ℝ) - z.im| < 1 / ((n : ℝ) + 1) := by
    rw [abs_lt]
    constructor <;> linarith [hq₂_lo n, hq₂_hi n]
  have hdiff : ((q₁ n : ℂ) + (q₂ n : ℂ) * Complex.I) - z =
      (((q₁ n : ℝ) - z.re : ℝ) : ℂ) + (((q₂ n : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [dist_eq_norm, hdiff]
  have hnorm_le : ‖(((q₁ n : ℝ) - z.re : ℝ) : ℂ) + (((q₂ n : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ ≤
      |(q₁ n : ℝ) - z.re| + |(q₂ n : ℝ) - z.im| := by
    calc
      ‖(((q₁ n : ℝ) - z.re : ℝ) : ℂ) + (((q₂ n : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ ≤
          ‖(((q₁ n : ℝ) - z.re : ℝ) : ℂ)‖ +
            ‖(((q₂ n : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(q₁ n : ℝ) - z.re| + |(q₂ n : ℝ) - z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
  have hbound : 2 / ((n : ℝ) + 1) < ε := by
    have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hgt : 2 / ε < (n : ℝ) + 1 := by linarith
    have hmul : 2 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hgt
    exact (div_lt_iff₀ hn1).mpr (by linarith)
  have hsum : 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
  linarith

/-- Every continuous unital ring endomorphism `σ : ℂ →+* ℂ` is either the identity or complex
conjugation (`\ref{Mycielski:theorem:C-cont}`). -/
theorem complex_ringHom_eq_id_or_conj_of_continuous (σ : ℂ →+* ℂ) (hcont : Continuous σ) :
    σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ := by
  rcases complex_ringHom_map_I_eq_I_or_neg_I σ with hI | hI
  · left
    ext z
    obtain ⟨q₁, q₂, hw⟩ := exists_seq_gaussianRat_tendsto z
    have hσw : (fun n ↦ σ (((q₁ n : ℚ) : ℂ) + ((q₂ n : ℚ) : ℂ) * Complex.I)) =
        (fun n ↦ ((q₁ n : ℚ) : ℂ) + ((q₂ n : ℚ) : ℂ) * Complex.I) := by
      ext n
      rw [map_add, map_mul, map_ratCast, map_ratCast, hI]
    have hlim : Filter.Tendsto
        (fun n ↦ σ (((q₁ n : ℚ) : ℂ) + ((q₂ n : ℚ) : ℂ) * Complex.I))
        Filter.atTop (nhds (σ z)) :=
      hcont.continuousAt.tendsto.comp hw
    rw [hσw] at hlim
    exact tendsto_nhds_unique hlim hw
  · right
    ext z
    obtain ⟨q₁, q₂, hw⟩ := exists_seq_gaussianRat_tendsto z
    have hσw : (fun n ↦ σ (((q₁ n : ℚ) : ℂ) + ((q₂ n : ℚ) : ℂ) * Complex.I)) =
        (fun n ↦ starRingEnd ℂ (((q₁ n : ℚ) : ℂ) + ((q₂ n : ℚ) : ℂ) * Complex.I)) := by
      ext n
      rw [map_add, map_mul, map_ratCast, map_ratCast, hI, map_add, map_mul,
        map_ratCast, map_ratCast, Complex.conj_I]
    have hlim1 : Filter.Tendsto
        (fun n ↦ σ (((q₁ n : ℚ) : ℂ) + ((q₂ n : ℚ) : ℂ) * Complex.I))
        Filter.atTop (nhds (σ z)) :=
      hcont.continuousAt.tendsto.comp hw
    have hlim2 : Filter.Tendsto
        (fun n ↦ starRingEnd ℂ (((q₁ n : ℚ) : ℂ) + ((q₂ n : ℚ) : ℂ) * Complex.I))
        Filter.atTop (nhds (starRingEnd ℂ z)) :=
      (Complex.continuous_conj.continuousAt.tendsto).comp hw
    rw [hσw] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2

/-- Every continuous ring automorphism `σ : ℂ ≃+* ℂ` is either the identity or complex
conjugation (`\ref{Mycielski:theorem:C-cont}`). -/
theorem complex_ringEquiv_eq_id_or_conj_of_continuous (σ : ℂ ≃+* ℂ) (hcont : Continuous σ) :
    σ = RingEquiv.refl ℂ ∨ σ = Complex.conjAe.toRingEquiv := by
  rcases complex_ringHom_eq_id_or_conj_of_continuous σ.toRingHom hcont with hid | hconj
  · left
    ext z
    exact DFunLike.congr_fun hid z
  · right
    ext z
    exact DFunLike.congr_fun hconj z

end Papers.arxiv_2209_01027
