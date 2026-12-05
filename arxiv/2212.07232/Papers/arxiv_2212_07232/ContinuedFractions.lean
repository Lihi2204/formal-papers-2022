module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.ContinuedFraction

/-!
# S-, J-, and T-Continued Fractions: Contraction and Augmentation Formulae

This module formalizes Subsections 2.1--2.3 of Deb and Sokal (`arXiv:2212.07232v1`) on canonical
univariate formal power series `R⟦X⟧` using `PowerSeries.cfLimit` from
`PaperLib.RingTheory.PowerSeries.ContinuedFraction`:

* `sFraction`, `jFraction`, `tFraction`: Stieltjes-type, Jacobi-type, and Thron-type formal
  continued fractions in `R⟦X⟧` over any commutative ring `R`, following the paper's indexing
  conventions (`α`, `δ`, `β` 1-indexed at `1, 2, ...` and `γ` 0-indexed at `0, 1, ...`).
* `tFraction_even_contraction` (**Proposition 2.1**, ) and
  `tFraction_eq_of_even_contraction`: even contraction of a T-fraction with `δ (2 * k) = 0` to a
  J-fraction, and equality of two odd-`δ` T-fractions with the same contracted J-fraction.
* `tFraction_odd_contraction` (**Proposition 2.2**, ): odd
  contraction of a T-fraction with `δ (2 * k + 1) = 0` to `1 + α₁ X J(X; β, γ)`.
* `tFraction_shift_contraction` (**Corollary 2.3**, ): combining
  odd and even contraction for the once-shifted generating series `∑_{n ≥ 0} a_{n+1} X^n`.
* `one_add_X_mul_div_sub` (**Lemma 2.4**, ) and `tFraction_augment`,
  `tFraction_augment_seq`, `tFraction_restrict_seq` (**Proposition 2.5**,
  ): augmentation and restriction transformation formulae for
  T-fractions.
-/

namespace Papers.arxiv_2212_07232

open PowerSeries

public section

variable {R : Type*} [CommRing R]

/-! ### Section 2.1: S-fractions, J-fractions, and T-fractions -/

/-- Partial denominator `1 - δ_{k+1} X` at 0-based depth `k` for a T-fraction. -/
noncomputable def tFracDenSeq (δ : ℕ → R) (k : ℕ) : R⟦X⟧ :=
  1 - C (δ (k + 1)) * X

/-- Partial numerator `-α_{k+1} X` at 0-based depth `k` for a T-fraction or S-fraction. -/
noncomputable def tFracNumSeq (α : ℕ → R) (k : ℕ) : R⟦X⟧ :=
  -(C (α (k + 1)) * X)

/-- Partial denominator `1 - γ_k X` at 0-based depth `k` for a J-fraction. -/
noncomputable def jFracDenSeq (γ : ℕ → R) (k : ℕ) : R⟦X⟧ :=
  1 - C (γ k) * X

/-- Partial numerator `-β_{k+1} X^2` at 0-based depth `k` for a J-fraction. -/
noncomputable def jFracNumSeq (β : ℕ → R) (k : ℕ) : R⟦X⟧ :=
  -(C (β (k + 1)) * X ^ 2)

@[simp]
theorem constantCoeff_tFracDenSeq (δ : ℕ → R) (k : ℕ) :
    constantCoeff (tFracDenSeq δ k) = 1 := by
  simp [tFracDenSeq]

@[simp]
theorem constantCoeff_tFracNumSeq (α : ℕ → R) (k : ℕ) :
    constantCoeff (tFracNumSeq α k) = 0 := by
  simp [tFracNumSeq]

@[simp]
theorem constantCoeff_jFracDenSeq (γ : ℕ → R) (k : ℕ) :
    constantCoeff (jFracDenSeq γ k) = 1 := by
  simp [jFracDenSeq]

@[simp]
theorem constantCoeff_jFracNumSeq (β : ℕ → R) (k : ℕ) :
    constantCoeff (jFracNumSeq β k) = 0 := by
  simp [jFracNumSeq]

/-- **Thron-type continued fraction (T-fraction)**:
`1 / (1 - δ₁ X - α₁ X / (1 - δ₂ X - α₂ X / (1 - ⋯)))` in `R⟦X⟧`, where `α, δ : ℕ → R` are
1-indexed (`α 1, α 2, ...` and `δ 1, δ 2, ...`). -/
noncomputable def tFraction (α δ : ℕ → R) : R⟦X⟧ :=
  Ring.inverse (cfLimit (tFracDenSeq δ) (tFracNumSeq α))

/-- Definitional expansion of `tFraction`. -/
theorem tFraction_def (α δ : ℕ → R) :
    tFraction α δ = Ring.inverse (cfLimit (tFracDenSeq δ) (tFracNumSeq α)) := by rfl

/-- **Stieltjes-type continued fraction (S-fraction)**:
`1 / (1 - α₁ X / (1 - α₂ X / (1 - ⋯)))` in `R⟦X⟧`, where `α : ℕ → R` is 1-indexed
(`α 1, α 2, ...`). -/
noncomputable def sFraction (α : ℕ → R) : R⟦X⟧ :=
  tFraction α 0

/-- Definitional identification of `sFraction α` with `tFraction α 0`. -/
theorem sFraction_def (α : ℕ → R) : sFraction α = tFraction α 0 := by rfl

@[simp]
theorem tFraction_zero_right (α : ℕ → R) : tFraction α 0 = sFraction α := by rfl

@[simp]
theorem tFraction_fun_zero (α : ℕ → R) : tFraction α (fun _ ↦ 0) = sFraction α := by rfl

/-- Direct `PowerSeries.cfLimit` representation of `sFraction α`. -/
theorem sFraction_eq_inv_cfLimit (α : ℕ → R) :
    sFraction α = Ring.inverse (cfLimit (fun _ ↦ 1) (tFracNumSeq α)) := by
  have hden : tFracDenSeq (0 : ℕ → R) = fun _ ↦ (1 : R⟦X⟧) := by
    ext k n
    simp [tFracDenSeq]
  rw [sFraction_def, tFraction_def, hden]

/-- **Jacobi-type continued fraction (J-fraction)**:
`1 / (1 - γ₀ X - β₁ X^2 / (1 - γ₁ X - β₂ X^2 / (1 - ⋯)))` in `R⟦X⟧`, where `β : ℕ → R` is
1-indexed (`β 1, β 2, ...`) and `γ : ℕ → R` is 0-indexed (`γ 0, γ 1, ...`). -/
noncomputable def jFraction (β γ : ℕ → R) : R⟦X⟧ :=
  Ring.inverse (cfLimit (jFracDenSeq γ) (jFracNumSeq β))

/-- Definitional expansion of `jFraction`. -/
theorem jFraction_def (β γ : ℕ → R) :
    jFraction β γ = Ring.inverse (cfLimit (jFracDenSeq γ) (jFracNumSeq β)) := by rfl

/-- `tFraction α δ` depends only on `α (k + 1)` and `δ (k + 1)` (`k ≥ 0`). -/
theorem tFraction_congr {α α' δ δ' : ℕ → R}
    (hα : ∀ k, α (k + 1) = α' (k + 1)) (hδ : ∀ k, δ (k + 1) = δ' (k + 1)) :
    tFraction α δ = tFraction α' δ' := by
  have hd : tFracDenSeq δ = tFracDenSeq δ' := funext fun k ↦ by simp [tFracDenSeq, hδ k]
  have hn : tFracNumSeq α = tFracNumSeq α' := funext fun k ↦ by simp [tFracNumSeq, hα k]
  rw [tFraction_def, tFraction_def, hd, hn]

/-- `sFraction α` depends only on `α (k + 1)` (`k ≥ 0`). -/
theorem sFraction_congr {α α' : ℕ → R} (hα : ∀ k, α (k + 1) = α' (k + 1)) :
    sFraction α = sFraction α' := by
  rw [sFraction_def, sFraction_def]
  exact tFraction_congr hα (fun _ ↦ rfl)

/-- `jFraction β γ` depends only on `β (k + 1)` and `γ k` (`k ≥ 0`). -/
theorem jFraction_congr {β β' γ γ' : ℕ → R}
    (hβ : ∀ k, β (k + 1) = β' (k + 1)) (hγ : ∀ k, γ k = γ' k) :
    jFraction β γ = jFraction β' γ' := by
  have hd : jFracDenSeq γ = jFracDenSeq γ' := funext fun k ↦ by simp [jFracDenSeq, hγ k]
  have hn : jFracNumSeq β = jFracNumSeq β' := funext fun k ↦ by simp [jFracNumSeq, hβ k]
  rw [jFraction_def, jFraction_def, hd, hn]

private theorem isUnit_cfLimit_tFrac (α δ : ℕ → R) :
    IsUnit (cfLimit (tFracDenSeq δ) (tFracNumSeq α)) :=
  isUnit_cfLimit (by simp) (by simp)

private theorem isUnit_cfLimit_jFrac (β γ : ℕ → R) :
    IsUnit (cfLimit (jFracDenSeq γ) (jFracNumSeq β)) :=
  isUnit_cfLimit (by simp) (by simp)

/-- Constant coefficient of any T-fraction is `1`. -/
@[simp]
theorem constantCoeff_tFraction (α δ : ℕ → R) :
    constantCoeff (tFraction α δ) = 1 := by
  have hu := isUnit_cfLimit_tFrac α δ
  have hmul := congrArg constantCoeff (Ring.mul_inverse_cancel _ hu)
  rw [map_mul, constantCoeff_cfLimit (by simp), constantCoeff_tFracDenSeq, one_mul, map_one]
    at hmul
  exact hmul

/-- Constant coefficient of any S-fraction is `1`. -/
@[simp]
theorem constantCoeff_sFraction (α : ℕ → R) :
    constantCoeff (sFraction α) = 1 :=
  constantCoeff_tFraction α 0

/-- Constant coefficient of any J-fraction is `1`. -/
@[simp]
theorem constantCoeff_jFraction (β γ : ℕ → R) :
    constantCoeff (jFraction β γ) = 1 := by
  have hu := isUnit_cfLimit_jFrac β γ
  have hmul := congrArg constantCoeff (Ring.mul_inverse_cancel _ hu)
  rw [map_mul, constantCoeff_cfLimit (by simp), constantCoeff_jFracDenSeq, one_mul, map_one]
    at hmul
  exact hmul

/-- Every T-fraction is a unit in `R⟦X⟧`. -/
theorem isUnit_tFraction (α δ : ℕ → R) : IsUnit (tFraction α δ) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Every S-fraction is a unit in `R⟦X⟧`. -/
theorem isUnit_sFraction (α : ℕ → R) : IsUnit (sFraction α) :=
  isUnit_tFraction α 0

/-- Every J-fraction is a unit in `R⟦X⟧`. -/
theorem isUnit_jFraction (β γ : ℕ → R) : IsUnit (jFraction β γ) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Functoriality of `tFraction` under ring homomorphisms via `PowerSeries.map`. -/
theorem map_tFraction {S : Type*} [CommRing S] (φ : R →+* S) (α δ : ℕ → R) :
    PowerSeries.map φ (tFraction α δ) = tFraction (φ ∘ α) (φ ∘ δ) := by
  have hu := isUnit_cfLimit_tFrac α δ
  rw [tFraction_def, tFraction_def, hu.map_ringInverse (PowerSeries.map φ),
    map_cfLimit φ (fun _ ↦ by simp) (fun _ ↦ by simp)]
  congr 1; congr 1 <;> ext k n <;> simp [tFracDenSeq, tFracNumSeq]

/-- Functoriality of `sFraction` under ring homomorphisms via `PowerSeries.map`. -/
theorem map_sFraction {S : Type*} [CommRing S] (φ : R →+* S) (α : ℕ → R) :
    PowerSeries.map φ (sFraction α) = sFraction (φ ∘ α) := by
  have hz : φ ∘ (0 : ℕ → R) = 0 := funext fun _ ↦ map_zero φ
  rw [sFraction_def, map_tFraction φ α 0, hz, tFraction_zero_right]

/-- Functoriality of `jFraction` under ring homomorphisms via `PowerSeries.map`. -/
theorem map_jFraction {S : Type*} [CommRing S] (φ : R →+* S) (β γ : ℕ → R) :
    PowerSeries.map φ (jFraction β γ) = jFraction (φ ∘ β) (φ ∘ γ) := by
  have hu := isUnit_cfLimit_jFrac β γ
  rw [jFraction_def, jFraction_def, hu.map_ringInverse (PowerSeries.map φ),
    map_cfLimit φ (fun _ ↦ by simp) (fun _ ↦ by simp)]
  congr 1; congr 1 <;> ext k n <;> simp [jFracDenSeq, jFracNumSeq, sq]

/-- Shift equation for `tFraction`:
`(1 - δ₁ X - α₁ X · tFraction (α ∘ succ) (δ ∘ succ)) * tFraction α δ = 1`. -/
theorem mul_tFraction_eq_one (α δ : ℕ → R) :
    (1 - C (δ 1) * X - C (α 1) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))) *
      tFraction α δ = 1 := by
  have hshift := cfLimit_eq_add_mul_inv (a := tFracDenSeq δ) (b := tFracNumSeq α)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hd : (fun k ↦ tFracDenSeq δ (k + 1)) = tFracDenSeq (fun k ↦ δ (k + 1)) :=
    funext fun k ↦ by simp [tFracDenSeq]
  have hn : (fun k ↦ tFracNumSeq α (k + 1)) = tFracNumSeq (fun k ↦ α (k + 1)) :=
    funext fun k ↦ by simp [tFracNumSeq]
  rw [hd, hn] at hshift
  have hlhs : 1 - C (δ 1) * X -
      C (α 1) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1)) =
      cfLimit (tFracDenSeq δ) (tFracNumSeq α) := by
    rw [hshift, tFracDenSeq, tFracNumSeq, tFraction_def]
    ring
  rw [hlhs, tFraction_def]
  exact Ring.mul_inverse_cancel _ (isUnit_cfLimit_tFrac α δ)

/-- Explicit recursive unfolding of `tFraction`. -/
theorem tFraction_eq (α δ : ℕ → R) :
    tFraction α δ =
      Ring.inverse
        (1 - C (δ 1) * X - C (α 1) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))) := by
  have h := mul_tFraction_eq_one α δ
  have hu : IsUnit
      (1 - C (δ 1) * X - C (α 1) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))) :=
    IsUnit.of_mul_eq_one _ h
  exact hu.mul_left_cancel (h.trans (Ring.mul_inverse_cancel _ hu).symm)

/-- Explicit recursive unfolding of `sFraction`. -/
theorem sFraction_eq (α : ℕ → R) :
    sFraction α = Ring.inverse (1 - C (α 1) * X * sFraction (fun k ↦ α (k + 1))) := by
  have h := tFraction_eq α (fun _ ↦ 0)
  simpa only [tFraction_fun_zero, map_zero, zero_mul, sub_zero] using h

/-- Shift equation for `jFraction`:
`(1 - γ₀ X - β₁ X^2 · jFraction (β ∘ succ) (γ ∘ succ)) * jFraction β γ = 1`. -/
theorem mul_jFraction_eq_one (β γ : ℕ → R) :
    (1 - C (γ 0) * X - C (β 1) * X ^ 2 * jFraction (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))) *
      jFraction β γ = 1 := by
  have hshift := cfLimit_eq_add_mul_inv (a := jFracDenSeq γ) (b := jFracNumSeq β)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hd : (fun k ↦ jFracDenSeq γ (k + 1)) = jFracDenSeq (fun k ↦ γ (k + 1)) := rfl
  have hn : (fun k ↦ jFracNumSeq β (k + 1)) = jFracNumSeq (fun k ↦ β (k + 1)) :=
    funext fun k ↦ by simp [jFracNumSeq]
  rw [hd, hn] at hshift
  have hlhs : 1 - C (γ 0) * X -
      C (β 1) * X ^ 2 * jFraction (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1)) =
      cfLimit (jFracDenSeq γ) (jFracNumSeq β) := by
    rw [hshift, jFracDenSeq, jFracNumSeq, jFraction_def]
    ring
  rw [hlhs, jFraction_def]
  exact Ring.mul_inverse_cancel _ (isUnit_cfLimit_jFrac β γ)

/-- Explicit recursive unfolding of `jFraction`. -/
theorem jFraction_eq (β γ : ℕ → R) :
    jFraction β γ =
      Ring.inverse
        (1 - C (γ 0) * X -
          C (β 1) * X ^ 2 * jFraction (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))) := by
  have h := mul_jFraction_eq_one β γ
  have hu : IsUnit
      (1 - C (γ 0) * X -
        C (β 1) * X ^ 2 * jFraction (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1))) :=
    IsUnit.of_mul_eq_one _ h
  exact hu.mul_left_cancel (h.trans (Ring.mul_inverse_cancel _ hu).symm)

/-- Tail-sequence uniqueness criterion for `tFraction`: if
`(1 - δ_{k+1} X - α_{k+1} X · F (k + 1)) * F k = 1` for all `k`, then `F 0 = tFraction α δ`. -/
theorem eq_tFraction_of_shift {α δ : ℕ → R} {F : ℕ → R⟦X⟧}
    (hF : ∀ k, (1 - C (δ (k + 1)) * X - C (α (k + 1)) * X * F (k + 1)) * F k = 1) :
    F 0 = tFraction α δ := by
  let g : ℕ → R⟦X⟧ := fun k ↦ 1 - C (δ (k + 1)) * X - C (α (k + 1)) * X * F (k + 1)
  have hug : ∀ k, IsUnit (g k) := fun k ↦ IsUnit.of_mul_eq_one _ (hF k)
  have hinv : ∀ k, F k = Ring.inverse (g k) := fun k ↦
    (hug k).mul_left_cancel ((hF k).trans (Ring.mul_inverse_cancel _ (hug k)).symm)
  have hg_shift : ∀ k, g k = tFracDenSeq δ k + tFracNumSeq α k * Ring.inverse (g (k + 1)) := by
    intro k
    rw [← hinv (k + 1)]
    simp only [g, tFracDenSeq, tFracNumSeq]
    ring
  rw [hinv 0, tFraction_def, eq_cfLimit_of_shift (fun _ ↦ by simp) (fun _ ↦ by simp) hg_shift]

/-- Tail-sequence uniqueness criterion for `jFraction`: if `F : ℕ → R⟦X⟧` satisfies
`(1 - γ_k X - β_{k+1} X^2 · F (k + 1)) * F k = 1` for all `k`, then `F 0 = jFraction β γ`. -/
theorem eq_jFraction_of_shift {β γ : ℕ → R} {F : ℕ → R⟦X⟧}
    (hF : ∀ k, (1 - C (γ k) * X - C (β (k + 1)) * X ^ 2 * F (k + 1)) * F k = 1) :
    F 0 = jFraction β γ := by
  let g : ℕ → R⟦X⟧ := fun k ↦ 1 - C (γ k) * X - C (β (k + 1)) * X ^ 2 * F (k + 1)
  have hug : ∀ k, IsUnit (g k) := fun k ↦ IsUnit.of_mul_eq_one _ (hF k)
  have hinv : ∀ k, F k = Ring.inverse (g k) := fun k ↦
    (hug k).mul_left_cancel ((hF k).trans (Ring.mul_inverse_cancel _ (hug k)).symm)
  have hg_shift : ∀ k, g k = jFracDenSeq γ k + jFracNumSeq β k * Ring.inverse (g (k + 1)) := by
    intro k
    rw [← hinv (k + 1)]
    simp only [g, jFracDenSeq, jFracNumSeq]
    ring
  rw [hinv 0, jFraction_def, eq_cfLimit_of_shift (fun _ ↦ by simp) (fun _ ↦ by simp) hg_shift]

/-- First-order coefficient of `tFraction α δ`: `coeff 1 (tFraction α δ) = δ 1 + α 1`. -/
theorem coeff_one_tFraction (α δ : ℕ → R) :
    coeff 1 (tFraction α δ) = δ 1 + α 1 := by
  have h := congrArg (coeff 1) (mul_tFraction_eq_one α δ)
  rw [coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 one_ne_zero), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
    Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_tFraction, mul_one] at h
  have hc0 : constantCoeff
      (1 - C (δ 1) * X - C (α 1) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))) = 1 := by
    simp
  have hc1 : coeff 1
      (1 - C (δ 1) * X - C (α 1) * X * tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))) =
      -(δ 1 + α 1) := by
    have hX : ∀ (r : R) (f : R⟦X⟧), coeff 1 (C r * X * f) = r * constantCoeff f := by
      intro r f
      rw [mul_assoc, coeff_C_mul, mul_comm X f, coeff_succ_mul_X, coeff_zero_eq_constantCoeff_apply]
    have hX1 : ∀ r : R, coeff 1 (C r * X) = r := by
      intro r
      simp
    rw [map_sub, map_sub, coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 one_ne_zero),
      hX1 (δ 1), hX (α 1), constantCoeff_tFraction]
    ring
  rw [hc0, one_mul, hc1] at h
  linear_combination h

/-! ### Section 2.2: Even and odd contraction formulae -/

/-- **Proposition 2.1**: *Even contraction for T-fractions
with `δ_2 = δ_4 = δ_6 = ⋯ = 0`*. When `δ (2 * (k + 1)) = 0` for all `k`, `tFraction α δ` equals
`jFraction β γ` with `γ 0 = α 1 + δ 1`, `γ (n + 1) = α (2 * n + 2) + α (2 * n + 3) + δ (2 * n + 3)`
(`γ_n = α_{2n} + α_{2n+1} + δ_{2n+1}` for `n ≥ 1`), and `β (n + 1) = α (2 * n + 1) * α (2 * n + 2)`
(`β_n = α_{2n-1} α_{2n}` for `n ≥ 1`). -/
theorem tFraction_even_contraction {α δ β γ : ℕ → R}
    (hδ : ∀ k, δ (2 * (k + 1)) = 0)
    (hγ0 : γ 0 = α 1 + δ 1)
    (hγ : ∀ n, γ (n + 1) = α (2 * n + 2) + α (2 * n + 3) + δ (2 * n + 3))
    (hβ : ∀ n, β (n + 1) = α (2 * n + 1) * α (2 * n + 2)) :
    tFraction α δ = jFraction β γ := by
  let D : ℕ → R⟦X⟧ := fun m ↦
    cfLimit (fun j ↦ tFracDenSeq δ (m + j)) (fun j ↦ tFracNumSeq α (m + j))
  have hD_unit : ∀ m, IsUnit (D m) := fun m ↦ isUnit_cfLimit (by simp) (by simp)
  have hD_shift : ∀ m, D m = 1 - C (δ (m + 1)) * X - C (α (m + 1)) * X * Ring.inverse (D (m + 1)) :=
    fun m ↦ by
      have hs := cfLimit_eq_add_mul_inv
        (a := fun j ↦ tFracDenSeq δ (m + j)) (b := fun j ↦ tFracNumSeq α (m + j))
        (fun _ ↦ by simp) (fun _ ↦ by simp)
      have ha' : (fun k ↦ tFracDenSeq δ (m + (k + 1))) = (fun j ↦ tFracDenSeq δ (m + 1 + j)) :=
        funext fun k ↦ congrArg (tFracDenSeq δ) (by omega)
      have hb' : (fun k ↦ tFracNumSeq α (m + (k + 1))) = (fun j ↦ tFracNumSeq α (m + 1 + j)) :=
        funext fun k ↦ congrArg (tFracNumSeq α) (by omega)
      rw [ha', hb'] at hs
      simpa only [D, tFracDenSeq, tFracNumSeq, Nat.add_zero, sub_eq_add_neg, neg_mul] using hs
  let E : ℕ → R⟦X⟧ := fun m ↦
    match m with
    | 0 => D 0
    | k + 1 => D (2 * k + 2) - C (α (2 * k + 2)) * X
  have hE_unit : ∀ m, IsUnit (E m) := by
    intro m
    rw [isUnit_iff_constantCoeff]
    rcases m with _ | k
    · simp only [E, D]
      rw [constantCoeff_cfLimit (by simp), constantCoeff_tFracDenSeq]
      exact isUnit_one
    · simp only [E, D, map_sub, map_mul, constantCoeff_X, mul_zero, sub_zero]
      rw [constantCoeff_cfLimit (by simp), constantCoeff_tFracDenSeq]
      exact isUnit_one
  have hD_odd : ∀ k, D (2 * k + 1) * D (2 * k + 2) = E (k + 1) := by
    intro k
    have hs := hD_shift (2 * k + 1)
    have hδk : δ (2 * k + 1 + 1) = 0 := by simpa [Nat.mul_add] using hδ k
    rw [hδk, map_zero, zero_mul, sub_zero] at hs
    calc
      D (2 * k + 1) * D (2 * k + 2)
        = (1 - C (α (2 * k + 2)) * X * Ring.inverse (D (2 * k + 2))) * D (2 * k + 2) := by
            rw [hs]
      _ = D (2 * k + 2) -
            C (α (2 * k + 2)) * X * (Ring.inverse (D (2 * k + 2)) * D (2 * k + 2)) := by ring
      _ = E (k + 1) := by rw [Ring.inverse_mul_cancel _ (hD_unit (2 * k + 2)), mul_one]
  have hinv_odd : ∀ k, Ring.inverse (D (2 * k + 1)) =
      D (2 * k + 2) * Ring.inverse (E (k + 1)) := by
    intro k
    apply (hD_unit (2 * k + 1)).mul_left_cancel
    rw [Ring.mul_inverse_cancel _ (hD_unit (2 * k + 1)), ← mul_assoc, hD_odd k,
      Ring.mul_inverse_cancel _ (hE_unit (k + 1))]
  have hE_rec : ∀ m, E m = jFracDenSeq γ m + jFracNumSeq β m * Ring.inverse (E (m + 1)) := by
    intro m
    rcases m with _ | k
    · change D 0 = jFracDenSeq γ 0 + jFracNumSeq β 0 * Ring.inverse (E 1)
      rw [hD_shift 0, show (0 + 1 : ℕ) = 2 * 0 + 1 by rfl, hinv_odd 0]
      have hD2 : D (2 * 0 + 2) = E 1 + C (α 2) * X := by simp [E]
      rw [hD2]
      have h1 : E 1 * Ring.inverse (E 1) = 1 := Ring.mul_inverse_cancel _ (hE_unit 1)
      simp only [jFracDenSeq, jFracNumSeq, hγ0, hβ 0, map_add, map_mul, Nat.mul_zero, Nat.zero_add]
      linear_combination -C (α 1) * X * h1
    · change D (2 * k + 2) - C (α (2 * k + 2)) * X =
        jFracDenSeq γ (k + 1) + jFracNumSeq β (k + 1) * Ring.inverse (E (k + 2))
      have hidx : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
      rw [hD_shift (2 * k + 2), hidx, hinv_odd (k + 1)]
      have hD4 : D (2 * (k + 1) + 2) = E (k + 2) + C (α (2 * (k + 1) + 2)) * X := by simp [E]
      rw [hD4]
      have hidx1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have hidx2 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
      have hidx3 : (k + 1) + 1 = k + 2 := rfl
      rw [hidx1, hidx2, hidx3]
      have h1 : E (k + 2) * Ring.inverse (E (k + 2)) = 1 :=
        Ring.mul_inverse_cancel _ (hE_unit (k + 2))
      simp only [jFracDenSeq, jFracNumSeq, hγ k, hβ (k + 1), map_add, map_mul, hidx1, hidx2]
      linear_combination -C (α (2 * k + 3)) * X * h1
  have hlim : E 0 = cfLimit (jFracDenSeq γ) (jFracNumSeq β) :=
    eq_cfLimit_of_shift (fun _ ↦ by simp) (fun _ ↦ by simp) hE_rec
  have hD0 : D 0 = cfLimit (tFracDenSeq δ) (tFracNumSeq α) := by simp [D]
  rw [tFraction_def, jFraction_def, ← hD0, ← hlim]

/-- Consequence of Proposition 2.1 (`L1220--1228`): two T-fractions whose even-indexed `δ`
coefficients vanish and whose contracted J-fraction parameters agree are equal. -/
theorem tFraction_eq_of_even_contraction {α δ α' δ' : ℕ → R}
    (hδ : ∀ k, δ (2 * (k + 1)) = 0) (hδ' : ∀ k, δ' (2 * (k + 1)) = 0)
    (h0 : α 1 + δ 1 = α' 1 + δ' 1)
    (hγ : ∀ n, α (2 * n + 2) + α (2 * n + 3) + δ (2 * n + 3) =
      α' (2 * n + 2) + α' (2 * n + 3) + δ' (2 * n + 3))
    (hβ : ∀ n, α (2 * n + 1) * α (2 * n + 2) = α' (2 * n + 1) * α' (2 * n + 2)) :
    tFraction α δ = tFraction α' δ' := by
  let γ : ℕ → R := fun m ↦
    match m with
    | 0 => α 1 + δ 1
    | n + 1 => α (2 * n + 2) + α (2 * n + 3) + δ (2 * n + 3)
  let β : ℕ → R := fun m ↦
    match m with
    | 0 => 0
    | n + 1 => α (2 * n + 1) * α (2 * n + 2)
  rw [tFraction_even_contraction (β := β) (γ := γ) hδ rfl (fun _ ↦ rfl) (fun _ ↦ rfl),
    tFraction_even_contraction (β := β) (γ := γ) hδ' h0 hγ hβ]

/-- **Proposition 2.2**: *Odd contraction for T-fractions
with `δ_1 = δ_3 = δ_5 = ⋯ = 0`*. When `δ (2 * k + 1) = 0` for all `k`, `tFraction α δ` equals
`1 + α₁ X · jFraction β γ` with `γ n = α (2 * n + 1) + α (2 * n + 2) + δ (2 * n + 2)` and
`β (n + 1) = α (2 * n + 2) * α (2 * n + 3)` (`β_n = α_{2n} α_{2n+1}` for `n ≥ 1`). -/
theorem tFraction_odd_contraction {α δ β γ : ℕ → R}
    (hδ : ∀ k, δ (2 * k + 1) = 0)
    (hγ : ∀ n, γ n = α (2 * n + 1) + α (2 * n + 2) + δ (2 * n + 2))
    (hβ : ∀ n, β (n + 1) = α (2 * n + 2) * α (2 * n + 3)) :
    tFraction α δ = 1 + C (α 1) * X * jFraction β γ := by
  let D : ℕ → R⟦X⟧ := fun m ↦
    cfLimit (fun j ↦ tFracDenSeq δ (m + j)) (fun j ↦ tFracNumSeq α (m + j))
  have hD_unit : ∀ m, IsUnit (D m) := fun m ↦ isUnit_cfLimit (by simp) (by simp)
  have hD_shift : ∀ m, D m = 1 - C (δ (m + 1)) * X - C (α (m + 1)) * X * Ring.inverse (D (m + 1)) :=
    fun m ↦ by
      have hs := cfLimit_eq_add_mul_inv
        (a := fun j ↦ tFracDenSeq δ (m + j)) (b := fun j ↦ tFracNumSeq α (m + j))
        (fun _ ↦ by simp) (fun _ ↦ by simp)
      have ha' : (fun k ↦ tFracDenSeq δ (m + (k + 1))) = (fun j ↦ tFracDenSeq δ (m + 1 + j)) :=
        funext fun k ↦ congrArg (tFracDenSeq δ) (by omega)
      have hb' : (fun k ↦ tFracNumSeq α (m + (k + 1))) = (fun j ↦ tFracNumSeq α (m + 1 + j)) :=
        funext fun k ↦ congrArg (tFracNumSeq α) (by omega)
      rw [ha', hb'] at hs
      simpa only [D, tFracDenSeq, tFracNumSeq, Nat.add_zero, sub_eq_add_neg, neg_mul] using hs
  let F : ℕ → R⟦X⟧ := fun k ↦ D (2 * k + 1) - C (α (2 * k + 1)) * X
  have hF_unit : ∀ k, IsUnit (F k) := fun k ↦ by
    rw [isUnit_iff_constantCoeff]
    simp only [F, D, map_sub, map_mul, constantCoeff_X, mul_zero, sub_zero]
    rw [constantCoeff_cfLimit (by simp), constantCoeff_tFracDenSeq]
    exact isUnit_one
  have hD_even : ∀ k, D (2 * k) * D (2 * k + 1) = F k := by
    intro k
    have hs := hD_shift (2 * k)
    rw [hδ k, map_zero, zero_mul, sub_zero] at hs
    calc
      D (2 * k) * D (2 * k + 1)
        = (1 - C (α (2 * k + 1)) * X * Ring.inverse (D (2 * k + 1))) * D (2 * k + 1) := by
            rw [hs]
      _ = D (2 * k + 1) -
            C (α (2 * k + 1)) * X * (Ring.inverse (D (2 * k + 1)) * D (2 * k + 1)) := by ring
      _ = F k := by rw [Ring.inverse_mul_cancel _ (hD_unit (2 * k + 1)), mul_one]
  have hinv_even : ∀ k, Ring.inverse (D (2 * k)) = D (2 * k + 1) * Ring.inverse (F k) := by
    intro k
    apply (hD_unit (2 * k)).mul_left_cancel
    rw [Ring.mul_inverse_cancel _ (hD_unit (2 * k)), ← mul_assoc, hD_even k,
      Ring.mul_inverse_cancel _ (hF_unit k)]
  have hF_rec : ∀ k, F k = jFracDenSeq γ k + jFracNumSeq β k * Ring.inverse (F (k + 1)) := by
    intro k
    change D (2 * k + 1) - C (α (2 * k + 1)) * X =
      jFracDenSeq γ k + jFracNumSeq β k * Ring.inverse (F (k + 1))
    have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hD_shift (2 * k + 1), hidx, hinv_even (k + 1)]
    have hD3 : D (2 * (k + 1) + 1) = F (k + 1) + C (α (2 * (k + 1) + 1)) * X := by simp [F]
    rw [hD3]
    have h1 : F (k + 1) * Ring.inverse (F (k + 1)) = 1 :=
      Ring.mul_inverse_cancel _ (hF_unit (k + 1))
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
    rw [h2, h3]
    simp only [jFracDenSeq, jFracNumSeq, hγ k, hβ k, map_add, map_mul]
    linear_combination -C (α (2 * k + 2)) * X * h1
  have hlim : F 0 = cfLimit (jFracDenSeq γ) (jFracNumSeq β) :=
    eq_cfLimit_of_shift (fun _ ↦ by simp) (fun _ ↦ by simp) hF_rec
  have hD0 : D 0 = cfLimit (tFracDenSeq δ) (tFracNumSeq α) := by simp [D]
  rw [tFraction_def, ← hD0]
  simpa only [Nat.mul_zero, Nat.zero_add] using
    calc
      Ring.inverse (D 0) = D 1 * Ring.inverse (F 0) := hinv_even 0
      _ = (F 0 + C (α 1) * X) * Ring.inverse (F 0) := by
            have : D 1 = F 0 + C (α 1) * X := by simp [F]
            rw [this]
      _ = F 0 * Ring.inverse (F 0) + C (α 1) * X * Ring.inverse (F 0) := by ring
      _ = 1 + C (α 1) * X * jFraction β γ := by
            rw [Ring.mul_inverse_cancel _ (hF_unit 0), hlim, jFraction_def]

/-- **Corollary 2.3**: *Combining odd and even contraction*.
If `PowerSeries.mk a = tFraction α δ` with `δ_{2k+1} = 0`, and `(α', δ')` has `δ'_{2k} = 0` and
satisfies the contraction matching equations , then
`∑_{n ≥ 0} a_{n+1} X^n = a_1 · tFraction α' δ'`. -/
theorem tFraction_shift_contraction {a α δ α' δ' : ℕ → R}
    (ha : PowerSeries.mk a = tFraction α δ)
    (hδ : ∀ k, δ (2 * k + 1) = 0)
    (hδ' : ∀ k, δ' (2 * (k + 1)) = 0)
    (h0 : α 1 + α 2 + δ 2 = α' 1 + δ' 1)
    (hγ : ∀ n, α (2 * (n + 1) + 1) + α (2 * (n + 1) + 2) + δ (2 * (n + 1) + 2) =
      α' (2 * n + 2) + α' (2 * n + 3) + δ' (2 * n + 3))
    (hβ : ∀ n, α (2 * n + 2) * α (2 * n + 3) = α' (2 * n + 1) * α' (2 * n + 2)) :
    PowerSeries.mk (fun n ↦ a (n + 1)) = C (a 1) * tFraction α' δ' := by
  let γ : ℕ → R := fun n ↦ α (2 * n + 1) + α (2 * n + 2) + δ (2 * n + 2)
  let β : ℕ → R := fun m ↦
    match m with
    | 0 => 0
    | n + 1 => α (2 * n + 2) * α (2 * n + 3)
  have hodd : tFraction α δ = 1 + C (α 1) * X * jFraction β γ :=
    tFraction_odd_contraction hδ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hγ0' : γ 0 = α' 1 + δ' 1 := h0
  have hγ' : ∀ n, γ (n + 1) = α' (2 * n + 2) + α' (2 * n + 3) + δ' (2 * n + 3) := hγ
  have hβ' : ∀ n, β (n + 1) = α' (2 * n + 1) * α' (2 * n + 2) := hβ
  have heven : tFraction α' δ' = jFraction β γ :=
    tFraction_even_contraction hδ' hγ0' hγ' hβ'
  have ha1 : a 1 = α 1 := by
    have hc := congrArg (coeff 1) ha
    rw [coeff_mk, coeff_one_tFraction, hδ 0, zero_add] at hc
    exact hc
  ext n
  have hcoeff := congrArg (coeff (n + 1)) (ha.trans (hodd.trans (by rw [← heven])))
  rw [coeff_mk, map_add, coeff_one,
    ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero n)), zero_add, mul_assoc,
    coeff_C_mul, mul_comm X, coeff_succ_mul_X] at hcoeff
  rw [coeff_mk, coeff_C_mul, ha1, hcoeff]

/-! ### Section 2.3: Augmentation and restriction transformation formulae -/

/-- **Lemma 2.4**: for any `f, g : R⟦X⟧`,
`1 + X f / (1 - X f - X g) = 1 / (1 - X f / (1 - X g))` in `R⟦X⟧`. -/
theorem one_add_X_mul_div_sub (f g : R⟦X⟧) :
    1 + X * f * Ring.inverse (1 - X * f - X * g) =
      Ring.inverse (1 - X * f * Ring.inverse (1 - X * g)) := by
  have hu1 : IsUnit (1 - X * f - X * g) := isUnit_iff_constantCoeff.mpr (by simp)
  have hu2 : IsUnit (1 - X * g) := isUnit_iff_constantCoeff.mpr (by simp)
  have hu3 : IsUnit (1 - X * f * Ring.inverse (1 - X * g)) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have hrel : (1 - X * f * Ring.inverse (1 - X * g)) * (1 - X * g) = 1 - X * f - X * g := by
    calc
      (1 - X * f * Ring.inverse (1 - X * g)) * (1 - X * g)
        = (1 - X * g) - X * f * (Ring.inverse (1 - X * g) * (1 - X * g)) := by ring
      _ = 1 - X * f - X * g := by rw [Ring.inverse_mul_cancel _ hu2, mul_one]; ring
  have hlhs : (1 + X * f * Ring.inverse (1 - X * f - X * g)) * (1 - X * f - X * g) = 1 - X * g := by
    calc
      (1 + X * f * Ring.inverse (1 - X * f - X * g)) * (1 - X * f - X * g)
        = (1 - X * f - X * g) + X * f * (Ring.inverse (1 - X * f - X * g) * (1 - X * f - X * g)) :=
          by ring
      _ = 1 - X * g := by rw [Ring.inverse_mul_cancel _ hu1, mul_one]; ring
  apply hu3.mul_left_cancel
  apply hu2.mul_right_cancel
  calc
    (1 - X * f * Ring.inverse (1 - X * g)) *
        (1 + X * f * Ring.inverse (1 - X * f - X * g)) * (1 - X * g)
      = (1 - X * f * Ring.inverse (1 - X * g)) * (1 - X * g) *
          (1 + X * f * Ring.inverse (1 - X * f - X * g)) := by ring
    _ = (1 + X * f * Ring.inverse (1 - X * f - X * g)) * (1 - X * f - X * g) := by
          rw [hrel, mul_comm]
    _ = 1 - X * g := hlhs
    _ = 1 * (1 - X * g) := (one_mul _).symm
    _ = (1 - X * f * Ring.inverse (1 - X * g)) *
          Ring.inverse (1 - X * f * Ring.inverse (1 - X * g)) * (1 - X * g) := by
          rw [Ring.mul_inverse_cancel _ hu3]

/-- **Proposition 2.5**: *Augmentation/restriction of T-fraction*.
`1 + δ₁ X · tFraction α δ` equals `tFraction α' δ'` where `α' 1 = δ 1`, `α' (n + 2) = α (n + 1)`
(`α'_n = α_{n-1}` for `n ≥ 2`), `δ' 1 = 0`, `δ' 2 = 0`, and `δ' (n + 3) = δ (n + 2)`
(`δ'_n = δ_{n-1}` for `n ≥ 3`). -/
theorem tFraction_augment {α δ α' δ' : ℕ → R}
    (hα1 : α' 1 = δ 1)
    (hα : ∀ n, α' (n + 2) = α (n + 1))
    (hδ1 : δ' 1 = 0)
    (hδ2 : δ' 2 = 0)
    (hδ : ∀ n, δ' (n + 3) = δ (n + 2)) :
    1 + C (δ 1) * X * tFraction α δ = tFraction α' δ' := by
  let tail : R⟦X⟧ := tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))
  have hleft : tFraction α δ = Ring.inverse (1 - X * C (δ 1) - X * (C (α 1) * tail)) := by
    rw [tFraction_eq]
    congr 1
    ring
  have htail_eq : tFraction (fun k ↦ α' (k + 1 + 1)) (fun k ↦ δ' (k + 1 + 1)) = tail :=
    tFraction_congr (fun k ↦ by simpa only [Nat.add_assoc] using hα (k + 1))
      (fun k ↦ by simpa only [Nat.add_assoc] using hδ k)
  have hright1 : tFraction (fun k ↦ α' (k + 1)) (fun k ↦ δ' (k + 1)) =
      Ring.inverse (1 - X * (C (α 1) * tail)) := by
    rw [tFraction_eq, htail_eq]
    have ha2 : α' 2 = α 1 := hα 0
    rw [show (1 + 1 : ℕ) = 2 by rfl, hδ2, ha2]
    congr 1
    simp only [map_zero, zero_mul, sub_zero]
    ring
  rw [tFraction_eq α' δ', hδ1, hα1, hright1, hleft]
  simp only [map_zero, zero_mul, sub_zero]
  have hlem := one_add_X_mul_div_sub (C (δ 1)) (C (α 1) * tail)
  convert hlem using 2 <;> ring

/-- Augmentation form of Proposition 2.5 (`L1302--1318`): if `PowerSeries.mk a = tFraction α δ`,
then the augmented sequence `a' 0 = 1`, `a' (n + 1) = δ 1 * a n` has ordinary generating series
`tFraction α' δ'`. -/
theorem tFraction_augment_seq {a a' α δ α' δ' : ℕ → R}
    (ha : PowerSeries.mk a = tFraction α δ)
    (ha'0 : a' 0 = 1)
    (ha' : ∀ n, a' (n + 1) = δ 1 * a n)
    (hα1 : α' 1 = δ 1)
    (hα : ∀ n, α' (n + 2) = α (n + 1))
    (hδ1 : δ' 1 = 0)
    (hδ2 : δ' 2 = 0)
    (hδ : ∀ n, δ' (n + 3) = δ (n + 2)) :
    PowerSeries.mk a' = tFraction α' δ' := by
  rw [← tFraction_augment hα1 hα hδ1 hδ2 hδ, ← ha]
  ext n
  rcases n with _ | n
  · simp [ha'0]
  · rw [coeff_mk, map_add, coeff_one,
      ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero n)), zero_add, mul_assoc,
      coeff_C_mul, mul_comm X, coeff_succ_mul_X, coeff_mk, ha' n]

/-- Restriction form of Proposition 2.5 (`L1320--1333`): if `PowerSeries.mk a' = tFraction α' δ'`
with `δ' 1 = 0` and `δ' 2 = 0`, then `∑_{n ≥ 0} a'_{n+1} X^n = α'_1 · tFraction α δ` where
`α (n + 1) = α' (n + 2)`, `δ 1 = α' 1`, and `δ (n + 2) = δ' (n + 3)`. -/
theorem tFraction_restrict_seq {a' α δ α' δ' : ℕ → R}
    (ha' : PowerSeries.mk a' = tFraction α' δ')
    (hδ'1 : δ' 1 = 0)
    (hδ'2 : δ' 2 = 0)
    (hα : ∀ n, α (n + 1) = α' (n + 2))
    (hδ1 : δ 1 = α' 1)
    (hδ : ∀ n, δ (n + 2) = δ' (n + 3)) :
    PowerSeries.mk (fun n ↦ a' (n + 1)) = C (α' 1) * tFraction α δ := by
  have haug := tFraction_augment hδ1.symm (fun n ↦ (hα n).symm) hδ'1 hδ'2 (fun n ↦ (hδ n).symm)
  rw [← ha', hδ1] at haug
  ext n
  have hc := congrArg (coeff (n + 1)) haug.symm
  rw [coeff_mk, map_add, coeff_one,
    ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero n)), zero_add, mul_assoc, coeff_C_mul,
    mul_comm X, coeff_succ_mul_X] at hc
  rw [coeff_mk, coeff_C_mul, hc]

end

end Papers.arxiv_2212_07232
