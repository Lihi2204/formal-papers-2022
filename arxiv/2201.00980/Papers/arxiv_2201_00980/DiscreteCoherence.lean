module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.CoherenceBounds
public import PaperLib.Analysis.EquiangularTightFrame.BukhCox
public import PaperLib.Analysis.EquiangularTightFrame.BukhCoxBound
public import Papers.arxiv_2201_00980.Defs

/-!
# Gerzon's Bound and Higher-Order Coherence Lower Bounds in Hilbert Spaces

Formalization of Section 2, Definition 2.14 (`InnerProductSpace.gerzonBound`), Theorem 2.15
(: Bukh–Cox, Orthoplex/Rankin, Levenstein, and Exponential coherence
bounds), the one-dimensional exponent evaluation at `d = 1`, and the open problem predicates of
Question 2.16 (`HasBanachCoherenceLowerBound`) for K. Mahesh Krishna, *Discrete and Continuous
Welch Bounds for Banach Spaces with Applications* (`arXiv:2201.00980`).

## Main declarations

- `gerzonBound`, `gerzonBound_complex_eq`, `gerzonBound_real_eq`: Gerzon's bound `Z(d, 𝕜)`
  (Definition 2.14).
- `discreteCoherence_eq_maxCoherence`: bridge between `discreteOffDiagMax` and
  `InnerProductSpace.maxCoherence`.
- `discreteCoherence_bukh_cox_bound`: full general Theorem 2.15(i) Bukh–Cox bound for all
  `0 < d < n` under standard Lean axioms.
- `discreteCoherence_bukh_cox_bound_succ_finrank`,
  `discreteCoherence_bukh_cox_bound_finrank_eq_one`, `discreteCoherence_orthoplex_bound`,
  `discreteCoherence_levenstein_bound`, `discreteCoherence_exponential_bound`,
  `discreteCoherence_three_bounds`, `discreteCoherence_all_bounds`: the unconditional coherence
  lower bounds of Theorem 2.15 under standard Lean axioms.
- `exponential_bound_dim_one_eval`: evaluation on `EuclideanSpace ℝ (Fin 1)` (`d = 1, n = 2`)
  showing `d - 1 = 0` in the exponent `-1 / (d - 1)` when `1 < d` is omitted.
- `HasBanachBukhCoxBound`, `HasBanachOrthoplexBound`, `HasBanachLevensteinBound`,
  `HasBanachExponentialBound`, `HasBanachCoherenceLowerBound`: open problem statements from
  Question 2.16.

## Source correspondence

- `WELCH.tex` Section 2: Definition 2.14 (lines 658–667), Theorem 2.15
  (, lines 668–688), and Question 2.16 (lines 690–698).
-/

public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2201_00980

/-! ### Definition 2.14: Gerzon's bound -/

section GerzonBound

/-- **Gerzon's bound** `Z(d, 𝕜)`: `d ^ 2` when `𝕜 = ℂ` (`finrank ℝ 𝕜 = 2`) and `d * (d + 1) / 2`
when `𝕜 = ℝ` (`finrank ℝ 𝕜 = 1`). -/
noncomputable abbrev gerzonBound (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℕ :=
  InnerProductSpace.gerzonBound 𝕜 d

/-- Formula `Z(d, ℂ) = d ^ 2` for Gerzon's bound over `ℂ`. -/
theorem gerzonBound_complex_eq (d : ℕ) : gerzonBound ℂ d = d ^ 2 :=
  InnerProductSpace.gerzonBound_complex d

/-- Formula `Z(d, ℝ) = d * (d + 1) / 2` for Gerzon's bound over `ℝ`. -/
theorem gerzonBound_real_eq (d : ℕ) : gerzonBound ℝ d = d * (d + 1) / 2 :=
  InnerProductSpace.gerzonBound_real d

end GerzonBound

/-! ### Theorem 2.15: Bukh–Cox, Orthoplex/Rankin, Levenstein, and Exponential bounds -/

section HilbertCoherenceBounds

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Equivalence between `discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖)` and
`InnerProductSpace.maxCoherence 𝕜 hn τ`. -/
theorem discreteCoherence_eq_maxCoherence {n : ℕ} (hn : 1 < n) (τ : Fin n → H) :
    discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖) = InnerProductSpace.maxCoherence 𝕜 hn τ := by
  rw [discreteOffDiagMax_def, InnerProductSpace.maxCoherence_def]

variable [FiniteDimensional 𝕜 H]

/-- **Theorem 2.15(i) (Bukh–Cox bound)**: for any `n > d` unit vectors in a `d`-dimensional inner
product space `H` over `𝕜` (`0 < d`, `q = n - d`, `m = dim_ℝ(𝕜) / 2`, `Z = Z(n - d, 𝕜)`),
`Z / (n * (1 + m * (q - 1) * √(m⁻¹ + q)) - Z) ≤ max_{j ≠ k} |⟪τ_j, τ_k⟫|`, proved
unconditionally under standard Lean axioms. -/
theorem discreteCoherence_bukh_cox_bound {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (hnd : Module.finrank 𝕜 H < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let d := Module.finrank 𝕜 H
    let q : ℝ := (n : ℝ) - (d : ℝ)
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    let Z : ℝ := (InnerProductSpace.gerzonBound 𝕜 (n - d) : ℝ)
    Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) ≤
      discreteOffDiagMax (by omega) (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖) := by
  rw [discreteCoherence_eq_maxCoherence]
  exact InnerProductSpace.bukh_cox_bound hd hnd τ hunit

/-- **Theorem 2.15(i) (Bukh–Cox bound, simplex excess `n = d + 1`)**: for `n = d + 1` unit vectors
in a `d`-dimensional inner product space `H` over `𝕜` (`0 < d`), the Bukh–Cox lower bound equals
`1 / d` and holds unconditionally under standard Lean axioms. -/
theorem discreteCoherence_bukh_cox_bound_succ_finrank {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (hn_eq : n = Module.finrank 𝕜 H + 1)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    (InnerProductSpace.gerzonBound 𝕜 (n - Module.finrank 𝕜 H) : ℝ) /
      ((n : ℝ) * (1 + ((Module.finrank ℝ 𝕜 : ℝ) / 2) * (((n : ℝ) - Module.finrank 𝕜 H) - 1) *
        Real.sqrt (((Module.finrank ℝ 𝕜 : ℝ) / 2)⁻¹ + ((n : ℝ) - Module.finrank 𝕜 H))) -
        (InnerProductSpace.gerzonBound 𝕜 (n - Module.finrank 𝕜 H) : ℝ)) ≤
      discreteOffDiagMax (by omega) (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖) := by
  rw [discreteCoherence_eq_maxCoherence]
  exact (InnerProductSpace.bukh_cox_bound_succ_finrank hd hn_eq τ hunit).2

/-- **Theorem 2.15(i) (Bukh–Cox bound, one-dimensional case `d = 1`)**: for `1 < n` unit vectors in
a `1`-dimensional inner product space `H` over `𝕜`, the Bukh–Cox lower bound is at most `1` and
holds unconditionally under standard Lean axioms. -/
theorem discreteCoherence_bukh_cox_bound_finrank_eq_one {n : ℕ}
    (hd1 : Module.finrank 𝕜 H = 1) (hn : 1 < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    (InnerProductSpace.gerzonBound 𝕜 (n - Module.finrank 𝕜 H) : ℝ) /
      ((n : ℝ) * (1 + ((Module.finrank ℝ 𝕜 : ℝ) / 2) * (((n : ℝ) - Module.finrank 𝕜 H) - 1) *
        Real.sqrt (((Module.finrank ℝ 𝕜 : ℝ) / 2)⁻¹ + ((n : ℝ) - Module.finrank 𝕜 H))) -
        (InnerProductSpace.gerzonBound 𝕜 (n - Module.finrank 𝕜 H) : ℝ)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖) := by
  rw [discreteCoherence_eq_maxCoherence]
  exact (InnerProductSpace.bukh_cox_bound_finrank_eq_one hd1 hn τ hunit).2

/-- **Theorem 2.15(ii) (Orthoplex/Rankin bound)**: if `n > Z(d, 𝕜)` unit vectors lie in a
`d`-dimensional inner product space `H` (`0 < d`), then `1 / √d ≤ max_{j ≠ k} |⟪τ_j, τ_k⟫|`. -/
theorem discreteCoherence_orthoplex_bound {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H)
    (hn : InnerProductSpace.gerzonBound 𝕜 (Module.finrank 𝕜 H) < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    1 / Real.sqrt (Module.finrank 𝕜 H : ℝ) ≤
      discreteOffDiagMax
        (by have := InnerProductSpace.self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H); omega)
        (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖) := by
  rw [discreteCoherence_eq_maxCoherence]
  exact InnerProductSpace.orthoplex_bound hd hn τ hunit

/-- **Theorem 2.15(iii) (Levenstein bound)**: if `n > Z(d, 𝕜)` unit vectors lie in a
`d`-dimensional inner product space `H` (`0 < d`, `m = dim_ℝ(𝕜) / 2`), then
`√((n * (m + 1) - d * (m * d + 1)) / ((n - d) * (m * d + 1))) ≤ max_{j ≠ k} |⟪τ_j, τ_k⟫|`. -/
theorem discreteCoherence_levenstein_bound {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H)
    (hn : InnerProductSpace.gerzonBound 𝕜 (Module.finrank 𝕜 H) < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    let d : ℝ := Module.finrank 𝕜 H
    Real.sqrt (((n : ℝ) * (m + 1) - d * (m * d + 1)) / (((n : ℝ) - d) * (m * d + 1))) ≤
      discreteOffDiagMax
        (by have := InnerProductSpace.self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H); omega)
        (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖) := by
  rw [discreteCoherence_eq_maxCoherence]
  exact InnerProductSpace.levenshtein_bound hd hn τ hunit

/-- **Theorem 2.15(iv) (Exponential bound)**: for `n > 1` unit vectors in a `d`-dimensional
inner product space `H` (`1 < d`), `1 - 2 * n ^ (-1 / (d - 1)) ≤ max_{j ≠ k} |⟪τ_j, τ_k⟫|`. -/
theorem discreteCoherence_exponential_bound {n : ℕ}
    (hd : 1 < Module.finrank 𝕜 H) (hn : 1 < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    1 - 2 * (n : ℝ) ^ (-1 / ((Module.finrank 𝕜 H : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖) := by
  rw [discreteCoherence_eq_maxCoherence]
  exact InnerProductSpace.exponential_coherence_bound hd hn τ hunit

/-- Combined statement of Theorem 2.15(ii)–(iv) for `1 < d` and
`Z(d, 𝕜) < n`: Orthoplex/Rankin, Levenstein, and Exponential bounds simultaneously under standard
Lean axioms. -/
theorem discreteCoherence_three_bounds {n : ℕ}
    (hd : 1 < Module.finrank 𝕜 H)
    (hn : InnerProductSpace.gerzonBound 𝕜 (Module.finrank 𝕜 H) < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let d := Module.finrank 𝕜 H
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    have hle_gerz := InnerProductSpace.self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H)
    have hn1 : 1 < n := by omega
    (1 / Real.sqrt (d : ℝ) ≤ discreteOffDiagMax hn1 (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖)) ∧
      (Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
          (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
        discreteOffDiagMax hn1 (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖)) ∧
      (1 - 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) ≤
        discreteOffDiagMax hn1 (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖)) := by
  have hle_gerz := InnerProductSpace.self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H)
  exact ⟨discreteCoherence_orthoplex_bound (by omega) hn τ hunit,
    discreteCoherence_levenstein_bound (by omega) hn τ hunit,
    discreteCoherence_exponential_bound hd (by omega) τ hunit⟩

/-- Combined statement of all four parts of Theorem 2.15 for `1 < d`
and `Z(d, 𝕜) < n`: Bukh–Cox, Orthoplex/Rankin, Levenstein, and Exponential bounds simultaneously
under standard Lean axioms. -/
theorem discreteCoherence_all_bounds {n : ℕ}
    (hd : 1 < Module.finrank 𝕜 H)
    (hn : InnerProductSpace.gerzonBound 𝕜 (Module.finrank 𝕜 H) < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let d := Module.finrank 𝕜 H
    let q : ℝ := (n : ℝ) - (d : ℝ)
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    let Z : ℝ := (InnerProductSpace.gerzonBound 𝕜 (n - d) : ℝ)
    have hle_gerz := InnerProductSpace.self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H)
    have hn1 : 1 < n := by omega
    (Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) ≤
        discreteOffDiagMax hn1 (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖)) ∧
      (1 / Real.sqrt (d : ℝ) ≤ discreteOffDiagMax hn1 (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖)) ∧
      (Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
          (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
        discreteOffDiagMax hn1 (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖)) ∧
      (1 - 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) ≤
        discreteOffDiagMax hn1 (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖)) := by
  have hle_gerz := InnerProductSpace.self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H)
  exact ⟨discreteCoherence_bukh_cox_bound (by omega) (by omega) τ hunit,
    discreteCoherence_orthoplex_bound (by omega) hn τ hunit,
    discreteCoherence_levenstein_bound (by omega) hn τ hunit,
    discreteCoherence_exponential_bound hd (by omega) τ hunit⟩

end HilbertCoherenceBounds

/-- At `d = 1, n = 2` on `EuclideanSpace ℝ (Fin 1)`, the denominator `d - 1` in
`1 - 2 * n ^ (-1 / (d - 1))` vanishes (`1 - 2 * 2 ^ 0 = -1` while `discreteOffDiagMax = 1`),
illustrating why `1 < d` is imposed for a non-degenerate exponent in Theorem 2.15(iv). -/
theorem exponential_bound_dim_one_eval :
    let H := EuclideanSpace ℝ (Fin 1)
    let τ : Fin 2 → H := fun _ ↦ EuclideanSpace.single 0 1
    Module.finrank ℝ H = 1 ∧
      ((Module.finrank ℝ H : ℝ) - 1 = 0) ∧
      (∀ j : Fin 2, ‖τ j‖ = 1) ∧
      discreteOffDiagMax (by decide : 1 < 2) (fun j k ↦ ‖⟪τ j, τ k⟫_ℝ‖) = 1 ∧
      1 - 2 * (2 : ℝ) ^ (-1 / ((Module.finrank ℝ H : ℝ) - 1)) = -1 := by
  intro H τ
  have hfin : Module.finrank ℝ H = 1 := by simp [H]
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : H)‖ = 1 := by simp
  refine ⟨hfin, by simp [hfin], fun _ ↦ he0, ?_, by rw [hfin]; norm_num⟩
  apply le_antisymm
  · rw [discreteOffDiagMax_le_iff]
    intro j k _
    simp [τ, he0]
  · have h01 : (1 : ℝ) ≤ ‖⟪τ 0, τ 1⟫_ℝ‖ := by simp [τ, he0]
    exact h01.trans (le_discreteOffDiagMax (by decide : 1 < 2) (fun j k ↦ ‖⟪τ j, τ k⟫_ℝ‖)
      (show (0 : Fin 2) ≠ 1 by decide))

/-! ### Question 2.16: Open problems on Banach-space coherence lower bounds -/

section Question2_16

/-- Open question (Question 2.16(i)): whether the Bukh–Cox coherence lower bound extends to
normalized discrete approximate Schauder frames `(f, τ)` with nonnegative diagonalizable frame
operator in every `d`-dimensional Banach space `X` (`0 < d < n`). -/
def HasBanachBukhCoxBound.{u} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d n : ℕ} (_hd : 0 < d) (hnd : d < n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
    Module.finrank 𝕜 X = d →
    ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
      (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
      IsDiagNonnegSpec (discreteFrameOp f τ) →
      let q : ℝ := (n : ℝ) - (d : ℝ)
      let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
      let Z : ℝ := (InnerProductSpace.gerzonBound 𝕜 (n - d) : ℝ)
      Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) ≤
        discreteOffDiagMax (by omega) (fun j k ↦ ‖f j (τ k)‖)

theorem hasBanachBukhCoxBound_def.{u} (𝕜 : Type*) [RCLike 𝕜] :
    HasBanachBukhCoxBound.{u} 𝕜 =
      (∀ {d n : ℕ} (_hd : 0 < d) (hnd : d < n)
        (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
          (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
          IsDiagNonnegSpec (discreteFrameOp f τ) →
          let q : ℝ := (n : ℝ) - (d : ℝ)
          let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
          let Z : ℝ := (InnerProductSpace.gerzonBound 𝕜 (n - d) : ℝ)
          Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) ≤
            discreteOffDiagMax (by omega) (fun j k ↦ ‖f j (τ k)‖)) := by
  rfl

@[simp, grind =]
theorem hasBanachBukhCoxBound_iff.{u} {𝕜 : Type*} [RCLike 𝕜] :
    HasBanachBukhCoxBound.{u} 𝕜 ↔
      ∀ {d n : ℕ} (_hd : 0 < d) (hnd : d < n)
        (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
          (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
          IsDiagNonnegSpec (discreteFrameOp f τ) →
          let q : ℝ := (n : ℝ) - (d : ℝ)
          let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
          let Z : ℝ := (InnerProductSpace.gerzonBound 𝕜 (n - d) : ℝ)
          Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) ≤
            discreteOffDiagMax (by omega) (fun j k ↦ ‖f j (τ k)‖) := by
  rfl

/-- Open question (Question 2.16(ii)): whether the Orthoplex/Rankin coherence lower bound `1 / √d`
extends to normalized discrete approximate Schauder frames `(f, τ)` with nonnegative diagonalizable
frame operator in every `d`-dimensional Banach space `X` (`0 < d`, `Z(d, 𝕜) < n`). -/
def HasBanachOrthoplexBound.{u} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d n : ℕ} (_hd : 0 < d) (hn : InnerProductSpace.gerzonBound 𝕜 d < n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
    Module.finrank 𝕜 X = d →
    ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
      (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
      IsDiagNonnegSpec (discreteFrameOp f τ) →
      1 / Real.sqrt (d : ℝ) ≤
        discreteOffDiagMax
          (by have := InnerProductSpace.self_le_gerzonBound 𝕜 d; omega)
          (fun j k ↦ ‖f j (τ k)‖)

theorem hasBanachOrthoplexBound_def.{u} (𝕜 : Type*) [RCLike 𝕜] :
    HasBanachOrthoplexBound.{u} 𝕜 =
      (∀ {d n : ℕ} (_hd : 0 < d) (hn : InnerProductSpace.gerzonBound 𝕜 d < n)
        (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
          (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
          IsDiagNonnegSpec (discreteFrameOp f τ) →
          1 / Real.sqrt (d : ℝ) ≤
            discreteOffDiagMax
              (by have := InnerProductSpace.self_le_gerzonBound 𝕜 d; omega)
              (fun j k ↦ ‖f j (τ k)‖)) := by
  rfl

@[simp, grind =]
theorem hasBanachOrthoplexBound_iff.{u} {𝕜 : Type*} [RCLike 𝕜] :
    HasBanachOrthoplexBound.{u} 𝕜 ↔
      ∀ {d n : ℕ} (_hd : 0 < d) (hn : InnerProductSpace.gerzonBound 𝕜 d < n)
        (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
          (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
          IsDiagNonnegSpec (discreteFrameOp f τ) →
          1 / Real.sqrt (d : ℝ) ≤
            discreteOffDiagMax
              (by have := InnerProductSpace.self_le_gerzonBound 𝕜 d; omega)
              (fun j k ↦ ‖f j (τ k)‖) := by
  rfl

/-- Open question (Question 2.16(iii)): whether the Levenstein coherence lower bound extends to
normalized discrete approximate Schauder frames `(f, τ)` with nonnegative diagonalizable frame
operator in every `d`-dimensional Banach space `X` (`0 < d`, `Z(d, 𝕜) < n`). -/
def HasBanachLevensteinBound.{u} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d n : ℕ} (_hd : 0 < d) (hn : InnerProductSpace.gerzonBound 𝕜 d < n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
    Module.finrank 𝕜 X = d →
    ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
      (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
      IsDiagNonnegSpec (discreteFrameOp f τ) →
      let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
      Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
          (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
        discreteOffDiagMax
          (by have := InnerProductSpace.self_le_gerzonBound 𝕜 d; omega)
          (fun j k ↦ ‖f j (τ k)‖)

theorem hasBanachLevensteinBound_def.{u} (𝕜 : Type*) [RCLike 𝕜] :
    HasBanachLevensteinBound.{u} 𝕜 =
      (∀ {d n : ℕ} (_hd : 0 < d) (hn : InnerProductSpace.gerzonBound 𝕜 d < n)
        (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
          (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
          IsDiagNonnegSpec (discreteFrameOp f τ) →
          let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
          Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
              (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
            discreteOffDiagMax
              (by have := InnerProductSpace.self_le_gerzonBound 𝕜 d; omega)
              (fun j k ↦ ‖f j (τ k)‖)) := by
  rfl

@[simp, grind =]
theorem hasBanachLevensteinBound_iff.{u} {𝕜 : Type*} [RCLike 𝕜] :
    HasBanachLevensteinBound.{u} 𝕜 ↔
      ∀ {d n : ℕ} (_hd : 0 < d) (hn : InnerProductSpace.gerzonBound 𝕜 d < n)
        (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
          (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
          IsDiagNonnegSpec (discreteFrameOp f τ) →
          let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
          Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
              (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
            discreteOffDiagMax
              (by have := InnerProductSpace.self_le_gerzonBound 𝕜 d; omega)
              (fun j k ↦ ‖f j (τ k)‖) := by
  rfl

/-- Open question (Question 2.16(iv)): whether the Exponential coherence lower bound
`1 - 2 * n ^ (-1 / (d - 1))` extends to normalized discrete approximate Schauder frames `(f, τ)`
with nonnegative diagonalizable frame operator in every `d`-dimensional Banach space `X`
(`1 < d`, `1 < n`). -/
def HasBanachExponentialBound.{u} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ {d n : ℕ} (_hd : 1 < d) (hn : 1 < n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
    Module.finrank 𝕜 X = d →
    ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
      (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
      IsDiagNonnegSpec (discreteFrameOp f τ) →
      1 - 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) ≤
        discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖)

theorem hasBanachExponentialBound_def.{u} (𝕜 : Type*) [RCLike 𝕜] :
    HasBanachExponentialBound.{u} 𝕜 =
      (∀ {d n : ℕ} (_hd : 1 < d) (hn : 1 < n)
        (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
          (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
          IsDiagNonnegSpec (discreteFrameOp f τ) →
          1 - 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) ≤
            discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖)) := by
  rfl

@[simp, grind =]
theorem hasBanachExponentialBound_iff.{u} {𝕜 : Type*} [RCLike 𝕜] :
    HasBanachExponentialBound.{u} 𝕜 ↔
      ∀ {d n : ℕ} (_hd : 1 < d) (hn : 1 < n)
        (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = d →
        ∀ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
          (∀ j, ‖f j‖ = 1) → (∀ j, ‖τ j‖ = 1) → (∀ j, f j (τ j) = 1) →
          IsDiagNonnegSpec (discreteFrameOp f τ) →
          1 - 2 * (n : ℝ) ^ (-1 / ((d : ℝ) - 1)) ≤
            discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) := by
  rfl

/-- Open question (Question 2.16): whether discrete Banach-space versions of all four coherence
lower bounds of Theorem 2.15 (Bukh–Cox, Orthoplex/Rankin, Levenstein, and Exponential) hold
simultaneously over `𝕜`. -/
def HasBanachCoherenceLowerBound.{u} (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  HasBanachBukhCoxBound.{u} 𝕜 ∧
    HasBanachOrthoplexBound.{u} 𝕜 ∧
    HasBanachLevensteinBound.{u} 𝕜 ∧
    HasBanachExponentialBound.{u} 𝕜

theorem hasBanachCoherenceLowerBound_def.{u} (𝕜 : Type*) [RCLike 𝕜] :
    HasBanachCoherenceLowerBound.{u} 𝕜 =
      (HasBanachBukhCoxBound.{u} 𝕜 ∧
        HasBanachOrthoplexBound.{u} 𝕜 ∧
        HasBanachLevensteinBound.{u} 𝕜 ∧
        HasBanachExponentialBound.{u} 𝕜) := by
  rfl

@[simp, grind =]
theorem hasBanachCoherenceLowerBound_iff.{u} {𝕜 : Type*} [RCLike 𝕜] :
    HasBanachCoherenceLowerBound.{u} 𝕜 ↔
      HasBanachBukhCoxBound.{u} 𝕜 ∧
        HasBanachOrthoplexBound.{u} 𝕜 ∧
        HasBanachLevensteinBound.{u} 𝕜 ∧
        HasBanachExponentialBound.{u} 𝕜 := by
  rfl

end Question2_16

end Papers.arxiv_2201_00980
