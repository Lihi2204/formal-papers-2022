module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico G. Leumer, "On symmetric Tetranacci
   polynomials in mathematics and physics", arXiv:2208.10527, https://arxiv.org/abs/2208.10527,
   DOI: https://doi.org/10.1088/1751-8121/acfbcd. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10527.BasicIdentities
public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Symmetric Tetranacci Polynomials in Quantum Transport

Formalizes the open-chain NEGF quantum transport model, resolvent invertibility and Dyson
identities via `TauCeti.Analysis.Matrix.Resolvent.Basic`, the Landauer broadening-trace formula
`T(E) = 4 γ_L γ_R ‖G^r_{1,N}‖²`, and the closed-form Tetranacci expressions for `G^r_{1,N}`,
`G^r_{N,N}`, and `T(E)`.

## Main declarations

- `transportChainMatrix`, `leftSelfEnergy`, `rightSelfEnergy`, `leftBroadening`, `rightBroadening`,
  `transportCoupledMatrix`, `transportResolvent`, `retardedGreens`, `advancedGreens`,
  `transmissionProb`: open-chain NEGF transport operators and transmission probability.
- `isUnit_transportResolvent_of_im_pos`, `transportResolvent_dyson_eq`,
  `transmissionProb_eq_four_mul`: upper-half-plane invertibility, Dyson equation, and trace formula.
- `transportCoeffA`, `transportCoeffB`, `transportCoeffC`, `transportCoeffD`, `transportDet`,
  `isUnit_transportResolvent_iff_transportDet_ne_zero`, `retardedGreens_topRight_eq`,
  `retardedGreens_bottomRight_eq`, `transmissionProb_eq_tetranacci`: `2 × 2` boundary system,
  invertibility equivalence, and closed-form Tetranacci transport formulas.

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`, Appendix C, eqs.
  (C.4a)–(C.11), L1117–1252).

## Formalization Notes

- `Tetranacci.tex:1228`, eq. (C.10c) prints `-t₂ T_1(N + 2)` instead of `-t₂ T_{-2}(N + 2)`.
- `Tetranacci.tex:1242`, eq. (C.11) prints determinant `a b - c d` instead of `a d - b c`.
- `Tetranacci.tex:1249` identifies `G^r_{1,N}` with `σ_N` instead of `σ_1 = g_1`
  (`σ_N = G^r_{N,N}`). All three are repaired here and separated by
  `appendixC_repairs_separation_witness`.
-/

public section

namespace Papers.arxiv_2208_10527

open scoped ComplexConjugate Matrix

section ModelAndSelfEnergies

/-- Complex Hamiltonian matrix of the `N`-site chain with onsite `-μ` and hoppings `-t₁, -t₂`. -/
def transportChainMatrix (N : ℕ) (μ t₁ t₂ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0).map Complex.ofReal

theorem transportChainMatrix_def (N : ℕ) (μ t₁ t₂ : ℝ) : transportChainMatrix N μ t₁ t₂ =
    (boundaryPerturbedToeplitz N (-t₂) (-t₁) (-μ) 0 0).map Complex.ofReal := by
  rw [transportChainMatrix]

private lemma bandedToeplitz2_apply {R : Type*} [CommRing R] (N : ℕ) (a b c : R)
    (i j : Fin N) : Matrix.bandedToeplitz N 2 ![b, a] c ![b, a] i j =
      (if i = j then c else 0) + (if i.1 + 1 = j.1 then b else 0) +
      (if j.1 + 1 = i.1 then b else 0) + (if i.1 + 2 = j.1 then a else 0) +
      (if j.1 + 2 = i.1 then a else 0) := by
  by_cases h0 : i = j
  · subst h0; rw [Matrix.bandedToeplitz_apply_self]; simp
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
    by_cases h1 : i.1 + 1 = j.1
    · rw [Matrix.bandedToeplitz_apply_upper _ _ _ (by omega) (by omega),
        show (⟨j.1 - i.1 - 1, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega)]
      simp [h0, h1, show j.1 + 1 ≠ i.1 by omega, show i.1 + 2 ≠ j.1 by omega,
        show j.1 + 2 ≠ i.1 by omega]
    · by_cases h2 : j.1 + 1 = i.1
      · rw [Matrix.bandedToeplitz_apply_lower _ _ _ (by omega) (by omega),
          show (⟨i.1 - j.1 - 1, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega)]
        simp [h0, h1, h2, show i.1 + 2 ≠ j.1 by omega, show j.1 + 2 ≠ i.1 by omega]
      · by_cases h3 : i.1 + 2 = j.1
        · rw [Matrix.bandedToeplitz_apply_upper _ _ _ (by omega) (by omega),
            show (⟨j.1 - i.1 - 1, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
          simp [h0, h1, h2, h3, show j.1 + 2 ≠ i.1 by omega]
        · by_cases h4 : j.1 + 2 = i.1
          · rw [Matrix.bandedToeplitz_apply_lower _ _ _ (by omega) (by omega),
              show (⟨i.1 - j.1 - 1, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
            simp [h0, h1, h2, h3, h4]
          · rw [Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (by omega)]; simp [h0, h1, h2, h3, h4]

@[simp]
theorem transportChainMatrix_apply (N : ℕ) (μ t₁ t₂ : ℝ) (i j : Fin N) :
    transportChainMatrix N μ t₁ t₂ i j =
      (if i = j then -(μ : ℂ) else 0) + (if i.1 + 1 = j.1 then -(t₁ : ℂ) else 0) +
      (if j.1 + 1 = i.1 then -(t₁ : ℂ) else 0) + (if i.1 + 2 = j.1 then -(t₂ : ℂ) else 0) +
      (if j.1 + 2 = i.1 then -(t₂ : ℂ) else 0) := by
  rw [transportChainMatrix_def, Matrix.map_apply, boundaryPerturbedToeplitz_zero_zero,
    bandedToeplitz2_apply]
  simp only [Complex.ofReal_add]; split_ifs <;> simp

/-- The isolated complex transport chain Hamiltonian `transportChainMatrix` is Hermitian. -/
theorem transportChainMatrix_isHermitian (N : ℕ) (μ t₁ t₂ : ℝ) :
    (transportChainMatrix N μ t₁ t₂).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, transportChainMatrix_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · have hne : j ≠ i := Ne.symm h0; split_ifs <;> simp_all

private lemma siteMatrix_isHermitian {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hP : ∀ i j, P i j → P j i) (c : ℝ) :
    (Matrix.of fun i j : Fin N ↦ if P i j then (c : ℂ) else 0).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : P i j
  · simp [h, hP i j h]
  · simp [h, show ¬P j i from fun hj ↦ h (hP j i hj)]

private lemma siteMatrix_broadening {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hP : ∀ i j, P i j → P j i) (Λ γ : ℝ) :
    let A : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.of fun i j ↦ if P i j then (Λ : ℂ) - Complex.I * (γ : ℂ) else 0
    Complex.I • (A - Aᴴ) = Matrix.of fun i j ↦ if P i j then (2 * γ : ℂ) else 0 := by
  intro A; ext i j
  simp only [A, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases h : P i j
  · simp only [h, hP i j h, ↓reduceIte, Complex.star_def, map_sub, Complex.conj_ofReal,
      map_mul, Complex.conj_I]
    calc Complex.I * ((Λ - Complex.I * γ) - (Λ - -Complex.I * γ))
        = -(2 : ℂ) * Complex.I ^ 2 * γ := by ring
      _ = (2 * γ : ℂ) := by rw [Complex.I_sq]; ring
  · simp [h, show ¬P j i from fun hj ↦ h (hP j i hj)]

/-- Retarded self-energy matrix `Σ^r_L` of the left contact, supported at site `0`. -/
def leftSelfEnergy (N : ℕ) (Λ_L γ_L : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (Λ_L : ℂ) - Complex.I * (γ_L : ℂ) else 0

theorem leftSelfEnergy_def (N : ℕ) (Λ_L γ_L : ℝ) : leftSelfEnergy N Λ_L γ_L =
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (Λ_L : ℂ) - Complex.I * (γ_L : ℂ) else 0 := by
  rw [leftSelfEnergy]

@[simp]
theorem leftSelfEnergy_apply (N : ℕ) (Λ_L γ_L : ℝ) (i j : Fin N) :
    leftSelfEnergy N Λ_L γ_L i j =
      if i.1 = 0 ∧ j.1 = 0 then (Λ_L : ℂ) - Complex.I * (γ_L : ℂ) else 0 := by
  rw [leftSelfEnergy_def, Matrix.of_apply]

/-- The left self-energy matrix is Hermitian when `γ_L = 0`. -/
theorem leftSelfEnergy_zero_gamma_isHermitian (N : ℕ) (Λ_L : ℝ) :
    (leftSelfEnergy N Λ_L 0).IsHermitian := by
  rw [leftSelfEnergy_def]
  simpa using siteMatrix_isHermitian (fun i j : Fin N ↦ i.1 = 0 ∧ j.1 = 0)
    (fun _ _ h ↦ h.symm) Λ_L

/-- Retarded self-energy matrix `Σ^r_R` of the right contact, supported at site `N - 1`. -/
def rightSelfEnergy (N : ℕ) (Λ_R γ_R : ℝ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
  if i.1 + 1 = N ∧ j.1 + 1 = N then (Λ_R : ℂ) - Complex.I * (γ_R : ℂ) else 0

theorem rightSelfEnergy_def (N : ℕ) (Λ_R γ_R : ℝ) : rightSelfEnergy N Λ_R γ_R = Matrix.of
    fun i j ↦ if i.1 + 1 = N ∧ j.1 + 1 = N then (Λ_R : ℂ) - Complex.I * (γ_R : ℂ) else 0 := by
  rw [rightSelfEnergy]

@[simp]
theorem rightSelfEnergy_apply (N : ℕ) (Λ_R γ_R : ℝ) (i j : Fin N) :
    rightSelfEnergy N Λ_R γ_R i j =
      if i.1 + 1 = N ∧ j.1 + 1 = N then (Λ_R : ℂ) - Complex.I * (γ_R : ℂ) else 0 := by
  rw [rightSelfEnergy_def, Matrix.of_apply]

/-- The right self-energy matrix is Hermitian when `γ_R = 0`. -/
theorem rightSelfEnergy_zero_gamma_isHermitian (N : ℕ) (Λ_R : ℝ) :
    (rightSelfEnergy N Λ_R 0).IsHermitian := by
  rw [rightSelfEnergy_def]
  simpa using siteMatrix_isHermitian (fun i j : Fin N ↦ i.1 + 1 = N ∧ j.1 + 1 = N)
    (fun _ _ h ↦ h.symm) Λ_R

/-- Left lead broadening matrix `Γ_L = i (Σ^r_L - (Σ^r_L)ᴴ)`. -/
def leftBroadening (N : ℕ) (Λ_L γ_L : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • (leftSelfEnergy N Λ_L γ_L - (leftSelfEnergy N Λ_L γ_L)ᴴ)

theorem leftBroadening_def (N : ℕ) (Λ_L γ_L : ℝ) : leftBroadening N Λ_L γ_L =
    Complex.I • (leftSelfEnergy N Λ_L γ_L - (leftSelfEnergy N Λ_L γ_L)ᴴ) := by rw [leftBroadening]

/-- Explicit matrix-entry form of the left lead broadening matrix `leftBroadening`. -/
theorem leftBroadening_eq_of (N : ℕ) (Λ_L γ_L : ℝ) : leftBroadening N Λ_L γ_L =
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (2 * γ_L : ℂ) else 0 := by
  rw [leftBroadening_def, leftSelfEnergy_def]
  exact siteMatrix_broadening _ (fun _ _ h ↦ h.symm) Λ_L γ_L

@[simp]
theorem leftBroadening_apply (N : ℕ) (Λ_L γ_L : ℝ) (i j : Fin N) :
    leftBroadening N Λ_L γ_L i j = if i.1 = 0 ∧ j.1 = 0 then (2 * γ_L : ℂ) else 0 := by
  rw [leftBroadening_eq_of, Matrix.of_apply]

/-- Broadening identity `Γ_L = i (Σ_L - Σ_Lᴴ)` expressed via `-2 Im(Σ_L)`. -/
theorem leftBroadening_eq_neg_two_im (N : ℕ) (Λ_L γ_L : ℝ) : leftBroadening N Λ_L γ_L =
    Matrix.of fun i j ↦ ((-2 * (leftSelfEnergy N Λ_L γ_L i j).im : ℝ) : ℂ) := by
  ext i j; rw [leftBroadening_apply, Matrix.of_apply, leftSelfEnergy_apply]
  split_ifs <;> simp [mul_comm]

/-- The left lead broadening matrix `leftBroadening` is Hermitian. -/
theorem leftBroadening_isHermitian (N : ℕ) (Λ_L γ_L : ℝ) :
    (leftBroadening N Λ_L γ_L).IsHermitian := by
  rw [leftBroadening_eq_of]
  simpa using siteMatrix_isHermitian (fun i j : Fin N ↦ i.1 = 0 ∧ j.1 = 0)
    (fun _ _ h ↦ h.symm) (2 * γ_L)

/-- Right lead broadening matrix `Γ_R = i (Σ^r_R - (Σ^r_R)ᴴ)`. -/
def rightBroadening (N : ℕ) (Λ_R γ_R : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • (rightSelfEnergy N Λ_R γ_R - (rightSelfEnergy N Λ_R γ_R)ᴴ)

theorem rightBroadening_def (N : ℕ) (Λ_R γ_R : ℝ) : rightBroadening N Λ_R γ_R =
    Complex.I • (rightSelfEnergy N Λ_R γ_R - (rightSelfEnergy N Λ_R γ_R)ᴴ) := by
  rw [rightBroadening]

/-- Explicit matrix-entry form of the right lead broadening matrix `rightBroadening`. -/
theorem rightBroadening_eq_of (N : ℕ) (Λ_R γ_R : ℝ) : rightBroadening N Λ_R γ_R =
    Matrix.of fun i j ↦ if i.1 + 1 = N ∧ j.1 + 1 = N then (2 * γ_R : ℂ) else 0 := by
  rw [rightBroadening_def, rightSelfEnergy_def]
  exact siteMatrix_broadening _ (fun _ _ h ↦ h.symm) Λ_R γ_R

@[simp]
theorem rightBroadening_apply (N : ℕ) (Λ_R γ_R : ℝ) (i j : Fin N) :
    rightBroadening N Λ_R γ_R i j = if i.1 + 1 = N ∧ j.1 + 1 = N then (2 * γ_R : ℂ) else 0 := by
  rw [rightBroadening_eq_of, Matrix.of_apply]

/-- Broadening identity `Γ_R = i (Σ_R - Σ_Rᴴ)` expressed via `-2 Im(Σ_R)`. -/
theorem rightBroadening_eq_neg_two_im (N : ℕ) (Λ_R γ_R : ℝ) : rightBroadening N Λ_R γ_R =
    Matrix.of fun i j ↦ ((-2 * (rightSelfEnergy N Λ_R γ_R i j).im : ℝ) : ℂ) := by
  ext i j; rw [rightBroadening_apply, Matrix.of_apply, rightSelfEnergy_apply]
  split_ifs <;> simp [mul_comm]

/-- The right lead broadening matrix `rightBroadening` is Hermitian. -/
theorem rightBroadening_isHermitian (N : ℕ) (Λ_R γ_R : ℝ) :
    (rightBroadening N Λ_R γ_R).IsHermitian := by
  rw [rightBroadening_eq_of]
  simpa using siteMatrix_isHermitian (fun i j : Fin N ↦ i.1 + 1 = N ∧ j.1 + 1 = N)
    (fun _ _ h ↦ h.symm) (2 * γ_R)

/-- Effective non-Hermitian chain operator `H + Σ^r_L + Σ^r_R`. -/
def transportCoupledMatrix (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  transportChainMatrix N μ t₁ t₂ + leftSelfEnergy N Λ_L γ_L + rightSelfEnergy N Λ_R γ_R

theorem transportCoupledMatrix_def (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ) :
    transportCoupledMatrix N μ t₁ t₂ Λ_L γ_L Λ_R γ_R =
      transportChainMatrix N μ t₁ t₂ + leftSelfEnergy N Λ_L γ_L + rightSelfEnergy N Λ_R γ_R := by
  rw [transportCoupledMatrix]

/-- The lead-coupled Hamiltonian is Hermitian when both broadenings vanish (`γ_L = γ_R = 0`). -/
theorem transportCoupledMatrix_zero_gamma_isHermitian (N : ℕ) (μ t₁ t₂ Λ_L Λ_R : ℝ) :
    (transportCoupledMatrix N μ t₁ t₂ Λ_L 0 Λ_R 0).IsHermitian := by
  rw [transportCoupledMatrix_def]
  exact ((transportChainMatrix_isHermitian N μ t₁ t₂).add
    (leftSelfEnergy_zero_gamma_isHermitian N Λ_L)).add
    (rightSelfEnergy_zero_gamma_isHermitian N Λ_R)

/-- Inverse-resolvent operator `z • 1 - H - Σ^r_L - Σ^r_R` at complex energy `z`. -/
def transportResolvent (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ := z • (1 : Matrix (Fin N) (Fin N) ℂ) -
  transportChainMatrix N μ t₁ t₂ - leftSelfEnergy N Λ_L γ_L - rightSelfEnergy N Λ_R γ_R

theorem transportResolvent_def (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ) (z : ℂ) :
    transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z = z • (1 : Matrix (Fin N) (Fin N) ℂ) -
      transportChainMatrix N μ t₁ t₂ - leftSelfEnergy N Λ_L γ_L - rightSelfEnergy N Λ_R γ_R := by
  rw [transportResolvent]

/-- Sign relation `transportResolvent = -(H_coupled - z • 1)`. -/
theorem transportResolvent_eq_neg_sub (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ) (z : ℂ) :
    transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z =
      -(transportCoupledMatrix N μ t₁ t₂ Λ_L γ_L Λ_R γ_R - z • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  rw [transportResolvent_def, transportCoupledMatrix_def]; abel

/-- Exact identification of `transportResolvent` as a `boundaryPerturbedToeplitz` matrix. -/
theorem transportResolvent_eq_boundaryPerturbedToeplitz (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ)
    (z : ℂ) : transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z = boundaryPerturbedToeplitz N
      (t₂ : ℂ) (t₁ : ℂ) (z + (μ : ℂ)) ((Λ_L : ℂ) - Complex.I * (γ_L : ℂ))
      ((Λ_R : ℂ) - Complex.I * (γ_R : ℂ)) := by
  ext i j
  rw [transportResolvent_def, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, transportChainMatrix_apply, leftSelfEnergy_apply,
    rightSelfEnergy_apply, boundaryPerturbedToeplitz_apply, bandedToeplitz2_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · simp only [h0, Matrix.one_apply_ne h0, ↓reduceIte, mul_zero, zero_sub]; split_ifs <;> ring

/-- The transport resolvent matrix `transportResolvent` is complex symmetric (`Mᵀ = M`). -/
theorem transportResolvent_isSymm (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ) (z : ℂ) :
    (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z).IsSymm := by
  rw [transportResolvent_eq_boundaryPerturbedToeplitz]; exact boundaryPerturbedToeplitz_isSymm ..

/-- Retarded Green's function matrix `G^r = (E • 1 - H - Σ^r_L - Σ^r_R)⁻¹` at real energy `E`. -/
noncomputable def retardedGreens (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
  transportChainMatrix N μ t₁ t₂ - leftSelfEnergy N Λ_L γ_L - rightSelfEnergy N Λ_R γ_R)⁻¹

theorem retardedGreens_def (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) :
    retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E = ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      transportChainMatrix N μ t₁ t₂ - leftSelfEnergy N Λ_L γ_L - rightSelfEnergy N Λ_R γ_R)⁻¹ := by
  rw [retardedGreens]

/-- Expresses `retardedGreens` as the matrix inverse of `transportResolvent` at `z = E`. -/
theorem retardedGreens_eq_inv_transportResolvent (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) :
    retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E =
      (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ))⁻¹ := by
  rw [retardedGreens_def, transportResolvent_def]

/-- The retarded Green's function matrix `retardedGreens` is complex symmetric (`Gᵀ = G`). -/
theorem retardedGreens_isSymm (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) :
    (retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E).IsSymm := by
  rw [retardedGreens_eq_inv_transportResolvent, Matrix.IsSymm, Matrix.transpose_nonsing_inv,
    (transportResolvent_isSymm N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ)).eq]

/-- Advanced Green's function matrix `G^a = (G^r)ᴴ`. -/
noncomputable def advancedGreens (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := (retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E)ᴴ

theorem advancedGreens_def (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) : advancedGreens N μ t₁ t₂
    Λ_L γ_L Λ_R γ_R E = (retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E)ᴴ := by rw [advancedGreens]

@[simp]
theorem advancedGreens_apply (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) (i j : Fin N) :
    advancedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E i j =
      star (retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E j i) := by
  rw [advancedGreens_def, Matrix.conjTranspose_apply]

/-- Landauer transmission probability `T(E) = Re Tr(Γ_L G^r Γ_R G^a)`. -/
noncomputable def transmissionProb (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) : ℝ :=
  (Matrix.trace (leftBroadening N Λ_L γ_L * retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E *
    rightBroadening N Λ_R γ_R * advancedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E)).re

theorem transmissionProb_def (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) :
    transmissionProb N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E =
      (Matrix.trace (leftBroadening N Λ_L γ_L * retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E *
        rightBroadening N Λ_R γ_R * advancedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E)).re := by
  rw [transmissionProb]

end ModelAndSelfEnergies

section ResolventProperties

private lemma neg_matrix_inv_eq {n : Type*} [Fintype n] [DecidableEq n] {α : Type*}
    [CommRing α] (A : Matrix n n α) : (-A)⁻¹ = -A⁻¹ := by
  by_cases hA : IsUnit A
  · exact Matrix.inv_eq_right_inv (by
      rw [neg_mul_neg, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)])
  · have hnA : ¬IsUnit (-A) := fun h ↦ hA (by simpa using h.neg)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hnA),
      Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hA),
      neg_zero]

private lemma isUnit_iff_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    [Field K] (M : Matrix n n K) : IsUnit M ↔ ∀ v : n → K, M *ᵥ v = 0 → v = 0 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  exact ⟨fun hinj v hv ↦ hinj (hv.trans (Matrix.mulVec_zero M).symm),
    fun hker v₁ v₂ hv ↦ sub_eq_zero.mp (hker (v₁ - v₂) (by rw [Matrix.mulVec_sub, hv, sub_self]))⟩

/-- With Hermitian lead couplings (`γ_L = γ_R = 0`), the resolvent is invertible at any non-real
complex energy `z`. -/
theorem isUnit_transportResolvent_zero_gamma (N : ℕ) (μ t₁ t₂ Λ_L Λ_R : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : IsUnit (transportResolvent N μ t₁ t₂ Λ_L 0 Λ_R 0 z) := by
  rw [transportResolvent_eq_neg_sub]
  exact ((transportCoupledMatrix_zero_gamma_isHermitian N μ t₁ t₂ Λ_L
    Λ_R).isUnit_sub_smul_one_of_im_ne_zero hz).neg

open scoped Matrix.Norms.L2Operator in
/-- Resolvent norm bound `‖(z • 1 - H - Λ)⁻¹‖ ≤ |Im z|⁻¹` for non-real `z` and Hermitian
couplings. -/
theorem l2_opNorm_inv_transportResolvent_zero_gamma_le (N : ℕ) (μ t₁ t₂ Λ_L Λ_R : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : ‖(transportResolvent N μ t₁ t₂ Λ_L 0 Λ_R 0 z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [transportResolvent_eq_neg_sub, neg_matrix_inv_eq, norm_neg]
  exact (transportCoupledMatrix_zero_gamma_isHermitian N μ t₁ t₂ Λ_L
    Λ_R).l2_opNorm_inv_sub_smul_one_le hz

/-- Conjugate-transpose symmetry of the zero-width resolvent via `TauCeti`. -/
theorem conjTranspose_inv_transportResolvent_zero_gamma (N : ℕ) (μ t₁ t₂ Λ_L Λ_R : ℝ) (z : ℂ) :
    (transportResolvent N μ t₁ t₂ Λ_L 0 Λ_R 0 z)⁻¹ᴴ =
      (transportResolvent N μ t₁ t₂ Λ_L 0 Λ_R 0 (starRingEnd ℂ z))⁻¹ := by
  rw [transportResolvent_eq_neg_sub, transportResolvent_eq_neg_sub, neg_matrix_inv_eq,
    neg_matrix_inv_eq, Matrix.conjTranspose_neg,
    (transportCoupledMatrix_zero_gamma_isHermitian N μ t₁ t₂ Λ_L
      Λ_R).conjTranspose_inv_sub_smul_one z]

private lemma diag_proj_im_sum {N : ℕ} (k : Fin N) (γ : ℝ) (v : Fin N → ℂ) :
    (∑ i : Fin N, star (v i) * ((Complex.I •
      Matrix.of fun a b : Fin N ↦ if a.1 = k.1 ∧ b.1 = k.1 then (γ : ℂ) else 0) *ᵥ v) i).im =
      γ * ‖v k‖ ^ 2 := by
  have hterm (i : Fin N) : star (v i) * ((Complex.I •
      Matrix.of fun a b : Fin N ↦ if a.1 = k.1 ∧ b.1 = k.1 then (γ : ℂ) else 0) *ᵥ v) i =
      if i = k then Complex.I * (γ : ℂ) * ((‖v k‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum]
    by_cases hi : i = k
    · subst hi; rw [Finset.sum_eq_single i]
      · simp only [Matrix.of_apply, and_self, ↓reduceIte]
        calc star (v i) * (Complex.I * ((γ : ℂ) * v i))
            = Complex.I * γ * (star (v i) * v i) := by ring
          _ = Complex.I * γ * ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      · intro b _ hb; simp [Fin.val_ne_of_ne hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hi, Fin.val_ne_of_ne hi]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- In the upper half-plane `0 < Im z` with `0 ≤ γ_L, γ_R`, the full non-Hermitian resolvent
`z • 1 - H - Σ^r_L - Σ^r_R` is invertible. -/
theorem isUnit_transportResolvent_of_im_pos (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ)
    {z : ℂ} (hz : 0 < z.im) (hγL : 0 ≤ γ_L) (hγR : 0 ≤ γ_R) :
    IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z) := by
  rw [isUnit_iff_mulVec_eq_zero]; intro v hv
  rcases eq_or_ne N 0 with rfl | hN0
  · ext i; exact i.elim0
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  let i₀ : Fin N := ⟨0, hN⟩; let j₀ : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  let H₀ := transportCoupledMatrix N μ t₁ t₂ Λ_L 0 Λ_R 0
  have hH₀ : H₀.IsHermitian := transportCoupledMatrix_zero_gamma_isHermitian N μ t₁ t₂ Λ_L Λ_R
  let P_L : Matrix (Fin N) (Fin N) ℂ :=
    Complex.I • Matrix.of fun a b : Fin N ↦ if a.1 = i₀.1 ∧ b.1 = i₀.1 then (γ_L : ℂ) else 0
  let P_R : Matrix (Fin N) (Fin N) ℂ :=
    Complex.I • Matrix.of fun a b : Fin N ↦ if a.1 = j₀.1 ∧ b.1 = j₀.1 then (γ_R : ℂ) else 0
  have hdecomp : transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z =
      z • (1 : Matrix (Fin N) (Fin N) ℂ) - H₀ + P_L + P_R := by
    ext i j; simp only [transportResolvent_def, H₀, P_L, P_R, transportCoupledMatrix_def,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      leftSelfEnergy_apply, rightSelfEnergy_apply, Complex.ofReal_zero, mul_zero, sub_zero, i₀,
      j₀, show ∀ k : Fin N, k.1 + 1 = N ↔ k.1 = N - 1 from fun k ↦ by omega]
    split_ifs <;> ring
  have hH₀_im : (∑ i : Fin N, star (v i) * (H₀ *ᵥ v) i).im = 0 := by
    have hconj : star (∑ i : Fin N, star (v i) * (H₀ *ᵥ v) i) =
        ∑ i : Fin N, star (v i) * (H₀ *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : star (H₀ i j) = H₀ j i := congr_fun (congr_fun hH₀.eq j) i; rw [hij]; ring
    have him := congrArg Complex.im hconj
    have him' : (star (∑ i : Fin N, star (v i) * (H₀ *ᵥ v) i)).im =
        -(∑ i : Fin N, star (v i) * (H₀ *ᵥ v) i).im := Complex.conj_im _
    linarith
  have hz_im : (∑ i : Fin N, star (v i) * ((z • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ v) i).im =
      z.im * ∑ i : Fin N, ‖v i‖ ^ 2 := by
    have heq : (∑ i : Fin N, star (v i) * ((z • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ v) i) =
        z * ∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [heq, Complex.mul_im, Complex.re_sum, Complex.im_sum]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Finset.sum_const_zero, mul_zero, zero_add]
  have him0 : (∑ i : Fin N, star (v i) *
      (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z *ᵥ v) i).im = 0 := by simp [hv]
  rw [hdecomp] at him0
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Complex.add_im, Complex.sub_im] at him0
  rw [hz_im, hH₀_im, diag_proj_im_sum i₀ γ_L v, diag_proj_im_sum j₀ γ_R v, sub_zero] at him0
  have hL0 : 0 ≤ γ_L * ‖v i₀‖ ^ 2 := by positivity
  have hR0 : 0 ≤ γ_R * ‖v j₀‖ ^ 2 := by positivity
  have hnorm0 : ∑ i : Fin N, ‖v i‖ ^ 2 = 0 := (mul_eq_zero.mp (le_antisymm (by linarith)
    (mul_nonneg hz.le (Finset.sum_nonneg fun _ _ ↦ by positivity)))).resolve_left hz.ne'
  ext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hnorm0 i (Finset.mem_univ i)))

/-- Dyson / first resolvent identity relating the coupled resolvent to the zero-width Hermitian
resolvent via `TauCeti.Analysis.Matrix.Resolvent.Basic`. -/
theorem transportResolvent_dyson_eq (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ) {z w : ℂ}
    (hz : IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z))
    (hw : IsUnit (transportResolvent N μ t₁ t₂ Λ_L 0 Λ_R 0 w)) :
    (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z)⁻¹ -
        (transportResolvent N μ t₁ t₂ Λ_L 0 Λ_R 0 w)⁻¹ =
      (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z)⁻¹ *
        ((w - z) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          (leftSelfEnergy N Λ_L γ_L - leftSelfEnergy N Λ_L 0) +
          (rightSelfEnergy N Λ_R γ_R - rightSelfEnergy N Λ_R 0)) *
        (transportResolvent N μ t₁ t₂ Λ_L 0 Λ_R 0 w)⁻¹ := by
  let A := transportCoupledMatrix N μ t₁ t₂ Λ_L γ_L Λ_R γ_R
  let B := transportCoupledMatrix N μ t₁ t₂ Λ_L 0 Λ_R 0
  have hA : IsUnit (A - z • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    simpa using (show IsUnit (-(A - z • 1)) by
      simpa [A, transportResolvent_eq_neg_sub] using hz).neg
  have hB : IsUnit (B - w • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    simpa using (show IsUnit (-(B - w • 1)) by
      simpa [B, transportResolvent_eq_neg_sub] using hw).neg
  have hres := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one (iff_of_true hA hB)
  have hdiff : B - A + (z - w) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      -((w - z) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (leftSelfEnergy N Λ_L γ_L - leftSelfEnergy N Λ_L 0) +
        (rightSelfEnergy N Λ_R γ_R - rightSelfEnergy N Λ_R 0)) := by
    ext i j; simp only [A, B, transportCoupledMatrix_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [transportResolvent_eq_neg_sub, transportResolvent_eq_neg_sub, neg_matrix_inv_eq,
    neg_matrix_inv_eq]
  calc -((A - z • 1)⁻¹) - -((B - w • 1)⁻¹) = -((A - z • 1)⁻¹ - (B - w • 1)⁻¹) := by abel
    _ = -((A - z • 1)⁻¹ * (B - A + (z - w) • 1) * (B - w • 1)⁻¹) := by rw [hres]
    _ = -((A - z • 1)⁻¹) * ((w - z) • 1 + (leftSelfEnergy N Λ_L γ_L - leftSelfEnergy N Λ_L 0) +
          (rightSelfEnergy N Λ_R γ_R - rightSelfEnergy N Λ_R 0)) * -((B - w • 1)⁻¹) := by
        rw [hdiff]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- Right-inverse identity `transportResolvent * retardedGreens = 1` when invertible. -/
theorem transportResolvent_mul_retardedGreens (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ)
    (hunit : IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ))) :
    transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ) *
      retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E = 1 := by
  rw [retardedGreens_eq_inv_transportResolvent]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- Each column `i` of `retardedGreens` satisfies `(E • 1 - H - Σ^r_L - Σ^r_R) v_i = e_i`. -/
theorem transportResolvent_mulVec_col_retardedGreens (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ)
    (hunit : IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ))) (i : Fin N) :
    transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ) *ᵥ
        (fun k ↦ retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E k i) = Pi.single i 1 := by
  ext k
  simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm]
    using congr_fun (congr_fun
      (transportResolvent_mul_retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E hunit) k) i

end ResolventProperties

section TransmissionTrace

/-- Broadening-trace identity `Tr(Γ_L G Γ_R Gᴴ) = 4 γ_L γ_R ‖G_{0, N - 1}‖²` for `N ≥ 1`. -/
theorem trace_leftBroadening_mul_rightBroadening_conjTranspose {N : ℕ} (hN : 0 < N)
    (Λ_L γ_L Λ_R γ_R : ℝ) (G : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (leftBroadening N Λ_L γ_L * G * rightBroadening N Λ_R γ_R * Gᴴ) =
      ((4 * γ_L * γ_R * ‖G ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩‖ ^ 2 : ℝ) : ℂ) := by
  let i₀ : Fin N := ⟨0, hN⟩; let j₀ : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hL (i k : Fin N) : (leftBroadening N Λ_L γ_L * G) i k =
      if i = i₀ then (2 * γ_L : ℂ) * G i₀ k else 0 := by
    rw [Matrix.mul_apply]; by_cases hi : i = i₀
    · subst hi; rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro m _ hm; simp [show m.1 ≠ 0 from fun e ↦ hm (Fin.ext e)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hi, show i.1 ≠ 0 from fun e ↦ hi (Fin.ext e)]
  have hR (k i : Fin N) : (rightBroadening N Λ_R γ_R * Gᴴ) k i =
      if k = j₀ then (2 * γ_R : ℂ) * star (G i j₀) else 0 := by
    rw [Matrix.mul_apply]; by_cases hk : k = j₀
    · subst hk; rw [Finset.sum_eq_single j₀]
      · simp [j₀, show N - 1 + 1 = N by omega]
      · intro m _ hm
        simp [show ¬(j₀.1 + 1 = N ∧ m.1 + 1 = N) from fun ⟨_, e⟩ ↦
          hm (Fin.ext (by dsimp [j₀]; omega))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hk, show k.1 + 1 ≠ N from fun e ↦ hk (Fin.ext (by dsimp [j₀]; omega))]
  have hdiag (i : Fin N) : ((leftBroadening N Λ_L γ_L * G) * (rightBroadening N Λ_R γ_R * Gᴴ)) i i
      = if i = i₀ then ((4 * γ_L * γ_R * ‖G i₀ j₀‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rw [Matrix.mul_apply]; simp_rw [hL, hR]; by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      calc (2 * (γ_L : ℂ)) * G i₀ j₀ * ((2 * (γ_R : ℂ)) * star (G i₀ j₀))
          = 4 * (γ_L : ℂ) * (γ_R : ℂ) * (G i₀ j₀ * star (G i₀ j₀)) := by ring
        _ = ((4 * γ_L * γ_R * ‖G i₀ j₀‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]; push_cast; ring
    · simp [hi]
  rw [Matrix.mul_assoc (leftBroadening N Λ_L γ_L * G) (rightBroadening N Λ_R γ_R) Gᴴ,
    Matrix.trace]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

/-- Exact transmission probability formula `T(E) = 4 γ_L γ_R ‖G^r_{0, N - 1}‖²` for `N ≥ 1`. -/
theorem transmissionProb_eq_four_mul {N : ℕ} (hN : 0 < N) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ) :
    transmissionProb N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E = 4 * γ_L * γ_R *
      ‖retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩‖ ^
        2 := by
  rw [transmissionProb_def, advancedGreens_def,
    trace_leftBroadening_mul_rightBroadening_conjTranspose hN, Complex.ofReal_re]

/-- Nonnegativity of `transmissionProb` whenever `0 ≤ γ_L * γ_R`. -/
theorem transmissionProb_nonneg (N : ℕ) (μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ)
    (hγ : 0 ≤ γ_L * γ_R) : 0 ≤ transmissionProb N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [transmissionProb_def, Matrix.trace]
  · rw [transmissionProb_eq_four_mul (Nat.pos_of_ne_zero hN)]
    have h4 : 0 ≤ 4 * γ_L * γ_R := by nlinarith
    positivity

end TransmissionTrace

section TetranacciBridge

private lemma sum_fin_cond {M : Type*} [AddCommMonoid M] {N : ℕ} (p : Prop) [Decidable p]
    (m : ℕ) (hm : p → m < N) (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ k : Fin N, P k ↔ p ∧ k.1 = m) (f : Fin N → M) :
    (∑ k : Fin N, if P k then f k else 0) = if h : p then f ⟨m, hm h⟩ else 0 := by
  split_ifs with hp
  · rw [Finset.sum_eq_single ⟨m, hm hp⟩]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hP ⟨m, hm hp⟩).mpr ⟨hp, rfl⟩) h]
    · intro k _ hk; simp [(hP k).not.mpr fun ⟨_, e⟩ ↦ hk (Fin.ext e)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [(hP k).not.mpr fun ⟨h, _⟩ ↦ hp h]

private lemma boundaryPerturbedToeplitz_mulVec_vec_apply {R : Type*} [CommRing R] (N : ℕ)
    (a b c α β : R) (v : Fin N → R) (i : Fin N) :
    (boundaryPerturbedToeplitz N a b c α β *ᵥ v) i =
      (if h : 2 ≤ i.1 then a * v ⟨i.1 - 2, by omega⟩ else 0) +
      (if h : 1 ≤ i.1 then b * v ⟨i.1 - 1, by omega⟩ else 0) + c * v i +
      (if h : i.1 + 1 < N then b * v ⟨i.1 + 1, h⟩ else 0) +
      (if h : i.1 + 2 < N then a * v ⟨i.1 + 2, h⟩ else 0) -
      (if i.1 = 0 then α * v ⟨0, i.pos⟩ else 0) -
      (if i.1 + 1 = N then β * v ⟨N - 1, Nat.sub_lt i.pos Nat.one_pos⟩ else 0) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [boundaryPerturbedToeplitz_apply, bandedToeplitz2_apply, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [show (∑ k : Fin N, if i = k then c * v k else 0) = c * v i by simp,
    sum_fin_cond (i.1 + 1 < N) (i.1 + 1) id _ (fun k ↦ by constructor <;> omega) (fun k ↦ b * v k),
    sum_fin_cond (1 ≤ i.1) (i.1 - 1) (by omega) _ (fun k ↦ by constructor <;> omega)
      (fun k ↦ b * v k),
    sum_fin_cond (i.1 + 2 < N) (i.1 + 2) id _ (fun k ↦ by constructor <;> omega) (fun k ↦ a * v k),
    sum_fin_cond (2 ≤ i.1) (i.1 - 2) (by omega) _ (fun k ↦ by constructor <;> omega)
      (fun k ↦ a * v k),
    sum_fin_cond (i.1 = 0) 0 (fun _ ↦ i.pos) _ (fun k ↦ by simp) (fun k ↦ α * v k),
    sum_fin_cond (i.1 + 1 = N) (N - 1) (fun _ ↦ Nat.sub_lt i.pos Nat.one_pos) _
      (fun k ↦ by constructor <;> omega) (fun k ↦ β * v k)]
  split_ifs <;> ring

private lemma boundaryPerturbedToeplitz_mulVec_apply {R : Type*} [CommRing R] (N : ℕ)
    (a b c α β : R) (ξ : ℤ → R) (h0 : ξ 0 = 0) (hL : a * ξ (-1) = -α * ξ 1) (i : Fin N) :
    (boundaryPerturbedToeplitz N a b c α β *ᵥ (fun k : Fin N ↦ ξ ((k.1 : ℤ) + 1))) i =
      a * ξ ((i.1 : ℤ) - 1) + b * ξ (i.1 : ℤ) + c * ξ ((i.1 : ℤ) + 1) +
        (if i.1 + 1 = N then 0 else b * ξ ((i.1 : ℤ) + 2)) +
        (if i.1 + 2 < N then a * ξ ((i.1 : ℤ) + 3)
         else if i.1 + 1 = N then -(β * ξ (N : ℤ)) else 0) := by
  rw [boundaryPerturbedToeplitz_mulVec_vec_apply]
  have t1m : (if h : 1 ≤ i.1 then b * ξ (((i.1 - 1 : ℕ) : ℤ) + 1) else 0) = b * ξ (i.1 : ℤ) := by
    split_ifs with h
    · rw [show ((i.1 - 1 : ℕ) : ℤ) + 1 = (i.1 : ℤ) by omega]
    · simp [show i.1 = 0 by omega, h0]
  have t1p : (if h : i.1 + 1 < N then b * ξ (((i.1 + 1 : ℕ) : ℤ) + 1) else 0) =
      if i.1 + 1 = N then 0 else b * ξ ((i.1 : ℤ) + 2) := by
    split_ifs with h1 h2 <;> try (exfalso; omega)
    · rw [show ((i.1 + 1 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 2 by omega]
    · rfl
  have t2L : (if h : 2 ≤ i.1 then a * ξ (((i.1 - 2 : ℕ) : ℤ) + 1) else 0) -
      (if i.1 = 0 then α * ξ ((0 : ℤ) + 1) else 0) = a * ξ ((i.1 : ℤ) - 1) := by
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ 2 ≤ i.1) with h0' | h1' | hi
    · simp [h0', show (0 : ℤ) - 1 = -1 from rfl, hL]
    · simp [h1', h0]
    · simp only [hi, show i.1 ≠ 0 by omega, ↓reduceDIte, ↓reduceIte, sub_zero]
      rw [show ((i.1 - 2 : ℕ) : ℤ) + 1 = (i.1 : ℤ) - 1 by omega]
  have t2R : (if h : i.1 + 2 < N then a * ξ (((i.1 + 2 : ℕ) : ℤ) + 1) else 0) -
      (if i.1 + 1 = N then β * ξ (((N - 1 : ℕ) : ℤ) + 1) else 0) =
      if i.1 + 2 < N then a * ξ ((i.1 : ℤ) + 3)
      else if i.1 + 1 = N then -(β * ξ (N : ℤ)) else 0 := by
    split_ifs with hlt hN <;> try (exfalso; omega)
    · rw [show ((i.1 + 2 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 3 by omega, sub_zero]
    · rw [show ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) by omega, zero_sub]
    · ring
  linear_combination t1m + t1p + t2L + t2R

private lemma row_eq_zero_of_tetranacci {K : Type*} [Field K] {a b c : K} (ha : a ≠ 0)
    {ξ : ℤ → K} (hrec : IsSymTetranacci (-c / a) (-b / a) ξ) (j : ℤ) :
    a * ξ (j - 2) + b * ξ (j - 1) + c * ξ j + b * ξ (j + 1) + a * ξ (j + 2) = 0 := by
  have h := congrArg (a * ·) ((isSymTetranacci_iff (-c / a) (-b / a) ξ).mp hrec j)
  field_simp [ha] at h; linear_combination h

/-- Exact equivalence between solutions of the inhomogeneous last-column equation
`(z • 1 - H - Σ^r_L - Σ^r_R) v = w_R • e_N` (for `N ≥ 1`, `t₂ ≠ 0`) and two-sided symmetric
Tetranacci sequences satisfying the four boundary conditions. -/
theorem transportResolvent_mulVec_single_last_iff {N : ℕ} (hN : 0 < N)
    {μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ} (ht₂ : t₂ ≠ 0) (z wR : ℂ) (v : Fin N → ℂ) :
    transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z *ᵥ v =
        Pi.single ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ wR ↔
      ∃ σ : ℤ → ℂ, IsSymTetranacci (-(z + (μ : ℂ)) / (t₂ : ℂ)) (-(t₁ : ℂ) / (t₂ : ℂ)) σ ∧
        (∀ i : Fin N, σ ((i.1 : ℤ) + 1) = v i) ∧ σ 0 = 0 ∧ σ ((N : ℤ) + 1) = 0 ∧
        (Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) * σ 1 - (t₂ : ℂ) * σ (-1) = 0 ∧
        (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * σ (N : ℤ) - (t₂ : ℂ) * σ ((N : ℤ) + 2) = wR := by
  have ha : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂
  rw [transportResolvent_eq_boundaryPerturbedToeplitz]
  constructor
  · intro hv
    let g1 : ℂ := v ⟨0, hN⟩
    let gNeg1 : ℂ := (-((Λ_L : ℂ) - Complex.I * (γ_L : ℂ)) / (t₂ : ℂ)) * g1
    let gNeg2 : ℂ := if hN2 : 1 < N then (-(t₁ : ℂ) / (t₂ : ℂ)) * (g1 + gNeg1) - v ⟨1, hN2⟩
      else (-(t₁ : ℂ) / (t₂ : ℂ)) * (g1 + gNeg1)
    let σ : ℤ → ℂ := symTetranacci (-(z + (μ : ℂ)) / (t₂ : ℂ)) (-(t₁ : ℂ) / (t₂ : ℂ))
      gNeg2 gNeg1 0 g1
    have hσ_rec := symTetranacci_isSymTetranacci (-(z + (μ : ℂ)) / (t₂ : ℂ))
      (-(t₁ : ℂ) / (t₂ : ℂ)) gNeg2 gNeg1 0 g1
    have hσ0 : σ 0 = 0 := symTetranacci_zero _ _ _ _ _ _
    have hσ1 : σ 1 = g1 := symTetranacci_one _ _ _ _ _ _
    have hσm1 : σ (-1) = gNeg1 := symTetranacci_neg_one _ _ _ _ _ _
    have hσ2 : σ 2 = -gNeg2 + (-(t₁ : ℂ) / (t₂ : ℂ)) * gNeg1 +
        (-(z + (μ : ℂ)) / (t₂ : ℂ)) * 0 + (-(t₁ : ℂ) / (t₂ : ℂ)) * g1 :=
      symTetranacci_two _ _ _ _ _ _
    have hL' : (t₂ : ℂ) * σ (-1) = -((Λ_L : ℂ) - Complex.I * (γ_L : ℂ)) * σ 1 := by
      rw [hσm1, hσ1]; dsimp [gNeg1]; rw [← mul_assoc, mul_div_cancel₀ _ ha]
    have hL : (Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) * σ 1 - (t₂ : ℂ) * σ (-1) = 0 := by
      linear_combination -hL'
    have hrow_step (j : ℤ) : (t₂ : ℂ) * σ (j - 1) + (t₁ : ℂ) * σ j + (z + (μ : ℂ)) * σ (j + 1) +
        (t₁ : ℂ) * σ (j + 2) + (t₂ : ℂ) * σ (j + 3) = 0 := by
      simpa only [show j + 1 - 2 = j - 1 by ring, show j + 1 - 1 = j by ring,
        show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] using
        row_eq_zero_of_tetranacci ha (c := z + (μ : ℂ)) (b := (t₁ : ℂ)) hσ_rec (j + 1)
    have hvals : ∀ k : ℕ, (hk : k < N) → σ ((k : ℤ) + 1) = v ⟨k, hk⟩ := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk; rcases k with _ | _ | k
        · simpa using hσ1
        · rw [show ((1 : ℕ) : ℤ) + 1 = 2 from rfl, hσ2]; dsimp [gNeg2]
          simp only [hk, ↓reduceDIte]; ring
        · have hrow := congr_fun hv ⟨k, by omega⟩
          have hne : (⟨k, by omega⟩ : Fin N) ≠ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
            fun e ↦ by have hv' := congrArg Fin.val e; dsimp at hv'; omega
          rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            boundaryPerturbedToeplitz_mulVec_vec_apply] at hrow
          simp only [show k + 1 < N by omega, show k + 2 < N by omega,
            show k + 1 ≠ N by omega, ↓reduceDIte, ↓reduceIte, sub_zero] at hrow
          have hk0 : v ⟨k, by omega⟩ = σ ((k : ℤ) + 1) := (ih k (by omega) (by omega)).symm
          have hk1 : v ⟨k + 1, by omega⟩ = σ ((k : ℤ) + 2) :=
            (ih (k + 1) (by omega) (by omega)).symm.trans (congrArg σ (by push_cast; ring))
          have hLrow : (if h : 2 ≤ k then (t₂ : ℂ) * v ⟨k - 2, by omega⟩ else 0) -
              (if k = 0 then ((Λ_L : ℂ) - Complex.I * (γ_L : ℂ)) * v ⟨0, by omega⟩ else 0) =
              (t₂ : ℂ) * σ ((k : ℤ) - 1) := by
            rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h2
            · simp [show (0 : ℤ) - 1 = -1 from rfl, hL', hσ1, g1]; ring
            · simp [hσ0]
            · simp only [h2, show k ≠ 0 by omega, ↓reduceDIte, ↓reduceIte, sub_zero]
              rw [← ih (k - 2) (by omega) (by omega)]; exact congrArg ((t₂ : ℂ) * σ ·) (by omega)
          have h1mrow : (if h : 1 ≤ k then (t₁ : ℂ) * v ⟨k - 1, by omega⟩ else 0) =
              (t₁ : ℂ) * σ (k : ℤ) := by
            split_ifs with h1
            · rw [← ih (k - 1) (by omega) (by omega)]; exact congrArg ((t₁ : ℂ) * σ ·) (by omega)
            · simp [show k = 0 by omega, hσ0]
          have hs := hrow_step (k : ℤ); rw [← hk0, ← hk1, ← hLrow, ← h1mrow] at hs
          have hmul : (t₂ : ℂ) * (v ⟨k + 2, hk⟩ - σ (((k + 2 : ℕ) : ℤ) + 1)) = 0 := by
            rw [← show (k : ℤ) + 3 = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring]
            linear_combination hrow - hs
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)).symm
    have hv_all (i : Fin N) : σ ((i.1 : ℤ) + 1) = v i := hvals i.1 i.isLt
    have hvec : (fun m : Fin N ↦ σ ((m.1 : ℤ) + 1)) = v := funext hv_all
    have hN1 : σ ((N : ℤ) + 1) = 0 := by
      rcases eq_or_ne N 1 with rfl | hNne1
      · rw [show ((1 : ℕ) : ℤ) + 1 = 2 from rfl, hσ2]; dsimp [gNeg2, gNeg1]; ring
      · have hrow := congr_fun hv ⟨N - 2, by omega⟩
        have hne : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
          fun e ↦ by have hv' := congrArg Fin.val e; dsimp at hv'; omega
        rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← hvec,
          boundaryPerturbedToeplitz_mulVec_apply _ _ _ _ _ _ σ hσ0 hL'] at hrow
        simp only [show ¬(N - 2 + 2 < N) by omega, show N - 2 + 1 ≠ N by omega, ↓reduceIte]
          at hrow
        have ha0 : (t₂ : ℂ) * σ ((N : ℤ) + 1) = 0 := by
          rw [← show (((N - 2 : ℕ) : ℤ) + 3) = (N : ℤ) + 1 by omega]
          linear_combination hrow_step ((N - 2 : ℕ) : ℤ) - hrow
        exact (mul_eq_zero.mp ha0).resolve_left ha
    have hR : (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * σ (N : ℤ) -
        (t₂ : ℂ) * σ ((N : ℤ) + 2) = wR := by
      have hrow := congr_fun hv ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      rw [Pi.single_eq_same, ← hvec,
        boundaryPerturbedToeplitz_mulVec_apply _ _ _ _ _ _ σ hσ0 hL'] at hrow
      simp only [show ¬(N - 1 + 2 < N) by omega, show N - 1 + 1 = N by omega, ↓reduceIte]
        at hrow
      have hstep := hrow_step ((N - 1 : ℕ) : ℤ)
      rw [show ((N - 1 : ℕ) : ℤ) + 2 = (N : ℤ) + 1 by omega, hN1, mul_zero,
        show ((N - 1 : ℕ) : ℤ) + 3 = (N : ℤ) + 2 by omega] at hstep
      linear_combination hrow - hstep
    exact ⟨σ, hσ_rec, hv_all, hσ0, hN1, hL, hR⟩
  · rintro ⟨σ, hrec, hv, h0, hN1, hL, hR⟩
    have hL' : (t₂ : ℂ) * σ (-1) = -((Λ_L : ℂ) - Complex.I * (γ_L : ℂ)) * σ 1 := by
      linear_combination -hL
    ext i
    rw [show v = fun k : Fin N ↦ σ ((k.1 : ℤ) + 1) from funext fun k ↦ (hv k).symm,
      boundaryPerturbedToeplitz_mulVec_apply _ _ _ _ _ _ σ h0 hL' i, Pi.single_apply]
    have hstep' : (t₂ : ℂ) * σ ((i.1 : ℤ) - 1) + (t₁ : ℂ) * σ (i.1 : ℤ) +
        (z + (μ : ℂ)) * σ ((i.1 : ℤ) + 1) + (t₁ : ℂ) * σ ((i.1 : ℤ) + 2) +
        (t₂ : ℂ) * σ ((i.1 : ℤ) + 3) = 0 := by
      simpa only [show (i.1 : ℤ) + 1 - 2 = (i.1 : ℤ) - 1 by ring,
        show (i.1 : ℤ) + 1 - 1 = (i.1 : ℤ) by ring, show (i.1 : ℤ) + 1 + 1 = (i.1 : ℤ) + 2 by ring,
        show (i.1 : ℤ) + 1 + 2 = (i.1 : ℤ) + 3 by ring] using
        row_eq_zero_of_tetranacci ha (c := z + (μ : ℂ)) (b := (t₁ : ℂ)) hrec ((i.1 : ℤ) + 1)
    by_cases h1 : i.1 + 1 = N
    · have hiN : i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hiN hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
      rw [show (i.1 : ℤ) + 2 = (N : ℤ) + 1 by omega, hN1, mul_zero,
        show (i.1 : ℤ) + 3 = (N : ℤ) + 2 by omega] at hstep'
      linear_combination hstep' + hR
    · have hneN : i ≠ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := fun e ↦
        h1 (by have hv' := congrArg Fin.val e; dsimp at hv'; omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneN), ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      split_ifs with hlt
      · linear_combination hstep'
      · rw [show (i.1 : ℤ) + 3 = (N : ℤ) + 1 by omega, hN1, mul_zero] at hstep'
        linear_combination hstep'

/-- Uniqueness of the two-sided Tetranacci extension of `v : Fin N → ℂ` (`N ≥ 1`, `t₂ ≠ 0`). -/
theorem transportTetranacci_unique {N : ℕ} (hN : 0 < N) {μ t₁ t₂ Λ_L γ_L : ℝ} (ht₂ : t₂ ≠ 0)
    (z : ℂ) (v : Fin N → ℂ) {σ₁ σ₂ : ℤ → ℂ}
    (hrec₁ : IsSymTetranacci (-(z + (μ : ℂ)) / (t₂ : ℂ)) (-(t₁ : ℂ) / (t₂ : ℂ)) σ₁)
    (hrec₂ : IsSymTetranacci (-(z + (μ : ℂ)) / (t₂ : ℂ)) (-(t₁ : ℂ) / (t₂ : ℂ)) σ₂)
    (hv₁ : ∀ i : Fin N, σ₁ ((i.1 : ℤ) + 1) = v i)
    (hv₂ : ∀ i : Fin N, σ₂ ((i.1 : ℤ) + 1) = v i)
    (h0₁ : σ₁ 0 = 0) (h0₂ : σ₂ 0 = 0)
    (hN₁ : σ₁ ((N : ℤ) + 1) = 0) (hN₂ : σ₂ ((N : ℤ) + 1) = 0)
    (hL₁ : (Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) * σ₁ 1 - (t₂ : ℂ) * σ₁ (-1) = 0)
    (hL₂ : (Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) * σ₂ 1 - (t₂ : ℂ) * σ₂ (-1) = 0) :
    ∀ j : ℤ, σ₁ j = σ₂ j := by
  have h1 : σ₁ 1 = σ₂ 1 := by
    have a1 := hv₁ ⟨0, hN⟩; have a2 := hv₂ ⟨0, hN⟩
    simp only [Nat.cast_zero, zero_add] at a1 a2; exact a1.trans a2.symm
  have hm1 : σ₁ (-1) = σ₂ (-1) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht₂)
    rw [← sub_eq_zero]; linear_combination -hL₁ + hL₂ + (Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) * h1
  have h2 : σ₁ 2 = σ₂ 2 := by
    rcases lt_or_ge 1 N with hN2 | hN1_le
    · have a1 := hv₁ ⟨1, hN2⟩; have a2 := hv₂ ⟨1, hN2⟩
      simp only [Nat.cast_one, one_add_one_eq_two] at a1 a2; exact a1.trans a2.symm
    · have hNeq1 : N = 1 := by omega
      subst hNeq1; simpa using hN₁.trans hN₂.symm
  refine hrec₁.eq_of_eq_four_consec hrec₂ (-1) fun k ↦ ?_
  fin_cases k <;> simp [hm1, h0₁, h0₂, h1, h2]

/-- Existence and uniqueness of the two-sided Tetranacci sequence representing the last column of
`retardedGreens`. -/
theorem existsUnique_tetranacci_of_retardedGreens {N : ℕ} (hN : 0 < N)
    {μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ} (ht₂ : t₂ ≠ 0)
    (hunit : IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ))) :
    ∃! σ : ℤ → ℂ, IsSymTetranacci (-((E : ℂ) + (μ : ℂ)) / (t₂ : ℂ)) (-(t₁ : ℂ) / (t₂ : ℂ)) σ ∧
      (∀ i : Fin N, σ ((i.1 : ℤ) + 1) =
        retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E i ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) ∧
      σ 0 = 0 ∧ σ ((N : ℤ) + 1) = 0 ∧
      (Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) * σ 1 - (t₂ : ℂ) * σ (-1) = 0 ∧
      (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * σ (N : ℤ) - (t₂ : ℂ) * σ ((N : ℤ) + 2) = 1 := by
  let v : Fin N → ℂ :=
    fun i ↦ retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E i ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hcol := transportResolvent_mulVec_col_retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E hunit
    ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  obtain ⟨σ, hrec, hv, h0, hN1, hL, hR⟩ :=
    (transportResolvent_mulVec_single_last_iff hN ht₂ (E : ℂ) 1 v).mp hcol
  exact ⟨σ, ⟨hrec, hv, h0, hN1, hL, hR⟩, fun σ' ⟨hrec', hv', h0', hN1', hL', _⟩ ↦ funext fun j ↦
    transportTetranacci_unique hN ht₂ (E : ℂ) v hrec' hrec hv' hv h0' h0 hN1' hN1 hL' hL j⟩

end TetranacciBridge

section BoundarySystemAndClosedForm

/-- Expansion of a symmetric Tetranacci sequence satisfying the zero and left-lead boundary
conditions in terms of `basicTetranacci` and initial values `σ(-2)` and `σ(1)`. -/
theorem eq_sum_basicTetranacci_of_left_boundary {K : Type*} [Field K] {ζ η cL t₂ : K}
    (ht₂ : t₂ ≠ 0) {σ : ℤ → K} (hσ : IsSymTetranacci ζ η σ) (h0 : σ 0 = 0)
    (hL : cL * σ 1 - t₂ * σ (-1) = 0) (j : ℤ) :
    σ j = σ (-2) * basicTetranacci ζ η (-2) j +
      σ 1 * (basicTetranacci ζ η 1 j + (cL / t₂) * basicTetranacci ζ η (-1) j) := by
  have hm1 : σ (-1) = (cL / t₂) * σ 1 := mul_left_cancel₀ ht₂ (by
    calc t₂ * σ (-1) = cL * σ 1 := by linear_combination -hL
      _ = t₂ * ((cL / t₂) * σ 1) := by field_simp [ht₂])
  rw [hσ.eq_sum_basicTetranacci j, h0, hm1, zero_mul, add_zero]; ring

/-- Any linear combination `gNeg2 * T_{-2} + g1 * (T_1 + (cL / t₂) * T_{-1})` satisfies
`IsSymTetranacci`, takes initial values `gNeg2` and `g1`, vanishes at `0`, and satisfies the left
lead boundary condition. -/
theorem transportAnsatz_spec {K : Type*} [Field K] (ζ η cL t₂ gNeg2 g1 : K) (ht₂ : t₂ ≠ 0) :
    let σ : ℤ → K := fun j ↦ gNeg2 * basicTetranacci ζ η (-2) j +
      g1 * (basicTetranacci ζ η 1 j + (cL / t₂) * basicTetranacci ζ η (-1) j)
    IsSymTetranacci ζ η σ ∧ σ (-2) = gNeg2 ∧ σ 1 = g1 ∧ σ 0 = 0 ∧
      cL * σ 1 - t₂ * σ (-1) = 0 := by
  intro σ
  have hcomb := ((basicTetranacci_isSymTetranacci ζ η (-2)).smul gNeg2).add
    (((basicTetranacci_isSymTetranacci ζ η 1).add
      ((basicTetranacci_isSymTetranacci ζ η (-1)).smul (cL / t₂))).smul g1)
  have hrec : IsSymTetranacci ζ η σ := (isSymTetranacci_iff ζ η σ).mpr fun k ↦ by
    have hk := (isSymTetranacci_iff ζ η _).mp hcomb k
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; dsimp only [σ]
    linear_combination hk
  have hm2 : σ (-2) = gNeg2 := by simp [σ]
  have h1 : σ 1 = g1 := by simp [σ]
  have h0 : σ 0 = 0 := by simp [σ]
  have hL : cL * σ 1 - t₂ * σ (-1) = 0 := by
    have hm1 : σ (-1) = g1 * (cL / t₂) := by simp [σ]
    rw [h1, hm1]
    calc cL * g1 - t₂ * (g1 * (cL / t₂)) = g1 * (cL - cL * (t₂ / t₂)) := by ring
      _ = 0 := by rw [div_self ht₂]; ring
  exact ⟨hrec, hm2, h1, h0, hL⟩

/-- First coefficient `a = T_{-2}(N + 1)` of the `2 × 2` boundary system. -/
def transportCoeffA (N : ℕ) (ζ η : ℂ) : ℂ := basicTetranacci ζ η (-2) ((N : ℤ) + 1)

theorem transportCoeffA_def (N : ℕ) (ζ η : ℂ) :
    transportCoeffA N ζ η = basicTetranacci ζ η (-2) ((N : ℤ) + 1) := by rw [transportCoeffA]

/-- Second coefficient `b = T_1(N + 1) + ((i γ_L - Λ_L) / t₂) T_{-1}(N + 1)` of the `2 × 2`
boundary system. -/
noncomputable def transportCoeffB (N : ℕ) (ζ η : ℂ) (Λ_L γ_L t₂ : ℝ) : ℂ :=
  basicTetranacci ζ η 1 ((N : ℤ) + 1) +
    ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) * basicTetranacci ζ η (-1) ((N : ℤ) + 1)

theorem transportCoeffB_def (N : ℕ) (ζ η : ℂ) (Λ_L γ_L t₂ : ℝ) :
    transportCoeffB N ζ η Λ_L γ_L t₂ = basicTetranacci ζ η 1 ((N : ℤ) + 1) +
      ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) *
        basicTetranacci ζ η (-1) ((N : ℤ) + 1) := by rw [transportCoeffB]

/-- Repaired third coefficient `c = (i γ_R - Λ_R) T_{-2}(N) - t₂ T_{-2}(N + 2)` of the `2 × 2`
boundary system. -/
noncomputable def transportCoeffC (N : ℕ) (ζ η : ℂ) (Λ_R γ_R t₂ : ℝ) : ℂ :=
  (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * basicTetranacci ζ η (-2) (N : ℤ) -
    (t₂ : ℂ) * basicTetranacci ζ η (-2) ((N : ℤ) + 2)

theorem transportCoeffC_def (N : ℕ) (ζ η : ℂ) (Λ_R γ_R t₂ : ℝ) :
    transportCoeffC N ζ η Λ_R γ_R t₂ =
      (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * basicTetranacci ζ η (-2) (N : ℤ) -
        (t₂ : ℂ) * basicTetranacci ζ η (-2) ((N : ℤ) + 2) := by rw [transportCoeffC]

/-- Fourth coefficient `d` of the `2 × 2` boundary system. -/
noncomputable def transportCoeffD (N : ℕ) (ζ η : ℂ) (Λ_L γ_L Λ_R γ_R t₂ : ℝ) : ℂ :=
  (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * (basicTetranacci ζ η 1 (N : ℤ) +
      ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) * basicTetranacci ζ η (-1) (N : ℤ)) -
    (t₂ : ℂ) * (basicTetranacci ζ η 1 ((N : ℤ) + 2) +
      ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) *
        basicTetranacci ζ η (-1) ((N : ℤ) + 2))

theorem transportCoeffD_def (N : ℕ) (ζ η : ℂ) (Λ_L γ_L Λ_R γ_R t₂ : ℝ) :
    transportCoeffD N ζ η Λ_L γ_L Λ_R γ_R t₂ =
      (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * (basicTetranacci ζ η 1 (N : ℤ) +
          ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) * basicTetranacci ζ η (-1) (N : ℤ)) -
        (t₂ : ℂ) * (basicTetranacci ζ η 1 ((N : ℤ) + 2) +
          ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) *
            basicTetranacci ζ η (-1) ((N : ℤ) + 2)) := by rw [transportCoeffD]

/-- True determinant `a * d - b * c` of the `2 × 2` boundary system. -/
noncomputable def transportDet (N : ℕ) (ζ η : ℂ) (Λ_L γ_L Λ_R γ_R t₂ : ℝ) : ℂ :=
  transportCoeffA N ζ η * transportCoeffD N ζ η Λ_L γ_L Λ_R γ_R t₂ -
    transportCoeffB N ζ η Λ_L γ_L t₂ * transportCoeffC N ζ η Λ_R γ_R t₂

theorem transportDet_def (N : ℕ) (ζ η : ℂ) (Λ_L γ_L Λ_R γ_R t₂ : ℝ) :
    transportDet N ζ η Λ_L γ_L Λ_R γ_R t₂ =
      transportCoeffA N ζ η * transportCoeffD N ζ η Λ_L γ_L Λ_R γ_R t₂ -
        transportCoeffB N ζ η Λ_L γ_L t₂ * transportCoeffC N ζ η Λ_R γ_R t₂ := by
  rw [transportDet]

/-- Equivalence between the remaining two right-boundary constraints on the Tetranacci ansatz and
the repaired `2 × 2` linear system `a * gNeg2 + b * g1 = 0`, `c * gNeg2 + d * g1 = wR`. -/
theorem transportAnsatz_right_boundary_iff (N : ℕ) (ζ η : ℂ) (Λ_L γ_L Λ_R γ_R t₂ : ℝ)
    (gNeg2 g1 wR : ℂ) :
    let σ : ℤ → ℂ := fun j ↦ gNeg2 * basicTetranacci ζ η (-2) j + g1 *
      (basicTetranacci ζ η 1 j + ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) *
        basicTetranacci ζ η (-1) j)
    (σ ((N : ℤ) + 1) = 0 ∧
        (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * σ (N : ℤ) - (t₂ : ℂ) * σ ((N : ℤ) + 2) = wR) ↔
      (transportCoeffA N ζ η * gNeg2 + transportCoeffB N ζ η Λ_L γ_L t₂ * g1 = 0 ∧
        transportCoeffC N ζ η Λ_R γ_R t₂ * gNeg2 +
          transportCoeffD N ζ η Λ_L γ_L Λ_R γ_R t₂ * g1 = wR) := by
  intro σ
  have h1 : σ ((N : ℤ) + 1) = transportCoeffA N ζ η * gNeg2 +
      transportCoeffB N ζ η Λ_L γ_L t₂ * g1 := by
    dsimp [σ]; rw [transportCoeffA_def, transportCoeffB_def]; ring
  have h2 : (Complex.I * (γ_R : ℂ) - (Λ_R : ℂ)) * σ (N : ℤ) - (t₂ : ℂ) * σ ((N : ℤ) + 2) =
      transportCoeffC N ζ η Λ_R γ_R t₂ * gNeg2 +
        transportCoeffD N ζ η Λ_L γ_L Λ_R γ_R t₂ * g1 := by
    dsimp [σ]; rw [transportCoeffC_def, transportCoeffD_def]; ring
  rw [h1, h2]

/-- Repaired Cramer solution of the `2 × 2` linear system `a * x + b * y = 0`, `c * x + d * y = 1`
for nonzero determinant `a * d - b * c ≠ 0`. -/
theorem linearSystem2x2_solution_iff {K : Type*} [Field K] {a b c d x y : K}
    (hdet : a * d - b * c ≠ 0) :
    (a * x + b * y = 0 ∧ c * x + d * y = 1) ↔
      (x = -b / (a * d - b * c) ∧ y = a / (a * d - b * c)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx : (a * d - b * c) * x = -b := by linear_combination d * h1 - b * h2
    have hy : (a * d - b * c) * y = a := by linear_combination -c * h1 + a * h2
    exact ⟨eq_div_of_mul_eq hdet (by rw [mul_comm, hx]),
      eq_div_of_mul_eq hdet (by rw [mul_comm, hy])⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by ring, ?_⟩
    calc c * (-b / (a * d - b * c)) + d * (a / (a * d - b * c))
        = (a * d - b * c) / (a * d - b * c) := by ring
      _ = 1 := div_self hdet

private lemma det2x2_ne_zero_iff_trivial_ker {K : Type*} [Field K] (a b c d : K) :
    a * d - b * c ≠ 0 ↔ ∀ x y : K, a * x + b * y = 0 → c * x + d * y = 0 → x = 0 ∧ y = 0 := by
  constructor
  · intro hdet x y h1 h2
    have hx : (a * d - b * c) * x = 0 := by linear_combination d * h1 - b * h2
    have hy : (a * d - b * c) * y = 0 := by linear_combination -c * h1 + a * h2
    exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩
  · intro hker hdet
    have hab := hker (-b) a (by ring) (by linear_combination hdet)
    have hcd := hker (-d) c (by rw [hab.2, neg_eq_zero.mp hab.1]; ring) (by ring)
    exact one_ne_zero (hker 1 0 (by rw [hab.2, neg_eq_zero.mp hab.1]; ring)
      (by rw [hcd.2, neg_eq_zero.mp hcd.1]; ring)).1

/-- The resolvent matrix `z • 1 - H - Σ^r_L - Σ^r_R` is invertible if and only if the `2 × 2`
Tetranacci boundary determinant `a * d - b * c` is nonzero (`N ≥ 1`, `t₂ ≠ 0`). -/
theorem isUnit_transportResolvent_iff_transportDet_ne_zero {N : ℕ} (hN : 0 < N)
    {μ t₁ t₂ Λ_L γ_L Λ_R γ_R : ℝ} (ht₂ : t₂ ≠ 0) (z : ℂ) :
    IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R z) ↔
      transportDet N (-(z + (μ : ℂ)) / (t₂ : ℂ)) (-(t₁ : ℂ) / (t₂ : ℂ))
        Λ_L γ_L Λ_R γ_R t₂ ≠ 0 := by
  let ζ : ℂ := -(z + (μ : ℂ)) / (t₂ : ℂ); let η : ℂ := -(t₁ : ℂ) / (t₂ : ℂ)
  rw [isUnit_iff_mulVec_eq_zero, transportDet_def, det2x2_ne_zero_iff_trivial_ker]
  have h0single : (0 : Fin N → ℂ) = Pi.single ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ (0 : ℂ) := by
    simp
  constructor
  · intro hinj gNeg2 g1 h1 h2
    obtain ⟨hrec, hm2, h1val, h0, hL⟩ :=
      transportAnsatz_spec ζ η (Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) (t₂ : ℂ) gNeg2 g1
        (Complex.ofReal_ne_zero.mpr ht₂)
    let σ : ℤ → ℂ := fun j ↦ gNeg2 * basicTetranacci ζ η (-2) j + g1 *
      (basicTetranacci ζ η 1 j + ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) *
        basicTetranacci ζ η (-1) j)
    obtain ⟨hN1, hR⟩ :=
      (transportAnsatz_right_boundary_iff N ζ η Λ_L γ_L Λ_R γ_R t₂ gNeg2 g1 0).mpr ⟨h1, h2⟩
    let v : Fin N → ℂ := fun i ↦ σ ((i.1 : ℤ) + 1)
    have hv0 : v = 0 := hinj v (by
      rw [h0single]; exact (transportResolvent_mulVec_single_last_iff hN ht₂ z 0 v).mpr
        ⟨σ, hrec, fun _ ↦ rfl, h0, hN1, hL, hR⟩)
    have hg1_zero : g1 = 0 := by
      have h := congr_fun hv0 ⟨0, hN⟩; dsimp [v] at h; exact h1val.symm.trans h
    have hσ_2 : σ 2 = 0 := by
      rcases lt_or_ge 1 N with hN2 | hN1_le
      · have h := congr_fun hv0 ⟨1, hN2⟩; dsimp [v] at h; exact h
      · have hNeq1 : N = 1 := by omega
        subst hNeq1; simpa using hN1
    have hσ_m1 : σ (-1) = 0 := by
      have hL'' : (t₂ : ℂ) * σ (-1) = 0 := by
        linear_combination -hL + (Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) * (h1val.trans hg1_zero)
      exact (mul_eq_zero.mp hL'').resolve_left (Complex.ofReal_ne_zero.mpr ht₂)
    have hσ_zero : ∀ j : ℤ, σ j = 0 := by
      refine hrec.eq_of_eq_four_consec (isSymTetranacci_zero ζ η) (-1) fun k ↦ ?_
      fin_cases k
      · change σ (-1) = 0; exact hσ_m1
      · change σ 0 = 0; exact h0
      · change σ 1 = 0; exact h1val.trans hg1_zero
      · change σ 2 = 0; exact hσ_2
    exact ⟨hm2.symm.trans (hσ_zero (-2)), hg1_zero⟩
  · intro hker v hv
    rw [h0single] at hv
    obtain ⟨σ, hrec, hvals, h0, hN1, hL, hR⟩ :=
      (transportResolvent_mulVec_single_last_iff hN ht₂ z 0 v).mp hv
    have hexp := eq_sum_basicTetranacci_of_left_boundary (Complex.ofReal_ne_zero.mpr ht₂) hrec h0 hL
    have hσ_eq : σ = fun j ↦ σ (-2) * basicTetranacci ζ η (-2) j + σ 1 *
        (basicTetranacci ζ η 1 j + ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) *
          basicTetranacci ζ η (-1) j) := funext hexp
    obtain ⟨hsys1, hsys2⟩ :=
      (transportAnsatz_right_boundary_iff N ζ η Λ_L γ_L Λ_R γ_R t₂ (σ (-2)) (σ 1) 0).mp
        ⟨by rw [← hσ_eq]; exact hN1, by rw [← hσ_eq]; exact hR⟩
    obtain ⟨hm2_zero, h1_zero⟩ := hker (σ (-2)) (σ 1) hsys1 hsys2
    ext i; rw [← hvals i, hexp, hm2_zero, h1_zero]; simp

private lemma retardedGreens_lastCol_solution {N : ℕ} (hN : 0 < N)
    {μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ} (ht₂ : t₂ ≠ 0)
    (hunit : IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ))) :
    let ζ : ℂ := -((E : ℂ) + (μ : ℂ)) / (t₂ : ℂ); let η : ℂ := -(t₁ : ℂ) / (t₂ : ℂ)
    let a := transportCoeffA N ζ η; let b := transportCoeffB N ζ η Λ_L γ_L t₂
    let det := transportDet N ζ η Λ_L γ_L Λ_R γ_R t₂
    ∃ σ : ℤ → ℂ, (∀ i : Fin N, σ ((i.1 : ℤ) + 1) =
        retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E i ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) ∧
      (∀ j : ℤ, σ j = σ (-2) * basicTetranacci ζ η (-2) j + σ 1 * (basicTetranacci ζ η 1 j +
        ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) * basicTetranacci ζ η (-1) j)) ∧
      σ (-2) = -b / det ∧ σ 1 = a / det := by
  intro ζ η a b det
  have hdet := (isUnit_transportResolvent_iff_transportDet_ne_zero hN ht₂ (E : ℂ)).mp hunit
  obtain ⟨σ, ⟨hrec, hv, h0, hN1, hL, hR⟩, _⟩ :=
    existsUnique_tetranacci_of_retardedGreens hN ht₂ hunit
  have hexp := eq_sum_basicTetranacci_of_left_boundary (Complex.ofReal_ne_zero.mpr ht₂) hrec h0 hL
  have hσ_eq : σ = fun j ↦ σ (-2) * basicTetranacci ζ η (-2) j + σ 1 *
      (basicTetranacci ζ η 1 j + ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) *
        basicTetranacci ζ η (-1) j) := funext hexp
  obtain ⟨hsys1, hsys2⟩ :=
    (transportAnsatz_right_boundary_iff N ζ η Λ_L γ_L Λ_R γ_R t₂ (σ (-2)) (σ 1) 1).mp
      ⟨by rw [← hσ_eq]; exact hN1, by rw [← hσ_eq]; exact hR⟩
  have hsol := (linearSystem2x2_solution_iff hdet).mp ⟨hsys1, hsys2⟩
  exact ⟨σ, hv, hexp, hsol.1, hsol.2⟩

/-- Repaired entry formula `G^r_{1, N} = σ_1 = g_1 = a / (a * d - b * c)` (`N ≥ 1`, `t₂ ≠ 0`,
under resolvent invertibility). -/
theorem retardedGreens_topRight_eq {N : ℕ} (hN : 0 < N) {μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ}
    (ht₂ : t₂ ≠ 0) (hunit : IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ))) :
    let ζ : ℂ := -((E : ℂ) + (μ : ℂ)) / (t₂ : ℂ); let η : ℂ := -(t₁ : ℂ) / (t₂ : ℂ)
    retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ =
      transportCoeffA N ζ η / transportDet N ζ η Λ_L γ_L Λ_R γ_R t₂ := by
  intro ζ η; obtain ⟨σ, hv, _, _, hg1⟩ := retardedGreens_lastCol_solution hN ht₂ hunit
  have hv0 : σ 1 = retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E ⟨0, hN⟩
      ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by simpa using hv ⟨0, hN⟩
  rw [← hv0, hg1, transportDet_def]

/-- Closed-form Tetranacci formula for `G^r_{1,N}` assuming `transportDet ≠ 0`. -/
theorem retardedGreens_topRight_eq_of_det {N : ℕ} (hN : 0 < N) {μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ}
    (ht₂ : t₂ ≠ 0)
    (hdet : transportDet N (-((E : ℂ) + (μ : ℂ)) / (t₂ : ℂ)) (-(t₁ : ℂ) / (t₂ : ℂ))
      Λ_L γ_L Λ_R γ_R t₂ ≠ 0) :
    let ζ : ℂ := -((E : ℂ) + (μ : ℂ)) / (t₂ : ℂ); let η : ℂ := -(t₁ : ℂ) / (t₂ : ℂ)
    retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ =
      transportCoeffA N ζ η / transportDet N ζ η Λ_L γ_L Λ_R γ_R t₂ :=
  retardedGreens_topRight_eq hN ht₂
    ((isUnit_transportResolvent_iff_transportDet_ne_zero hN ht₂ (E : ℂ)).mpr hdet)

/-- Explicit formula for the diagonal entry `G^r_{N, N} = σ_N` (showing that `σ_N` is the last
diagonal entry rather than `G^r_{1, N}`). -/
theorem retardedGreens_bottomRight_eq {N : ℕ} (hN : 0 < N) {μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ}
    (ht₂ : t₂ ≠ 0) (hunit : IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ))) :
    let ζ : ℂ := -((E : ℂ) + (μ : ℂ)) / (t₂ : ℂ); let η : ℂ := -(t₁ : ℂ) / (t₂ : ℂ)
    let det := transportDet N ζ η Λ_L γ_L Λ_R γ_R t₂
    retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E
        ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ =
      (-transportCoeffB N ζ η Λ_L γ_L t₂ / det) * basicTetranacci ζ η (-2) (N : ℤ) +
        (transportCoeffA N ζ η / det) * (basicTetranacci ζ η 1 (N : ℤ) +
          ((Complex.I * (γ_L : ℂ) - (Λ_L : ℂ)) / (t₂ : ℂ)) * basicTetranacci ζ η (-1) (N : ℤ)) := by
  intro ζ η det; obtain ⟨σ, hv, hexp, hgm2, hg1⟩ := retardedGreens_lastCol_solution hN ht₂ hunit
  have hvN : σ (N : ℤ) = retardedGreens N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E
      ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    have h := hv ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    rwa [show (((N - 1 : ℕ) : ℤ) + 1) = (N : ℤ) by omega] at h
  rw [← hvN, hexp (N : ℤ), hgm2, hg1]

/-- Closed-form transmission probability `T(E) = 4 γ_L γ_R ‖a / (a * d - b * c)‖²` in terms of
basic Tetranacci polynomials (`N ≥ 1`, `t₂ ≠ 0`, under resolvent invertibility). -/
theorem transmissionProb_eq_tetranacci {N : ℕ} (hN : 0 < N) {μ t₁ t₂ Λ_L γ_L Λ_R γ_R E : ℝ}
    (ht₂ : t₂ ≠ 0) (hunit : IsUnit (transportResolvent N μ t₁ t₂ Λ_L γ_L Λ_R γ_R (E : ℂ))) :
    let ζ : ℂ := -((E : ℂ) + (μ : ℂ)) / (t₂ : ℂ); let η : ℂ := -(t₁ : ℂ) / (t₂ : ℂ)
    transmissionProb N μ t₁ t₂ Λ_L γ_L Λ_R γ_R E =
      4 * γ_L * γ_R * ‖transportCoeffA N ζ η / transportDet N ζ η Λ_L γ_L Λ_R γ_R t₂‖ ^ 2 := by
  rw [transmissionProb_eq_four_mul hN, retardedGreens_topRight_eq hN ht₂ hunit]

end BoundarySystemAndClosedForm

section NonVacuityAndRepairs

/-- Non-degenerate joint witness (`N = 2`, `μ = 0`, `t₁ = 1`, `t₂ = 1`, `γ_L = γ_R = 1`, `E = 0`)
verifying unit transmission resonance `T(0) = 1` and distinctness `G^r_{1,2} ≠ G^r_{2,2}`. -/
theorem transportDet_N2_resonance_witness :
    IsUnit (transportResolvent 2 0 1 1 0 1 0 1 0) ∧
      retardedGreens 2 0 1 1 0 1 0 1 0 ⟨0, by decide⟩ ⟨1, by decide⟩ = (1 / 2 : ℂ) ∧
      retardedGreens 2 0 1 1 0 1 0 1 0 ⟨1, by decide⟩ ⟨1, by decide⟩ = -(Complex.I / 2) ∧
      transmissionProb 2 0 1 1 0 1 0 1 0 = 1 := by
  have hM : transportResolvent 2 0 1 1 0 1 0 1 0 = !![Complex.I, 1; 1, Complex.I] := by
    ext i j; rw [transportResolvent_def]
    fin_cases i <;> fin_cases j <;> simp [transportChainMatrix_apply]
  have hinv_mul : !![Complex.I, 1; 1, Complex.I] *
      !![-(Complex.I / 2), (1 / 2 : ℂ); (1 / 2 : ℂ), -(Complex.I / 2)] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hunit_M : IsUnit !![Complex.I, 1; 1, Complex.I] := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (!![Complex.I, 1; 1, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).det = -2 := by
      simp [Matrix.det_fin_two]; ring
    rw [hdet]; exact Ne.isUnit (by norm_num)
  have hG : retardedGreens 2 0 1 1 0 1 0 1 0 =
      !![-(Complex.I / 2), (1 / 2 : ℂ); (1 / 2 : ℂ), -(Complex.I / 2)] := by
    rw [retardedGreens_eq_inv_transportResolvent, Complex.ofReal_zero, hM]
    exact Matrix.inv_eq_right_inv hinv_mul
  refine ⟨hM ▸ hunit_M, by rw [hG]; simp, by rw [hG]; simp, ?_⟩
  rw [transmissionProb_eq_four_mul (by decide : 0 < 2), hG]; simp; norm_num

/-- Concrete `N = 2` (`E = 1`, `t₂ = 1`, `t₁ = μ = Λ = γ = 0`) and `N = 1` witness demonstrating
all three source discrepancies: `-t₂ T_1(N + 2) ≠ -t₂ T_{-2}(N + 2)`, `a * b - c * d = 0` while
`a * d - b * c = -1 ≠ 0`, and `G^r_{1,2} = 0 ≠ 1 = σ_2 = G^r_{2,2}`. -/
theorem appendixC_repairs_separation_witness :
    IsUnit (transportResolvent 2 0 0 1 0 0 0 0 1) ∧
      transportDet 2 (-1) 0 0 0 0 0 1 = -1 ∧
      transportCoeffA 2 (-1) 0 * transportCoeffB 2 (-1) 0 0 0 1 -
        transportCoeffC 2 (-1) 0 0 0 1 * transportCoeffD 2 (-1) 0 0 0 0 0 1 = 0 ∧
      retardedGreens 2 0 0 1 0 0 0 0 1 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 ∧
      retardedGreens 2 0 0 1 0 0 0 0 1 ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 ∧
      transportCoeffC 1 1 0 0 0 1 ≠ -(1 : ℂ) * basicTetranacci (1 : ℂ) 0 1 3 := by
  have hM : transportResolvent 2 0 0 1 0 0 0 0 1 = 1 := by
    ext i j; rw [transportResolvent_def]
    fin_cases i <;> fin_cases j <;> simp [transportChainMatrix_apply]
  have hT2_3 : basicTetranacci (-1 : ℂ) 0 (-2) 3 = 0 := by
    rw [basicTetranacci_neg_two_three]; ring
  have hT2_4 : basicTetranacci (-1 : ℂ) 0 (-2) 4 = 1 := by
    simp [basicTetranacci_def, symTetranacci_four]
  have hT1_3 : basicTetranacci (-1 : ℂ) 0 1 3 = -1 := by
    rw [basicTetranacci_one_eq, show (3 : ℤ) + 1 = 4 from rfl, hT2_4]
  have hT1_4 : basicTetranacci (-1 : ℂ) 0 1 4 = 0 := by
    rw [basicTetranacci_one_eq, show (4 : ℤ) + 1 = 5 from rfl]
    have hrec := basicTetranacci_add_two (-1 : ℂ) 0 (-2) 3
    rw [show (3 : ℤ) + 2 = 5 from rfl, show (3 : ℤ) - 2 = 1 from rfl,
      show (3 : ℤ) + 1 = 4 from rfl, show (3 : ℤ) - 1 = 2 from rfl] at hrec
    rw [hrec, hT2_3]; simp
  have ha : transportCoeffA 2 (-1) 0 = 0 := by rw [transportCoeffA_def]; norm_num [hT2_3]
  have hb : transportCoeffB 2 (-1) 0 0 0 1 = -1 := by
    rw [transportCoeffB_def]; norm_num [hT1_3]
  have hc : transportCoeffC 2 (-1) 0 0 0 1 = -1 := by
    rw [transportCoeffC_def]; norm_num [hT2_4]
  have hd : transportCoeffD 2 (-1) 0 0 0 0 0 1 = 0 := by
    rw [transportCoeffD_def]; norm_num [hT1_4]
  have hc_N1 : transportCoeffC 1 1 0 0 0 1 = 0 := by
    rw [transportCoeffC_def]; norm_num [basicTetranacci_neg_two_three]
  have hT1_3_N1 : basicTetranacci (1 : ℂ) 0 1 3 = 1 := by
    rw [basicTetranacci_one_eq, show (3 : ℤ) + 1 = 4 from rfl]
    simp [basicTetranacci_def, symTetranacci_four]
  have hG : retardedGreens 2 0 0 1 0 0 0 0 1 = 1 := by
    rw [retardedGreens_eq_inv_transportResolvent, Complex.ofReal_one, hM, inv_one]
  refine ⟨hM ▸ isUnit_one, by rw [transportDet_def, ha, hb, hc, hd]; ring,
    by rw [ha, hb, hc, hd]; ring, by rw [hG]; simp, by rw [hG]; simp, ?_⟩
  rw [hc_N1, hT1_3_N1]; norm_num

end NonVacuityAndRepairs

end Papers.arxiv_2208_10527
