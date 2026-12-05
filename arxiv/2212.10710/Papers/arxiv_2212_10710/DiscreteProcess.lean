module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10710.ContinuousProcess

import Papers.arxiv_2212_10710.ContinuousEvolution

/-!
# Discrete-Time Classical Birth and Death Transition Matrices, Reversibility, and Spectrum Bounds

Formalization of the discrete-time Markov transition matrix `K`, probability conservation on
`Fin (N + 1)` and `ℕ`, detailed balance (reversibility) and stationary distribution uniqueness,
the symmetrized transition matrix `𝒯 = Φ⁻¹ K Φ`, the discrete quantum Hamiltonian `ℋᵈ = 1 - 𝒯`,
spectral decomposition of `K`, and sharp sum-of-squares eigenvalue bounds (`0 ≤ ℰᵈ < 2` and
`-1 < κ ≤ 1`) for `arXiv:2212.10710` (`arXiv:2212.10710v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.IsFinBirthDeathRates.sum_pos_of_pos`,
  `Papers.arxiv_2212_10710.isFinDiscreteBirthDeathRates_iff_of_pos`,
  `Papers.arxiv_2212_10710.finTransitionMatrix_nonneg`,
  `Papers.arxiv_2212_10710.finTransitionMatrix_col_sum`,
  `Papers.arxiv_2212_10710.natTransitionApply_nonneg`,
  `Papers.arxiv_2212_10710.natTransitionApply_hasSum`: discrete rate positivity reductions,
  entry formulas, nonnegativity, and one-step column/series probability conservation.
* `Papers.arxiv_2212_10710.finTransitionMatrix_detailed_balance`,
  `Papers.arxiv_2212_10710.finTransitionMatrix_mulVec_finStationaryDist`,
  `Papers.arxiv_2212_10710.finStationaryDist_unique_of_detailed_balance`,
  `Papers.arxiv_2212_10710.natStationaryDist_step_eq`,
  `Papers.arxiv_2212_10710.natTransitionApply_natStationaryDist`,
  `Papers.arxiv_2212_10710.natStationaryDist_unique_of_detailed_balance`: reversibility, unit
  eigenvalue stationarity, and uniqueness of `π(x)` on `Fin (N + 1)` and `ℕ`.
* `Papers.arxiv_2212_10710.finSymTransition_eq_conj`,
  `Papers.arxiv_2212_10710.finSymTransition_eq_phi0_conj`,
  `Papers.arxiv_2212_10710.finSymTransition_eq_sqrt_stationaryDist_conj`,
  `Papers.arxiv_2212_10710.finDiscreteHamiltonian_eq_conj_one_sub`,
  `Papers.arxiv_2212_10710.finDiscreteKappa`,
  `Papers.arxiv_2212_10710.finTransitionMatrix_eq_spectral`: similarity transformations of `K`,
  eigenvalue identities, and spectral representation of `K`.
* `Papers.arxiv_2212_10710.finDiscreteHamiltonian_quadratic_add_sum_sq`,
  `Papers.arxiv_2212_10710.finEigenvalue_lt_two`,
  `Papers.arxiv_2212_10710.finDiscreteKappa_bounds`,
  `Papers.arxiv_2212_10710.finDiscreteKappa_abs_lt_one`,
  `Papers.arxiv_2212_10710.natDiscreteHamiltonianApply_eigenvalue_bounds`: sum-of-squares
  identities and strict spectral exclusion of `ℰᵈ = 2` (`κ = -1`) on `Fin (N + 1)` and `ℓ²(ℕ)`.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`), Section 3:
  - `\eqref{bdcond2}`, `\eqref{KBDdef}`–`\eqref{Kbdproconv}`:
    `IsFinBirthDeathRates.sum_pos_of_pos`, `isFinDiscreteBirthDeathRates_iff_of_pos`,
    `finTransitionMatrix_diag`, `finTransitionMatrix_of_val_eq_succ`,
    `finTransitionMatrix_of_succ_eq_val`, `finTransitionMatrix_of_dist_ge_two`,
    `finTransitionMatrix_nonneg`, `finTransitionMatrix_col_sum`, `natTransitionApply_nonneg`,
    `natTransitionApply_hasSum_of_summable`, `natTransitionApply_hasSum`.
  - `\eqref{revcond}`–`\eqref{dpidef}`: `finStationaryDist_step_eq`,
    `finTransitionMatrix_detailed_balance`, `finTransitionMatrix_mulVec_finStationaryDist`,
    `finStationaryDist_unique_of_detailed_balance`, `natStationaryDist_step_eq`,
    `natTransitionApply_natStationaryDist`, `natStationaryDist_unique_of_detailed_balance`.
  - `\eqref{eigbound}`, `\eqref{Tdef}`–`\eqref{eigbound2}`, lines 583–592:
    `finSymTransition_isSymm`, `finSymTransition_nonneg`, `finSymTransition_eq_conj`,
    `finSymTransition_eq_phi0_conj`, `finSymTransition_eq_sqrt_stationaryDist_conj`,
    `finDiscreteHamiltonian_eq_conj_one_sub`, `finDiscreteKappa`,
    `finDiscreteHamiltonian_mulVec_finPhiHat`, `finSymTransition_mulVec_finPhiHat`,
    `finTransitionMatrix_mulVec_finPhi0_mul_finPhiHat`, `finTransitionMatrix_eq_spectral`,
    `finDiscreteHamiltonian_quadratic_add_sum_sq`, `finEigenvalue_lt_two`,
    `finDiscreteKappa_bounds`, `finDiscreteKappa_abs_lt_one`,
    `natDiscreteHamiltonianApply_eigenvalue_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset Filter
open scoped ENNReal BigOperators Matrix Topology

/-! ### Section 1: Stochastic Matrix `K` and One-Step Probability Conservation -/

/-- Underlying `IsFinBirthDeathRates b d` predicate of `IsFinDiscreteBirthDeathRates b d`. -/
theorem IsFinDiscreteBirthDeathRates.toIsFinBirthDeathRates {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) : IsFinBirthDeathRates b d :=
  ((isFinDiscreteBirthDeathRates_iff b d).mp hbd).1

/-- Underlying `IsSummableNatBirthDeathRates b d` predicate of
`IsNatDiscreteBirthDeathRates b d`. -/
theorem IsNatDiscreteBirthDeathRates.toIsSummable {b d : ℕ → ℝ}
    (hbd : IsNatDiscreteBirthDeathRates b d) : IsSummableNatBirthDeathRates b d :=
  ((isNatDiscreteBirthDeathRates_iff b d).mp hbd).1

/-- On a nontrivial finite state space (`0 < N`), reflecting interior-positivity conditions
automatically force `0 < b(x) + d(x)` at every site `x`. -/
theorem IsFinBirthDeathRates.sum_pos_of_pos {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (hN : 0 < N) (x : Fin (N + 1)) :
    0 < b x + d x := by
  rcases (isFinBirthDeathRates_iff b d).mp hBD with ⟨hb_pos, _, _, hd_pos⟩
  rcases Nat.eq_zero_or_pos x.1 with hx0 | hxpos
  · have hxN : x.1 < N := hx0 ▸ hN
    linarith [hb_pos x hxN, hBD.D_nonneg x]
  · linarith [hBD.B_nonneg x, hd_pos x hxpos]

/-- When `0 < N`, `IsFinDiscreteBirthDeathRates b d` reduces to `IsFinBirthDeathRates b d`
together with `b(x) + d(x) < 1` for all `x`. -/
theorem isFinDiscreteBirthDeathRates_iff_of_pos {N : ℕ} (hN : 0 < N) (b d : Fin (N + 1) → ℝ) :
    IsFinDiscreteBirthDeathRates b d ↔
      IsFinBirthDeathRates b d ∧ ∀ x : Fin (N + 1), b x + d x < 1 := by
  rw [isFinDiscreteBirthDeathRates_iff]
  exact ⟨fun ⟨hBD, h⟩ ↦ ⟨hBD, fun x ↦ (h x).2⟩,
    fun ⟨hBD, h⟩ ↦ ⟨hBD, fun x ↦ ⟨hBD.sum_pos_of_pos hN x, h x⟩⟩⟩

/-- On the semi-infinite lattice `ℕ`, `IsNatBirthDeathRates b d` implies `0 < b(x) + d(x)` at
every site `x`. -/
theorem IsNatBirthDeathRates.sum_pos {b d : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates b d) (x : ℕ) :
    0 < b x + d x := by
  linarith [((isNatBirthDeathRates_iff b d).mp hBD).1 x, hBD.D_nonneg x]

/-- Characterization of `IsNatDiscreteBirthDeathRates b d` via `b(x) + d(x) < 1`. -/
theorem isNatDiscreteBirthDeathRates_iff_lt_one (b d : ℕ → ℝ) :
    IsNatDiscreteBirthDeathRates b d ↔
      IsSummableNatBirthDeathRates b d ∧ ∀ x : ℕ, b x + d x < 1 := by
  rw [isNatDiscreteBirthDeathRates_iff]
  refine ⟨fun ⟨hS, h⟩ ↦ ⟨hS, fun x ↦ (h x).2⟩, fun ⟨hS, h⟩ ↦ ⟨hS, fun x ↦ ?_⟩⟩
  exact ⟨(((isSummableNatBirthDeathRates_iff b d).mp hS).1).sum_pos x, h x⟩

/-- Identity `K = 1 + L` relating the discrete transition matrix to the continuous generator on
`Fin (N + 1)`. -/
theorem finTransitionMatrix_eq_one_add_generator {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finTransitionMatrix b d = 1 + finBDGenerator b d := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp; ring
  · have hval : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
    simp [hxy, hval]

/-- Diagonal entries `K_{x,x} = 1 - b(x) - d(x)` of `finTransitionMatrix`. -/
theorem finTransitionMatrix_diag {N : ℕ} (b d : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finTransitionMatrix b d x x = 1 - b x - d x := by
  simp

/-- Sub-diagonal entries `K_{y+1, y} = b(y)` of `finTransitionMatrix`. -/
theorem finTransitionMatrix_of_val_eq_succ {N : ℕ} (b d : Fin (N + 1) → ℝ)
    {x y : Fin (N + 1)} (hxy : x.1 = y.1 + 1) :
    finTransitionMatrix b d x y = b y := by
  rw [finTransitionMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Super-diagonal entries `K_{x, x+1} = d(x + 1)` of `finTransitionMatrix`. -/
theorem finTransitionMatrix_of_succ_eq_val {N : ℕ} (b d : Fin (N + 1) → ℝ)
    {x y : Fin (N + 1)} (hyx : y.1 = x.1 + 1) :
    finTransitionMatrix b d x y = d y := by
  rw [finTransitionMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Off-tridiagonal entries of `finTransitionMatrix` vanish whenever `|x - y| ≥ 2`. -/
theorem finTransitionMatrix_of_dist_ge_two {N : ℕ} (b d : Fin (N + 1) → ℝ)
    {x y : Fin (N + 1)} (hxy : 2 ≤ |(x.1 : ℤ) - (y.1 : ℤ)|) :
    finTransitionMatrix b d x y = 0 := by
  rw [finTransitionMatrix_apply]
  rcases le_abs.mp hxy with h | h <;> (split_ifs <;> first | rfl | (exfalso; omega))

/-- Entrywise nonnegativity `K_{x,y} ≥ 0` under `IsFinDiscreteBirthDeathRates`. -/
theorem finTransitionMatrix_nonneg {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (x y : Fin (N + 1)) :
    0 ≤ finTransitionMatrix b d x y := by
  rcases (isFinDiscreteBirthDeathRates_iff b d).mp hbd with ⟨hBD, hsum⟩
  rw [finTransitionMatrix_apply]
  split_ifs with h1 h2 h3
  · linarith [(hsum x).2]
  · exact hBD.B_nonneg y
  · exact hBD.D_nonneg y
  · exact le_rfl

/-- Column stochasticity `∑_x K_{x,y} = 1` of `finTransitionMatrix` under reflecting boundary
conditions. -/
theorem finTransitionMatrix_col_sum {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (y : Fin (N + 1)) :
    ∑ x : Fin (N + 1), finTransitionMatrix b d x y = 1 := by
  rw [finTransitionMatrix_eq_one_add_generator]
  simp only [Matrix.add_apply, Matrix.one_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, finBDGenerator_col_sum hBD y, add_zero]

/-- Decomposition `(K P)(x) = P(x) + (L P)(x)` on `ℕ`. -/
theorem natTransitionApply_eq_add_generator (b d P : ℕ → ℝ) (x : ℕ) :
    natTransitionApply b d P x = P x + natBDGeneratorApply b d P x := by
  rw [natTransitionApply_apply, natBDGeneratorApply_apply]
  ring

/-- Nonnegativity `(K P)(x) ≥ 0` of the semi-infinite transition action for nonnegative `P`. -/
theorem natTransitionApply_nonneg {b d : ℕ → ℝ} (hbd : IsNatDiscreteBirthDeathRates b d)
    {P : ℕ → ℝ} (hP : ∀ x : ℕ, 0 ≤ P x) (x : ℕ) :
    0 ≤ natTransitionApply b d P x := by
  rcases (isNatDiscreteBirthDeathRates_iff b d).mp hbd with ⟨hS, hsum⟩
  have hBD := ((isSummableNatBirthDeathRates_iff b d).mp hS).1
  rw [natTransitionApply_apply]
  have h1 : 0 ≤ (1 - b x - d x) * P x := mul_nonneg (by linarith [(hsum x).2]) (hP x)
  have h2 : 0 ≤ (if x = 0 then 0 else b (x - 1) * P (x - 1)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hBD.B_nonneg _) (hP _)
  have h3 : 0 ≤ d (x + 1) * P (x + 1) := mul_nonneg (hBD.D_nonneg _) (hP _)
  linarith

/-- Under `IsNatDiscreteBirthDeathRates`, any summable sequence `P` satisfies
`Summable (fun x ↦ (b x + d x) * |P x|)`. -/
theorem IsNatDiscreteBirthDeathRates.summable_mul_abs {b d : ℕ → ℝ}
    (hbd : IsNatDiscreteBirthDeathRates b d) {P : ℕ → ℝ} (hP : Summable P) :
    Summable fun x : ℕ ↦ (b x + d x) * |P x| := by
  rcases (isNatDiscreteBirthDeathRates_iff b d).mp hbd with ⟨_, hsum⟩
  refine hP.abs.of_nonneg_of_le (fun x ↦ mul_nonneg (hsum x).1.le (abs_nonneg _)) fun x ↦ ?_
  exact mul_le_of_le_one_left (abs_nonneg _) (hsum x).2.le

/-- Semi-infinite probability conservation `HasSum (natTransitionApply b d P) 1` whenever
`d(0) = 0`, `b, d ≥ 0`, `HasSum P 1`, and `(b + d) |P|` is summable. -/
theorem natTransitionApply_hasSum_of_summable {b d P : ℕ → ℝ}
    (hd0 : d 0 = 0) (hb : ∀ x : ℕ, 0 ≤ b x) (hd : ∀ x : ℕ, 0 ≤ d x)
    (hP : HasSum P 1) (hsum : Summable fun x : ℕ ↦ (b x + d x) * |P x|) :
    HasSum (natTransitionApply b d P) 1 := by
  have hbP : Summable fun x : ℕ ↦ b x * P x :=
    Summable.of_norm_bounded hsum fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb x)]
      exact mul_le_mul_of_nonneg_right (by linarith [hd x]) (abs_nonneg _)
  have hdP : Summable fun x : ℕ ↦ d x * P x :=
    Summable.of_norm_bounded hsum fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd x)]
      exact mul_le_mul_of_nonneg_right (by linarith [hb x]) (abs_nonneg _)
  let g : ℕ → ℝ := fun x ↦ if x = 0 then 0 else b (x - 1) * P (x - 1)
  have hg_shift : HasSum (fun n : ℕ ↦ g (n + 1)) (∑' n : ℕ, b n * P n) :=
    hbP.hasSum.congr_fun fun _ ↦ rfl
  have hg : HasSum g (∑' n : ℕ, b n * P n) := by
    have h1 := (hasSum_nat_add_iff (f := g) 1).mp hg_shift
    simpa [g] using h1
  let h : ℕ → ℝ := fun x ↦ d x * P x
  have hd_shift : HasSum (fun n : ℕ ↦ d (n + 1) * P (n + 1)) (∑' n : ℕ, d n * P n) := by
    have hzero : (∑' n : ℕ, d n * P n) + ∑ i ∈ Finset.range 1, h i = ∑' n : ℕ, d n * P n := by
      simp [h, hd0]
    exact (hasSum_nat_add_iff (f := h) 1).mpr (hzero.symm ▸ hdP.hasSum)
  have hdiag : HasSum (fun x : ℕ ↦ (1 - b x - d x) * P x)
      (1 - (∑' n : ℕ, b n * P n) - ∑' n : ℕ, d n * P n) :=
    ((hP.sub hbP.hasSum).sub hdP.hasSum).congr_fun fun x ↦ by ring
  have htot := (hdiag.add hg).add hd_shift
  have hval : 1 - (∑' n : ℕ, b n * P n) - (∑' n : ℕ, d n * P n) +
      (∑' n : ℕ, b n * P n) + ∑' n : ℕ, d n * P n = 1 := by ring
  rw [hval] at htot
  exact htot.congr_fun fun x ↦ by dsimp [g]; rw [natTransitionApply_apply]

/-- Semi-infinite probability conservation `HasSum (natTransitionApply b d P) 1` under
`IsNatDiscreteBirthDeathRates`. -/
theorem natTransitionApply_hasSum {b d : ℕ → ℝ} (hbd : IsNatDiscreteBirthDeathRates b d)
    {P : ℕ → ℝ} (hP : HasSum P 1) :
    HasSum (natTransitionApply b d P) 1 := by
  have hBD := ((isSummableNatBirthDeathRates_iff b d).mp
    ((isNatDiscreteBirthDeathRates_iff b d).mp hbd).1).1
  exact natTransitionApply_hasSum_of_summable
    ((isNatBirthDeathRates_iff b d).mp hBD).2.1 hBD.B_nonneg hBD.D_nonneg hP
    (hbd.summable_mul_abs hP.summable)

/-! ### Section 2: Detailed Balance (Reversibility) and Stationary Uniqueness -/

/-- Adjacent detailed-balance relation `d(x + 1) π(x + 1) = b(x) π(x)` on `Fin (N + 1)`. -/
theorem finStationaryDist_step_eq {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (x : Fin (N + 1)) (hx : x.1 + 1 < N + 1) :
    d ⟨x.1 + 1, hx⟩ * finStationaryDist b d ⟨x.1 + 1, hx⟩ = b x * finStationaryDist b d x := by
  have hxN : x.1 < N := Nat.lt_of_succ_lt_succ hx
  have hd_pos : 0 < d ⟨x.1 + 1, hx⟩ :=
    ((isFinBirthDeathRates_iff b d).mp hBD).2.2.2 ⟨x.1 + 1, hx⟩ (Nat.succ_pos x.1)
  have hphi : d ⟨x.1 + 1, hx⟩ * finPhi0 b d ⟨x.1 + 1, hx⟩ ^ 2 = b x * finPhi0 b d x ^ 2 := by
    rw [finPhi0_sq hBD ⟨x.1 + 1, hx⟩, finPhi0_sq hBD x, Finset.prod_range_succ,
      finRateRatio_of_lt b d hxN]
    have hxeq : (⟨x.1, Nat.lt_succ_of_lt hxN⟩ : Fin (N + 1)) = x := Fin.ext rfl
    rw [hxeq]
    field_simp [hd_pos.ne']
  rw [finStationaryDist_apply, finStationaryDist_apply]
  calc d ⟨x.1 + 1, hx⟩ * (finNormConst0 b d ^ 2 * finPhi0 b d ⟨x.1 + 1, hx⟩ ^ 2)
      = finNormConst0 b d ^ 2 * (d ⟨x.1 + 1, hx⟩ * finPhi0 b d ⟨x.1 + 1, hx⟩ ^ 2) := by ring
    _ = finNormConst0 b d ^ 2 * (b x * finPhi0 b d x ^ 2) := by rw [hphi]
    _ = b x * (finNormConst0 b d ^ 2 * finPhi0 b d x ^ 2) := by ring

/-- Detailed balance (reversibility) `K_{x,y} π(y) = K_{y,x} π(x)` on `Fin (N + 1)`. -/
theorem finTransitionMatrix_detailed_balance {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (x y : Fin (N + 1)) :
    finTransitionMatrix b d x y * finStationaryDist b d y =
      finTransitionMatrix b d y x * finStationaryDist b d x := by
  by_cases h1 : x.1 = y.1
  · rw [show x = y from Fin.ext h1]
  · by_cases h2 : x.1 = y.1 + 1
    · have hxeq : x = ⟨y.1 + 1, h2 ▸ x.2⟩ := Fin.ext h2
      rw [finTransitionMatrix_of_val_eq_succ b d h2, finTransitionMatrix_of_succ_eq_val b d h2,
        hxeq, finStationaryDist_step_eq hBD y (h2 ▸ x.2)]
    · by_cases h3 : y.1 = x.1 + 1
      · have hyeq : y = ⟨x.1 + 1, h3 ▸ y.2⟩ := Fin.ext h3
        rw [finTransitionMatrix_of_succ_eq_val b d h3, finTransitionMatrix_of_val_eq_succ b d h3,
          hyeq, finStationaryDist_step_eq hBD x (h3 ▸ y.2)]
      · have hdist : 2 ≤ |(x.1 : ℤ) - (y.1 : ℤ)| := by rw [le_abs]; omega
        have hdist' : 2 ≤ |(y.1 : ℤ) - (x.1 : ℤ)| := by rw [le_abs]; omega
        rw [finTransitionMatrix_of_dist_ge_two b d hdist,
          finTransitionMatrix_of_dist_ge_two b d hdist', zero_mul, zero_mul]

/-- The stationary distribution `π` is a right eigenvector of `K` with eigenvalue `1`. -/
theorem finTransitionMatrix_mulVec_finStationaryDist {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) :
    finTransitionMatrix b d *ᵥ finStationaryDist b d = finStationaryDist b d := by
  ext x
  rw [Matrix.mulVec, dotProduct]
  calc ∑ y : Fin (N + 1), finTransitionMatrix b d x y * finStationaryDist b d y
      = ∑ y : Fin (N + 1), finTransitionMatrix b d y x * finStationaryDist b d x :=
        Finset.sum_congr rfl fun y _ ↦ finTransitionMatrix_detailed_balance hBD x y
    _ = (∑ y : Fin (N + 1), finTransitionMatrix b d y x) * finStationaryDist b d x :=
        (Finset.sum_mul _ _ _).symm
    _ = finStationaryDist b d x := by rw [finTransitionMatrix_col_sum hBD x, one_mul]

/-- Uniqueness of the reversible stationary distribution on `Fin (N + 1)`: any normalized `π'`
satisfying detailed balance `K_{x,y} π'(y) = K_{y,x} π'(x)` coincides with `finStationaryDist`. -/
theorem finStationaryDist_unique_of_detailed_balance {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) {π' : Fin (N + 1) → ℝ}
    (hrev : ∀ x y : Fin (N + 1),
      finTransitionMatrix b d x y * π' y = finTransitionMatrix b d y x * π' x)
    (hsum : ∑ x : Fin (N + 1), π' x = 1) :
    π' = finStationaryDist b d := by
  have hprop : ∀ k : ℕ, ∀ hk : k < N + 1, π' ⟨k, hk⟩ = π' 0 * finPhi0 b d ⟨k, hk⟩ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (N + 1)) = 0 := Fin.ext rfl
      rw [h0, finPhi0_zero, one_pow, mul_one]
    | succ m ih =>
      intro hk
      have hmN : m < N := Nat.lt_of_succ_lt_succ hk
      let xm : Fin (N + 1) := ⟨m, Nat.lt_of_succ_lt hk⟩
      let xsucc : Fin (N + 1) := ⟨m + 1, hk⟩
      have hstep := hrev xm xsucc
      rw [finTransitionMatrix_of_succ_eq_val b d (rfl : xsucc.1 = xm.1 + 1),
        finTransitionMatrix_of_val_eq_succ b d (rfl : xsucc.1 = xm.1 + 1)] at hstep
      have hd_pos : 0 < d xsucc :=
        ((isFinBirthDeathRates_iff b d).mp hBD).2.2.2 xsucc (Nat.succ_pos m)
      have hsq : finPhi0 b d xsucc ^ 2 = finPhi0 b d xm ^ 2 * (b xm / d xsucc) := by
        rw [finPhi0_sq hBD xsucc, finPhi0_sq hBD xm, Finset.prod_range_succ,
          finRateRatio_of_lt b d hmN]
      calc π' xsucc
          = (b xm * π' xm) / d xsucc := eq_div_of_mul_eq hd_pos.ne' (by linarith [hstep])
        _ = (b xm * (π' 0 * finPhi0 b d xm ^ 2)) / d xsucc := by
            rw [ih (Nat.lt_of_succ_lt hk)]
        _ = π' 0 * (finPhi0 b d xm ^ 2 * (b xm / d xsucc)) := by ring
        _ = π' 0 * finPhi0 b d xsucc ^ 2 := by rw [hsq]
  have hπ_eq : ∀ x : Fin (N + 1), π' x = π' 0 * finPhi0 b d x ^ 2 :=
    fun ⟨k, hk⟩ ↦ hprop k hk
  have hsum_pos : 0 < ∑ x : Fin (N + 1), finPhi0 b d x ^ 2 :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < finPhi0 b d 0 ^ 2)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  have hπ0 : π' 0 = finNormConst0 b d ^ 2 := by
    have h1 : π' 0 * (∑ x : Fin (N + 1), finPhi0 b d x ^ 2) = 1 := by
      rw [Finset.mul_sum, ← hsum]
      exact (Finset.sum_congr rfl fun x _ ↦ hπ_eq x).symm
    rw [finNormConst0_def, div_pow, one_pow, Real.sq_sqrt hsum_pos.le, eq_div_iff hsum_pos.ne']
    exact h1
  ext x
  rw [hπ_eq x, hπ0, finStationaryDist_apply]

/-- Adjacent detailed-balance relation `d(x + 1) π(x + 1) = b(x) π(x)` on `ℕ` under
`IsSummableNatBirthDeathRates b d`. -/
theorem natStationaryDist_step_eq {b d : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates b d) (x : ℕ) :
    d (x + 1) * natStationaryDist b d (x + 1) = b x * natStationaryDist b d x := by
  have hRates : IsNatBirthDeathRates b d := ((isSummableNatBirthDeathRates_iff b d).mp hBD).1
  have hd_pos : 0 < d (x + 1) :=
    ((isNatBirthDeathRates_iff b d).mp hRates).2.2 (x + 1) (Nat.succ_pos x)
  have hphi : d (x + 1) * natPhi0 b d (x + 1) ^ 2 = b x * natPhi0 b d x ^ 2 := by
    rw [natPhi0_sq hRates (x + 1), natPhi0_sq hRates x, Finset.prod_range_succ]
    field_simp [hd_pos.ne']
  rw [natStationaryDist_apply, natStationaryDist_apply]
  calc d (x + 1) * (natNormConst0 b d ^ 2 * natPhi0 b d (x + 1) ^ 2)
      = natNormConst0 b d ^ 2 * (d (x + 1) * natPhi0 b d (x + 1) ^ 2) := by ring
    _ = natNormConst0 b d ^ 2 * (b x * natPhi0 b d x ^ 2) := by rw [hphi]
    _ = b x * (natNormConst0 b d ^ 2 * natPhi0 b d x ^ 2) := by ring

/-- Stationarity `(K π)(x) = π(x)` of `natStationaryDist b d` under `natTransitionApply` and
`IsSummableNatBirthDeathRates b d`. -/
theorem natTransitionApply_natStationaryDist {b d : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates b d) (x : ℕ) :
    natTransitionApply b d (natStationaryDist b d) x = natStationaryDist b d x := by
  rw [natTransitionApply_eq_add_generator, natBDGeneratorApply_natStationaryDist hBD x, add_zero]

/-- Uniqueness of the reversible stationary distribution on `ℕ`: any sequence `π'` with
`HasSum π' 1` satisfying `d(x + 1) π'(x + 1) = b(x) π'(x)` equals `natStationaryDist b d`. -/
theorem natStationaryDist_unique_of_detailed_balance {b d : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates b d) {π' : ℕ → ℝ}
    (hrev : ∀ x : ℕ, d (x + 1) * π' (x + 1) = b x * π' x)
    (hsum : HasSum π' 1) :
    π' = natStationaryDist b d := by
  rcases (isSummableNatBirthDeathRates_iff b d).mp hBD with ⟨hRates, hMem⟩
  have hprop : ∀ x : ℕ, π' x = π' 0 * natPhi0 b d x ^ 2 := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      have hd_pos : 0 < d (k + 1) :=
        ((isNatBirthDeathRates_iff b d).mp hRates).2.2 (k + 1) (Nat.succ_pos k)
      calc π' (k + 1)
          = (b k * π' k) / d (k + 1) := eq_div_of_mul_eq hd_pos.ne' (by linarith [hrev k])
        _ = π' 0 * (natPhi0 b d k ^ 2 * (b k / d (k + 1))) := by rw [ih]; ring
        _ = π' 0 * natPhi0 b d (k + 1) ^ 2 := by
            rw [natPhi0_sq hRates (k + 1), natPhi0_sq hRates k, Finset.prod_range_succ]
  have hphi_sum : Summable fun x : ℕ ↦ natPhi0 b d x ^ 2 := by
    have hs := hMem.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
  have htsum_pos : 0 < ∑' x : ℕ, natPhi0 b d x ^ 2 :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < natPhi0 b d 0 ^ 2)
      (hphi_sum.le_tsum 0 fun y _ ↦ sq_nonneg _)
  have hmul : HasSum π' (π' 0 * ∑' x : ℕ, natPhi0 b d x ^ 2) :=
    (hphi_sum.hasSum.mul_left (π' 0)).congr_fun hprop
  have hπ0 : π' 0 = natNormConst0 b d ^ 2 := by
    have h1 : π' 0 * (∑' x : ℕ, natPhi0 b d x ^ 2) = 1 := hmul.unique hsum
    rw [natNormConst0_def, div_pow, one_pow, Real.sq_sqrt htsum_pos.le,
      eq_div_iff htsum_pos.ne', h1]
  ext x
  rw [hprop x, hπ0, natStationaryDist_apply]

/-! ### Section 3: Symmetrized Matrix `𝒯`, Similarity, and Sharp Spectrum Bounds -/

/-- Symmetry `𝒯ᵀ = 𝒯` of the symmetrized transition matrix on `Fin (N + 1)`. -/
theorem finSymTransition_isSymm {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    (finSymTransition b d).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, finSymTransition_apply, finSymTransition_apply]
  by_cases h1 : x.1 = y.1
  · rw [show x = y from Fin.ext h1]
  · split_ifs <;> first | rfl | (exfalso; omega)

/-- Entrywise nonnegativity `𝒯_{x,y} ≥ 0` under `IsFinDiscreteBirthDeathRates`. -/
theorem finSymTransition_nonneg {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (x y : Fin (N + 1)) :
    0 ≤ finSymTransition b d x y := by
  rcases (isFinDiscreteBirthDeathRates_iff b d).mp hbd with ⟨_, hsum⟩
  rw [finSymTransition_apply]
  split_ifs with h1 h2 h3
  · linarith [(hsum x).2]
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Off-tridiagonal entries of `finSymTransition` vanish whenever `|x - y| ≥ 2`. -/
theorem finSymTransition_of_dist_ge_two {N : ℕ} (b d : Fin (N + 1) → ℝ)
    {x y : Fin (N + 1)} (hxy : 2 ≤ |(x.1 : ℤ) - (y.1 : ℤ)|) :
    finSymTransition b d x y = 0 := by
  rw [finSymTransition_apply]
  rcases le_abs.mp hxy with h | h <;> (split_ifs <;> first | rfl | (exfalso; omega))

/-- Diagonal entries `𝒯_{x,x} = 1 - b(x) - d(x)` of `finSymTransition`. -/
theorem finSymTransition_diag {N : ℕ} (b d : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finSymTransition b d x x = 1 - b x - d x := by
  simp

/-- Sub-diagonal entries `𝒯_{y+1, y} = √(b(y) d(y + 1))` of `finSymTransition`. -/
theorem finSymTransition_of_val_eq_succ {N : ℕ} (b d : Fin (N + 1) → ℝ)
    {x y : Fin (N + 1)} (hxy : x.1 = y.1 + 1) :
    finSymTransition b d x y = √(b y * d x) := by
  rw [finSymTransition_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Super-diagonal entries `𝒯_{x, x+1} = √(b(x) d(x + 1))` of `finSymTransition`. -/
theorem finSymTransition_of_succ_eq_val {N : ℕ} (b d : Fin (N + 1) → ℝ)
    {x y : Fin (N + 1)} (hyx : y.1 = x.1 + 1) :
    finSymTransition b d x y = √(b x * d y) := by
  rw [finSymTransition_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Identity `𝒯 = 1 - ℋᵈ` on `Fin (N + 1)`. -/
theorem finSymTransition_eq_one_sub_discreteHamiltonian {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finSymTransition b d = 1 - finDiscreteHamiltonian b d := by
  rw [finDiscreteHamiltonian_def, sub_sub_cancel]

/-- Similarity relation `ℋᵈ = Φ⁻¹ (1 - K) Φ` on `Fin (N + 1)`. -/
theorem finDiscreteHamiltonian_eq_conj_one_sub {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) :
    finDiscreteHamiltonian b d =
      (finPhiDiag b d)⁻¹ * (1 - finTransitionMatrix b d) * finPhiDiag b d := by
  have hsub : 1 - finTransitionMatrix b d = -finBDGenerator b d := by
    rw [finTransitionMatrix_eq_one_add_generator]; abel
  rw [finDiscreteHamiltonian_eq_quantumHamiltonian, finQuantumHamiltonian_eq_neg_inv_conj hBD,
    hsub, Matrix.mul_neg, Matrix.neg_mul]

/-- Similarity transformation `𝒯 = Φ⁻¹ K Φ` on `Fin (N + 1)`. -/
theorem finSymTransition_eq_conj {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) :
    finSymTransition b d = (finPhiDiag b d)⁻¹ * finTransitionMatrix b d * finPhiDiag b d := by
  have hdet : IsUnit (finPhiDiag b d).det := isUnit_iff_ne_zero.mpr (finPhiDiag_det_ne_zero hBD)
  have hinv : (finPhiDiag b d)⁻¹ * finPhiDiag b d = 1 := (finPhiDiag b d).nonsing_inv_mul hdet
  rw [finSymTransition_eq_one_sub_discreteHamiltonian, finDiscreteHamiltonian_eq_conj_one_sub hBD,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinv, sub_sub_cancel]

private lemma finPhiDiag_inv_eq_diagonal {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) :
    (finPhiDiag b d)⁻¹ = Matrix.diagonal fun z ↦ (finPhi0 b d z)⁻¹ := by
  have hdet : IsUnit (finPhiDiag b d).det := isUnit_iff_ne_zero.mpr (finPhiDiag_det_ne_zero hBD)
  have hmul : finPhiDiag b d * Matrix.diagonal (fun z ↦ (finPhi0 b d z)⁻¹) = 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [finPhiDiag_def, (finPhi0_pos hBD x).ne']
    · simp [finPhiDiag_def, hxy]
  calc (finPhiDiag b d)⁻¹
      = (finPhiDiag b d)⁻¹ * (finPhiDiag b d * Matrix.diagonal fun z ↦ (finPhi0 b d z)⁻¹) := by
          rw [hmul, Matrix.mul_one]
    _ = ((finPhiDiag b d)⁻¹ * finPhiDiag b d) * Matrix.diagonal fun z ↦ (finPhi0 b d z)⁻¹ :=
          (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.diagonal fun z ↦ (finPhi0 b d z)⁻¹ := by
          rw [(finPhiDiag b d).nonsing_inv_mul hdet, Matrix.one_mul]

/-- Entrywise similarity formula `𝒯_{x,y} = φ₀(x)⁻¹ K_{x,y} φ₀(y)` on `Fin (N + 1)`. -/
theorem finSymTransition_eq_phi0_conj {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (x y : Fin (N + 1)) :
    finSymTransition b d x y = (finPhi0 b d x)⁻¹ * finTransitionMatrix b d x y * finPhi0 b d y := by
  rw [finSymTransition_eq_conj hBD, finPhiDiag_inv_eq_diagonal hBD, finPhiDiag_def,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Entrywise stationary-root similarity `𝒯_{x,y} = π(x)⁻¹/² K_{x,y} π(y)¹/²` on `Fin (N + 1)`. -/
theorem finSymTransition_eq_sqrt_stationaryDist_conj {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (x y : Fin (N + 1)) :
    finSymTransition b d x y =
      (√(finStationaryDist b d x))⁻¹ * finTransitionMatrix b d x y *
        √(finStationaryDist b d y) := by
  have hsqrt : ∀ z : Fin (N + 1), √(finStationaryDist b d z) =
      finNormConst0 b d * finPhi0 b d z := fun z ↦ by
    rw [← finPhiHat_zero_sq hBD z, Real.sqrt_sq (by
      rw [finPhiHat_zero_apply hBD z]
      exact mul_nonneg (finNormConst0_pos b d).le (finPhi0_pos hBD z).le),
      finPhiHat_zero_apply hBD z]
  rw [hsqrt x, hsqrt y, finSymTransition_eq_phi0_conj hBD x y, mul_inv]
  have hd0 : finNormConst0 b d ≠ 0 := (finNormConst0_pos b d).ne'
  have hx0 : finPhi0 b d x ≠ 0 := (finPhi0_pos hBD x).ne'
  field_simp [hd0, hx0]

/-- Positive semi-definiteness of the discrete quantum Hamiltonian `ℋᵈ`. -/
theorem finDiscreteHamiltonian_posSemidef {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) :
    (finDiscreteHamiltonian b d).PosSemidef := by
  rw [finDiscreteHamiltonian_eq_quantumHamiltonian]
  exact finQuantumHamiltonian_posSemidef hBD

/-- Semi-infinite intertwining `(K(φ₀ u))(x) = φ₀(x) (𝒯 u)(x)` on `ℕ`. -/
theorem natTransitionApply_natPhi0_mul {b d : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates b d) (u : ℕ → ℝ) (x : ℕ) :
    natTransitionApply b d (fun y ↦ natPhi0 b d y * u y) x =
      natPhi0 b d x * natSymTransitionApply b d u x := by
  have hsym : natSymTransitionApply b d u x = u x - natQuantumHamiltonianApply b d u x := by
    rw [← natDiscreteHamiltonianApply_eq_quantumHamiltonianApply, natDiscreteHamiltonianApply_def]
    ring
  rw [natTransitionApply_eq_add_generator, natBDGeneratorApply_natPhi0_mul hBD u x, hsym]
  ring

/-- Eigenvalues `κ(n) = 1 - ℰᵈ(n)` of the discrete-time transition matrix `K` and symmetrized
matrix `𝒯` on `Fin (N + 1)`. -/
def finDiscreteKappa {N : ℕ} (b d : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates b d)
    (n : Fin (N + 1)) : ℝ :=
  1 - finEigenvalue b d hBD n

theorem finDiscreteKappa_def {N : ℕ} (b d : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates b d) :
    finDiscreteKappa b d hBD = fun n ↦ 1 - finEigenvalue b d hBD n := by
  rfl

@[simp]
theorem finDiscreteKappa_apply {N : ℕ} (b d : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates b d)
    (n : Fin (N + 1)) :
    finDiscreteKappa b d hBD n = 1 - finEigenvalue b d hBD n := by
  rfl

/-- Ground transition eigenvalue `κ(0) = 1`. -/
theorem finDiscreteKappa_zero {N : ℕ} {b d : Fin (N + 1) → ℝ} (hBD : IsFinBirthDeathRates b d) :
    finDiscreteKappa b d hBD 0 = 1 := by
  simp

/-- Discrete Hamiltonian eigenvector equation `ℋᵈ φ̂_n = ℰᵈ(n) φ̂_n` on `Fin (N + 1)`. -/
theorem finDiscreteHamiltonian_mulVec_finPhiHat {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (n : Fin (N + 1)) :
    finDiscreteHamiltonian b d *ᵥ finPhiHat b d hBD n =
      finEigenvalue b d hBD n • finPhiHat b d hBD n := by
  rw [finDiscreteHamiltonian_eq_quantumHamiltonian]
  exact finQuantumHamiltonian_mulVec_finPhiHat hBD n

/-- Symmetrized transition eigenvector equation `𝒯 φ̂_n = (1 - ℰᵈ(n)) φ̂_n` on `Fin (N + 1)`. -/
theorem finSymTransition_mulVec_finPhiHat {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (n : Fin (N + 1)) :
    finSymTransition b d *ᵥ finPhiHat b d hBD n =
      finDiscreteKappa b d hBD n • finPhiHat b d hBD n := by
  rw [finSymTransition_eq_one_sub_discreteHamiltonian, Matrix.sub_mulVec, Matrix.one_mulVec,
    finDiscreteHamiltonian_mulVec_finPhiHat hBD n, finDiscreteKappa_apply, sub_smul, one_smul]

/-- Transition matrix eigenvector equation `K(φ₀ φ̂_n) = κ(n) (φ₀ φ̂_n)` on `Fin (N + 1)`. -/
theorem finTransitionMatrix_mulVec_finPhi0_mul_finPhiHat {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (n : Fin (N + 1)) :
    (finTransitionMatrix b d *ᵥ fun x ↦ finPhi0 b d x * finPhiHat b d hBD n x) =
      finDiscreteKappa b d hBD n • fun x ↦ finPhi0 b d x * finPhiHat b d hBD n x := by
  rw [finTransitionMatrix_eq_one_add_generator, Matrix.add_mulVec, Matrix.one_mulVec,
    finBDGenerator_mulVec_finPhi0_mul_finPhiHat hBD n, finDiscreteKappa_apply]
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Spectral representation `K_{x,y} = φ̂₀(x) (∑_n κ(n) φ̂_n(x) φ̂_n(y)) φ̂₀(y)⁻¹` on
`Fin (N + 1)`. -/
theorem finTransitionMatrix_eq_spectral {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (x y : Fin (N + 1)) :
    finTransitionMatrix b d x y =
      finPhiHat b d hBD 0 x *
        (∑ n : Fin (N + 1),
          finDiscreteKappa b d hBD n * finPhiHat b d hBD n x * finPhiHat b d hBD n y) *
        (finPhiHat b d hBD 0 y)⁻¹ := by
  have hsym_spec : finSymTransition b d x y =
      ∑ n : Fin (N + 1),
        finDiscreteKappa b d hBD n * finPhiHat b d hBD n x * finPhiHat b d hBD n y := by
    calc finSymTransition b d x y
        = ∑ z : Fin (N + 1), finSymTransition b d x z * (if z = y then 1 else 0) := by simp
      _ = ∑ z : Fin (N + 1), finSymTransition b d x z *
            ∑ n : Fin (N + 1), finPhiHat b d hBD n z * finPhiHat b d hBD n y := by
          simp_rw [finPhiHat_complete hBD]
      _ = ∑ n : Fin (N + 1),
            (finSymTransition b d *ᵥ finPhiHat b d hBD n) x * finPhiHat b d hBD n y := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.sum_mul, Matrix.mulVec, dotProduct]
      _ = ∑ n : Fin (N + 1),
            finDiscreteKappa b d hBD n * finPhiHat b d hBD n x * finPhiHat b d hBD n y := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [finSymTransition_mulVec_finPhiHat hBD n, Pi.smul_apply, smul_eq_mul]
  have hT := finSymTransition_eq_phi0_conj hBD x y
  have hx0 : finPhi0 b d x ≠ 0 := (finPhi0_pos hBD x).ne'
  have hy0 : finPhi0 b d y ≠ 0 := (finPhi0_pos hBD y).ne'
  have hd0 : finNormConst0 b d ≠ 0 := (finNormConst0_pos b d).ne'
  have hK : finTransitionMatrix b d x y =
      finPhi0 b d x * finSymTransition b d x y * (finPhi0 b d y)⁻¹ := by
    rw [hT]; field_simp [hx0, hy0]
  rw [hK, hsym_spec, finPhiHat_zero_apply hBD x, finPhiHat_zero_apply hBD y]
  field_simp [hx0, hy0, hd0]

private lemma finFactorA_mulVec_castSucc {N : ℕ} (b d u : Fin (N + 1) → ℝ) (i : Fin N) :
    (finFactorA b d *ᵥ u) i.castSucc =
      √(b i.castSucc) * u i.castSucc - √(d i.succ) * u i.succ := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ y : Fin (N + 1), finFactorA b d i.castSucc y * u y =
      (if y = i.castSucc then √(b i.castSucc) * u i.castSucc else 0) +
        (if y = i.succ then -√(d i.succ) * u i.succ else 0) := fun y ↦ by
    have heq1 : y = i.castSucc ↔ y.1 = i.1 := by simp [Fin.ext_iff]
    have heq2 : y = i.succ ↔ y.1 = i.1 + 1 := by simp [Fin.ext_iff]
    rw [finFactorA_apply]
    by_cases hy1 : y = i.castSucc
    · subst hy1
      have hne : (i.castSucc : Fin (N + 1)) ≠ i.succ := by simp [Fin.ext_iff]
      simp [hne]
    · by_cases hy2 : y = i.succ
      · subst hy2
        simp [hy1]
      · have hne1 : i.1 ≠ y.1 := fun h ↦ hy1 (heq1.mpr h.symm)
        have hne2 : y.1 ≠ i.1 + 1 := fun h ↦ hy2 (heq2.mpr h)
        simp [Fin.val_castSucc, hne1, hne2, hy1, hy2]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma finFactorA_mulVec_last {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (u : Fin (N + 1) → ℝ) :
    (finFactorA b d *ᵥ u) (Fin.last N) = 0 := by
  rcases (isFinBirthDeathRates_iff b d).mp hBD with ⟨_, hbN, _, _⟩
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [finFactorA_apply]
  split_ifs with h1 h2
  · rw [hbN, Real.sqrt_zero, zero_mul]
  · exfalso; have := y.2; rw [Fin.val_last] at h2; omega
  · ring

/-- Exact sum-of-squares identity
`∑_x u(x) (ℋᵈ u)(x) + ∑_{i < N} (√(b(i)) u(i) + √(d(i + 1)) u(i + 1))² = 2 ∑_x (b(x) + d(x)) u(x)²`
on `Fin (N + 1)`. -/
theorem finDiscreteHamiltonian_quadratic_add_sum_sq {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (u : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), u x * (finDiscreteHamiltonian b d *ᵥ u) x) +
      (∑ i : Fin N, (√(b i.castSucc) * u i.castSucc + √(d i.succ) * u i.succ) ^ 2) =
      2 * ∑ x : Fin (N + 1), (b x + d x) * u x ^ 2 := by
  rcases (isFinBirthDeathRates_iff b d).mp hBD with ⟨_, hbN, hd0, _⟩
  have hquad : (∑ x : Fin (N + 1), u x * (finDiscreteHamiltonian b d *ᵥ u) x) =
      ∑ i : Fin N, (√(b i.castSucc) * u i.castSucc - √(d i.succ) * u i.succ) ^ 2 := by
    change u ⬝ᵥ (finDiscreteHamiltonian b d *ᵥ u) = _
    rw [finDiscreteHamiltonian_eq_quantumHamiltonian,
      finQuantumHamiltonian_eq_transpose_mul_self hBD, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct, Fin.sum_univ_castSucc, finFactorA_mulVec_last hBD u, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finFactorA_mulVec_castSucc, sq]
  rw [hquad, ← Finset.sum_add_distrib]
  have hpair : ∀ i : Fin N,
      (√(b i.castSucc) * u i.castSucc - √(d i.succ) * u i.succ) ^ 2 +
        (√(b i.castSucc) * u i.castSucc + √(d i.succ) * u i.succ) ^ 2 =
        2 * (b i.castSucc * u i.castSucc ^ 2) + 2 * (d i.succ * u i.succ ^ 2) := fun i ↦ by
    calc (√(b i.castSucc) * u i.castSucc - √(d i.succ) * u i.succ) ^ 2 +
            (√(b i.castSucc) * u i.castSucc + √(d i.succ) * u i.succ) ^ 2
        = 2 * (√(b i.castSucc) ^ 2 * u i.castSucc ^ 2) +
            2 * (√(d i.succ) ^ 2 * u i.succ ^ 2) := by ring
      _ = 2 * (b i.castSucc * u i.castSucc ^ 2) + 2 * (d i.succ * u i.succ ^ 2) := by
          rw [Real.sq_sqrt (hBD.B_nonneg _), Real.sq_sqrt (hBD.D_nonneg _)]
  simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_b : (∑ i : Fin N, b i.castSucc * u i.castSucc ^ 2) =
      ∑ x : Fin (N + 1), b x * u x ^ 2 := by
    rw [Fin.sum_univ_castSucc (f := fun x ↦ b x * u x ^ 2), hbN, zero_mul, add_zero]
  have hsum_d : (∑ i : Fin N, d i.succ * u i.succ ^ 2) =
      ∑ x : Fin (N + 1), d x * u x ^ 2 := by
    rw [Fin.sum_univ_succ (f := fun x ↦ d x * u x ^ 2), hd0, zero_mul, zero_add]
  rw [hsum_b, hsum_d, ← mul_add, ← Finset.sum_add_distrib]
  exact congr_arg (2 * ·) (Finset.sum_congr rfl fun x _ ↦ by ring)

/-- Strict upper bound `ℰᵈ(n) < 2` on all eigenvalues of `ℋᵈ` under
`IsFinDiscreteBirthDeathRates`. -/
theorem finEigenvalue_lt_two {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (n : Fin (N + 1)) :
    finEigenvalue b d hbd.toIsFinBirthDeathRates n < 2 := by
  rcases (isFinDiscreteBirthDeathRates_iff b d).mp hbd with ⟨hBD, hsum_lt⟩
  let u := finPhiHat b d hBD n
  have hnorm : ∑ x : Fin (N + 1), u x ^ 2 = 1 := by
    simpa [u, sq] using finPhiHat_orthonormal hBD n n
  have hquad : (∑ x : Fin (N + 1), u x * (finDiscreteHamiltonian b d *ᵥ u) x) =
      finEigenvalue b d hBD n := by
    calc ∑ x : Fin (N + 1), u x * (finDiscreteHamiltonian b d *ᵥ u) x
        = ∑ x : Fin (N + 1), finEigenvalue b d hBD n * u x ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [finDiscreteHamiltonian_mulVec_finPhiHat hBD n, Pi.smul_apply, smul_eq_mul]
            ring
      _ = finEigenvalue b d hBD n := by rw [← Finset.mul_sum, hnorm, mul_one]
  have hle : finEigenvalue b d hBD n ≤
      2 * ∑ x : Fin (N + 1), (b x + d x) * u x ^ 2 := by
    rw [← finDiscreteHamiltonian_quadratic_add_sum_sq hBD u, hquad]
    have hsq_nn : 0 ≤ ∑ i : Fin N,
        (√(b i.castSucc) * u i.castSucc + √(d i.succ) * u i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  have hgap : 0 < 2 - 2 * ∑ x : Fin (N + 1), (b x + d x) * u x ^ 2 := by
    have hrewrite : 2 - 2 * ∑ x : Fin (N + 1), (b x + d x) * u x ^ 2 =
        2 * ∑ x : Fin (N + 1), (1 - b x - d x) * u x ^ 2 := by
      nth_rw 1 [← mul_one (2 : ℝ), ← hnorm]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congr_arg (2 * ·) (Finset.sum_congr rfl fun x _ ↦ by ring)
    rw [hrewrite]
    have h0_pos : 0 < (1 - b 0 - d 0) * u 0 ^ 2 :=
      mul_pos (by linarith [(hsum_lt 0).2]) (sq_pos_of_pos (finPhiHat_zero_coord_pos hBD n))
    have hle_sum : (1 - b 0 - d 0) * u 0 ^ 2 ≤
        ∑ x : Fin (N + 1), (1 - b x - d x) * u x ^ 2 :=
      Finset.single_le_sum (f := fun x : Fin (N + 1) ↦ (1 - b x - d x) * u x ^ 2)
        (fun x _ ↦ mul_nonneg (by linarith [(hsum_lt x).2]) (sq_nonneg (u x)))
        (Finset.mem_univ 0)
    linarith
  linarith

/-- Sharp discrete Hamiltonian eigenvalue bounds `0 ≤ ℰᵈ(n) < 2` on `Fin (N + 1)`. -/
theorem finDiscreteHamiltonian_eigenvalue_bounds {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (n : Fin (N + 1)) :
    0 ≤ finEigenvalue b d hbd.toIsFinBirthDeathRates n ∧
      finEigenvalue b d hbd.toIsFinBirthDeathRates n < 2 :=
  ⟨finEigenvalue_nonneg hbd.toIsFinBirthDeathRates n, finEigenvalue_lt_two hbd n⟩

/-- Sharp transition spectrum bounds `-1 < κ(n) ≤ 1` on `Fin (N + 1)`, excluding `-1`. -/
theorem finDiscreteKappa_bounds {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (n : Fin (N + 1)) :
    -1 < finDiscreteKappa b d hbd.toIsFinBirthDeathRates n ∧
      finDiscreteKappa b d hbd.toIsFinBirthDeathRates n ≤ 1 := by
  rw [finDiscreteKappa_apply]
  exact ⟨by linarith [finEigenvalue_lt_two hbd n],
    by linarith [finEigenvalue_nonneg hbd.toIsFinBirthDeathRates n]⟩

/-- Strict contraction `|κ(n)| < 1` for every excited mode `n ≠ 0` on `Fin (N + 1)`. -/
theorem finDiscreteKappa_abs_lt_one {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) {n : Fin (N + 1)} (hn : n ≠ 0) :
    |finDiscreteKappa b d hbd.toIsFinBirthDeathRates n| < 1 := by
  rw [abs_lt, finDiscreteKappa_apply]
  exact ⟨by linarith [finEigenvalue_lt_two hbd n],
    by linarith [finEigenvalue_pos hbd.toIsFinBirthDeathRates hn]⟩

private lemma natDiscreteHamiltonian_partial_sum_sub_sq {b d : ℕ → ℝ}
    (hd0 : d 0 = 0) (hb : ∀ x : ℕ, 0 ≤ b x) (hd : ∀ x : ℕ, 0 ≤ d x) (u : ℕ → ℝ) (M : ℕ) :
    (∑ x ∈ Finset.range (M + 1), u x * natDiscreteHamiltonianApply b d u x) =
      (∑ x ∈ Finset.range M, (√(b x) * u x - √(d (x + 1)) * u (x + 1)) ^ 2) +
        b M * u M ^ 2 - √(b M * d (M + 1)) * u M * u (M + 1) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty,
      natDiscreteHamiltonianApply_eq_quantumHamiltonianApply, natQuantumHamiltonianApply_apply]
    simp only [↓reduceIte, hd0]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m)]
    simp only [natDiscreteHamiltonianApply_eq_quantumHamiltonianApply,
      natQuantumHamiltonianApply_apply, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsq : (√(b m) * u m - √(d (m + 1)) * u (m + 1)) ^ 2 =
        b m * u m ^ 2 - 2 * √(b m * d (m + 1)) * u m * u (m + 1) +
          d (m + 1) * u (m + 1) ^ 2 := by
      calc (√(b m) * u m - √(d (m + 1)) * u (m + 1)) ^ 2
          = √(b m) ^ 2 * u m ^ 2 - 2 * (√(b m) * √(d (m + 1))) * u m * u (m + 1) +
              √(d (m + 1)) ^ 2 * u (m + 1) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hb m), Real.sq_sqrt (hd (m + 1)), ← Real.sqrt_mul (hb m)]
    rw [hsq]
    ring

private lemma natDiscreteHamiltonian_partial_sum_add_sq {b d : ℕ → ℝ}
    (hd0 : d 0 = 0) (hb : ∀ x : ℕ, 0 ≤ b x) (hd : ∀ x : ℕ, 0 ≤ d x) (u : ℕ → ℝ) (M : ℕ) :
    (∑ x ∈ Finset.range (M + 1), u x * natDiscreteHamiltonianApply b d u x) +
      (∑ x ∈ Finset.range M, (√(b x) * u x + √(d (x + 1)) * u (x + 1)) ^ 2) =
      2 * (∑ x ∈ Finset.range (M + 1), (b x + d x) * u x ^ 2) -
        b M * u M ^ 2 - √(b M * d (M + 1)) * u M * u (M + 1) := by
  rw [natDiscreteHamiltonian_partial_sum_sub_sq hd0 hb hd u M]
  have hpair : (∑ x ∈ Finset.range M, (√(b x) * u x - √(d (x + 1)) * u (x + 1)) ^ 2) +
      (∑ x ∈ Finset.range M, (√(b x) * u x + √(d (x + 1)) * u (x + 1)) ^ 2) =
      2 * (∑ x ∈ Finset.range (M + 1), (b x + d x) * u x ^ 2) - 2 * (b M * u M ^ 2) := by
    induction M with
    | zero => simp [hd0]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m),
        Finset.sum_range_succ (n := m + 1)]
      have hstep : (√(b m) * u m - √(d (m + 1)) * u (m + 1)) ^ 2 +
          (√(b m) * u m + √(d (m + 1)) * u (m + 1)) ^ 2 =
          2 * (b m * u m ^ 2) + 2 * (d (m + 1) * u (m + 1) ^ 2) := by
        calc (√(b m) * u m - √(d (m + 1)) * u (m + 1)) ^ 2 +
              (√(b m) * u m + √(d (m + 1)) * u (m + 1)) ^ 2
            = 2 * (√(b m) ^ 2 * u m ^ 2) + 2 * (√(d (m + 1)) ^ 2 * u (m + 1) ^ 2) := by ring
          _ = _ := by rw [Real.sq_sqrt (hb m), Real.sq_sqrt (hd (m + 1))]
      linarith
  linarith

private lemma natBoundaryRem_tendsto_zero {b d : ℕ → ℝ} (hbd : IsNatDiscreteBirthDeathRates b d)
    {u : ℕ → ℝ} (hu_sq : Summable fun x : ℕ ↦ u x ^ 2) (s : ℝ) (hs : |s| ≤ 1) :
    Tendsto (fun M : ℕ ↦ b M * u M ^ 2 + s * (√(b M * d (M + 1)) * u M * u (M + 1)))
      atTop (𝓝 0) := by
  rcases (isNatDiscreteBirthDeathRates_iff b d).mp hbd with ⟨hS, hsum_lt⟩
  have hBD := ((isSummableNatBirthDeathRates_iff b d).mp hS).1
  have hb_nn := hBD.B_nonneg
  have hd_nn := hBD.D_nonneg
  have hmaj : Tendsto (fun M : ℕ ↦ u M ^ 2 + (u M ^ 2 + u (M + 1) ^ 2) / 2) atTop (𝓝 0) := by
    have h1 := hu_sq.tendsto_atTop_zero
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    simpa using h1.add ((h1.add h2).div_const 2)
  refine squeeze_zero_norm (fun M ↦ ?_) hmaj
  rw [Real.norm_eq_abs]
  have hb1 : b M ≤ 1 := by linarith [(hsum_lt M).2, hd_nn M]
  have hd1 : d (M + 1) ≤ 1 := by linarith [(hsum_lt (M + 1)).2, hb_nn (M + 1)]
  have hrad1 : √(b M * d (M + 1)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [hb1, hd_nn (M + 1), hd1])
  have hamgm : |u M * u (M + 1)| ≤ (u M ^ 2 + u (M + 1) ^ 2) / 2 := by
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (u M + u (M + 1))],
      by nlinarith [sq_nonneg (u M - u (M + 1))]⟩
  have hprod_le : |s * (√(b M * d (M + 1)) * u M * u (M + 1))| ≤
      (u M ^ 2 + u (M + 1) ^ 2) / 2 := by
    rw [show s * (√(b M * d (M + 1)) * u M * u (M + 1)) =
      (s * √(b M * d (M + 1))) * (u M * u (M + 1)) by ring, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsrad : |s| * √(b M * d (M + 1)) ≤ 1 := by
      nlinarith [abs_nonneg s, Real.sqrt_nonneg (b M * d (M + 1)), hs, hrad1]
    nlinarith [abs_nonneg (u M * u (M + 1)), hsrad, hamgm]
  have hb_abs : |b M * u M ^ 2| ≤ u M ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (hb_nn M) (sq_nonneg _))]
    nlinarith [sq_nonneg (u M), hb1]
  linarith [abs_add_le (b M * u M ^ 2) (s * (√(b M * d (M + 1)) * u M * u (M + 1))),
    hb_abs, hprod_le]

/-- Sharp eigenvalue bounds `0 ≤ E < 2` for any nonzero `ℓ²(ℕ)` eigenvector `u` of
`natDiscreteHamiltonianApply` under `IsNatDiscreteBirthDeathRates`. -/
theorem natDiscreteHamiltonianApply_eigenvalue_bounds {b d : ℕ → ℝ}
    (hbd : IsNatDiscreteBirthDeathRates b d) {u : lp (fun _ : ℕ ↦ ℝ) 2} {E : ℝ}
    (hu_ne : u ≠ 0) (heig : ∀ x : ℕ, natDiscreteHamiltonianApply b d u x = E * u x) :
    0 ≤ E ∧ E < 2 := by
  rcases (isNatDiscreteBirthDeathRates_iff b d).mp hbd with ⟨hS, hsum_lt⟩
  have hBD := ((isSummableNatBirthDeathRates_iff b d).mp hS).1
  have hd0 := ((isNatBirthDeathRates_iff b d).mp hBD).2.1
  have hb_nn := hBD.B_nonneg
  have hd_nn := hBD.D_nonneg
  have hu_sq : Summable fun x : ℕ ↦ u x ^ 2 := by
    have hs := (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
  have hbd_sq : Summable fun x : ℕ ↦ (b x + d x) * u x ^ 2 :=
    hu_sq.of_nonneg_of_le (fun x ↦ mul_nonneg (hsum_lt x).1.le (sq_nonneg _)) fun x ↦
      mul_le_of_le_one_left (sq_nonneg _) (hsum_lt x).2.le
  have hrem_sub : Tendsto
      (fun M : ℕ ↦ b M * u M ^ 2 - √(b M * d (M + 1)) * u M * u (M + 1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using
      natBoundaryRem_tendsto_zero hbd hu_sq (-1) (by norm_num)
  have hrem_add : Tendsto
      (fun M : ℕ ↦ b M * u M ^ 2 + √(b M * d (M + 1)) * u M * u (M + 1)) atTop (𝓝 0) := by
    simpa using natBoundaryRem_tendsto_zero hbd hu_sq 1 (by norm_num)
  have hlhs_lim : Tendsto
      (fun M : ℕ ↦ ∑ x ∈ Finset.range (M + 1), u x * natDiscreteHamiltonianApply b d u x)
      atTop (𝓝 (E * ∑' x : ℕ, u x ^ 2)) := by
    have heq : (fun M : ℕ ↦
        ∑ x ∈ Finset.range (M + 1), u x * natDiscreteHamiltonianApply b d u x) =
        fun M : ℕ ↦ E * ∑ x ∈ Finset.range (M + 1), u x ^ 2 := by
      ext M; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [heig x]; ring
    rw [heq]
    exact ((hu_sq.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul E)
  obtain ⟨x₀, hx₀⟩ : ∃ x : ℕ, u x ≠ 0 := by
    by_contra! hall
    exact hu_ne (lp.ext (funext hall))
  have htsum_pos : 0 < ∑' x : ℕ, u x ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hx₀) (hu_sq.le_tsum x₀ fun y _ ↦ sq_nonneg _)
  have hE_nonneg : 0 ≤ E := by
    have h0_le : 0 ≤ E * ∑' x : ℕ, u x ^ 2 :=
      le_of_tendsto_of_tendsto hrem_sub hlhs_lim <| Eventually.of_forall fun M ↦ by
        dsimp only
        rw [natDiscreteHamiltonian_partial_sum_sub_sq hd0 hb_nn hd_nn u M]
        linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.range M) ↦
          sq_nonneg (√(b x) * u x - √(d (x + 1)) * u (x + 1))]
    exact nonneg_of_mul_nonneg_left h0_le htsum_pos
  have hE_le : E * (∑' x : ℕ, u x ^ 2) ≤ 2 * ∑' x : ℕ, (b x + d x) * u x ^ 2 := by
    have hrhs_lim : Tendsto
        (fun M : ℕ ↦ 2 * (∑ x ∈ Finset.range (M + 1), (b x + d x) * u x ^ 2) -
          (b M * u M ^ 2 + √(b M * d (M + 1)) * u M * u (M + 1)))
        atTop (𝓝 (2 * ∑' x : ℕ, (b x + d x) * u x ^ 2)) := by
      simpa using
        (((hbd_sq.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul 2).sub hrem_add)
    refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim <| Eventually.of_forall fun M ↦ ?_
    dsimp only
    have hid := natDiscreteHamiltonian_partial_sum_add_sq hd0 hb_nn hd_nn u M
    linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.range M) ↦
      sq_nonneg (√(b x) * u x + √(d (x + 1)) * u (x + 1))]
  have hgap_sum : Summable fun x : ℕ ↦ (1 - b x - d x) * u x ^ 2 :=
    (hu_sq.sub hbd_sq).congr fun x ↦ by ring
  have hgap_pos : 0 < ∑' x : ℕ, (1 - b x - d x) * u x ^ 2 :=
    lt_of_lt_of_le (mul_pos (by linarith [(hsum_lt x₀).2]) (sq_pos_of_ne_zero hx₀))
      (hgap_sum.le_tsum x₀ fun y _ ↦ mul_nonneg (by linarith [(hsum_lt y).2]) (sq_nonneg _))
  have htsum_sub : (∑' x : ℕ, u x ^ 2) - (∑' x : ℕ, (b x + d x) * u x ^ 2) =
      ∑' x : ℕ, (1 - b x - d x) * u x ^ 2 := by
    rw [← Summable.tsum_sub hu_sq hbd_sq]
    exact tsum_congr fun x ↦ by ring
  have h2_sub : 0 < (2 - E) * ∑' x : ℕ, u x ^ 2 := by
    nlinarith [hE_le, hgap_pos, htsum_sub]
  exact ⟨hE_nonneg, by linarith [pos_of_mul_pos_left h2_sub htsum_pos.le]⟩

end Papers.arxiv_2212_10710
