module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Trivedi, Ram Singh, Anushaya
   Mohapatra, "The evolutionary stability of partial migration with Allee effects",
   arXiv:2203.00321 (v1), https://arxiv.org/abs/2203.00321. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00321.DarwinianDynamics
public import Papers.arxiv_2203_00321.Examples
public import Papers.arxiv_2203_00321.PopulationDynamics

/-!
# Evolutionarily Stable Partial Migration Strategy and Ideal Free Distribution

Zero-variance fixed-strategy dynamics, evolutionary stability characterization, two-habitat
payoff equalization, Ideal Free Distribution equivalence, Allee-threshold basin sharpness at
pure migration, and concrete benchmark instantiation for the coupled stage-structured partial
migration model of Trivedi, Singh, and Mohapatra (`arXiv:2203.00321v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00321.stableEquilibrium`,
  `Papers.arxiv_2203_00321.eq_stableEquilibrium_iff`: canonical locally asymptotically stable
  nonzero population equilibrium `x*(φ)` across all allocation strategies `φ ∈ [0, 1]`.
* `Papers.arxiv_2203_00321.fixedStrategySlice`,
  `Papers.arxiv_2203_00321.posFixedStrategySlice`,
  `Papers.arxiv_2203_00321.darwinian_sigma_zero_interior`,
  `Papers.arxiv_2203_00321.darwinian_sigma_zero_phi_zero`,
  `Papers.arxiv_2203_00321.darwinian_sigma_zero_phi_one_local_and_basin`,
  `Papers.arxiv_2203_00321.darwinian_sigma_zero_phi_one_not_forall_posCone_tendsto`:
  fixed-strategy invariance and asymptotic dynamics at `σ² = 0` for interior strategies
  `φ₀ ∈ (0, 1)`, pure residency `φ₀ = 0`, and pure migration `φ₀ = 1` (together with the sharp
  Allee persistence basin and extinction counterexample from small positive initial states).
* `Papers.arxiv_2203_00321.IsESS`,
  `Papers.arxiv_2203_00321.isESS_essStrategy`,
  `Papers.arxiv_2203_00321.isESS_iff_eq_essStrategy`,
  `Papers.arxiv_2203_00321.existsUnique_isESS`,
  `Papers.arxiv_2203_00321.darwinian_pos_sigma_ess`: definition, explicit formula, local
  asymptotic stability for small positive evolutionary speed `σ² > 0`, and uniqueness of the
  evolutionarily stable allocation strategy `φ*` across `[0, 1]`.
* `Papers.arxiv_2203_00321.migrantHabitatPayoff`,
  `Papers.arxiv_2203_00321.nonMigrantHabitatPayoff`,
  `Papers.arxiv_2203_00321.IsIFDStrategy`,
  `Papers.arxiv_2203_00321.isIFDStrategy_iff_eq_essStrategy`,
  `Papers.arxiv_2203_00321.isIFDStrategy_iff_isESS`,
  `Papers.arxiv_2203_00321.existsUnique_isIFDStrategy`: two-habitat reproductive payoffs at
  equilibrium, Ideal Free Distribution strategy predicate, uniqueness, and exact equivalence with
  evolutionary stability.
* `Papers.arxiv_2203_00321.example2_darwinian_sigma_zero_phi_one_counterexample`,
  `Papers.arxiv_2203_00321.example2_ess_and_ifd`: concrete rational-parameter benchmark
  instantiations witnessing joint satisfiability of all evolutionary and Ideal Free Distribution
  theorems.

## Source correspondence

Corresponds to `PM-Allee-Effect-Ess-V2.tex` (`arXiv:2203.00321v1`),
Sections 3 and 4:
* : `stableEquilibrium`, `eq_stableEquilibrium_iff`, `fixedStrategySlice`,
  `posFixedStrategySlice`, `darwinian_sigma_zero_interior`, `darwinian_sigma_zero_phi_zero`,
  `darwinian_sigma_zero_phi_one_local_and_basin`,
  `darwinian_sigma_zero_phi_one_not_forall_posCone_tendsto`.
* , , : `IsESS`, `not_isESS_zero`,
  `not_isESS_one`, `isESS_essStrategy`, `isESS_iff_eq_essStrategy`, `existsUnique_isESS`,
  `darwinian_pos_sigma_ess`.
* Section 4 payoff definition and : `migrantHabitatPayoff`,
  `nonMigrantHabitatPayoff`, `IsIFDStrategy`, `isIFDStrategy_iff_exists_equilibrium`,
  `migrantHabitatPayoff_eq_nonMigrantHabitatPayoff_iff`, `isIFDStrategy_iff_eq_essStrategy`,
  `isIFDStrategy_iff_isESS`, `existsUnique_isIFDStrategy`, `example2_ess_and_ifd`.

## Formalization Notes

At `σ² = 0` and pure migration `φ₀ = 1` (, item 3), the migrant Allee threshold
yields a second nonzero fixed point `(x̃_M / s_M, x̃_M, 0, 1)` and small strictly positive initial
conditions converge to `(0, 0, 0, 1)`; repaired in `darwinian_sigma_zero_phi_one_local_and_basin`
with counterexamples `darwinian_sigma_zero_phi_one_not_forall_posCone_tendsto` and
`example2_darwinian_sigma_zero_phi_one_counterexample` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2203_00321

open Filter Topology

/-! ### 1. Canonical Locally Stable Nonzero Equilibrium Map Across `[0, 1]` -/

/-- Canonical locally asymptotically stable nonzero population equilibrium `x*(φ)` for each
allocation strategy `φ ∈ [0, 1]`: `nonMigrantBoundaryEquilibrium` at `φ = 0`,
`migrantStableBoundaryEquilibrium` at `φ = 1`, and `upperPositiveEquilibrium` on `(0, 1)`. -/
noncomputable def stableEquilibrium (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) : Fin 3 → ℝ :=
  if φ = 0 then nonMigrantBoundaryEquilibrium fN sN
  else if φ = 1 then migrantStableBoundaryEquilibrium fM sM C₀
  else upperPositiveEquilibrium fM fN sM sN p q C₀ φ

theorem stableEquilibrium_def (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    stableEquilibrium fM fN sM sN p q C₀ φ =
      if φ = 0 then nonMigrantBoundaryEquilibrium fN sN
      else if φ = 1 then migrantStableBoundaryEquilibrium fM sM C₀
      else upperPositiveEquilibrium fM fN sM sN p q C₀ φ := by rfl

@[simp, grind =]
theorem stableEquilibrium_zero (fM fN : ℝ → ℝ) (sM sN p q C₀ : ℝ) :
    stableEquilibrium fM fN sM sN p q C₀ 0 = nonMigrantBoundaryEquilibrium fN sN := by
  simp [stableEquilibrium_def]

@[simp, grind =]
theorem stableEquilibrium_one (fM fN : ℝ → ℝ) (sM sN p q C₀ : ℝ) :
    stableEquilibrium fM fN sM sN p q C₀ 1 = migrantStableBoundaryEquilibrium fM sM C₀ := by
  simp [stableEquilibrium_def]

theorem stableEquilibrium_of_ne_zero_of_ne_one {φ : ℝ} (h0 : φ ≠ 0) (h1 : φ ≠ 1)
    (fM fN : ℝ → ℝ) (sM sN p q C₀ : ℝ) :
    stableEquilibrium fM fN sM sN p q C₀ φ = upperPositiveEquilibrium fM fN sM sN p q C₀ φ := by
  rw [stableEquilibrium_def, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]

theorem stableEquilibrium_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1)
    (fM fN : ℝ → ℝ) (sM sN p q C₀ : ℝ) :
    stableEquilibrium fM fN sM sN p q C₀ φ = upperPositiveEquilibrium fM fN sM sN p q C₀ φ :=
  stableEquilibrium_of_ne_zero_of_ne_one hφ.1.ne' hφ.2.ne fM fN sM sN p q C₀

theorem stableEquilibrium_mem_nonnegCone {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Icc 0 1) :
    stableEquilibrium fM fN sM sN p q C₀ φ ∈ nonnegCone := by
  rcases eq_or_lt_of_le hφ.1 with rfl | h0
  · rw [stableEquilibrium_zero]; exact nonMigrantBoundaryEquilibrium_mem_nonnegCone hH2
  · rcases eq_or_lt_of_le hφ.2 with rfl | h1
    · rw [stableEquilibrium_one]; exact migrantStableBoundaryEquilibrium_mem_nonnegCone hH1
    · rw [stableEquilibrium_of_mem_Ioo ⟨h0, h1⟩]
      exact posCone_subset_nonnegCone (upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 ⟨h0, h1⟩)

theorem stableEquilibrium_ne_zero {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Icc 0 1) :
    stableEquilibrium fM fN sM sN p q C₀ φ ≠ 0 := by
  rcases eq_or_lt_of_le hφ.1 with rfl | h0
  · rw [stableEquilibrium_zero]; exact nonMigrantBoundaryEquilibrium_ne_zero hH2
  · rcases eq_or_lt_of_le hφ.2 with rfl | h1
    · rw [stableEquilibrium_one]; exact migrantStableBoundaryEquilibrium_ne_zero hH1
    · rw [stableEquilibrium_of_mem_Ioo ⟨h0, h1⟩]
      intro hEq
      exact (upperEggEquilibrium_pos hH1 hH2 hH3 ⟨h0, h1⟩).ne' (by simpa using congrFun hEq 0)

theorem popStep_stableEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Icc 0 1) :
    popStep fM fN sM sN p q φ (stableEquilibrium fM fN sM sN p q C₀ φ) =
      stableEquilibrium fM fN sM sN p q C₀ φ := by
  rcases eq_or_lt_of_le hφ.1 with rfl | h0
  · rw [stableEquilibrium_zero]; exact popStep_nonMigrantBoundaryEquilibrium hH2
  · rcases eq_or_lt_of_le hφ.2 with rfl | h1
    · rw [stableEquilibrium_one]; exact popStep_migrantStableBoundaryEquilibrium hH1
    · rw [stableEquilibrium_of_mem_Ioo ⟨h0, h1⟩]
      exact popStep_upperPositiveEquilibrium hH1 hH2 hH3 ⟨h0, h1⟩

theorem r0_stableEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Icc 0 1) :
    r0 fM fN sM sN p q (stableEquilibrium fM fN sM sN p q C₀ φ) φ = 1 := by
  rcases eq_or_lt_of_le hφ.1 with rfl | h0
  · rw [stableEquilibrium_zero, r0_apply]
    have hzn : competingNonMigrant q (nonMigrantBoundaryEquilibrium fN sN) =
        nonMigrantCarryingCapacity fN sN := by simp [competingNonMigrant_apply]
    rw [hzn, mul_fN_nonMigrantCarryingCapacity hH2]
    ring
  · rcases eq_or_lt_of_le hφ.2 with rfl | h1
    · rw [stableEquilibrium_one, r0_apply]
      have hzm : competingMigrant p (migrantStableBoundaryEquilibrium fM sM C₀) =
          migrantCarryingCapacity fM sM C₀ := by simp [competingMigrant_apply]
      rw [hzm, mul_fM_migrantCarryingCapacity hH1]
      ring
    · rw [stableEquilibrium_of_mem_Ioo ⟨h0, h1⟩]
      exact r0_upperPositiveEquilibrium hH1 hH2 hH3 ⟨h0, h1⟩

theorem isDiscreteLocallyAsymptoticallyStable_stableEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Icc 0 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ)
      (stableEquilibrium fM fN sM sN p q C₀ φ) := by
  rcases eq_or_lt_of_le hφ.1 with rfl | h0
  · rw [stableEquilibrium_zero]
    exact isDiscreteLocallyAsymptoticallyStable_nonMigrantBoundaryEquilibrium
      hH1 hH2 hH3.p_pos.le hH3.q_pos.le
  · rcases eq_or_lt_of_le hφ.2 with rfl | h1
    · rw [stableEquilibrium_one]
      exact isDiscreteLocallyAsymptoticallyStable_migrantStableBoundaryEquilibrium
        hH1 hH2 hH3.p_pos.le hH3.q_pos.le
    · rw [stableEquilibrium_of_mem_Ioo ⟨h0, h1⟩]
      exact isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium hH1 hH2 hH3 ⟨h0, h1⟩

/-- Across all allocation strategies `φ ∈ [0, 1]`, a nonzero population vector `x ∈ nonnegCone`
is a locally asymptotically stable fixed point of `popStep` if and only if it equals
`stableEquilibrium`. -/
theorem eq_stableEquilibrium_iff {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Icc 0 1)
    (hx : x ∈ nonnegCone) (hne : x ≠ 0) :
    (popStep fM fN sM sN p q φ x = x ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x) ↔
      x = stableEquilibrium fM fN sM sN p q C₀ φ := by
  constructor
  · rintro ⟨hfix, hstab⟩
    obtain ⟨x₀, _, huniq⟩ := existsUnique_nonzero_locallyStable_equilibrium hH1 hH2 hH3 hφ
    have hx_eq := huniq x ⟨hx, hne, hfix, hstab⟩
    have hs_eq := huniq (stableEquilibrium fM fN sM sN p q C₀ φ)
      ⟨stableEquilibrium_mem_nonnegCone hH1 hH2 hH3 hφ,
        stableEquilibrium_ne_zero hH1 hH2 hH3 hφ,
        popStep_stableEquilibrium hH1 hH2 hH3 hφ,
        isDiscreteLocallyAsymptoticallyStable_stableEquilibrium hH1 hH2 hH3 hφ⟩
    exact hx_eq.trans hs_eq.symm
  · rintro rfl
    exact ⟨popStep_stableEquilibrium hH1 hH2 hH3 hφ,
      isDiscreteLocallyAsymptoticallyStable_stableEquilibrium hH1 hH2 hH3 hφ⟩

/-! ### 2. Zero-Variance Coupled Dynamics (`σ² = 0`) and Allee Basin Sharpness -/

/-- Nonnegative fixed-strategy slice `{(x, φ) ∈ ℝ³₊ × ℝ | φ = φ₀}` in `Fin 4 → ℝ`. -/
def fixedStrategySlice (φ₀ : ℝ) : Set (Fin 4 → ℝ) :=
  {y | darwinianPop y ∈ nonnegCone ∧ y 3 = φ₀}

theorem fixedStrategySlice_def (φ₀ : ℝ) :
    fixedStrategySlice φ₀ = {y | darwinianPop y ∈ nonnegCone ∧ y 3 = φ₀} := by rfl

@[simp, grind =]
theorem mem_fixedStrategySlice_iff {φ₀ : ℝ} {y : Fin 4 → ℝ} :
    y ∈ fixedStrategySlice φ₀ ↔ darwinianPop y ∈ nonnegCone ∧ y 3 = φ₀ := by rfl

/-- Strictly positive fixed-strategy slice `{(x, φ) ∈ ℝ³_{>0} × ℝ | φ = φ₀}` in `Fin 4 → ℝ`. -/
def posFixedStrategySlice (φ₀ : ℝ) : Set (Fin 4 → ℝ) :=
  {y | darwinianPop y ∈ posCone ∧ y 3 = φ₀}

theorem posFixedStrategySlice_def (φ₀ : ℝ) :
    posFixedStrategySlice φ₀ = {y | darwinianPop y ∈ posCone ∧ y 3 = φ₀} := by rfl

@[simp, grind =]
theorem mem_posFixedStrategySlice_iff {φ₀ : ℝ} {y : Fin 4 → ℝ} :
    y ∈ posFixedStrategySlice φ₀ ↔ darwinianPop y ∈ posCone ∧ y 3 = φ₀ := by rfl

theorem posFixedStrategySlice_subset_fixedStrategySlice (φ₀ : ℝ) :
    posFixedStrategySlice φ₀ ⊆ fixedStrategySlice φ₀ :=
  fun _ ⟨hx, hφ⟩ ↦ ⟨posCone_subset_nonnegCone hx, hφ⟩

/-- Forward invariance of `fixedStrategySlice φ₀` (`φ₀ ∈ [0, 1]`) under `darwinianStep` when
`σ² = 0`. -/
theorem darwinianStep_zero_mapsTo_fixedStrategySlice {fM fN : ℝ → ℝ} {sM sN p q C₀ φ₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hφ₀ : φ₀ ∈ Set.Icc 0 1) :
    Set.MapsTo (darwinianStep fM fN sM sN p q 0)
      (fixedStrategySlice φ₀) (fixedStrategySlice φ₀) := by
  rintro y ⟨hx, h3⟩
  have hy : y = darwinianState (darwinianPop y) φ₀ := by
    rw [← h3, darwinianState_pop_three]
  rw [hy, darwinianStep_zero_sigma]
  exact ⟨by
      rw [darwinianPop_darwinianState]
      exact popStep_mem_nonnegCone hH1.hnonneg (fun _ hz ↦ hH2.nonneg hz)
        hH1.sM_pos.le hH2.sN_pos.le hp hq hφ₀ hx,
    darwinianState_three _ _⟩

private lemma continuous_darwinianState_left (φ₀ : ℝ) :
    Continuous (fun x : Fin 3 → ℝ ↦ darwinianState x φ₀) :=
  continuous_darwinianState.comp (Continuous.prodMk_left φ₀)

private lemma darwinianState_zero_zero : darwinianState 0 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma darwinianPop_zero_vec : darwinianPop 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma darwinianStep_zero_iterate_of_three_eq (fM fN : ℝ → ℝ) (sM sN p q φ₀ : ℝ)
    {y : Fin 4 → ℝ} (h3 : y 3 = φ₀) (n : ℕ) :
    (darwinianStep fM fN sM sN p q 0)^[n] y =
      darwinianState ((popStep fM fN sM sN p q φ₀)^[n] (darwinianPop y)) φ₀ := by
  have hy : y = darwinianState (darwinianPop y) φ₀ := by
    rw [← h3, darwinianState_pop_three]
  conv_lhs => rw [hy]
  exact darwinianStep_zero_sigma_iterate fM fN sM sN p q (darwinianPop y) φ₀ n

private lemma isDiscreteLyapunovStableIn_darwinianStep_zero_iff
    (fM fN : ℝ → ℝ) (sM sN p q φ₀ : ℝ) (s : Set (Fin 3 → ℝ)) (xstar : Fin 3 → ℝ) :
    Dynamics.IsDiscreteLyapunovStableIn (darwinianStep fM fN sM sN p q 0)
        {y : Fin 4 → ℝ | darwinianPop y ∈ s ∧ y 3 = φ₀} (darwinianState xstar φ₀) ↔
      Dynamics.IsDiscreteLyapunovStableIn (popStep fM fN sM sN p q φ₀) s xstar := by
  rw [Dynamics.isDiscreteLyapunovStableIn_iff, Dynamics.isDiscreteLyapunovStableIn_iff]
  have hcont_emb := continuous_darwinianState_left φ₀
  constructor
  · intro hg U hU
    have hU' : darwinianPop ⁻¹' U ∈ 𝓝 (darwinianState xstar φ₀) :=
      continuous_darwinianPop.continuousAt.preimage_mem_nhds
        (by simpa [darwinianPop_darwinianState] using hU)
    obtain ⟨V', hV', hUV'⟩ := hg (darwinianPop ⁻¹' U) hU'
    refine ⟨(fun x ↦ darwinianState x φ₀) ⁻¹' V',
      hcont_emb.continuousAt.preimage_mem_nhds hV', fun x hxs hxV n ↦ ?_⟩
    have hmem := hUV' (darwinianState x φ₀) ⟨by simpa using hxs, darwinianState_three x φ₀⟩ hxV n
    simpa [darwinianStep_zero_sigma_iterate] using hmem
  · intro hf U' hU'
    obtain ⟨V, hV, hUV⟩ := hf ((fun x ↦ darwinianState x φ₀) ⁻¹' U')
      (hcont_emb.continuousAt.preimage_mem_nhds hU')
    have hV' : darwinianPop ⁻¹' V ∈ 𝓝 (darwinianState xstar φ₀) :=
      continuous_darwinianPop.continuousAt.preimage_mem_nhds
        (by simpa [darwinianPop_darwinianState] using hV)
    refine ⟨darwinianPop ⁻¹' V, hV', fun y ⟨hys, hy3⟩ hyV n ↦ ?_⟩
    rw [darwinianStep_zero_iterate_of_three_eq fM fN sM sN p q φ₀ hy3 n]
    exact hUV (darwinianPop y) hys hyV n

private lemma isDiscreteLocallyAsymptoticallyStableIn_darwinianStep_zero_iff
    (fM fN : ℝ → ℝ) (sM sN p q φ₀ : ℝ) (s : Set (Fin 3 → ℝ)) (xstar : Fin 3 → ℝ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
        {y : Fin 4 → ℝ | darwinianPop y ∈ s ∧ y 3 = φ₀} (darwinianState xstar φ₀) ↔
      Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (popStep fM fN sM sN p q φ₀) s xstar := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStableIn_def,
    Dynamics.isDiscreteLocallyAsymptoticallyStableIn_def,
    isDiscreteLyapunovStableIn_darwinianStep_zero_iff]
  refine and_congr_right' ?_
  have hcont_emb := continuous_darwinianState_left φ₀
  constructor
  · rintro ⟨W', hW', hattr⟩
    refine ⟨(fun x ↦ darwinianState x φ₀) ⁻¹' W',
      hcont_emb.continuousAt.preimage_mem_nhds hW', fun x hxs hxW ↦ ?_⟩
    have ht := hattr (darwinianState x φ₀) ⟨by simpa using hxs, darwinianState_three x φ₀⟩ hxW
    simp_rw [darwinianStep_zero_sigma_iterate] at ht
    exact (tendsto_darwinianState_iff.mp ht).1
  · rintro ⟨W, hW, hattr⟩
    have hW' : darwinianPop ⁻¹' W ∈ 𝓝 (darwinianState xstar φ₀) :=
      continuous_darwinianPop.continuousAt.preimage_mem_nhds
        (by simpa [darwinianPop_darwinianState] using hW)
    refine ⟨darwinianPop ⁻¹' W, hW', fun y ⟨hys, hy3⟩ hyW ↦ ?_⟩
    simp_rw [darwinianStep_zero_iterate_of_three_eq fM fN sM sN p q φ₀ hy3]
    exact tendsto_darwinianState_iff.mpr ⟨hattr (darwinianPop y) hys hyW, tendsto_const_nhds⟩

/-- At `σ² = 0`, `(x*, φ₀)` is locally asymptotically stable relative to the fixed-strategy
hyperplane `{y | y 3 = φ₀}` if and only if `x*` is locally asymptotically stable for
`popStep ... φ₀`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_strategyHyperplane_iff
    (fM fN : ℝ → ℝ) (sM sN p q φ₀ : ℝ) (xstar : Fin 3 → ℝ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
        {y : Fin 4 → ℝ | y 3 = φ₀} (darwinianState xstar φ₀) ↔
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ₀) xstar := by
  have hset : {y : Fin 4 → ℝ | y 3 = φ₀} =
      {y : Fin 4 → ℝ | darwinianPop y ∈ (Set.univ : Set (Fin 3 → ℝ)) ∧ y 3 = φ₀} := by
    ext y; simp
  rw [hset, isDiscreteLocallyAsymptoticallyStableIn_darwinianStep_zero_iff,
    Dynamics.isDiscreteLocallyAsymptoticallyStable_def]

/-- **Zero-variance interior dynamics (`φ₀ ∈ (0, 1)`)**: `(x*(φ₀), φ₀)` is a positive fixed point
of `darwinianStep ... 0` that is locally asymptotically stable on `posFixedStrategySlice φ₀` and
on `{y | y 3 = φ₀}`, and is the unique locally asymptotically stable positive fixed point on that
slice. -/
theorem darwinian_sigma_zero_interior {fM fN : ℝ → ℝ} {sM sN p q C₀ φ₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ₀ : φ₀ ∈ Set.Ioo 0 1) :
    let xstar := upperPositiveEquilibrium fM fN sM sN p q C₀ φ₀
    xstar ∈ posCone ∧
      darwinianStep fM fN sM sN p q 0 (darwinianState xstar φ₀) = darwinianState xstar φ₀ ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
        (posFixedStrategySlice φ₀) (darwinianState xstar φ₀) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
        {y : Fin 4 → ℝ | y 3 = φ₀} (darwinianState xstar φ₀) ∧
      ∀ y ∈ posFixedStrategySlice φ₀,
        darwinianStep fM fN sM sN p q 0 y = y →
        Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
          (posFixedStrategySlice φ₀) y →
        y = darwinianState xstar φ₀ := by
  intro xstar
  have hx_pos : xstar ∈ posCone := upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ₀
  have hfix : darwinianStep fM fN sM sN p q 0 (darwinianState xstar φ₀) =
      darwinianState xstar φ₀ := by
    rw [darwinianStep_zero_sigma, popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ₀]
  have hstab_hyp : Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (darwinianStep fM fN sM sN p q 0) {y : Fin 4 → ℝ | y 3 = φ₀}
      (darwinianState xstar φ₀) :=
    (isDiscreteLocallyAsymptoticallyStableIn_strategyHyperplane_iff _ _ _ _ _ _ φ₀ xstar).mpr
      (isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium hH1 hH2 hH3 hφ₀)
  have hstab_pos : Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (darwinianStep fM fN sM sN p q 0) (posFixedStrategySlice φ₀)
      (darwinianState xstar φ₀) :=
    hstab_hyp.mono fun _ hy ↦ hy.2
  refine ⟨hx_pos, hfix, hstab_pos, hstab_hyp, fun y ⟨hy_pos, hy3⟩ hy_fix hy_stab ↦ ?_⟩
  have hy_eta : y = darwinianState (darwinianPop y) φ₀ := by
    rw [← hy3, darwinianState_pop_three]
  have hpop_fix : popStep fM fN sM sN p q φ₀ (darwinianPop y) = darwinianPop y := by
    simpa [hy3] using congrArg darwinianPop hy_fix
  have hpop_stab : Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (popStep fM fN sM sN p q φ₀)
      posCone (darwinianPop y) := by
    rw [← isDiscreteLocallyAsymptoticallyStableIn_darwinianStep_zero_iff]
    simpa [posFixedStrategySlice_def, ← hy_eta] using hy_stab
  have hpop_eq : darwinianPop y = xstar :=
    (posEquilibrium_eq_upper_or_lt_crit hH1 hH2 hH3 hφ₀ hy_pos hpop_fix).resolve_right fun hlt ↦
      not_isDiscreteLocallyAsymptoticallyStableIn_of_lt_crit hH1 hH2 hH3 hφ₀ hy_pos hpop_fix hlt
        hpop_stab
  rw [hy_eta, hpop_eq]

/-- **Zero-variance pure non-migrant dynamics (`φ₀ = 0`)**: `(x̃_N / s_N, 0, x̃_N, 0)` is the
unique nonzero fixed point of `darwinianStep ... 0` in `fixedStrategySlice 0`, attracts every
positive initial condition `(x₀, 0)` with `x₀ ∈ posCone`, and is globally asymptotically stable
relative to `posFixedStrategySlice 0` and locally asymptotically stable on `{y | y 3 = 0}`. -/
theorem darwinian_sigma_zero_phi_zero {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let ystar := darwinianState (nonMigrantBoundaryEquilibrium fN sN) 0
    {y : Fin 4 → ℝ |
        y ∈ fixedStrategySlice 0 ∧ y ≠ 0 ∧ darwinianStep fM fN sM sN p q 0 y = y} = {ystar} ∧
      (∀ x₀ ∈ posCone,
        Tendsto (fun n : ℕ ↦ (darwinianStep fM fN sM sN p q 0)^[n] (darwinianState x₀ 0))
          atTop (𝓝 ystar)) ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
        (posFixedStrategySlice 0) ystar ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
        {y : Fin 4 → ℝ | y 3 = 0} ystar := by
  intro ystar
  have huniq_set : {y : Fin 4 → ℝ |
      y ∈ fixedStrategySlice 0 ∧ y ≠ 0 ∧ darwinianStep fM fN sM sN p q 0 y = y} = {ystar} := by
    ext y
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hy_nn, hy3⟩, hy_ne, hy_fix⟩
      have hy_eta : y = darwinianState (darwinianPop y) 0 := by
        rw [← hy3, darwinianState_pop_three]
      have hpop_ne : darwinianPop y ≠ 0 := fun h0 ↦ hy_ne (by
        rw [hy_eta, h0, darwinianState_zero_zero])
      have hpop_fix : popStep fM fN sM sN p q 0 (darwinianPop y) = darwinianPop y := by
        simpa [hy3] using congrArg darwinianPop hy_fix
      have hmem : darwinianPop y ∈
          {x : Fin 3 → ℝ | x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 0 x = x} :=
        ⟨hy_nn, hpop_ne, hpop_fix⟩
      rw [nonMigrantBoundaryEquilibrium_unique_nonzero hH2, Set.mem_singleton_iff] at hmem
      rw [hy_eta, hmem]
    · rintro rfl
      refine ⟨⟨by simpa [ystar] using nonMigrantBoundaryEquilibrium_mem_nonnegCone hH2,
          darwinianState_three _ _⟩,
        fun h0 ↦ nonMigrantBoundaryEquilibrium_ne_zero hH2
          (by simpa [ystar, darwinianPop_zero_vec] using congrArg darwinianPop h0),
        by simp [ystar, popStep_nonMigrantBoundaryEquilibrium hH2]⟩
  have htend_pos : ∀ x₀ ∈ posCone,
      Tendsto (fun n : ℕ ↦ (darwinianStep fM fN sM sN p q 0)^[n] (darwinianState x₀ 0))
        atTop (𝓝 ystar) := fun x₀ hx₀ ↦ by
    simp_rw [darwinianStep_zero_sigma_iterate]
    exact tendsto_darwinianState_iff.mpr
      ⟨tendsto_iterate_popStep_zero_of_pos hH1 hH2 hp hq hx₀, tendsto_const_nhds⟩
  have hstab_hyp : Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (darwinianStep fM fN sM sN p q 0) {y : Fin 4 → ℝ | y 3 = 0} ystar :=
    (isDiscreteLocallyAsymptoticallyStableIn_strategyHyperplane_iff _ _ _ _ _ _ 0 _).mpr
      (isDiscreteLocallyAsymptoticallyStable_nonMigrantBoundaryEquilibrium hH1 hH2 hp hq)
  have hglob : Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (darwinianStep fM fN sM sN p q 0) (posFixedStrategySlice 0) ystar := by
    rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_def]
    refine ⟨hstab_hyp.isDiscreteLyapunovStableIn.mono fun _ hy ↦ hy.2, fun y ⟨hy_pos, hy3⟩ ↦ ?_⟩
    have hy_eta : y = darwinianState (darwinianPop y) 0 := by
      rw [← hy3, darwinianState_pop_three]
    rw [hy_eta]
    exact htend_pos (darwinianPop y) hy_pos
  exact ⟨huniq_set, htend_pos, hglob, hstab_hyp⟩

/-- **Zero-variance pure migrant dynamics (`φ₀ = 1` — local stability and Allee persistence
basin)**: `(x̂_M / s_M, x̂_M, 0, 1)` is locally asymptotically stable on `{y | y 3 = 1}`, is the
unique locally asymptotically stable non-extinction fixed point (`darwinianPop y ≠ 0`) in
`fixedStrategySlice 1`, and attracts every initial condition `(x₀, 1)` in the supercritical Allee
persistence basin `s_M x₀ 0 > x̃_M` and `s_M (popStep ... 1 x₀ 0) > x̃_M`. -/
theorem darwinian_sigma_zero_phi_one_local_and_basin {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let ystar := darwinianState (migrantStableBoundaryEquilibrium fM sM C₀) 1
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
        {y : Fin 4 → ℝ | y 3 = 1} ystar ∧
      {y : Fin 4 → ℝ |
        y ∈ fixedStrategySlice 1 ∧ darwinianPop y ≠ 0 ∧
        darwinianStep fM fN sM sN p q 0 y = y ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
          (fixedStrategySlice 1) y} = {ystar} ∧
      (∀ x₀ : Fin 3 → ℝ,
        migrantAlleeThreshold fM sM C₀ < sM * (popStep fM fN sM sN p q 1 x₀ 0) →
        migrantAlleeThreshold fM sM C₀ < sM * x₀ 0 →
        Tendsto (fun n : ℕ ↦ (darwinianStep fM fN sM sN p q 0)^[n] (darwinianState x₀ 1))
          atTop (𝓝 ystar)) := by
  intro ystar
  have hstab_hyp : Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (darwinianStep fM fN sM sN p q 0) {y : Fin 4 → ℝ | y 3 = 1} ystar :=
    (isDiscreteLocallyAsymptoticallyStableIn_strategyHyperplane_iff _ _ _ _ _ _ 1 _).mpr
      (isDiscreteLocallyAsymptoticallyStable_migrantStableBoundaryEquilibrium hH1 hH2 hp hq)
  refine ⟨hstab_hyp, ?_, fun x₀ hu hv ↦ ?_⟩
  · ext y
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hy_nn, hy3⟩, hy_ne, hy_fix, hy_stab⟩
      have hy_eta : y = darwinianState (darwinianPop y) 1 := by
        rw [← hy3, darwinianState_pop_three]
      have hpop_fix : popStep fM fN sM sN p q 1 (darwinianPop y) = darwinianPop y := by
        simpa [hy3] using congrArg darwinianPop hy_fix
      have hpop_stab : Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
          (popStep fM fN sM sN p q 1) nonnegCone (darwinianPop y) := by
        rw [← isDiscreteLocallyAsymptoticallyStableIn_darwinianStep_zero_iff]
        simpa [fixedStrategySlice_def, ← hy_eta] using hy_stab
      have hmem : darwinianPop y ∈
          {x : Fin 3 → ℝ | x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 1 x = x} :=
        ⟨hy_nn, hy_ne, hpop_fix⟩
      rw [migrant_nonzero_fixedPoints_eq_pair hH1, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      have hpop_eq : darwinianPop y = migrantStableBoundaryEquilibrium fM sM C₀ :=
        hmem.resolve_left fun hEq ↦
          not_isDiscreteLyapunovStableIn_migrantThresholdBoundaryEquilibrium hH1 hH2 hp hq
            (hEq ▸ hpop_stab.isDiscreteLyapunovStableIn)
      rw [hy_eta, hpop_eq]
    · rintro rfl
      exact ⟨⟨by simpa [ystar] using migrantStableBoundaryEquilibrium_mem_nonnegCone hH1,
          darwinianState_three _ _⟩,
        by simpa [ystar] using migrantStableBoundaryEquilibrium_ne_zero hH1,
        by simp [ystar, popStep_migrantStableBoundaryEquilibrium hH1],
        hstab_hyp.mono fun _ hy ↦ hy.2⟩
  · simp_rw [darwinianStep_zero_sigma_iterate]
    exact tendsto_darwinianState_iff.mpr
      ⟨tendsto_iterate_popStep_one_of_gt_threshold hH1 hu hv, tendsto_const_nhds⟩

/-- **Counterexample to global convergence from arbitrary `x₀ ∈ posCone` at `φ₀ = 1` (`σ² = 0`)**:
`fixedStrategySlice 1` admits two distinct non-extinction fixed points (`(x̃_M / s_M, x̃_M, 0, 1)`
and `(x̂_M / s_M, x̂_M, 0, 1)`), and there exist strictly positive initial abundances `x₀ ∈ posCone`
whose orbits `(darwinianStep ... 0)^[n] (darwinianState x₀ 1)` converge to the extinction slice
point `(0, 0, 0, 1)` rather than `(x̂_M / s_M, x̂_M, 0, 1)`. -/
theorem darwinian_sigma_zero_phi_one_not_forall_posCone_tendsto
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    darwinianState (migrantThresholdBoundaryEquilibrium fM sM C₀) 1 ≠
        darwinianState (migrantStableBoundaryEquilibrium fM sM C₀) 1 ∧
      {y : Fin 4 → ℝ |
        y ∈ fixedStrategySlice 1 ∧ darwinianPop y ≠ 0 ∧
        darwinianStep fM fN sM sN p q 0 y = y} =
        {darwinianState (migrantThresholdBoundaryEquilibrium fM sM C₀) 1,
          darwinianState (migrantStableBoundaryEquilibrium fM sM C₀) 1} ∧
      (∃ x₀ ∈ posCone,
        Tendsto (fun n : ℕ ↦ (darwinianStep fM fN sM sN p q 0)^[n] (darwinianState x₀ 1))
          atTop (𝓝 (darwinianState 0 1))) ∧
      ¬ ∀ x₀ ∈ posCone,
        Tendsto (fun n : ℕ ↦ (darwinianStep fM fN sM sN p q 0)^[n] (darwinianState x₀ 1))
          atTop (𝓝 (darwinianState (migrantStableBoundaryEquilibrium fM sM C₀) 1)) := by
  have hne_pair : darwinianState (migrantThresholdBoundaryEquilibrium fM sM C₀) 1 ≠
      darwinianState (migrantStableBoundaryEquilibrium fM sM C₀) 1 := fun hEq ↦
    (migrantAlleeThreshold_lt_migrantCarryingCapacity hH1).ne
      (by simpa using congrFun hEq 1)
  have hpair_set : {y : Fin 4 → ℝ |
      y ∈ fixedStrategySlice 1 ∧ darwinianPop y ≠ 0 ∧
      darwinianStep fM fN sM sN p q 0 y = y} =
      {darwinianState (migrantThresholdBoundaryEquilibrium fM sM C₀) 1,
        darwinianState (migrantStableBoundaryEquilibrium fM sM C₀) 1} := by
    ext y
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hy_nn, hy3⟩, hy_ne, hy_fix⟩
      have hy_eta : y = darwinianState (darwinianPop y) 1 := by
        rw [← hy3, darwinianState_pop_three]
      have hpop_fix : popStep fM fN sM sN p q 1 (darwinianPop y) = darwinianPop y := by
        simpa [hy3] using congrArg darwinianPop hy_fix
      have hmem : darwinianPop y ∈
          {x : Fin 3 → ℝ | x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 1 x = x} :=
        ⟨hy_nn, hy_ne, hpop_fix⟩
      rw [migrant_nonzero_fixedPoints_eq_pair hH1, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · left; rw [hy_eta, h1]
      · right; rw [hy_eta, h2]
    · rintro (rfl | rfl)
      · exact ⟨⟨by simpa using migrantThresholdBoundaryEquilibrium_mem_nonnegCone hH1,
            darwinianState_three _ _⟩,
          by simpa using migrantThresholdBoundaryEquilibrium_ne_zero hH1,
          by simp [popStep_migrantThresholdBoundaryEquilibrium hH1]⟩
      · exact ⟨⟨by simpa using migrantStableBoundaryEquilibrium_mem_nonnegCone hH1,
            darwinianState_three _ _⟩,
          by simpa using migrantStableBoundaryEquilibrium_ne_zero hH1,
          by simp [popStep_migrantStableBoundaryEquilibrium hH1]⟩
  obtain ⟨x₀, hx₀_pos, htend0⟩ :=
    exists_posCone_tendsto_iterate_popStep_one_zero hH1 hH2 hp hq
  have htend_ext : Tendsto
      (fun n : ℕ ↦ (darwinianStep fM fN sM sN p q 0)^[n] (darwinianState x₀ 1))
      atTop (𝓝 (darwinianState 0 1)) := by
    simp_rw [darwinianStep_zero_sigma_iterate]
    exact tendsto_darwinianState_iff.mpr ⟨htend0, tendsto_const_nhds⟩
  refine ⟨hne_pair, hpair_set, ⟨x₀, hx₀_pos, htend_ext⟩, fun hall ↦ ?_⟩
  have heq := tendsto_nhds_unique htend_ext (hall x₀ hx₀_pos)
  exact migrantStableBoundaryEquilibrium_ne_zero hH1
    (by simpa using (congrArg darwinianPop heq).symm)

/-! ### 3. Evolutionarily Stable Strategy (`IsESS`) and Uniqueness Across `[0, 1]` -/

/-- An allocation strategy `φ ∈ [0, 1]` is an evolutionarily stable strategy (`IsESS`) if there
exists a non-extinction population equilibrium `x ∈ nonnegCone` (`x ≠ 0`) that is locally
asymptotically stable for `popStep ... φ` and such that `(x, φ)` is locally asymptotically stable
for the coupled Darwinian system `darwinianStep ... σSq` for all sufficiently small `σSq > 0`. -/
def IsESS (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) : Prop :=
  φ ∈ Set.Icc 0 1 ∧
    ∃ x ∈ nonnegCone, x ≠ 0 ∧
      popStep fM fN sM sN p q φ x = x ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x ∧
      ∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (darwinianStep fM fN sM sN p q σSq) (darwinianState x φ)

theorem isESS_def (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) :
    IsESS fM fN sM sN p q φ =
      (φ ∈ Set.Icc 0 1 ∧
        ∃ x ∈ nonnegCone, x ≠ 0 ∧
          popStep fM fN sM sN p q φ x = x ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x ∧
          ∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ,
            Dynamics.IsDiscreteLocallyAsymptoticallyStable
              (darwinianStep fM fN sM sN p q σSq) (darwinianState x φ)) := by rfl

@[grind =]
theorem isESS_iff {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ} :
    IsESS fM fN sM sN p q φ ↔
      φ ∈ Set.Icc 0 1 ∧
        ∃ x ∈ nonnegCone, x ≠ 0 ∧
          popStep fM fN sM sN p q φ x = x ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x ∧
          ∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ,
            Dynamics.IsDiscreteLocallyAsymptoticallyStable
              (darwinianStep fM fN sM sN p q σSq) (darwinianState x φ) := Iff.rfl

/-- Equivalent formulation of `IsESS` directly in terms of fixed-strategy hyperplane stability of
`darwinianStep ... 0` at `(x, φ)`. -/
theorem isESS_iff_sigma_zero_slice {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ} :
    IsESS fM fN sM sN p q φ ↔
      φ ∈ Set.Icc 0 1 ∧
        ∃ x ∈ nonnegCone, x ≠ 0 ∧
          darwinianStep fM fN sM sN p q 0 (darwinianState x φ) = darwinianState x φ ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (darwinianStep fM fN sM sN p q 0)
            {y : Fin 4 → ℝ | y 3 = φ} (darwinianState x φ) ∧
          ∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ,
            Dynamics.IsDiscreteLocallyAsymptoticallyStable
              (darwinianStep fM fN sM sN p q σSq) (darwinianState x φ) := by
  rw [isESS_iff]
  refine and_congr_right' (exists_congr fun x ↦ and_congr_right' (and_congr_right' ?_))
  rw [darwinianStep_zero_sigma, darwinianState_inj,
    isDiscreteLocallyAsymptoticallyStableIn_strategyHyperplane_iff]
  simp

/-- Under the standing fertility and competition assumptions, `IsESS` reduces to local asymptotic
stability of `(stableEquilibrium ... φ, φ)` for sufficiently small `σSq > 0`. -/
theorem isESS_iff_stableEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) :
    IsESS fM fN sM sN p q φ ↔
      φ ∈ Set.Icc 0 1 ∧
        ∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ,
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (darwinianStep fM fN sM sN p q σSq)
            (darwinianState (stableEquilibrium fM fN sM sN p q C₀ φ) φ) := by
  rw [isESS_iff]
  refine and_congr_right fun hφ ↦ ⟨?_, fun hδ ↦ ?_⟩
  · rintro ⟨x, hx, hne, hfix, hstab, hδ⟩
    have hx_eq := (eq_stableEquilibrium_iff hH1 hH2 hH3 hφ hx hne).mp ⟨hfix, hstab⟩
    rwa [← hx_eq]
  · exact ⟨stableEquilibrium fM fN sM sN p q C₀ φ,
      stableEquilibrium_mem_nonnegCone hH1 hH2 hH3 hφ,
      stableEquilibrium_ne_zero hH1 hH2 hH3 hφ,
      popStep_stableEquilibrium hH1 hH2 hH3 hφ,
      isDiscreteLocallyAsymptoticallyStable_stableEquilibrium hH1 hH2 hH3 hφ, hδ⟩

/-- At pure residency `φ = 0`, migrant invasion payoff `s_M f_M(p x̃_N)` strictly exceeds `1`
whenever `C₀ < p x̃_N < x̂_M`. -/
theorem one_lt_migrantPayoff_at_nonMigrantBoundary {fM fN : ℝ → ℝ} {sM sN p C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀)
    (hc0_lt : C₀ < p * nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    1 < sM * fM (competingMigrant p (nonMigrantBoundaryEquilibrium fN sN)) := by
  have hzm : competingMigrant p (nonMigrantBoundaryEquilibrium fN sN) =
      p * nonMigrantCarryingCapacity fN sN := by simp [competingMigrant_apply]
  rw [hzm, ← mul_fM_migrantCarryingCapacity hH1]
  exact mul_lt_mul_of_pos_left
    (hH1.strictAntiOn_Ici hc0_lt.le (c0_lt_migrantCarryingCapacity hH1).le hp_cap) hH1.sM_pos

/-- At pure migration `φ = 1`, non-migrant invasion payoff `s_N f_N(q x̂_M)` strictly exceeds `1`
whenever `q x̂_M < x̃_N`. -/
theorem one_lt_nonMigrantPayoff_at_migrantBoundary {fM fN : ℝ → ℝ} {sM sN q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hq : 0 ≤ q)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN) :
    1 < sN * fN (competingNonMigrant q (migrantStableBoundaryEquilibrium fM sM C₀)) := by
  have hzn : competingNonMigrant q (migrantStableBoundaryEquilibrium fM sM C₀) =
      q * migrantCarryingCapacity fM sM C₀ := by simp [competingNonMigrant_apply]
  rw [hzn]
  exact (one_lt_mul_fN_iff_lt_nonMigrantCarryingCapacity hH2
    (mul_nonneg hq (migrantCarryingCapacity_pos hH1).le)).mpr hq_cap

/-- Pure residency `φ = 0` is not an evolutionarily stable strategy when `C₀ < p x̃_N < x̂_M`,
because `(x*(0), 0)` ceases to be a fixed point of `darwinianStep` for every `σSq ≠ 0`. -/
theorem not_isESS_zero {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    ¬ IsESS fM fN sM sN p q 0 := by
  rw [isESS_iff_stableEquilibrium hH1 hH2 hH3]
  rintro ⟨_, δ, hδ_pos, hstab⟩
  have hσ_mem : δ / 2 ∈ Set.Ioo 0 δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  have hfix : darwinianStep fM fN sM sN p q (δ / 2)
      (darwinianState (stableEquilibrium fM fN sM sN p q C₀ 0) 0) =
      darwinianState (stableEquilibrium fM fN sM sN p q C₀ 0) 0 :=
    (hstab (δ / 2) hσ_mem).isDiscreteLyapunovStable.isFixedPt
  have h3 := congrFun hfix 3
  have hr0 := r0_stableEquilibrium hH1 hH2 hH3 ⟨le_rfl, zero_le_one⟩
  rw [darwinianStep_three, darwinianPop_darwinianState, darwinianState_three, hr0, div_one,
    stableEquilibrium_zero] at h3
  have hzn : competingNonMigrant q (nonMigrantBoundaryEquilibrium fN sN) =
      nonMigrantCarryingCapacity fN sN := by simp [competingNonMigrant_apply]
  rw [hzn, mul_fN_nonMigrantCarryingCapacity hH2] at h3
  have hgt := one_lt_migrantPayoff_at_nonMigrantBoundary hH1 hH3.hc0_lt hp_cap
  have hpos : 0 < (1 / 2) * (δ / 2) *
      (sM * fM (competingMigrant p (nonMigrantBoundaryEquilibrium fN sN)) - 1) :=
    mul_pos (mul_pos (by norm_num) (half_pos hδ_pos)) (sub_pos.mpr hgt)
  linarith

/-- Pure migration `φ = 1` is not an evolutionarily stable strategy when `q x̂_M < x̃_N`, because
`(x*(1), 1)` ceases to be a fixed point of `darwinianStep` for every `σSq ≠ 0`. -/
theorem not_isESS_one {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN) :
    ¬ IsESS fM fN sM sN p q 1 := by
  rw [isESS_iff_stableEquilibrium hH1 hH2 hH3]
  rintro ⟨_, δ, hδ_pos, hstab⟩
  have hσ_mem : δ / 2 ∈ Set.Ioo 0 δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  have hfix : darwinianStep fM fN sM sN p q (δ / 2)
      (darwinianState (stableEquilibrium fM fN sM sN p q C₀ 1) 1) =
      darwinianState (stableEquilibrium fM fN sM sN p q C₀ 1) 1 :=
    (hstab (δ / 2) hσ_mem).isDiscreteLyapunovStable.isFixedPt
  have h3 := congrFun hfix 3
  have hr0 := r0_stableEquilibrium hH1 hH2 hH3 ⟨zero_le_one, le_rfl⟩
  rw [darwinianStep_three, darwinianPop_darwinianState, darwinianState_three, hr0, div_one,
    stableEquilibrium_one] at h3
  have hzm : competingMigrant p (migrantStableBoundaryEquilibrium fM sM C₀) =
      migrantCarryingCapacity fM sM C₀ := by simp [competingMigrant_apply]
  rw [hzm, mul_fM_migrantCarryingCapacity hH1] at h3
  have hgt := one_lt_nonMigrantPayoff_at_migrantBoundary hH1 hH2 hH3.q_pos.le hq_cap
  have hneg : (1 / 2) * (δ / 2) *
      (1 - sN * fN (competingNonMigrant q (migrantStableBoundaryEquilibrium fM sM C₀))) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (half_pos hδ_pos)) (sub_neg.mpr hgt)
  linarith

/-- Under the mutual-invasibility inequalities `q x̂_M < x̃_N` and `p x̃_N < x̂_M`, `essStrategy`
is an evolutionarily stable strategy. -/
theorem isESS_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    IsESS fM fN sM sN p q (essStrategy fM fN sM sN C₀ p q) := by
  have hφ := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
  rw [isESS_iff_stableEquilibrium hH1 hH2 hH3, stableEquilibrium_of_mem_Ioo hφ]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_sigma_isDiscreteLocallyAsymptoticallyStable_darwinianStep
      hH1 hH2 hH3 hq_cap hp_cap
  exact ⟨Set.Ioo_subset_Icc_self hφ, δ, hδ_pos, fun σSq hσ ↦ (hδ σSq hσ).2⟩

/-- Exact characterization of evolutionarily stable strategies across all of `[0, 1]`:
`IsESS fM fN sM sN p q φ` holds if and only if `φ = essStrategy fM fN sM sN C₀ p q`. -/
theorem isESS_iff_eq_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    IsESS fM fN sM sN p q φ ↔ φ = essStrategy fM fN sM sN C₀ p q := by
  constructor
  · intro hESS
    have hφ_Icc : φ ∈ Set.Icc 0 1 := hESS.1
    rcases eq_or_lt_of_le hφ_Icc.1 with rfl | h0
    · exact (not_isESS_zero hH1 hH2 hH3 hp_cap hESS).elim
    · rcases eq_or_lt_of_le hφ_Icc.2 with rfl | h1
      · exact (not_isESS_one hH1 hH2 hH3 hq_cap hESS).elim
      · have hφ_Ioo : φ ∈ Set.Ioo 0 1 := ⟨h0, h1⟩
        obtain ⟨_, δ, hδ_pos, hstab⟩ :=
          (isESS_iff_stableEquilibrium hH1 hH2 hH3).mp hESS
        rw [stableEquilibrium_of_mem_Ioo hφ_Ioo] at hstab
        have hfix : darwinianStep fM fN sM sN p q (δ / 2)
            (darwinianState (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) φ) =
            darwinianState (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) φ :=
          (hstab (δ / 2) ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
            ).isDiscreteLyapunovStable.isFixedPt
        have hy_eq := eq_ess_of_darwinianStep_fixedPoint hH1 hH2 hH3 hq_cap hp_cap
          (half_pos hδ_pos).ne'
          (by simpa using upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ_Ioo) hfix
        exact (darwinianState_inj.mp hy_eq).2
  · rintro rfl
    exact isESS_essStrategy hH1 hH2 hH3 hq_cap hp_cap

/-- Existence and uniqueness of an evolutionarily stable allocation strategy `φ*`. -/
theorem existsUnique_isESS {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    ∃! φ : ℝ, IsESS fM fN sM sN p q φ :=
  ⟨essStrategy fM fN sM sN C₀ p q, isESS_essStrategy hH1 hH2 hH3 hq_cap hp_cap,
    fun _ hφ ↦ (isESS_iff_eq_essStrategy hH1 hH2 hH3 hq_cap hp_cap).mp hφ⟩

/-- Complete positive-variance evolutionary stability theorem: under the standing fertility and
competition hypotheses together with `q x̂_M < x̃_N` and `p x̃_N < x̂_M`, `φ* = essStrategy` lies in
`(0, 1)`, `(x*(φ*), φ*)` is the unique positive Darwinian equilibrium for every `σ² > 0`,
`(x*(φ*), φ*)` is locally asymptotically stable for sufficiently small `σ² > 0`, and `φ*` is the
unique `IsESS` strategy. -/
theorem darwinian_pos_sigma_ess {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    let φstar := essStrategy fM fN sM sN C₀ p q
    let xstar := upperPositiveEquilibrium fM fN sM sN p q C₀ φstar
    φstar ∈ Set.Ioo 0 1 ∧
      φstar =
        ((migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN) /
            (nonMigrantCarryingCapacity fN sN - q * migrantCarryingCapacity fM sM C₀)) /
          (((migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN) /
              (nonMigrantCarryingCapacity fN sN - q * migrantCarryingCapacity fM sM C₀)) +
            sM / sN) ∧
      (∀ σSq > 0,
        {y : Fin 4 → ℝ |
          darwinianPop y ∈ posCone ∧ y 3 ∈ Set.Icc 0 1 ∧
          darwinianStep fM fN sM sN p q σSq y = y} =
          {darwinianState xstar φstar}) ∧
      (∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (darwinianStep fM fN sM sN p q σSq)
          (darwinianState xstar φstar)) ∧
      (∀ φ : ℝ, IsESS fM fN sM sN p q φ ↔ φ = φstar) := by
  intro φstar xstar
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_sigma_isDiscreteLocallyAsymptoticallyStable_darwinianStep
      hH1 hH2 hH3 hq_cap hp_cap
  exact ⟨essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap,
    by dsimp only [φstar]; rw [essStrategy_def, essRatio_def],
    fun σSq hσ ↦ darwinianFixedPoints_eq_singleton hH1 hH2 hH3 hq_cap hp_cap hσ.ne',
    ⟨δ, hδ_pos, fun σSq hσ ↦ (hδ σSq hσ).2⟩,
    fun φ ↦ isESS_iff_eq_essStrategy hH1 hH2 hH3 hq_cap hp_cap⟩

/-! ### 4. Two-Habitat Payoff Functions and Ideal Free Distribution Equivalence -/

/-- Equilibrium reproductive payoff `R₀^M(z*_M(φ)) = s_M f_M(z*_M(φ))` in the migrant habitat at
the locally asymptotically stable population equilibrium `stableEquilibrium ... φ`. -/
noncomputable def migrantHabitatPayoff (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) : ℝ :=
  r0M fM sM (competingMigrant p (stableEquilibrium fM fN sM sN p q C₀ φ))

theorem migrantHabitatPayoff_def (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    migrantHabitatPayoff fM fN sM sN p q C₀ φ =
      r0M fM sM (competingMigrant p (stableEquilibrium fM fN sM sN p q C₀ φ)) := by rfl

@[simp, grind =]
theorem migrantHabitatPayoff_apply (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    migrantHabitatPayoff fM fN sM sN p q C₀ φ =
      sM * fM (competingMigrant p (stableEquilibrium fM fN sM sN p q C₀ φ)) := by
  rw [migrantHabitatPayoff_def, r0M_apply]

/-- Equilibrium reproductive payoff `R₀^N(z*_N(φ)) = s_N f_N(z*_N(φ))` in the non-migrant habitat
at the locally asymptotically stable population equilibrium `stableEquilibrium ... φ`. -/
noncomputable def nonMigrantHabitatPayoff (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) : ℝ :=
  r0N fN sN (competingNonMigrant q (stableEquilibrium fM fN sM sN p q C₀ φ))

theorem nonMigrantHabitatPayoff_def (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    nonMigrantHabitatPayoff fM fN sM sN p q C₀ φ =
      r0N fN sN (competingNonMigrant q (stableEquilibrium fM fN sM sN p q C₀ φ)) := by rfl

@[simp, grind =]
theorem nonMigrantHabitatPayoff_apply (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    nonMigrantHabitatPayoff fM fN sM sN p q C₀ φ =
      sN * fN (competingNonMigrant q (stableEquilibrium fM fN sM sN p q C₀ φ)) := by
  rw [nonMigrantHabitatPayoff_def, r0N_apply]

/-- An allocation strategy `φ ∈ [0, 1]` is an Ideal Free Distribution strategy (`IsIFDStrategy`)
if it equalizes the equilibrium payoffs of the migrant and non-migrant habitats and no other
payoff-equalizing strategy in `[0, 1]` achieves a strictly higher equilibrium payoff. -/
def IsIFDStrategy (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) : Prop :=
  φ ∈ Set.Icc 0 1 ∧
    migrantHabitatPayoff fM fN sM sN p q C₀ φ =
      nonMigrantHabitatPayoff fM fN sM sN p q C₀ φ ∧
    ∀ ψ ∈ Set.Icc 0 1,
      migrantHabitatPayoff fM fN sM sN p q C₀ ψ =
        nonMigrantHabitatPayoff fM fN sM sN p q C₀ ψ →
      migrantHabitatPayoff fM fN sM sN p q C₀ ψ ≤
        migrantHabitatPayoff fM fN sM sN p q C₀ φ

theorem isIFDStrategy_def (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    IsIFDStrategy fM fN sM sN p q C₀ φ =
      (φ ∈ Set.Icc 0 1 ∧
        migrantHabitatPayoff fM fN sM sN p q C₀ φ =
          nonMigrantHabitatPayoff fM fN sM sN p q C₀ φ ∧
        ∀ ψ ∈ Set.Icc 0 1,
          migrantHabitatPayoff fM fN sM sN p q C₀ ψ =
            nonMigrantHabitatPayoff fM fN sM sN p q C₀ ψ →
          migrantHabitatPayoff fM fN sM sN p q C₀ ψ ≤
            migrantHabitatPayoff fM fN sM sN p q C₀ φ) := by rfl

@[grind =]
theorem isIFDStrategy_iff {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} :
    IsIFDStrategy fM fN sM sN p q C₀ φ ↔
      φ ∈ Set.Icc 0 1 ∧
        migrantHabitatPayoff fM fN sM sN p q C₀ φ =
          nonMigrantHabitatPayoff fM fN sM sN p q C₀ φ ∧
        ∀ ψ ∈ Set.Icc 0 1,
          migrantHabitatPayoff fM fN sM sN p q C₀ ψ =
            nonMigrantHabitatPayoff fM fN sM sN p q C₀ ψ →
          migrantHabitatPayoff fM fN sM sN p q C₀ ψ ≤
            migrantHabitatPayoff fM fN sM sN p q C₀ φ := Iff.rfl

/-- Equivalent `C₀`-free characterization of `IsIFDStrategy` directly in terms of locally
asymptotically stable non-extinction population equilibria across `[0, 1]`. -/
theorem isIFDStrategy_iff_exists_equilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) :
    IsIFDStrategy fM fN sM sN p q C₀ φ ↔
      φ ∈ Set.Icc 0 1 ∧
        ∃ x ∈ nonnegCone, x ≠ 0 ∧
          popStep fM fN sM sN p q φ x = x ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x ∧
          r0M fM sM (competingMigrant p x) = r0N fN sN (competingNonMigrant q x) ∧
          ∀ ψ ∈ Set.Icc 0 1, ∀ y ∈ nonnegCone, y ≠ 0 →
            popStep fM fN sM sN p q ψ y = y →
            Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q ψ) y →
            r0M fM sM (competingMigrant p y) = r0N fN sN (competingNonMigrant q y) →
            r0M fM sM (competingMigrant p y) ≤ r0M fM sM (competingMigrant p x) := by
  rw [isIFDStrategy_iff]
  refine and_congr_right fun hφ ↦ ⟨fun ⟨hpay, hmax⟩ ↦ ?_, ?_⟩
  · refine ⟨stableEquilibrium fM fN sM sN p q C₀ φ,
      stableEquilibrium_mem_nonnegCone hH1 hH2 hH3 hφ,
      stableEquilibrium_ne_zero hH1 hH2 hH3 hφ,
      popStep_stableEquilibrium hH1 hH2 hH3 hφ,
      isDiscreteLocallyAsymptoticallyStable_stableEquilibrium hH1 hH2 hH3 hφ,
      by rwa [← migrantHabitatPayoff_def, ← nonMigrantHabitatPayoff_def],
      fun ψ hψ y hy_nn hy_ne hy_fix hy_stab hy_pay ↦ ?_⟩
    have hy_eq := (eq_stableEquilibrium_iff hH1 hH2 hH3 hψ hy_nn hy_ne).mp ⟨hy_fix, hy_stab⟩
    rw [hy_eq, ← migrantHabitatPayoff_def, ← migrantHabitatPayoff_def]
    exact hmax ψ hψ (by rwa [migrantHabitatPayoff_def, nonMigrantHabitatPayoff_def, ← hy_eq])
  · rintro ⟨x, hx_nn, hx_ne, hx_fix, hx_stab, hx_pay, hmax⟩
    have hx_eq := (eq_stableEquilibrium_iff hH1 hH2 hH3 hφ hx_nn hx_ne).mp ⟨hx_fix, hx_stab⟩
    refine ⟨by rwa [migrantHabitatPayoff_def, nonMigrantHabitatPayoff_def, ← hx_eq],
      fun ψ hψ hψ_pay ↦ ?_⟩
    rw [migrantHabitatPayoff_def, migrantHabitatPayoff_def, ← hx_eq]
    exact hmax ψ hψ (stableEquilibrium fM fN sM sN p q C₀ ψ)
      (stableEquilibrium_mem_nonnegCone hH1 hH2 hH3 hψ)
      (stableEquilibrium_ne_zero hH1 hH2 hH3 hψ)
      (popStep_stableEquilibrium hH1 hH2 hH3 hψ)
      (isDiscreteLocallyAsymptoticallyStable_stableEquilibrium hH1 hH2 hH3 hψ)
      (by rwa [← migrantHabitatPayoff_def, ← nonMigrantHabitatPayoff_def])

theorem migrantHabitatPayoff_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    migrantHabitatPayoff fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q) = 1 := by
  rw [migrantHabitatPayoff_def,
    stableEquilibrium_of_mem_Ioo (essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap)]
  exact r0M_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap

theorem nonMigrantHabitatPayoff_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    nonMigrantHabitatPayoff fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q) = 1 := by
  rw [nonMigrantHabitatPayoff_def,
    stableEquilibrium_of_mem_Ioo (essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap)]
  exact r0N_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap

/-- Across all allocation strategies `φ ∈ [0, 1]`, the migrant and non-migrant equilibrium
habitat payoffs coincide if and only if `φ = essStrategy`. -/
theorem migrantHabitatPayoff_eq_nonMigrantHabitatPayoff_iff
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀)
    (hφ : φ ∈ Set.Icc 0 1) :
    migrantHabitatPayoff fM fN sM sN p q C₀ φ =
        nonMigrantHabitatPayoff fM fN sM sN p q C₀ φ ↔
      φ = essStrategy fM fN sM sN C₀ p q := by
  constructor
  · intro hpay
    rcases eq_or_lt_of_le hφ.1 with rfl | h0
    · exfalso
      rw [migrantHabitatPayoff_apply, nonMigrantHabitatPayoff_apply,
        stableEquilibrium_zero] at hpay
      have hzn : competingNonMigrant q (nonMigrantBoundaryEquilibrium fN sN) =
          nonMigrantCarryingCapacity fN sN := by simp [competingNonMigrant_apply]
      rw [hzn, mul_fN_nonMigrantCarryingCapacity hH2] at hpay
      exact (one_lt_migrantPayoff_at_nonMigrantBoundary hH1 hH3.hc0_lt hp_cap).ne' hpay
    · rcases eq_or_lt_of_le hφ.2 with rfl | h1
      · exfalso
        rw [migrantHabitatPayoff_apply, nonMigrantHabitatPayoff_apply,
          stableEquilibrium_one] at hpay
        have hzm : competingMigrant p (migrantStableBoundaryEquilibrium fM sM C₀) =
            migrantCarryingCapacity fM sM C₀ := by simp [competingMigrant_apply]
        rw [hzm, mul_fM_migrantCarryingCapacity hH1] at hpay
        exact (one_lt_nonMigrantPayoff_at_migrantBoundary hH1 hH2 hH3.q_pos.le hq_cap).ne hpay
      · have hφ_Ioo : φ ∈ Set.Ioo 0 1 := ⟨h0, h1⟩
        rw [migrantHabitatPayoff_apply, nonMigrantHabitatPayoff_apply,
          stableEquilibrium_of_mem_Ioo hφ_Ioo] at hpay
        exact (eq_essStrategy_of_popStep_fixedPoint_of_payoff_eq hH1 hH2 hH3 hq_cap hp_cap
          (upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ_Ioo)
          (popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ_Ioo) hpay).1
  · rintro rfl
    rw [migrantHabitatPayoff_essStrategy hH1 hH2 hH3 hq_cap hp_cap,
      nonMigrantHabitatPayoff_essStrategy hH1 hH2 hH3 hq_cap hp_cap]

/-- `essStrategy` is an Ideal Free Distribution strategy. -/
theorem isIFDStrategy_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    IsIFDStrategy fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q) := by
  refine ⟨essStrategy_mem_Icc hH1 hH2 hq_cap hp_cap,
    (migrantHabitatPayoff_eq_nonMigrantHabitatPayoff_iff hH1 hH2 hH3 hq_cap hp_cap
      (essStrategy_mem_Icc hH1 hH2 hq_cap hp_cap)).mpr rfl,
    fun ψ hψ hpay ↦ ?_⟩
  have hψ_eq := (migrantHabitatPayoff_eq_nonMigrantHabitatPayoff_iff
    hH1 hH2 hH3 hq_cap hp_cap hψ).mp hpay
  rw [hψ_eq]

/-- Exact characterization of Ideal Free Distribution strategies: `IsIFDStrategy ... φ` holds if
and only if `φ = essStrategy fM fN sM sN C₀ p q`. -/
theorem isIFDStrategy_iff_eq_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    IsIFDStrategy fM fN sM sN p q C₀ φ ↔ φ = essStrategy fM fN sM sN C₀ p q :=
  ⟨fun ⟨hφ, hpay, _⟩ ↦
      (migrantHabitatPayoff_eq_nonMigrantHabitatPayoff_iff hH1 hH2 hH3 hq_cap hp_cap hφ).mp hpay,
   fun hEq ↦ hEq ▸ isIFDStrategy_essStrategy hH1 hH2 hH3 hq_cap hp_cap⟩

/-- Equivalence between Ideal Free Distribution strategies and evolutionarily stable strategies
under the mutual-invasibility conditions. -/
theorem isIFDStrategy_iff_isESS {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    IsIFDStrategy fM fN sM sN p q C₀ φ ↔ IsESS fM fN sM sN p q φ :=
  (isIFDStrategy_iff_eq_essStrategy hH1 hH2 hH3 hq_cap hp_cap).trans
    (isESS_iff_eq_essStrategy hH1 hH2 hH3 hq_cap hp_cap).symm

/-- Existence and uniqueness of an Ideal Free Distribution allocation strategy `φ*`. -/
theorem existsUnique_isIFDStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    ∃! φ : ℝ, IsIFDStrategy fM fN sM sN p q C₀ φ :=
  ⟨essStrategy fM fN sM sN C₀ p q, isIFDStrategy_essStrategy hH1 hH2 hH3 hq_cap hp_cap,
    fun _ hφ ↦ (isIFDStrategy_iff_eq_essStrategy hH1 hH2 hH3 hq_cap hp_cap).mp hφ⟩

/-! ### 5. Concrete Benchmark Instantiation and Joint Non-Vacuity Witnesses -/

/-- Concrete instantiation on the rational-parameter saturating-predator / Beverton–Holt system
witnessing failure of global convergence from arbitrary `x₀ ∈ posCone` at `φ₀ = 1` (`σ² = 0`). -/
theorem example2_darwinian_sigma_zero_phi_one_counterexample :
    (∃ x₀ ∈ posCone,
      Tendsto (fun n : ℕ ↦
        (darwinianStep (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
          (3 / 5) (7 / 25) (9 / 10) (9 / 20) 0)^[n] (darwinianState x₀ 1))
        atTop (𝓝 (darwinianState 0 1))) ∧
    ¬ ∀ x₀ ∈ posCone,
      Tendsto (fun n : ℕ ↦
        (darwinianStep (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
          (3 / 5) (7 / 25) (9 / 10) (9 / 20) 0)^[n] (darwinianState x₀ 1))
        atTop (𝓝 (darwinianState
          (migrantStableBoundaryEquilibrium (predationAlleeFertility 8 1) (3 / 5) 1) 1)) := by
  obtain ⟨hH1, hH2, _, _, _, _, _⟩ := example2_satisfies_all_main_theorem_hypotheses
  obtain ⟨_, _, hex, hnot⟩ :=
    darwinian_sigma_zero_phi_one_not_forall_posCone_tendsto
      (p := 9 / 10) (q := 9 / 20) hH1 hH2 (by norm_num) (by norm_num)
  exact ⟨hex, hnot⟩

/-- Concrete end-to-end witness on the rational-parameter saturating-predator / Beverton–Holt
benchmark (`f_M(z) = 8 z / (1 + z)²`, `f_N(z) = 9 / (1 + (6 / 5) z)`, `s_M = 3 / 5`,
`s_N = 7 / 25`, `p = 9 / 10`, `q = 9 / 20`): there exists a unique interior allocation strategy
`φ* ∈ (0, 1)` that is simultaneously the unique evolutionarily stable strategy and the unique
Ideal Free Distribution strategy, with `(x*(φ*), φ*)` locally asymptotically stable for all
sufficiently small evolutionary speeds `σ² > 0`. -/
theorem example2_ess_and_ifd :
    let fM := predationAlleeFertility 8 1
    let fN := bevertonHoltFertility 9 (6 / 5)
    let φstar := essStrategy fM fN (3 / 5) (7 / 25) 1 (9 / 10) (9 / 20)
    let xstar := upperPositiveEquilibrium fM fN (3 / 5) (7 / 25) (9 / 10) (9 / 20) 1 φstar
    φstar ∈ Set.Ioo 0 1 ∧
      (∀ φ : ℝ, IsESS fM fN (3 / 5) (7 / 25) (9 / 10) (9 / 20) φ ↔ φ = φstar) ∧
      (∀ φ : ℝ, IsIFDStrategy fM fN (3 / 5) (7 / 25) (9 / 10) (9 / 20) 1 φ ↔ φ = φstar) ∧
      (∃! φ : ℝ, IsESS fM fN (3 / 5) (7 / 25) (9 / 10) (9 / 20) φ) ∧
      (∃! φ : ℝ, IsIFDStrategy fM fN (3 / 5) (7 / 25) (9 / 10) (9 / 20) 1 φ) ∧
      (∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (darwinianStep fM fN (3 / 5) (7 / 25) (9 / 10) (9 / 20) σSq)
          (darwinianState xstar φstar)) := by
  intro fM fN φstar xstar
  obtain ⟨hH1, hH2, _, _, hH3, hq_cap, hp_cap⟩ := example2_satisfies_all_main_theorem_hypotheses
  obtain ⟨hφ_Ioo, _, _, hstab, hess_iff⟩ :=
    darwinian_pos_sigma_ess hH1 hH2 hH3 hq_cap hp_cap
  exact ⟨hφ_Ioo, hess_iff,
    fun φ ↦ isIFDStrategy_iff_eq_essStrategy hH1 hH2 hH3 hq_cap hp_cap,
    existsUnique_isESS hH1 hH2 hH3 hq_cap hp_cap,
    existsUnique_isIFDStrategy hH1 hH2 hH3 hq_cap hp_cap,
    hstab⟩

end Papers.arxiv_2203_00321
