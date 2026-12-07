module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao, Michele Ducceschi, Fabiana
   Zama, "Explicit Exactly Energy-conserving Methods for Hamiltonian Systems", arXiv:2206.12391,
   https://arxiv.org/abs/2206.12391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_12391.Hamiltonian
public import Papers.arxiv_2206_12391.SplitAndClassical
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fermi–Pasta–Ulam Chain and Geometrically Exact Nonlinear String Vibration

This module formalizes under standard Lean axioms Sections 4.1 and 4.2 of Stefan Bilbao,
Michele Ducceschi, and Fabiana Zama, *Explicit Exactly Energy-conserving Methods for Hamiltonian
Systems* (`arXiv:2206.12391v2`):

1. **Fermi–Pasta–Ulam (FPU) chain (Section 4.1, eqs. (46)–(48))**:
   * Zero-boundary extended displacement coordinates `q_0 = q_{2M+1} = 0` (`fpuExtCoord`), total
     potential `V(q) = (ω² / 4) ∑_{i=1}^M (q_{2i} - q_{2i-1})² + ∑_{i=0}^M (q_{2i+1} - q_{2i})⁴`
     (`fpuPotential`), non-negativity (`fpuPotential_nonneg`), and radial unboundedness along
     `Bornology.cobounded` (`fpuPotential_tendsto_cobounded`) for `ω ≠ 0`.
   * Kronecker-product stiffness matrix `K = (ω² / 2) (I_M ⊗ [[1, -1], [-1, 1]])`
     (`fpuStiffnessMatrix`), split potential decomposition (`fpuPotential_eq_splitPotential`),
     symmetry, positive semidefiniteness, Rayleigh quotient bound `xᵀ K x ≤ ω² ‖x‖²`, maximal
     eigenvalue bound `λ_max(K) ≤ ω²`, split-scheme stability condition `k ≤ 2 / ω`
     (`fpu_stability_bound`), and the concrete `M = 3, ω = 50, k = 10⁻³` benchmark witness.
2. **Geometrically exact nonlinear string vibration (Section 4.2)**:
   * Algebraic equivalence of the two continuous potential energy densities
     eq. (51a) and eq. (51b) (`stringPotentialDensity1_eq_two`) and non-negativity under
     `0 ≤ T₀ ≤ E A` (`stringPotentialDensity_nonneg`).
   * Exact continuous-time energy conservation along smooth solutions of the coupled transverse–
     longitudinal PDE eq. (50) on `[0, L]` with fixed endpoints
     (`stringContinuousEnergy_conserved`).
   * Semi-discrete difference matrices `D_-`, `D_+ = -D_-ᵀ`, and `D_2 = D_+ D_- = -L_{m,h}` built
     directly from `Matrix.diffBidiagMatrix` and `Matrix.dirichletLaplacian1D`, semi-discrete
     Hamiltonian conservation (`stringSemiDiscrete_energy_conserved`), exact discrete energy
     conservation for the discrete-gradient scheme eq. (60)
     (`stringDiscreteGrad_energy_conserved`), potential splitting
     eq. (58), eigenvalue bound `λ_k(T_m) ≤ 4`, and the CFL stability
     condition `k ≤ √(ρ A / T₀) h` (`string_cfl_sufficient`).

## Source correspondence

All declarations below reside in `namespace Papers.arxiv_2206_12391`:

* Section 4.1 (eqs. (46)–(48)): `fpuExtCoord`, `fpuLinearPotential`,
  `fpuNonlinearPotential`, `fpuPotential`, `fpuPotential_nonneg`,
  `fpuPotential_tendsto_cobounded`, `fpuStiffnessMatrix`, `fpuPotential_eq_splitPotential`,
  `fpuStiffnessMatrix_maxEigenvalue_le`, `fpu_stability_bound`,
  `fpu_benchmark_fin_six_stability`.
* Section 4.2 (eqs. (50)–(61)): `stringPotentialDensity1`,
  `stringPotentialDensity2`, `stringPotentialDensity1_eq_two`, `stringPotentialDensity_nonneg`,
  `stringContinuousEnergy`, `stringContinuousEnergy_conserved`, `stringDiffMinus`,
  `stringDiffPlus`, `stringDiffSecond`, `stringDiffSecond_eq_neg_dirichletLaplacian1D`,
  `stringSemiDiscrete_energy_conserved`, `stringDiscreteGrad_energy_conserved`,
  `stringSplitStiffnessMatrix`, `stringSemiDiscretePotential_eq_splitPotential`,
  `string_cfl_sufficient`.
-/

public section

open scoped InnerProductSpace Matrix Kronecker

namespace Papers.arxiv_2206_12391

/-! ### 1. Fermi–Pasta–Ulam Problem (Section 4.1) -/

section FPU

/-- Zero-extended displacement coordinate `q_j` (`0 ≤ j ≤ 2M + 1`) for the FPU chain with fixed
endpoints `q_0 = q_{2M+1} = 0` and interior components `q_j = q[j - 1]` for `1 ≤ j ≤ 2M`. -/
@[nolint defsWithUnderscore]
def fpuExtCoord (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ 2 * M then q.ofLp ⟨j - 1, by omega⟩ else 0

theorem fpuExtCoord_def (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) (j : ℕ) :
    fpuExtCoord M q j = if h : 1 ≤ j ∧ j ≤ 2 * M then q.ofLp ⟨j - 1, by omega⟩ else 0 := by
  rfl

@[simp] theorem fpuExtCoord_zero (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) :
    fpuExtCoord M q 0 = 0 := by simp [fpuExtCoord_def]

@[simp] theorem fpuExtCoord_top (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) :
    fpuExtCoord M q (2 * M + 1) = 0 := by simp [fpuExtCoord_def]

@[simp] theorem fpuExtCoord_of_mem (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * M) :
    fpuExtCoord M q j = q.ofLp ⟨j - 1, by omega⟩ := by simp [fpuExtCoord_def, hj1, hj2]

/-- Linear harmonic spring contribution `(ω² / 4) ∑_{i=1}^M (q_{2i} - q_{2i-1})²`. -/
@[nolint defsWithUnderscore]
noncomputable def fpuLinearPotential (ω : ℝ) (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) : ℝ :=
  (ω ^ 2 / 4 : ℝ) *
    ∑ i : Fin M, (q.ofLp ⟨2 * i.1 + 1, by omega⟩ - q.ofLp ⟨2 * i.1, by omega⟩) ^ 2

theorem fpuLinearPotential_def (ω : ℝ) (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) :
    fpuLinearPotential ω M q =
      (ω ^ 2 / 4 : ℝ) *
        ∑ i : Fin M, (q.ofLp ⟨2 * i.1 + 1, by omega⟩ - q.ofLp ⟨2 * i.1, by omega⟩) ^ 2 := by
  rfl

/-- Quartic nonlinear spring contribution `V'(q) = ∑_{i=0}^M (q_{2i+1} - q_{2i})⁴`. -/
@[nolint defsWithUnderscore]
noncomputable def fpuNonlinearPotential (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) : ℝ :=
  ∑ i : Fin (M + 1), (fpuExtCoord M q (2 * i.1 + 1) - fpuExtCoord M q (2 * i.1)) ^ 4

theorem fpuNonlinearPotential_def (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) :
    fpuNonlinearPotential M q =
      ∑ i : Fin (M + 1), (fpuExtCoord M q (2 * i.1 + 1) - fpuExtCoord M q (2 * i.1)) ^ 4 := by
  rfl

/-- Total potential energy `V(q)` of the `2M`-mass Fermi–Pasta–Ulam chain (eq. (46)). -/
@[nolint defsWithUnderscore]
noncomputable def fpuPotential (ω : ℝ) (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) : ℝ :=
  (ω ^ 2 / 4 : ℝ) *
    ∑ i : Fin M, (q.ofLp ⟨2 * i.1 + 1, by omega⟩ - q.ofLp ⟨2 * i.1, by omega⟩) ^ 2 +
    ∑ i : Fin (M + 1), (fpuExtCoord M q (2 * i.1 + 1) - fpuExtCoord M q (2 * i.1)) ^ 4

theorem fpuPotential_def (ω : ℝ) (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) :
    fpuPotential ω M q =
      (ω ^ 2 / 4 : ℝ) *
        ∑ i : Fin M, (q.ofLp ⟨2 * i.1 + 1, by omega⟩ - q.ofLp ⟨2 * i.1, by omega⟩) ^ 2 +
        ∑ i : Fin (M + 1), (fpuExtCoord M q (2 * i.1 + 1) - fpuExtCoord M q (2 * i.1)) ^ 4 := by
  rfl

theorem fpuLinearPotential_nonneg (ω : ℝ) (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) :
    0 ≤ fpuLinearPotential ω M q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem fpuNonlinearPotential_nonneg (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) :
    0 ≤ fpuNonlinearPotential M q :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Global non-negativity `0 ≤ fpuPotential ω M q` for all `ω`, `M`, and `q`. -/
theorem fpuPotential_nonneg (ω : ℝ) (M : ℕ) (q : EuclideanSpace ℝ (Fin (2 * M))) :
    0 ≤ fpuPotential ω M q :=
  add_nonneg (fpuLinearPotential_nonneg ω M q) (fpuNonlinearPotential_nonneg M q)

private lemma fpu_spring_sq_bound {ω : ℝ} (hω : ω ≠ 0) (M : ℕ)
    (q : EuclideanSpace ℝ (Fin (2 * M))) (r : ℕ) (hr : r < 2 * M + 1) :
    (fpuExtCoord M q (r + 1) - fpuExtCoord M q r) ^ 2 ≤
      (1 + 4 / ω ^ 2) * fpuPotential ω M q + 1 := by
  have hpot_nonneg : 0 ≤ fpuPotential ω M q := fpuPotential_nonneg ω M q
  have hlin_le : fpuLinearPotential ω M q ≤ fpuPotential ω M q := by
    rw [fpuPotential_def, ← fpuLinearPotential_def, ← fpuNonlinearPotential_def]
    linarith [fpuNonlinearPotential_nonneg M q]
  have hnonlin_le : fpuNonlinearPotential M q ≤ fpuPotential ω M q := by
    rw [fpuPotential_def, ← fpuLinearPotential_def, ← fpuNonlinearPotential_def]
    linarith [fpuLinearPotential_nonneg ω M q]
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · let idx : Fin (M + 1) := ⟨k, by omega⟩
    have hterm : (fpuExtCoord M q (2 * idx.1 + 1) - fpuExtCoord M q (2 * idx.1)) ^ 4 ≤
        fpuNonlinearPotential M q := by
      rw [fpuNonlinearPotential_def]
      exact Finset.single_le_sum
        (f := fun i : Fin (M + 1) ↦
          (fpuExtCoord M q (2 * i.1 + 1) - fpuExtCoord M q (2 * i.1)) ^ 4)
        (fun _ _ ↦ by positivity) (Finset.mem_univ idx)
    have hr_eq : r = 2 * idx.1 := by dsimp [idx]; omega
    rw [hr_eq]
    set d : ℝ := fpuExtCoord M q (2 * idx.1 + 1) - fpuExtCoord M q (2 * idx.1)
    have hd2 : d ^ 2 ≤ d ^ 4 + 1 := by nlinarith [sq_nonneg (d ^ 2 - 1)]
    have h4ω : 0 ≤ (4 / ω ^ 2) * fpuPotential ω M q := by positivity
    linarith
  · let idx : Fin M := ⟨k, by omega⟩
    have hterm : (q.ofLp ⟨2 * idx.1 + 1, by omega⟩ - q.ofLp ⟨2 * idx.1, by omega⟩) ^ 2 ≤
        ∑ i : Fin M, (q.ofLp ⟨2 * i.1 + 1, by omega⟩ - q.ofLp ⟨2 * i.1, by omega⟩) ^ 2 :=
      Finset.single_le_sum
        (f := fun i : Fin M ↦
          (q.ofLp ⟨2 * i.1 + 1, by omega⟩ - q.ofLp ⟨2 * i.1, by omega⟩) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    have hlin_term : (ω ^ 2 / 4 : ℝ) *
        (q.ofLp ⟨2 * idx.1 + 1, by omega⟩ - q.ofLp ⟨2 * idx.1, by omega⟩) ^ 2 ≤
          fpuLinearPotential ω M q :=
      mul_le_mul_of_nonneg_left hterm (by positivity)
    have hr_eq : r = 2 * idx.1 + 1 := by dsimp [idx]; omega
    rw [hr_eq, fpuExtCoord_of_mem M q (by omega) (by omega),
      fpuExtCoord_of_mem M q (by omega) (by omega)]
    have h1 : (⟨2 * idx.1 + 1 + 1 - 1, by omega⟩ : Fin (2 * M)) = ⟨2 * idx.1 + 1, by omega⟩ := by
      ext; simp
    have h2 : (⟨2 * idx.1 + 1 - 1, by omega⟩ : Fin (2 * M)) = ⟨2 * idx.1, by omega⟩ := by ext; simp
    rw [h1, h2]
    set d : ℝ := q.ofLp ⟨2 * idx.1 + 1, by omega⟩ - q.ofLp ⟨2 * idx.1, by omega⟩
    have hmul : (4 / ω ^ 2) * ((ω ^ 2 / 4 : ℝ) * d ^ 2) ≤ (4 / ω ^ 2) * fpuPotential ω M q :=
      mul_le_mul_of_nonneg_left (hlin_term.trans hlin_le) (by positivity)
    have hcancel : (4 / ω ^ 2) * ((ω ^ 2 / 4 : ℝ) * d ^ 2) = d ^ 2 := by field_simp [hω]
    linarith

/-- Radial unboundedness of `fpuPotential ω M` along `Bornology.cobounded` whenever `ω ≠ 0`. -/
theorem fpuPotential_tendsto_cobounded {ω : ℝ} (hω : ω ≠ 0) (M : ℕ) :
    Filter.Tendsto (fpuPotential ω M)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin (2 * M)))) Filter.atTop := by
  let C₁ : ℝ := ((2 * (M : ℝ)) * ((2 * (M : ℝ) + 1) * (1 + 4 / ω ^ 2))) * (2 * (M : ℝ))
  let C₂ : ℝ := ((2 * (M : ℝ)) * (2 * (M : ℝ) + 1)) * (2 * (M : ℝ))
  have hlower : ∀ q : EuclideanSpace ℝ (Fin (2 * M)), ‖q‖ ^ 2 ≤ C₁ * fpuPotential ω M q + C₂ := by
    intro q
    let B : ℝ := (1 + 4 / ω ^ 2) * fpuPotential ω M q + 1
    have hB_nonneg : 0 ≤ B := by dsimp [B]; have := fpuPotential_nonneg ω M q; positivity
    have hcoord : ∀ j : Fin (2 * M),
        (q.ofLp j) ^ 2 ≤ (2 * (M : ℝ)) * ((2 * (M : ℝ) + 1) * B) := by
      intro j
      have htel : q.ofLp j =
          ∑ r ∈ Finset.range (j.1 + 1), (fpuExtCoord M q (r + 1) - fpuExtCoord M q r) := by
        rw [Finset.sum_range_sub (fun r ↦ fpuExtCoord M q r) (j.1 + 1), fpuExtCoord_zero,
          sub_zero, fpuExtCoord_of_mem M q (by omega) (by omega)]
        exact congrArg q.ofLp (Fin.ext (by simp))
      rw [htel]
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (j.1 + 1))
        (f := fun r ↦ fpuExtCoord M q (r + 1) - fpuExtCoord M q r)
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
      have hj_le : (j.1 : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast j.isLt
      have hsum_le :
          (∑ r ∈ Finset.range (j.1 + 1), (fpuExtCoord M q (r + 1) - fpuExtCoord M q r) ^ 2) ≤
            (2 * (M : ℝ) + 1) * B := by
        calc ∑ r ∈ Finset.range (j.1 + 1), (fpuExtCoord M q (r + 1) - fpuExtCoord M q r) ^ 2
            ≤ ∑ _r ∈ Finset.range (j.1 + 1), B :=
              Finset.sum_le_sum fun r hr ↦
                fpu_spring_sq_bound hω M q r (by rw [Finset.mem_range] at hr; omega)
          _ = ((j.1 : ℝ) + 1) * B := by simp [Finset.sum_const, Finset.card_range]
          _ ≤ (2 * (M : ℝ) + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB_nonneg
      calc (∑ r ∈ Finset.range (j.1 + 1), (fpuExtCoord M q (r + 1) - fpuExtCoord M q r)) ^ 2
          ≤ ((j.1 : ℝ) + 1) *
              ∑ r ∈ Finset.range (j.1 + 1), (fpuExtCoord M q (r + 1) - fpuExtCoord M q r) ^ 2 := hcs
        _ ≤ (2 * (M : ℝ)) * ((2 * (M : ℝ) + 1) * B) :=
              mul_le_mul hj_le hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin (2 * M), (q.ofLp j) ^ 2
        ≤ ∑ _j : Fin (2 * M), (2 * (M : ℝ)) * ((2 * (M : ℝ) + 1) * B) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = C₁ * fpuPotential ω M q + C₂ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat, B, C₁, C₂]; ring
  rcases eq_or_ne M 0 with rfl | hM
  · have hsub : Subsingleton (EuclideanSpace ℝ (Fin (2 * 0))) :=
      ⟨fun a b ↦ by ext i; exact Fin.elim0 i⟩
    have hcob : Bornology.cobounded (EuclideanSpace ℝ (Fin (2 * 0))) = ⊥ := by
      rw [Bornology.cobounded_eq_bot_iff, Metric.boundedSpace_iff]
      refine ⟨0, fun x y ↦ ?_⟩
      have hxy : x = y := by ext i; exact Fin.elim0 i
      simp [hxy]
    rw [hcob]; simp
  · have hC1_pos : 0 < C₁ := by
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      have hω2_pos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
      dsimp [C₁]; positivity
    have hlin : Filter.Tendsto (fun q : EuclideanSpace ℝ (Fin (2 * M)) ↦
        C₁ * fpuPotential ω M q + C₂)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin (2 * M)))) Filter.atTop :=
      Filter.tendsto_atTop_mono hlower
        ((Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_norm_cobounded_atTop)
    have hmul : Filter.Tendsto (fun q : EuclideanSpace ℝ (Fin (2 * M)) ↦ C₁ * fpuPotential ω M q)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin (2 * M)))) Filter.atTop := by
      simpa using hlin.atTop_add (tendsto_const_nhds (x := -C₂))
    rw [Filter.tendsto_atTop] at hmul ⊢
    intro b
    filter_upwards [hmul (b * C₁)] with q hq
    exact le_of_mul_le_mul_left (by linarith) hC1_pos

private def fpuBlock2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else -1

private def fpuIndexEquiv (M : ℕ) : Fin M × Fin 2 ≃ Fin (2 * M) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm M 2))

private lemma fpuIndexEquiv_apply_zero (M : ℕ) (i : Fin M) :
    fpuIndexEquiv M (i, 0) = ⟨2 * i.1, by omega⟩ := by
  ext; simp [fpuIndexEquiv, finProdFinEquiv]

private lemma fpuIndexEquiv_apply_one (M : ℕ) (i : Fin M) :
    fpuIndexEquiv M (i, 1) = ⟨2 * i.1 + 1, by omega⟩ := by
  ext; simp [fpuIndexEquiv, finProdFinEquiv]; omega

private lemma fpuIndexEquiv_symm_fst (M : ℕ) (a : Fin (2 * M)) :
    ((fpuIndexEquiv M).symm a).1.1 = a.1 / 2 := by
  rcases Nat.even_or_odd a.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have ha : a = fpuIndexEquiv M (⟨k, by omega⟩, 0) := by
      rw [fpuIndexEquiv_apply_zero, Fin.ext_iff]; dsimp; omega
    rw [ha, Equiv.symm_apply_apply]; dsimp; omega
  · have ha : a = fpuIndexEquiv M (⟨k, by omega⟩, 1) := by
      rw [fpuIndexEquiv_apply_one, Fin.ext_iff]; dsimp; omega
    rw [ha, Equiv.symm_apply_apply]; dsimp; omega

private lemma fpuIndexEquiv_symm_snd (M : ℕ) (a : Fin (2 * M)) :
    ((fpuIndexEquiv M).symm a).2.1 = a.1 % 2 := by
  rcases Nat.even_or_odd a.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have ha : a = fpuIndexEquiv M (⟨k, by omega⟩, 0) := by
      rw [fpuIndexEquiv_apply_zero, Fin.ext_iff]; dsimp; omega
    rw [ha, Equiv.symm_apply_apply]; dsimp; omega
  · have ha : a = fpuIndexEquiv M (⟨k, by omega⟩, 1) := by
      rw [fpuIndexEquiv_apply_one, Fin.ext_iff]; dsimp; omega
    rw [ha, Equiv.symm_apply_apply]; dsimp; omega

/-- Linear stiffness matrix `K = (ω² / 2) (I_M ⊗ [[1, -1], [-1, 1]])` of the split FPU system. -/
@[nolint defsWithUnderscore]
noncomputable def fpuStiffnessMatrix (ω : ℝ) (M : ℕ) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  ((ω ^ 2 / 2 : ℝ) • ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ fpuBlock2)).submatrix
    (fpuIndexEquiv M).symm (fpuIndexEquiv M).symm

theorem fpuStiffnessMatrix_apply (ω : ℝ) (M : ℕ) (a b : Fin (2 * M)) :
    fpuStiffnessMatrix ω M a b =
      if a.1 / 2 = b.1 / 2 then
        (if a = b then ω ^ 2 / 2 else -(ω ^ 2 / 2))
      else 0 := by
  simp only [fpuStiffnessMatrix, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    fpuBlock2]
  change (ω ^ 2 / 2 : ℝ) *
      ((1 : Matrix (Fin M) (Fin M) ℝ) ((fpuIndexEquiv M).symm a).1 ((fpuIndexEquiv M).symm b).1 *
        (if ((fpuIndexEquiv M).symm a).2 = ((fpuIndexEquiv M).symm b).2 then (1 : ℝ) else -1)) = _
  have hf : ((fpuIndexEquiv M).symm a).1 = ((fpuIndexEquiv M).symm b).1 ↔ a.1 / 2 = b.1 / 2 := by
    rw [Fin.ext_iff, fpuIndexEquiv_symm_fst, fpuIndexEquiv_symm_fst]
  have hs : ((fpuIndexEquiv M).symm a).2 = ((fpuIndexEquiv M).symm b).2 ↔ a.1 % 2 = b.1 % 2 := by
    rw [Fin.ext_iff, fpuIndexEquiv_symm_snd, fpuIndexEquiv_symm_snd]
  by_cases h1 : a.1 / 2 = b.1 / 2
  · have h1' : ((fpuIndexEquiv M).symm a).1 = ((fpuIndexEquiv M).symm b).1 := hf.mpr h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, h1', Matrix.one_apply_eq, one_mul]
    by_cases h2 : a = b
    · have h2' : ((fpuIndexEquiv M).symm a).2 = ((fpuIndexEquiv M).symm b).2 := by rw [h2]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2' h, mul_one]
    · have h2' : ((fpuIndexEquiv M).symm a).2 ≠ ((fpuIndexEquiv M).symm b).2 := by
        intro heq
        apply h2; ext
        have hmod := hs.mp heq
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2', mul_neg_one]
  · have h1' : ((fpuIndexEquiv M).symm a).1 ≠ ((fpuIndexEquiv M).symm b).1 := by
      intro heq; exact h1 (hf.mp heq)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, Matrix.one_apply_ne h1', zero_mul, mul_zero]

/-- `fpuStiffnessMatrix ω M` is symmetric for every `ω` and `M`. -/
theorem isSymm_fpuStiffnessMatrix (ω : ℝ) (M : ℕ) : (fpuStiffnessMatrix ω M).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, fpuStiffnessMatrix_apply, fpuStiffnessMatrix_apply]
  simp only [eq_comm]

/-- Exact quadratic form `x ⬝ᵥ (K *ᵥ x) = (ω² / 2) ∑_{i=0}^{M-1} (x_{2i+1} - x_{2i})²`. -/
theorem dotProduct_fpuStiffnessMatrix_mulVec (ω : ℝ) (M : ℕ) (x : Fin (2 * M) → ℝ) :
    dotProduct x (fpuStiffnessMatrix ω M *ᵥ x) =
      (ω ^ 2 / 2 : ℝ) * ∑ i : Fin M, (x ⟨2 * i.1 + 1, by omega⟩ - x ⟨2 * i.1, by omega⟩) ^ 2 := by
  let e := fpuIndexEquiv M
  let y : Fin M × Fin 2 → ℝ := fun p ↦ x (e p)
  have hsum : dotProduct x (fpuStiffnessMatrix ω M *ᵥ x) =
      dotProduct y (((ω ^ 2 / 2 : ℝ) • ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ fpuBlock2)) *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, fpuStiffnessMatrix]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← e.sum_comp]; simp [y, e]
  rw [hsum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, Matrix.one_apply, fpuBlock2, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hy0 : y (i, 0) = x ⟨2 * i.1, by omega⟩ := by simp [y, e, fpuIndexEquiv_apply_zero]
  have hy1 : y (i, 1) = x ⟨2 * i.1 + 1, by omega⟩ := by simp [y, e, fpuIndexEquiv_apply_one]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, hy0, hy1]
  ring

/-- `fpuStiffnessMatrix ω M` is positive semidefinite for every `ω` and `M`. -/
theorem posSemidef_fpuStiffnessMatrix (ω : ℝ) (M : ℕ) : (fpuStiffnessMatrix ω M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_fpuStiffnessMatrix ω M)) fun x ↦ ?_
  rw [star_trivial, dotProduct_fpuStiffnessMatrix_mulVec]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact split potential identity `fpuPotential ω M = splitPotential K V'` for the FPU chain. -/
theorem fpuPotential_eq_splitPotential (ω : ℝ) (M : ℕ) :
    fpuPotential ω M = splitPotential (fpuStiffnessMatrix ω M) (fpuNonlinearPotential M) := by
  funext q
  rw [fpuPotential_def, splitPotential_def, stiffnessEnergy_eq_dotProduct,
    dotProduct_fpuStiffnessMatrix_mulVec, fpuNonlinearPotential_def]
  ring

/-- Rayleigh quotient upper bound `x ⬝ᵥ (K *ᵥ x) ≤ ω² * (x ⬝ᵥ x)` for `fpuStiffnessMatrix ω M`. -/
theorem fpuStiffnessMatrix_rayleigh_le (ω : ℝ) (M : ℕ) (x : Fin (2 * M) → ℝ) :
    dotProduct x (fpuStiffnessMatrix ω M *ᵥ x) ≤ ω ^ 2 * dotProduct x x := by
  rw [dotProduct_fpuStiffnessMatrix_mulVec]
  have hsum : (∑ i : Fin M, (x ⟨2 * i.1 + 1, by omega⟩ - x ⟨2 * i.1, by omega⟩) ^ 2) ≤
      2 * dotProduct x x := by
    have hdot : dotProduct x x =
        ∑ i : Fin M, (x ⟨2 * i.1, by omega⟩ ^ 2 + x ⟨2 * i.1 + 1, by omega⟩ ^ 2) := by
      rw [dotProduct, ← (fpuIndexEquiv M).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.sum_univ_two, fpuIndexEquiv_apply_zero, fpuIndexEquiv_apply_one, sq]
    rw [hdot, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [sq_nonneg (x ⟨2 * i.1 + 1, by omega⟩ + x ⟨2 * i.1, by omega⟩)]
  calc (ω ^ 2 / 2 : ℝ) * ∑ i : Fin M, (x ⟨2 * i.1 + 1, by omega⟩ - x ⟨2 * i.1, by omega⟩) ^ 2
      ≤ (ω ^ 2 / 2 : ℝ) * (2 * dotProduct x x) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ω ^ 2 * dotProduct x x := by ring

/-- Spectral radius bound `λ_max(K) ≤ ω²` for the FPU stiffness matrix. -/
theorem fpuStiffnessMatrix_maxEigenvalue_le (ω : ℝ) (M : ℕ) :
    (isSymm_fpuStiffnessMatrix ω M).maxEigenvalue ≤ ω ^ 2 := by
  cases M with
  | zero =>
    rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty_iff.mpr ⟨fun i ↦ Fin.elim0 i⟩,
      Real.sSup_empty]
    positivity
  | succ m =>
    exact (isSymm_fpuStiffnessMatrix ω (m + 1)).maxEigenvalue_le_of_forall_le_dotProduct
      (fpuStiffnessMatrix_rayleigh_le ω (m + 1))

/-- Split-scheme stability condition (eq. (48)): for `ω > 0` and `0 < k ≤ 2 / ω`, the FPU
stiffness matrix satisfies `k² λ_max(K) ≤ 4` and hence
`0 ≤ splitDiscreteEnergy 1 K qCur qNext pNext ψNext` for unit mass matrix `M_mass = I_{2M}`. -/
theorem fpu_stability_bound {ω k : ℝ} (M : ℕ) (hω : 0 < ω) (hk_pos : 0 < k) (hk_le : k ≤ 2 / ω)
    {qCur qNext pNext : EuclideanSpace ℝ (Fin (2 * M))} (ψNext : ℝ)
    (hq : qNext = qCur + k • (1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)⁻¹.toEuclideanLin pNext) :
    k ^ 2 * (isSymm_fpuStiffnessMatrix ω M).maxEigenvalue ≤ 4 ∧
      0 ≤ splitDiscreteEnergy 1 (fpuStiffnessMatrix ω M) qCur qNext pNext ψNext := by
  have h1 : k * ω ≤ 2 := (le_div_iff₀ hω).mp hk_le
  have h2 : k ^ 2 * ω ^ 2 ≤ 4 := by
    calc k ^ 2 * ω ^ 2 = (k * ω) ^ 2 := by ring
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 := by norm_num
  have hspec : k ^ 2 * (isSymm_fpuStiffnessMatrix ω M).maxEigenvalue ≤ 4 := by
    calc k ^ 2 * (isSymm_fpuStiffnessMatrix ω M).maxEigenvalue
        ≤ k ^ 2 * ω ^ 2 :=
          mul_le_mul_of_nonneg_left (fpuStiffnessMatrix_maxEigenvalue_le ω M) (sq_nonneg k)
      _ ≤ 4 := h2
  refine ⟨hspec, splitDiscreteEnergy_nonneg_of_rayleigh_bound Matrix.PosDef.one
    (posSemidef_fpuStiffnessMatrix ω M) ψNext hq fun y ↦ ?_⟩
  have hray := fpuStiffnessMatrix_rayleigh_le ω M y
  calc k ^ 2 * dotProduct y (fpuStiffnessMatrix ω M *ᵥ y)
      ≤ k ^ 2 * (ω ^ 2 * dotProduct y y) :=
        mul_le_mul_of_nonneg_left hray (sq_nonneg k)
    _ = (k ^ 2 * ω ^ 2) * dotProduct y y := by ring
    _ ≤ 4 * dotProduct y ((1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ) *ᵥ y) := by
        rw [Matrix.one_mulVec]
        exact mul_le_mul_of_nonneg_right h2 (dotProduct_self_star_nonneg y)

/-- Concrete FPU benchmark witness (`M = 3`, `ω = 50`, `k = 10⁻³`, `q⁰ = [0, 0, 0, α, 0, 0]ᵀ`):
the stability condition `k ≤ 2 / ω` holds and `V(q⁰) = 625 α² + α⁴ ≥ 0`. -/
theorem fpu_benchmark_fin_six_stability (α : ℝ) :
    let k : ℝ := (10 : ℝ) ^ (-3 : ℤ)
    let q₀ : EuclideanSpace ℝ (Fin (2 * 3)) := WithLp.toLp 2 ![0, 0, 0, α, 0, 0]
    0 < k ∧ k ≤ 2 / (50 : ℝ) ∧
      k ^ 2 * (isSymm_fpuStiffnessMatrix 50 3).maxEigenvalue ≤ 4 ∧
      fpuPotential 50 3 q₀ = 625 * α ^ 2 + α ^ 4 ∧
      0 ≤ fpuPotential 50 3 q₀ := by
  intro k q₀
  have hk_pos : 0 < k := by norm_num [k]
  have hk_le : k ≤ 2 / (50 : ℝ) := by norm_num [k]
  have hpot : fpuPotential 50 3 q₀ = 625 * α ^ 2 + α ^ 4 := by
    simp [fpuPotential_def, fpuExtCoord_def, q₀, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have hstab := (fpu_stability_bound 3 (by norm_num) hk_pos hk_le (qCur := q₀)
    (qNext := q₀) (pNext := 0) 0 (by simp)).1
  exact ⟨hk_pos, hk_le, hstab, hpot, fpuPotential_nonneg 50 3 q₀⟩

end FPU

/-! ### 2. Geometrically Exact Nonlinear String Vibration (Section 4.2) -/

section NonlinearString

/-- First continuous potential energy density eq. (51a) for the geometrically
exact nonlinear string with axial stiffness `E A` and rest tension `T₀`. -/
@[nolint defsWithUnderscore]
noncomputable def stringPotentialDensity1 (E A T₀ ζ η : ℝ) : ℝ :=
  (E * A / 2) * (ζ ^ 2 + η ^ 2) - (E * A - T₀) * (Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1 - η)

theorem stringPotentialDensity1_def (E A T₀ ζ η : ℝ) :
    stringPotentialDensity1 E A T₀ ζ η =
      (E * A / 2) * (ζ ^ 2 + η ^ 2) -
        (E * A - T₀) * (Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1 - η) := by
  unfold stringPotentialDensity1; ring

/-- Second continuous potential energy density eq. (51b) isolating the
quadratic tension energy `(T₀ / 2)(ζ² + η²)` and nonlinear elongation energy. -/
@[nolint defsWithUnderscore]
noncomputable def stringPotentialDensity2 (E A T₀ ζ η : ℝ) : ℝ :=
  (T₀ / 2) * (ζ ^ 2 + η ^ 2) + ((E * A - T₀) / 2) * (Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1) ^ 2

theorem stringPotentialDensity2_def (E A T₀ ζ η : ℝ) :
    stringPotentialDensity2 E A T₀ ζ η =
      (T₀ / 2) * (ζ ^ 2 + η ^ 2) +
        ((E * A - T₀) / 2) * (Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1) ^ 2 := by
  unfold stringPotentialDensity2; ring

/-- Exact algebraic equivalence eq. (51a) = eq. (51b) for
all `E, A, T₀, ζ, η : ℝ`. -/
theorem stringPotentialDensity1_eq_two (E A T₀ ζ η : ℝ) :
    stringPotentialDensity1 E A T₀ ζ η = stringPotentialDensity2 E A T₀ ζ η := by
  rw [stringPotentialDensity1_def, stringPotentialDensity2_def]
  have hsq : Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) ^ 2 = (1 + η) ^ 2 + ζ ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc (E * A / 2) * (ζ ^ 2 + η ^ 2) -
          (E * A - T₀) * (Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1 - η)
      = (T₀ / 2) * (ζ ^ 2 + η ^ 2) +
          ((E * A - T₀) / 2) * (Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1) ^ 2 -
          ((E * A - T₀) / 2) * (Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) ^ 2 - ((1 + η) ^ 2 + ζ ^ 2)) := by
          ring
    _ = (T₀ / 2) * (ζ ^ 2 + η ^ 2) +
          ((E * A - T₀) / 2) * (Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1) ^ 2 := by
          rw [hsq]; ring

/-- Non-negativity `0 ≤ stringPotentialDensity1 E A T₀ ζ η` whenever `0 ≤ T₀` and `T₀ ≤ E * A`. -/
theorem stringPotentialDensity_nonneg {E A T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hEA : T₀ ≤ E * A)
    (ζ η : ℝ) : 0 ≤ stringPotentialDensity1 E A T₀ ζ η := by
  rw [stringPotentialDensity1_eq_two, stringPotentialDensity2_def]
  have hdiff : 0 ≤ E * A - T₀ := sub_nonneg.mpr hEA
  positivity

/-- Partial derivative `∂𝒱 / ∂ζ` of the nonlinear string potential density. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stringPotentialFluxZeta (E A T₀ ζ η : ℝ) : ℝ :=
  E * A * ζ - (E * A - T₀) * (ζ / Real.sqrt ((1 + η) ^ 2 + ζ ^ 2))

theorem stringPotentialFluxZeta_def (E A T₀ ζ η : ℝ) :
    stringPotentialFluxZeta E A T₀ ζ η =
      E * A * ζ - (E * A - T₀) * (ζ / Real.sqrt ((1 + η) ^ 2 + ζ ^ 2)) := rfl

/-- Partial derivative `∂𝒱 / ∂η` of the nonlinear string potential density. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stringPotentialFluxEta (E A T₀ ζ η : ℝ) : ℝ :=
  E * A * η - (E * A - T₀) * ((1 + η) / Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1)

theorem stringPotentialFluxEta_def (E A T₀ ζ η : ℝ) :
    stringPotentialFluxEta E A T₀ ζ η =
      E * A * η - (E * A - T₀) * ((1 + η) / Real.sqrt ((1 + η) ^ 2 + ζ ^ 2) - 1) := rfl

/-- Partial derivative of `stringPotentialDensity1` with respect to `ζ` away from zero stretch. -/
theorem hasDerivAt_stringPotentialDensity1_left (E A T₀ ζ η : ℝ)
    (hne : (1 + η) ^ 2 + ζ ^ 2 ≠ 0) :
    HasDerivAt (fun z ↦ stringPotentialDensity1 E A T₀ z η)
      (stringPotentialFluxZeta E A T₀ ζ η) ζ := by
  have hquad : HasDerivAt (fun z : ℝ ↦ (1 + η) ^ 2 + z ^ 2) (2 * ζ) ζ := by
    simpa using ((hasDerivAt_id ζ).pow 2).const_add ((1 + η) ^ 2)
  have hsqrt : HasDerivAt (fun z : ℝ ↦ Real.sqrt ((1 + η) ^ 2 + z ^ 2))
      (ζ / Real.sqrt ((1 + η) ^ 2 + ζ ^ 2)) ζ :=
    (hquad.sqrt hne).congr_deriv (by ring)
  have h1 : HasDerivAt (fun z : ℝ ↦ (E * A / 2) * (z ^ 2 + η ^ 2)) (E * A * ζ) ζ := by
    refine ((((hasDerivAt_id ζ).pow 2).add_const (η ^ 2)).const_mul (E * A / 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring
  exact h1.sub (((hsqrt.sub_const 1).sub_const η).const_mul (E * A - T₀))

/-- Partial derivative of `stringPotentialDensity1` with respect to `η` away from zero stretch. -/
theorem hasDerivAt_stringPotentialDensity1_right (E A T₀ ζ η : ℝ)
    (hne : (1 + η) ^ 2 + ζ ^ 2 ≠ 0) :
    HasDerivAt (fun w ↦ stringPotentialDensity1 E A T₀ ζ w)
      (stringPotentialFluxEta E A T₀ ζ η) η := by
  have hlin : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 η := by
    simpa using (hasDerivAt_id η).const_add (1 : ℝ)
  have hquad : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ 2 + ζ ^ 2) (2 * (1 + η)) η := by
    refine ((hlin.pow 2).add_const (ζ ^ 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hsqrt : HasDerivAt (fun w : ℝ ↦ Real.sqrt ((1 + w) ^ 2 + ζ ^ 2))
      ((1 + η) / Real.sqrt ((1 + η) ^ 2 + ζ ^ 2)) η :=
    (hquad.sqrt hne).congr_deriv (by ring)
  have h1 : HasDerivAt (fun w : ℝ ↦ (E * A / 2) * (ζ ^ 2 + w ^ 2)) (E * A * η) η := by
    refine ((((hasDerivAt_id η).pow 2).const_add (ζ ^ 2)).const_mul (E * A / 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring
  exact h1.sub (((hsqrt.sub_const 1).sub (hasDerivAt_id η)).const_mul (E * A - T₀))

/-- Total continuous energy `H(t) = ∫_0^L ((ρ A / 2)(u_t² + v_t²) + 𝒱(u_x, v_x)) dx` of the
geometrically exact nonlinear string. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stringContinuousEnergy (ρ E A T₀ L : ℝ)
    (ut vt ux vx : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    ((ρ * A / 2) * (ut x t ^ 2 + vt x t ^ 2) + stringPotentialDensity1 E A T₀ (ux x t) (vx x t))

theorem stringContinuousEnergy_def (ρ E A T₀ L : ℝ) (ut vt ux vx : ℝ → ℝ → ℝ) (t : ℝ) :
    stringContinuousEnergy ρ E A T₀ L ut vt ux vx t =
      ∫ x in (0 : ℝ)..L,
        ((ρ * A / 2) * (ut x t ^ 2 + vt x t ^ 2) +
          stringPotentialDensity1 E A T₀ (ux x t) (vx x t)) := rfl

/-- Exact continuous-time energy conservation for smooth solutions of eq. (50)
on `[0, L]` (`0 < L`) with fixed endpoints `u(0, t) = u(L, t) = v(0, t) = v(L, t) = 0`. -/
theorem stringContinuousEnergy_conserved {ρ E A T₀ L : ℝ} (hL : 0 < L)
    {ut vt utt vtt ux vx uxt vxt fluxZ fluxE fluxZx fluxEx : ℝ → ℝ → ℝ}
    (hut : Continuous (Function.uncurry ut)) (hvt : Continuous (Function.uncurry vt))
    (hutt : Continuous (Function.uncurry utt)) (hvtt : Continuous (Function.uncurry vtt))
    (hux : Continuous (Function.uncurry ux)) (hvx : Continuous (Function.uncurry vx))
    (huxt : Continuous (Function.uncurry uxt)) (hvxt : Continuous (Function.uncurry vxt))
    (hfluxZ : Continuous (Function.uncurry fluxZ))
    (hfluxE : Continuous (Function.uncurry fluxE))
    (hfluxZx : Continuous (Function.uncurry fluxZx))
    (hfluxEx : Continuous (Function.uncurry fluxEx))
    (hut_t : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, HasDerivAt (fun τ ↦ ut x τ) (utt x t) t)
    (hvt_t : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, HasDerivAt (fun τ ↦ vt x τ) (vtt x t) t)
    (hux_t : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, HasDerivAt (fun τ ↦ ux x τ) (uxt x t) t)
    (hvx_t : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, HasDerivAt (fun τ ↦ vx x τ) (vxt x t) t)
    (hut_x : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, HasDerivAt (fun ξ ↦ ut ξ t) (uxt x t) x)
    (hvt_x : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, HasDerivAt (fun ξ ↦ vt ξ t) (vxt x t) x)
    (hfluxZ_x : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, HasDerivAt (fun ξ ↦ fluxZ ξ t) (fluxZx x t) x)
    (hfluxE_x : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, HasDerivAt (fun ξ ↦ fluxE ξ t) (fluxEx x t) x)
    (hstretch : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, 0 < (1 + vx x t) ^ 2 + ux x t ^ 2)
    (hfluxZ_eq : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
      fluxZ x t = stringPotentialFluxZeta E A T₀ (ux x t) (vx x t))
    (hfluxE_eq : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
      fluxE x t = stringPotentialFluxEta E A T₀ (ux x t) (vx x t))
    (hpde_u : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, ρ * A * utt x t = fluxZx x t)
    (hpde_v : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ, ρ * A * vtt x t = fluxEx x t)
    (hbc_u0 : ∀ t : ℝ, ut 0 t = 0) (hbc_uL : ∀ t : ℝ, ut L t = 0)
    (hbc_v0 : ∀ t : ℝ, vt 0 t = 0) (hbc_vL : ∀ t : ℝ, vt L t = 0) (t : ℝ) :
    stringContinuousEnergy ρ E A T₀ L ut vt ux vx t =
      stringContinuousEnergy ρ E A T₀ L ut vt ux vx 0 := by
  let F : ℝ → ℝ → ℝ := fun x τ ↦
    (ρ * A / 2) * (ut x τ ^ 2 + vt x τ ^ 2) + stringPotentialDensity1 E A T₀ (ux x τ) (vx x τ)
  let Ft : ℝ → ℝ → ℝ := fun x τ ↦
    ρ * A * (ut x τ * utt x τ + vt x τ * vtt x τ) + (fluxZ x τ * uxt x τ + fluxE x τ * vxt x τ)
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (ρ * A / 2) * (ut p.1 p.2 ^ 2 + vt p.1 p.2 ^ 2)) :=
      continuous_const.mul ((hut.pow 2).add (hvt.pow 2))
    have h2 : Continuous (fun p : ℝ × ℝ ↦
        stringPotentialDensity1 E A T₀ (ux p.1 p.2) (vx p.1 p.2)) := by
      simp only [stringPotentialDensity1_def]
      exact (continuous_const.mul ((hux.pow 2).add (hvx.pow 2))).sub
        (continuous_const.mul
          ((((continuous_const.add hvx).pow 2).add (hux.pow 2)).sqrt.sub continuous_const |>.sub
            hvx))
    exact h1.add h2
  have hFt_cont : Continuous (Function.uncurry Ft) :=
    (continuous_const.mul ((hut.mul hutt).add (hvt.mul hvtt))).add
      ((hfluxZ.mul huxt).add (hfluxE.mul hvxt))
  have hderiv_zero : ∀ t₀ : ℝ, HasDerivAt (stringContinuousEnergy ρ E A T₀ L ut vt ux vx) 0 t₀ := by
    intro t₀
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := F) (Ft := Ft) (r := fun _ ↦ (0 : ℝ)) (s := fun _ ↦ L)
      (A := 0) (B := L) (δ := 1) (t₀ := t₀) (r' := 0) (s' := 0)
      zero_lt_one hF_cont.continuousOn hFt_cont.continuousOn
      (fun x hx τ _ ↦ by
        have hkin : HasDerivAt (fun s ↦ (ρ * A / 2) * (ut x s ^ 2 + vt x s ^ 2))
            (ρ * A * (ut x τ * utt x τ + vt x τ * vtt x τ)) τ := by
          have hu2 : HasDerivAt (fun s ↦ ut x s ^ 2) (2 * ut x τ * utt x τ) τ :=
            ((hut_t x hx τ).fun_pow 2).congr_deriv (by norm_num)
          have hv2 : HasDerivAt (fun s ↦ vt x s ^ 2) (2 * vt x τ * vtt x τ) τ :=
            ((hvt_t x hx τ).fun_pow 2).congr_deriv (by norm_num)
          exact ((hu2.add hv2).const_mul (ρ * A / 2)).congr_deriv (by ring)
        have hpot : HasDerivAt (fun s ↦ stringPotentialDensity1 E A T₀ (ux x s) (vx x s))
            (fluxZ x τ * uxt x τ + fluxE x τ * vxt x τ) τ := by
          have hne : (1 + vx x τ) ^ 2 + ux x τ ^ 2 ≠ 0 := (hstretch x hx τ).ne'
          have hux_d := hux_t x hx τ
          have hvx_d := hvx_t x hx τ
          have harg : HasDerivAt (fun s ↦ (1 + vx x s) ^ 2 + ux x s ^ 2)
              (2 * (1 + vx x τ) * vxt x τ + 2 * ux x τ * uxt x τ) τ := by
            have h1 : HasDerivAt (fun s ↦ (1 + vx x s) ^ 2) (2 * (1 + vx x τ) * vxt x τ) τ :=
              ((hvx_d.const_add (1 : ℝ)).fun_pow 2).congr_deriv (by norm_num)
            have h2 : HasDerivAt (fun s ↦ ux x s ^ 2) (2 * ux x τ * uxt x τ) τ :=
              (hux_d.fun_pow 2).congr_deriv (by norm_num)
            exact h1.add h2
          have hsqrt : HasDerivAt (fun s ↦ Real.sqrt ((1 + vx x s) ^ 2 + ux x s ^ 2))
              ((2 * (1 + vx x τ) * vxt x τ + 2 * ux x τ * uxt x τ) /
                (2 * Real.sqrt ((1 + vx x τ) ^ 2 + ux x τ ^ 2))) τ :=
            harg.sqrt hne
          have hquad : HasDerivAt (fun s ↦ (E * A / 2) * (ux x s ^ 2 + vx x s ^ 2))
              (E * A * (ux x τ * uxt x τ + vx x τ * vxt x τ)) τ := by
            have h1 : HasDerivAt (fun s ↦ ux x s ^ 2) (2 * ux x τ * uxt x τ) τ :=
              (hux_d.fun_pow 2).congr_deriv (by norm_num)
            have h2 : HasDerivAt (fun s ↦ vx x s ^ 2) (2 * vx x τ * vxt x τ) τ :=
              (hvx_d.fun_pow 2).congr_deriv (by norm_num)
            exact ((h1.add h2).const_mul (E * A / 2)).congr_deriv (by ring)
          have hsub := hquad.sub (((hsqrt.sub_const 1).sub hvx_d).const_mul (E * A - T₀))
          refine hsub.congr_deriv ?_
          rw [hfluxZ_eq x hx τ, hfluxE_eq x hx τ, stringPotentialFluxZeta_def,
            stringPotentialFluxEta_def]
          ring
        exact hkin.add hpot)
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, hL.le⟩)
      (Filter.Eventually.of_forall fun _ ↦ ⟨hL.le, le_rfl⟩)
      (hasDerivAt_const t₀ (0 : ℝ)) (hasDerivAt_const t₀ L)
    let sl (f : ℝ → ℝ → ℝ) : ℝ → ℝ := fun x ↦ f x t₀
    have hsl : ∀ {f : ℝ → ℝ → ℝ}, Continuous (Function.uncurry f) → Continuous (sl f) :=
      fun hf ↦ hf.comp (continuous_id.prodMk continuous_const)
    have hint_zero : (∫ x in (0 : ℝ)..L, Ft x t₀) = 0 := by
      have hrewrite : (∫ x in (0 : ℝ)..L, Ft x t₀) =
          (∫ x in (0 : ℝ)..L, (sl fluxZx x * sl ut x + sl fluxZ x * sl uxt x)) +
          (∫ x in (0 : ℝ)..L, (sl fluxEx x * sl vt x + sl fluxE x * sl vxt x)) := by
        have hint1 : IntervalIntegrable
            (fun x ↦ sl fluxZx x * sl ut x + sl fluxZ x * sl uxt x) MeasureTheory.volume 0 L :=
          (((hsl hfluxZx).mul (hsl hut)).add ((hsl hfluxZ).mul (hsl huxt))).intervalIntegrable 0 L
        have hint2 : IntervalIntegrable
            (fun x ↦ sl fluxEx x * sl vt x + sl fluxE x * sl vxt x) MeasureTheory.volume 0 L :=
          (((hsl hfluxEx).mul (hsl hvt)).add ((hsl hfluxE).mul (hsl hvxt))).intervalIntegrable 0 L
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hL.le] at hx
        dsimp [Ft, sl]
        rw [← hpde_u x hx t₀, ← hpde_v x hx t₀]
        ring
      have hibp_u :
          (∫ x in (0 : ℝ)..L, (sl fluxZx x * sl ut x + sl fluxZ x * sl uxt x)) = 0 := by
        have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
          (hsl hfluxZ).continuousOn (hsl hut).continuousOn
          (fun x hx ↦ hfluxZ_x x (Set.Ioo_subset_Icc_self (by simpa [hL.le] using hx)) t₀)
          (fun x hx ↦ hut_x x (Set.Ioo_subset_Icc_self (by simpa [hL.le] using hx)) t₀)
          ((hsl hfluxZx).intervalIntegrable 0 L) ((hsl huxt).intervalIntegrable 0 L)
        dsimp [sl] at h ⊢
        rw [hbc_uL t₀, hbc_u0 t₀, mul_zero, mul_zero, sub_self, zero_sub] at h
        rw [intervalIntegral.integral_add
          (f := fun x ↦ fluxZx x t₀ * ut x t₀) (g := fun x ↦ fluxZ x t₀ * uxt x t₀)
          (((hsl hfluxZx).mul (hsl hut)).intervalIntegrable 0 L)
          (((hsl hfluxZ).mul (hsl huxt)).intervalIntegrable 0 L), h, add_neg_cancel]
      have hibp_v :
          (∫ x in (0 : ℝ)..L, (sl fluxEx x * sl vt x + sl fluxE x * sl vxt x)) = 0 := by
        have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
          (hsl hfluxE).continuousOn (hsl hvt).continuousOn
          (fun x hx ↦ hfluxE_x x (Set.Ioo_subset_Icc_self (by simpa [hL.le] using hx)) t₀)
          (fun x hx ↦ hvt_x x (Set.Ioo_subset_Icc_self (by simpa [hL.le] using hx)) t₀)
          ((hsl hfluxEx).intervalIntegrable 0 L) ((hsl hvxt).intervalIntegrable 0 L)
        dsimp [sl] at h ⊢
        rw [hbc_vL t₀, hbc_v0 t₀, mul_zero, mul_zero, sub_self, zero_sub] at h
        rw [intervalIntegral.integral_add
          (f := fun x ↦ fluxEx x t₀ * vt x t₀) (g := fun x ↦ fluxE x t₀ * vxt x t₀)
          (((hsl hfluxEx).mul (hsl hvt)).intervalIntegrable 0 L)
          (((hsl hfluxE).mul (hsl hvxt)).intervalIntegrable 0 L), h, add_neg_cancel]
      rw [hrewrite, hibp_u, hibp_v, add_zero]
    refine hleib.congr_deriv ?_
    rw [mul_zero, mul_zero, sub_self, zero_add, hint_zero]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv_zero s).differentiableAt)
    (fun s ↦ (hderiv_zero s).deriv) t 0

/-- Backward finite-difference matrix `D_- = (1 / h) R_mᵀ` mapping `m = M - 1` interior nodes to
`m + 1 = M` string segments with homogeneous Dirichlet boundary values. -/
@[nolint defsWithUnderscore]
noncomputable def stringDiffMinus (m : ℕ) (h : ℝ) : Matrix (Fin (m + 1)) (Fin m) ℝ :=
  (1 / h) • (Matrix.diffBidiagMatrix m)ᵀ

theorem stringDiffMinus_def (m : ℕ) (h : ℝ) :
    stringDiffMinus m h = (1 / h) • (Matrix.diffBidiagMatrix m)ᵀ := by rfl

/-- Forward finite-difference matrix `D_+ = -(1 / h) R_m` mapping `m + 1 = M` segment fluxes to
`m = M - 1` interior nodes. -/
@[nolint defsWithUnderscore]
noncomputable def stringDiffPlus (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  -(1 / h) • Matrix.diffBidiagMatrix m

theorem stringDiffPlus_def (m : ℕ) (h : ℝ) :
    stringDiffPlus m h = -(1 / h) • Matrix.diffBidiagMatrix m := by rfl

/-- Second-order centered finite-difference matrix `D_2 = D_+ D_-` on `m = M - 1` interior nodes. -/
@[nolint defsWithUnderscore]
noncomputable def stringDiffSecond (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  stringDiffPlus m h * stringDiffMinus m h

theorem stringDiffSecond_def (m : ℕ) (h : ℝ) :
    stringDiffSecond m h = stringDiffPlus m h * stringDiffMinus m h := by rfl

/-- Adjoint identity `D_+ = -D_-ᵀ` for the 1D string finite-difference matrices. -/
theorem stringDiffPlus_eq_neg_transpose (m : ℕ) (h : ℝ) :
    stringDiffPlus m h = -(stringDiffMinus m h)ᵀ := by
  rw [stringDiffPlus_def, stringDiffMinus_def, Matrix.transpose_smul, Matrix.transpose_transpose,
    neg_smul]

/-- Exact factorization `D_2 = -L_{m,h}` relating `stringDiffSecond` to
`Matrix.dirichletLaplacian1D`. -/
theorem stringDiffSecond_eq_neg_dirichletLaplacian1D (m : ℕ) (h : ℝ) :
    stringDiffSecond m h = -Matrix.dirichletLaplacian1D m h := by
  rw [stringDiffSecond_def, stringDiffPlus_def, stringDiffMinus_def, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.diffBidiagMatrix_mul_transpose,
    Matrix.dirichletLaplacian1D_def, ← neg_smul]
  congr 1; ring

/-- Semi-discrete potential energy `V(u, v) = h ∑_{l=1}^M 𝒱((D_- u)_l, (D_- v)_l)`
(eq. (56)) on `EuclideanSpace ℝ (Fin m ⊕ Fin m)`. -/
@[nolint defsWithUnderscore]
noncomputable def stringSemiDiscretePotential (E A T₀ h : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  h * ∑ l : Fin (m + 1),
    stringPotentialDensity1 E A T₀
      ((stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) l)
      ((stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) l)

theorem stringSemiDiscretePotential_def (E A T₀ h : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    stringSemiDiscretePotential E A T₀ h m q =
      h * ∑ l : Fin (m + 1),
        stringPotentialDensity1 E A T₀
          ((stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) l)
          ((stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) l) := by rfl

/-- Semi-discrete Hamiltonian (eq. (56)) for the nonlinear string. -/
@[nolint defsWithUnderscore]
noncomputable def stringSemiDiscreteEnergy (ρ E A T₀ h : ℝ) (m : ℕ)
    (q qDot : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  (ρ * A * h / 2) * dotProduct qDot.ofLp qDot.ofLp + stringSemiDiscretePotential E A T₀ h m q

theorem stringSemiDiscreteEnergy_def (ρ E A T₀ h : ℝ) (m : ℕ)
    (q qDot : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    stringSemiDiscreteEnergy ρ E A T₀ h m q qDot =
      (ρ * A * h / 2) * dotProduct qDot.ofLp qDot.ofLp +
        stringSemiDiscretePotential E A T₀ h m q := by rfl

/-- Exact continuous-time energy conservation of the semi-discrete nonlinear string ODE
(eqs. (53)–(55)). -/
theorem stringSemiDiscrete_energy_conserved {ρ E A T₀ h : ℝ} {m : ℕ}
    {q qDot qDDot : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hq : ∀ t : ℝ, HasDerivAt q (qDot t) t)
    (hqDot : ∀ t : ℝ, HasDerivAt qDot (qDDot t) t)
    (hstretch : ∀ t : ℝ, ∀ l : Fin (m + 1),
      0 < (1 + (stringDiffMinus m h *ᵥ ((q t).ofLp ∘ Sum.inr)) l) ^ 2 +
        (stringDiffMinus m h *ᵥ ((q t).ofLp ∘ Sum.inl)) l ^ 2)
    (hode_u : ∀ t : ℝ, ∀ i : Fin m,
      ρ * A * (qDDot t).ofLp (Sum.inl i) =
        (stringDiffPlus m h *ᵥ fun l ↦
          stringPotentialFluxZeta E A T₀
            ((stringDiffMinus m h *ᵥ ((q t).ofLp ∘ Sum.inl)) l)
            ((stringDiffMinus m h *ᵥ ((q t).ofLp ∘ Sum.inr)) l)) i)
    (hode_v : ∀ t : ℝ, ∀ i : Fin m,
      ρ * A * (qDDot t).ofLp (Sum.inr i) =
        (stringDiffPlus m h *ᵥ fun l ↦
          stringPotentialFluxEta E A T₀
            ((stringDiffMinus m h *ᵥ ((q t).ofLp ∘ Sum.inl)) l)
            ((stringDiffMinus m h *ᵥ ((q t).ofLp ∘ Sum.inr)) l)) i)
    (t : ℝ) :
    stringSemiDiscreteEnergy ρ E A T₀ h m (q t) (qDot t) =
      stringSemiDiscreteEnergy ρ E A T₀ h m (q 0) (qDot 0) := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ stringSemiDiscreteEnergy ρ E A T₀ h m (q τ) (qDot τ)) 0 s := by
    intro s
    have hcomp (x : Fin m ⊕ Fin m) : HasDerivAt (fun τ ↦ (q τ).ofLp x) ((qDot s).ofLp x) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) x).hasFDerivAt.comp_hasDerivAt s (hq s)
    have hcompDot (x : Fin m ⊕ Fin m) :
        HasDerivAt (fun τ ↦ (qDot τ).ofLp x) ((qDDot s).ofLp x) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) x).hasFDerivAt.comp_hasDerivAt s (hqDot s)
    have hkin : HasDerivAt
        (fun τ ↦ (ρ * A * h / 2) * dotProduct (qDot τ).ofLp (qDot τ).ofLp)
        (ρ * A * h * dotProduct (qDot s).ofLp (qDDot s).ofLp) s := by
      simp only [dotProduct]
      have hsum_d : HasDerivAt (fun τ ↦ ∑ x : Fin m ⊕ Fin m, (qDot τ).ofLp x * (qDot τ).ofLp x)
          (∑ x : Fin m ⊕ Fin m, ((qDDot s).ofLp x * (qDot s).ofLp x +
            (qDot s).ofLp x * (qDDot s).ofLp x)) s :=
        HasDerivAt.fun_sum fun x _ ↦ (hcompDot x).mul (hcompDot x)
      refine (hsum_d.const_mul (ρ * A * h / 2)).congr_deriv ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    let ζ : ℝ → Fin (m + 1) → ℝ := fun τ ↦ stringDiffMinus m h *ᵥ ((q τ).ofLp ∘ Sum.inl)
    let η : ℝ → Fin (m + 1) → ℝ := fun τ ↦ stringDiffMinus m h *ᵥ ((q τ).ofLp ∘ Sum.inr)
    let ζDot : Fin (m + 1) → ℝ := stringDiffMinus m h *ᵥ ((qDot s).ofLp ∘ Sum.inl)
    let ηDot : Fin (m + 1) → ℝ := stringDiffMinus m h *ᵥ ((qDot s).ofLp ∘ Sum.inr)
    have hζ_d (l : Fin (m + 1)) : HasDerivAt (fun τ ↦ ζ τ l) (ζDot l) s := by
      simp only [ζ, ζDot, Matrix.mulVec, dotProduct, Function.comp_apply]
      exact HasDerivAt.fun_sum fun i _ ↦ (hcomp (Sum.inl i)).const_mul _
    have hη_d (l : Fin (m + 1)) : HasDerivAt (fun τ ↦ η τ l) (ηDot l) s := by
      simp only [η, ηDot, Matrix.mulVec, dotProduct, Function.comp_apply]
      exact HasDerivAt.fun_sum fun i _ ↦ (hcomp (Sum.inr i)).const_mul _
    let fZ : Fin (m + 1) → ℝ := fun l ↦ stringPotentialFluxZeta E A T₀ (ζ s l) (η s l)
    let fE : Fin (m + 1) → ℝ := fun l ↦ stringPotentialFluxEta E A T₀ (ζ s l) (η s l)
    have hpot : HasDerivAt (fun τ ↦ stringSemiDiscretePotential E A T₀ h m (q τ))
        (h * (dotProduct fZ ζDot + dotProduct fE ηDot)) s := by
      simp only [stringSemiDiscretePotential_def, dotProduct, ← Finset.sum_add_distrib]
      refine (HasDerivAt.fun_sum fun l _ ↦ ?_).const_mul h
      have hne : (1 + η s l) ^ 2 + ζ s l ^ 2 ≠ 0 := (hstretch s l).ne'
      have harg : HasDerivAt (fun τ ↦ (1 + η τ l) ^ 2 + ζ τ l ^ 2)
          (2 * (1 + η s l) * ηDot l + 2 * ζ s l * ζDot l) s := by
        have h1 : HasDerivAt (fun τ ↦ (1 + η τ l) ^ 2) (2 * (1 + η s l) * ηDot l) s :=
          (((hη_d l).const_add (1 : ℝ)).fun_pow 2).congr_deriv (by norm_num)
        have h2 : HasDerivAt (fun τ ↦ ζ τ l ^ 2) (2 * ζ s l * ζDot l) s :=
          ((hζ_d l).fun_pow 2).congr_deriv (by norm_num)
        exact h1.add h2
      have hsqrt := harg.sqrt hne
      have hquad : HasDerivAt (fun τ ↦ (E * A / 2) * (ζ τ l ^ 2 + η τ l ^ 2))
          (E * A * (ζ s l * ζDot l + η s l * ηDot l)) s := by
        have h1 : HasDerivAt (fun τ ↦ ζ τ l ^ 2) (2 * ζ s l * ζDot l) s :=
          ((hζ_d l).fun_pow 2).congr_deriv (by norm_num)
        have h2 : HasDerivAt (fun τ ↦ η τ l ^ 2) (2 * η s l * ηDot l) s :=
          ((hη_d l).fun_pow 2).congr_deriv (by norm_num)
        exact ((h1.add h2).const_mul (E * A / 2)).congr_deriv (by ring)
      have hsub := hquad.sub (((hsqrt.sub_const 1).sub (hη_d l)).const_mul (E * A - T₀))
      refine hsub.congr_deriv ?_
      simp only [fZ, fE, stringPotentialFluxZeta_def, stringPotentialFluxEta_def]
      ring
    refine (hkin.add hpot).congr_deriv ?_
    have hadjZ : dotProduct fZ ζDot =
        -dotProduct ((qDot s).ofLp ∘ Sum.inl) (stringDiffPlus m h *ᵥ fZ) := by
      dsimp [ζDot]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
        stringDiffPlus_eq_neg_transpose, Matrix.vecMul_neg, neg_dotProduct, neg_neg]
    have hadjE : dotProduct fE ηDot =
        -dotProduct ((qDot s).ofLp ∘ Sum.inr) (stringDiffPlus m h *ᵥ fE) := by
      dsimp [ηDot]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
        stringDiffPlus_eq_neg_transpose, Matrix.vecMul_neg, neg_dotProduct, neg_neg]
    have hode_dot :
        ρ * A * dotProduct (qDot s).ofLp (qDDot s).ofLp =
          dotProduct ((qDot s).ofLp ∘ Sum.inl) (stringDiffPlus m h *ᵥ fZ) +
            dotProduct ((qDot s).ofLp ∘ Sum.inr) (stringDiffPlus m h *ᵥ fE) := by
      simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := hode_u s i
        dsimp [fZ, ζ, η] at hi ⊢
        calc ρ * A * ((qDot s).ofLp (Sum.inl i) * (qDDot s).ofLp (Sum.inl i))
            = (qDot s).ofLp (Sum.inl i) * (ρ * A * (qDDot s).ofLp (Sum.inl i)) := by ring
          _ = (qDot s).ofLp (Sum.inl i) * _ := by rw [hi]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := hode_v s i
        dsimp [fE, ζ, η] at hi ⊢
        calc ρ * A * ((qDot s).ofLp (Sum.inr i) * (qDDot s).ofLp (Sum.inr i))
            = (qDot s).ofLp (Sum.inr i) * (ρ * A * (qDDot s).ofLp (Sum.inr i)) := by ring
          _ = (qDot s).ofLp (Sum.inr i) * _ := by rw [hi]
    rw [hadjZ, hadjE]
    calc ρ * A * h * dotProduct (qDot s).ofLp (qDDot s).ofLp +
          h * (-dotProduct ((qDot s).ofLp ∘ Sum.inl) (stringDiffPlus m h *ᵥ fZ) +
            -dotProduct ((qDot s).ofLp ∘ Sum.inr) (stringDiffPlus m h *ᵥ fE))
        = h * (ρ * A * dotProduct (qDot s).ofLp (qDDot s).ofLp -
            (dotProduct ((qDot s).ofLp ∘ Sum.inl) (stringDiffPlus m h *ᵥ fZ) +
              dotProduct ((qDot s).ofLp ∘ Sum.inr) (stringDiffPlus m h *ᵥ fE))) := by ring
      _ = 0 := by rw [hode_dot, sub_self, mul_zero]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Conserved half-step discrete energy of the discrete-gradient nonlinear string scheme
(eq. (60)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stringDiscreteGradEnergy (ρ E A T₀ h k : ℝ) (m : ℕ)
    (qCurr qNext : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  let ζCurr := stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)
  let ηCurr := stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)
  let ζNext := stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)
  let ηNext := stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)
  (ρ * A * h / (2 * k ^ 2)) *
    dotProduct (qNext.ofLp - qCurr.ofLp) (qNext.ofLp - qCurr.ofLp) +
    (h / 2) * ∑ l : Fin (m + 1),
      (stringPotentialDensity1 E A T₀ (ζNext l) (ηCurr l) +
        stringPotentialDensity1 E A T₀ (ζCurr l) (ηNext l))

theorem stringDiscreteGradEnergy_def (ρ E A T₀ h k : ℝ) (m : ℕ)
    (qCurr qNext : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    stringDiscreteGradEnergy ρ E A T₀ h k m qCurr qNext =
      let ζCurr := stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)
      let ηCurr := stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)
      let ζNext := stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)
      let ηNext := stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)
      (ρ * A * h / (2 * k ^ 2)) *
        dotProduct (qNext.ofLp - qCurr.ofLp) (qNext.ofLp - qCurr.ofLp) +
        (h / 2) * ∑ l : Fin (m + 1),
          (stringPotentialDensity1 E A T₀ (ζNext l) (ηCurr l) +
            stringPotentialDensity1 E A T₀ (ζCurr l) (ηNext l)) := rfl

/-- Exact discrete energy conservation for the discrete-gradient scheme (eq. (60)):
under the secant slope relations for `g_ζ` and `g_η`, `H^{n+1/2} = H^{n-1/2}`. -/
theorem stringDiscreteGrad_energy_conserved {ρ E A T₀ h k : ℝ} {m : ℕ}
    (hρ : ρ ≠ 0) (hA : A ≠ 0) (hk : k ≠ 0)
    {qPrev qCurr qNext : EuclideanSpace ℝ (Fin m ⊕ Fin m)} {gZ gE : Fin (m + 1) → ℝ}
    (hstep_u : ∀ i : Fin m,
      (qNext.ofLp (Sum.inl i) - 2 * qCurr.ofLp (Sum.inl i) + qPrev.ofLp (Sum.inl i)) =
        (k ^ 2 / (ρ * A)) * (stringDiffPlus m h *ᵥ gZ) i)
    (hstep_v : ∀ i : Fin m,
      (qNext.ofLp (Sum.inr i) - 2 * qCurr.ofLp (Sum.inr i) + qPrev.ofLp (Sum.inr i)) =
        (k ^ 2 / (ρ * A)) * (stringDiffPlus m h *ᵥ gE) i)
    (hsec_u : ∀ l : Fin (m + 1),
      ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)) l -
        (stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inl)) l) * gZ l =
      stringPotentialDensity1 E A T₀
        ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)) l)
        ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)) l) -
      stringPotentialDensity1 E A T₀
        ((stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inl)) l)
        ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)) l))
    (hsec_v : ∀ l : Fin (m + 1),
      ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)) l -
        (stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inr)) l) * gE l =
      stringPotentialDensity1 E A T₀
        ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)) l)
        ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)) l) -
      stringPotentialDensity1 E A T₀
        ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)) l)
        ((stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inr)) l)) :
    stringDiscreteGradEnergy ρ E A T₀ h k m qCurr qNext =
      stringDiscreteGradEnergy ρ E A T₀ h k m qPrev qCurr := by
  have hkin_diff :
      (ρ * A * h / (2 * k ^ 2)) *
        (dotProduct (qNext.ofLp - qCurr.ofLp) (qNext.ofLp - qCurr.ofLp) -
          dotProduct (qCurr.ofLp - qPrev.ofLp) (qCurr.ofLp - qPrev.ofLp)) =
      (h / 2) *
    (dotProduct ((qNext.ofLp ∘ Sum.inl) - (qPrev.ofLp ∘ Sum.inl))
        (stringDiffPlus m h *ᵥ gZ) +
      dotProduct ((qNext.ofLp ∘ Sum.inr) - (qPrev.ofLp ∘ Sum.inr))
        (stringDiffPlus m h *ᵥ gE)) := by
    have hdot_id :
        dotProduct (qNext.ofLp - qCurr.ofLp)
            (qNext.ofLp - qCurr.ofLp) -
          dotProduct (qCurr.ofLp - qPrev.ofLp)
            (qCurr.ofLp - qPrev.ofLp) =
        dotProduct (qNext.ofLp - qPrev.ofLp)
          (fun x ↦ qNext.ofLp x - 2 * qCurr.ofLp x + qPrev.ofLp x) := by
      simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hstep_dot :
        dotProduct (qNext.ofLp - qPrev.ofLp)
            (fun x ↦ qNext.ofLp x - 2 * qCurr.ofLp x + qPrev.ofLp x) =
          (k ^ 2 / (ρ * A)) *
            (dotProduct ((qNext.ofLp ∘ Sum.inl) - (qPrev.ofLp ∘ Sum.inl))
              (stringDiffPlus m h *ᵥ gZ) +
              dotProduct ((qNext.ofLp ∘ Sum.inr) - (qPrev.ofLp ∘ Sum.inr))
                (stringDiffPlus m h *ᵥ gE)) := by
      simp only [dotProduct, Fintype.sum_sum_type, Pi.sub_apply, Function.comp_apply]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hstep_u i]; ring
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hstep_v i]; ring
    rw [hdot_id, hstep_dot]
    field_simp [hρ, hA, hk]
  have hadj_u :
      dotProduct ((qNext.ofLp ∘ Sum.inl) - (qPrev.ofLp ∘ Sum.inl)) (stringDiffPlus m h *ᵥ gZ) =
        -dotProduct
          ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)) -
            (stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inl))) gZ := by
    rw [stringDiffPlus_eq_neg_transpose, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_sub]
  have hadj_v :
      dotProduct ((qNext.ofLp ∘ Sum.inr) - (qPrev.ofLp ∘ Sum.inr)) (stringDiffPlus m h *ᵥ gE) =
        -dotProduct
          ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)) -
            (stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inr))) gE := by
    rw [stringDiffPlus_eq_neg_transpose, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_sub]
  have hpot_diff :
      dotProduct
          ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)) -
            (stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inl))) gZ +
        dotProduct
          ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)) -
            (stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inr))) gE =
      (∑ l : Fin (m + 1),
        (stringPotentialDensity1 E A T₀
            ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)) l)
            ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)) l) +
          stringPotentialDensity1 E A T₀
            ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)) l)
            ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)) l))) -
      (∑ l : Fin (m + 1),
        (stringPotentialDensity1 E A T₀
            ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)) l)
            ((stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inr)) l) +
          stringPotentialDensity1 E A T₀
            ((stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inl)) l)
            ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)) l))) := by
    rw [← Finset.sum_sub_distrib]
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by linarith [hsec_u l, hsec_v l]
  dsimp only [stringDiscreteGradEnergy]
  rw [hadj_u, hadj_v] at hkin_diff
  calc (ρ * A * h / (2 * k ^ 2)) *
          dotProduct (qNext.ofLp - qCurr.ofLp) (qNext.ofLp - qCurr.ofLp) +
        (h / 2) * ∑ l : Fin (m + 1),
          (stringPotentialDensity1 E A T₀
              ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)) l)
              ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)) l) +
            stringPotentialDensity1 E A T₀
              ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)) l)
              ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)) l))
      = (ρ * A * h / (2 * k ^ 2)) *
            dotProduct (qCurr.ofLp - qPrev.ofLp) (qCurr.ofLp - qPrev.ofLp) +
          (h / 2) * ∑ l : Fin (m + 1),
            (stringPotentialDensity1 E A T₀
                ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)) l)
                ((stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inr)) l) +
              stringPotentialDensity1 E A T₀
                ((stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inl)) l)
                ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)) l)) +
          ((ρ * A * h / (2 * k ^ 2)) *
              (dotProduct (qNext.ofLp - qCurr.ofLp) (qNext.ofLp - qCurr.ofLp) -
                dotProduct (qCurr.ofLp - qPrev.ofLp) (qCurr.ofLp - qPrev.ofLp)) +
            (h / 2) * (dotProduct
                ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inl)) -
                  (stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inl))) gZ +
              dotProduct
                ((stringDiffMinus m h *ᵥ (qNext.ofLp ∘ Sum.inr)) -
                  (stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inr))) gE)) := by
          rw [hpot_diff]; ring
    _ = (ρ * A * h / (2 * k ^ 2)) *
            dotProduct (qCurr.ofLp - qPrev.ofLp) (qCurr.ofLp - qPrev.ofLp) +
          (h / 2) * ∑ l : Fin (m + 1),
            (stringPotentialDensity1 E A T₀
                ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inl)) l)
                ((stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inr)) l) +
              stringPotentialDensity1 E A T₀
                ((stringDiffMinus m h *ᵥ (qPrev.ofLp ∘ Sum.inl)) l)
                ((stringDiffMinus m h *ᵥ (qCurr.ofLp ∘ Sum.inr)) l)) := by
          rw [hkin_diff]; ring

/-- Split stiffness matrix `K = -T₀ h diag(D_2, D_2) = (T₀ h) diag(L_{m,h}, L_{m,h})`
(eq. (58)) for the semi-discrete nonlinear string. -/
@[nolint defsWithUnderscore]
noncomputable def stringSplitStiffnessMatrix (T₀ h : ℝ) (m : ℕ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (-T₀ * h) • Matrix.fromBlocks (stringDiffSecond m h) 0 0 (stringDiffSecond m h)

theorem stringSplitStiffnessMatrix_def (T₀ h : ℝ) (m : ℕ) :
    stringSplitStiffnessMatrix T₀ h m =
      (-T₀ * h) • Matrix.fromBlocks (stringDiffSecond m h) 0 0 (stringDiffSecond m h) := by rfl

/-- Residual nonlinear potential `V'(q) = (h (E A - T₀) / 2) ∑_{l=1}^M (√((1 + η_l)² + ζ_l²) - 1)²`
(eq. (58)) for the split semi-discrete string. -/
@[nolint defsWithUnderscore]
noncomputable def stringSplitNonlinearPotential (E A T₀ h : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  (h * (E * A - T₀) / 2) * ∑ l : Fin (m + 1),
    (Real.sqrt ((1 + (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) l) ^ 2 +
      (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) l ^ 2) - 1) ^ 2

theorem stringSplitNonlinearPotential_def (E A T₀ h : ℝ) (m : ℕ)
    (q : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    stringSplitNonlinearPotential E A T₀ h m q =
      (h * (E * A - T₀) / 2) * ∑ l : Fin (m + 1),
        (Real.sqrt ((1 + (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) l) ^ 2 +
          (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) l ^ 2) - 1) ^ 2 := by rfl

/-- Non-negativity `0 ≤ stringSplitNonlinearPotential E A T₀ h m q`
when `0 ≤ h` and `T₀ ≤ E * A`. -/
theorem stringSplitNonlinearPotential_nonneg {E A T₀ h : ℝ} (hh : 0 ≤ h) (hEA : T₀ ≤ E * A)
    (m : ℕ) (q : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    0 ≤ stringSplitNonlinearPotential E A T₀ h m q := by
  rw [stringSplitNonlinearPotential_def]
  have hdiff : 0 ≤ E * A - T₀ := sub_nonneg.mpr hEA
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact quadratic form of `stringSplitStiffnessMatrix T₀ h m`. -/
theorem dotProduct_stringSplitStiffnessMatrix_mulVec (T₀ h : ℝ) (m : ℕ)
    (x : Fin m ⊕ Fin m → ℝ) :
    dotProduct x (stringSplitStiffnessMatrix T₀ h m *ᵥ x) =
      (T₀ * h) *
        (dotProduct (x ∘ Sum.inl) (Matrix.dirichletLaplacian1D m h *ᵥ (x ∘ Sum.inl)) +
          dotProduct (x ∘ Sum.inr) (Matrix.dirichletLaplacian1D m h *ᵥ (x ∘ Sum.inr))) := by
  rw [stringSplitStiffnessMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    stringDiffSecond_eq_neg_dirichletLaplacian1D]
  simp only [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec, Sum.elim_inl,
    Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add, Matrix.neg_mulVec, Pi.neg_apply,
    mul_neg, Finset.sum_neg_distrib, Function.comp_apply]
  ring

/-- `stringSplitStiffnessMatrix T₀ h m` is symmetric for all `T₀, h, m`. -/
theorem isSymm_stringSplitStiffnessMatrix (T₀ h : ℝ) (m : ℕ) :
    (stringSplitStiffnessMatrix T₀ h m).IsSymm := by
  rw [stringSplitStiffnessMatrix_def, stringDiffSecond_eq_neg_dirichletLaplacian1D]
  have hL := (Matrix.isSymm_dirichletLaplacian1D m h).neg
  exact (Matrix.IsSymm.fromBlocks hL rfl hL).smul _

/-- `stringSplitStiffnessMatrix T₀ h m` is positive semidefinite when `0 ≤ T₀` and `0 ≤ h`. -/
theorem posSemidef_stringSplitStiffnessMatrix {T₀ h : ℝ} (hT₀ : 0 ≤ T₀) (hh : 0 ≤ h) (m : ℕ) :
    (stringSplitStiffnessMatrix T₀ h m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_stringSplitStiffnessMatrix T₀ h m)) fun x ↦ ?_
  rw [star_trivial, dotProduct_stringSplitStiffnessMatrix_mulVec]
  have hpsd : (Matrix.dirichletLaplacian1D m h).PosSemidef := by
    rw [Matrix.dirichletLaplacian1D_def]
    exact (Matrix.posDef_poissonTridiag m).posSemidef.smul (by positivity)
  have h1 : 0 ≤ dotProduct (x ∘ Sum.inl) (Matrix.dirichletLaplacian1D m h *ᵥ (x ∘ Sum.inl)) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ dotProduct (x ∘ Sum.inr) (Matrix.dirichletLaplacian1D m h *ᵥ (x ∘ Sum.inr)) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg _
  positivity

/-- Exact potential splitting identity (eq. (58)) for the semi-discrete
nonlinear string. -/
theorem stringSemiDiscretePotential_eq_splitPotential (E A T₀ h : ℝ) (m : ℕ) :
    stringSemiDiscretePotential E A T₀ h m =
      splitPotential (stringSplitStiffnessMatrix T₀ h m)
        (stringSplitNonlinearPotential E A T₀ h m) := by
  funext q
  rw [stringSemiDiscretePotential_def, splitPotential_def, stiffnessEnergy_eq_dotProduct,
    dotProduct_stringSplitStiffnessMatrix_mulVec, stringSplitNonlinearPotential_def]
  have hlap : ∀ u : Fin m → ℝ,
      dotProduct u (Matrix.dirichletLaplacian1D m h *ᵥ u) =
        dotProduct (stringDiffMinus m h *ᵥ u) (stringDiffMinus m h *ᵥ u) := fun u ↦ by
    have hL : Matrix.dirichletLaplacian1D m h = (stringDiffMinus m h)ᵀ * stringDiffMinus m h := by
      rw [Matrix.dirichletLaplacian1D_def, stringDiffMinus_def, Matrix.transpose_smul,
        Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.diffBidiagMatrix_mul_transpose]
      congr 1; ring
    rw [hL, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  simp_rw [stringPotentialDensity1_eq_two, stringPotentialDensity2_def, hlap]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  have h1 : (1 / 2 : ℝ) * (T₀ * h * ∑ x : Fin (m + 1),
      ((stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) x *
        (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) x +
      (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) x *
        (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) x)) =
      h * ∑ x : Fin (m + 1), (T₀ / 2) *
        ((stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) x ^ 2 +
          (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) x ^ 2) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : (h * (E * A - T₀) / 2) * ∑ l : Fin (m + 1),
      (Real.sqrt ((1 + (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) l) ^ 2 +
        (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) l ^ 2) - 1) ^ 2 =
      h * ∑ l : Fin (m + 1), ((E * A - T₀) / 2) *
        (Real.sqrt ((1 + (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inr)) l) ^ 2 +
          (stringDiffMinus m h *ᵥ (q.ofLp ∘ Sum.inl)) l ^ 2) - 1) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]

/-- Every eigenvalue `λ_k(T_m) = 4 sin²((k + 1) π / (2(m + 1)))` of the 1D Poisson tridiagonal
matrix satisfies `λ_k(T_m) ≤ 4`. -/
theorem poissonTridiagEig_le_four (m : ℕ) (k : Fin m) :
    Matrix.poissonTridiagEig m k ≤ 4 := by
  rw [Matrix.poissonTridiagEig_def]
  nlinarith [Real.sin_sq_le_one (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)))]

/-- Rayleigh quotient bound `c ⬝ᵥ (L_{m,h} *ᵥ c) ≤ (4 / h²) * (c ⬝ᵥ c)` for `L_{m,h}`. -/
theorem dirichletLaplacian1D_rayleigh_le (m : ℕ) (h : ℝ) (c : Fin m → ℝ) :
    dotProduct c (Matrix.dirichletLaplacian1D m h *ᵥ c) ≤ (4 / h ^ 2) * dotProduct c c := by
  rw [Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  calc (1 / h ^ 2) * dotProduct c (Matrix.poissonTridiag m *ᵥ c)
      ≤ (1 / h ^ 2) * (4 * dotProduct c c) :=
        mul_le_mul_of_nonneg_left (Matrix.dotProduct_poissonTridiag_le_four_mul m c) (by positivity)
    _ = (4 / h ^ 2) * dotProduct c c := by ring

/-- Spectral radius bound `λ_max(K) ≤ 4 T₀ / h` for the split nonlinear string stiffness matrix
when `0 ≤ T₀` and `0 ≤ h`. -/
theorem stringSplitStiffnessMatrix_maxEigenvalue_le {T₀ h : ℝ} (hT₀ : 0 ≤ T₀) (hh : 0 ≤ h)
    (m : ℕ) :
    (isSymm_stringSplitStiffnessMatrix T₀ h m).maxEigenvalue ≤ 4 * T₀ / h := by
  cases m with
  | zero =>
    rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    positivity
  | succ m =>
    refine (isSymm_stringSplitStiffnessMatrix T₀ h (m + 1)).maxEigenvalue_le_of_forall_le_dotProduct
      fun x ↦ ?_
    rw [dotProduct_stringSplitStiffnessMatrix_mulVec]
    have h1 := dirichletLaplacian1D_rayleigh_le (m + 1) h (x ∘ Sum.inl)
    have h2 := dirichletLaplacian1D_rayleigh_le (m + 1) h (x ∘ Sum.inr)
    have hdot : dotProduct x x =
        dotProduct (x ∘ Sum.inl) (x ∘ Sum.inl) + dotProduct (x ∘ Sum.inr) (x ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rcases eq_or_ne h 0 with rfl | hh_ne
    · simp
    · have hsum :
          dotProduct (x ∘ Sum.inl) (Matrix.dirichletLaplacian1D (m + 1) h *ᵥ (x ∘ Sum.inl)) +
            dotProduct (x ∘ Sum.inr) (Matrix.dirichletLaplacian1D (m + 1) h *ᵥ (x ∘ Sum.inr)) ≤
              (4 / h ^ 2) * dotProduct x x := by
        rw [hdot]; linarith
      calc (T₀ * h) *
            (dotProduct (x ∘ Sum.inl) (Matrix.dirichletLaplacian1D (m + 1) h *ᵥ (x ∘ Sum.inl)) +
              dotProduct (x ∘ Sum.inr) (Matrix.dirichletLaplacian1D (m + 1) h *ᵥ (x ∘ Sum.inr)))
          ≤ (T₀ * h) * ((4 / h ^ 2) * dotProduct x x) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (4 * T₀ / h) * dotProduct x x := by field_simp [hh_ne]

/-- Courant–Friedrichs–Lewy (CFL) stability condition (eq. (61)): when `0 < ρ`, `0 < A`, `0 < T₀`,
`0 < h`, and `0 < k ≤ √(ρ A / T₀) h`, the split string stiffness matrix satisfies
`k² λ_max(K) ≤ 4 ρ A h` and hence
`0 ≤ splitDiscreteEnergy ((ρ A h) • 1) K qCur qNext pNext ψNext`. -/
theorem string_cfl_sufficient {ρ A T₀ h k : ℝ} (m : ℕ)
    (hρ : 0 < ρ) (hA : 0 < A) (hT₀ : 0 < T₀) (hh : 0 < h)
    (hk_pos : 0 < k) (hk_le : k ≤ Real.sqrt (ρ * A / T₀) * h)
    {qCur qNext pNext : EuclideanSpace ℝ (Fin m ⊕ Fin m)} (ψNext : ℝ)
    (hq : qNext = qCur +
      k • ((ρ * A * h) •
        (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))⁻¹.toEuclideanLin pNext) :
    k ^ 2 * (isSymm_stringSplitStiffnessMatrix T₀ h m).maxEigenvalue ≤
        4 * (ρ * A * h) ∧
      0 ≤ splitDiscreteEnergy ((ρ * A * h) • 1) (stringSplitStiffnessMatrix T₀ h m)
        qCur qNext pNext ψNext := by
  have hk2 : k ^ 2 ≤ (ρ * A / T₀) * h ^ 2 := by
    have hsq := pow_le_pow_left₀ hk_pos.le hk_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  have hspec :
      k ^ 2 * (isSymm_stringSplitStiffnessMatrix T₀ h m).maxEigenvalue ≤
        4 * (ρ * A * h) := by
    have hmax := stringSplitStiffnessMatrix_maxEigenvalue_le hT₀.le hh.le m
    calc k ^ 2 * (isSymm_stringSplitStiffnessMatrix T₀ h m).maxEigenvalue
        ≤ k ^ 2 * (4 * T₀ / h) := by
          exact mul_le_mul_of_nonneg_left hmax (sq_nonneg k)
      _ ≤ ((ρ * A / T₀) * h ^ 2) * (4 * T₀ / h) :=
          mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ = 4 * (ρ * A * h) := by field_simp [hT₀.ne', hh.ne']
  have hM : ((ρ * A * h) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  refine ⟨hspec, splitDiscreteEnergy_nonneg_of_rayleigh_bound hM
    (posSemidef_stringSplitStiffnessMatrix hT₀.le hh.le m) ψNext hq fun y ↦ ?_⟩
  have hray_k :
      dotProduct y (stringSplitStiffnessMatrix T₀ h m *ᵥ y) ≤ (4 * T₀ / h) * dotProduct y y := by
    rw [dotProduct_stringSplitStiffnessMatrix_mulVec]
    have h1 := dirichletLaplacian1D_rayleigh_le m h (y ∘ Sum.inl)
    have h2 := dirichletLaplacian1D_rayleigh_le m h (y ∘ Sum.inr)
    have hdot : dotProduct y y =
        dotProduct (y ∘ Sum.inl) (y ∘ Sum.inl) + dotProduct (y ∘ Sum.inr) (y ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    have hsum :
        dotProduct (y ∘ Sum.inl) (Matrix.dirichletLaplacian1D m h *ᵥ (y ∘ Sum.inl)) +
          dotProduct (y ∘ Sum.inr) (Matrix.dirichletLaplacian1D m h *ᵥ (y ∘ Sum.inr)) ≤
            (4 / h ^ 2) * dotProduct y y := by
      rw [hdot]; linarith
    calc (T₀ * h) *
          (dotProduct (y ∘ Sum.inl) (Matrix.dirichletLaplacian1D m h *ᵥ (y ∘ Sum.inl)) +
            dotProduct (y ∘ Sum.inr) (Matrix.dirichletLaplacian1D m h *ᵥ (y ∘ Sum.inr)))
        ≤ (T₀ * h) * ((4 / h ^ 2) * dotProduct y y) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (4 * T₀ / h) * dotProduct y y := by field_simp [hh.ne']
  calc k ^ 2 * dotProduct y (stringSplitStiffnessMatrix T₀ h m *ᵥ y)
      ≤ k ^ 2 * ((4 * T₀ / h) * dotProduct y y) :=
        mul_le_mul_of_nonneg_left hray_k (sq_nonneg k)
    _ ≤ (((ρ * A / T₀) * h ^ 2) * (4 * T₀ / h)) * dotProduct y y := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk2 (by positivity))
          (dotProduct_self_star_nonneg y)
    _ = 4 * dotProduct y
          (((ρ * A * h) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) *ᵥ y) := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        field_simp [hT₀.ne', hh.ne']

end NonlinearString

end Papers.arxiv_2206_12391
