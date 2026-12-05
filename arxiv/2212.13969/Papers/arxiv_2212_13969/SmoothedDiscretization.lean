module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13969.SmoothedKernel
public import Papers.arxiv_2212_13969.StatePrep
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Discrete QFT Schrödingerisation Error Analysis on the Dyadic Window

This module builds on `SmoothedKernel` and `StatePrep` to prove the finite `2^q`-point discrete
frequency-truncation error bound and end-to-end `ℓ²` post-selection window error bound on the
dyadic interval `[1, 2)` for arbitrary non-commuting `A = H + i H̄` with `H ⪰ 0`.

## Main definitions

* `Papers.arxiv_2212_13969.discreteSmoothedKernel`: `2^q`-point frequency Riemann sum on
  `freqGrid (2^q) L`.
* `Papers.arxiv_2212_13969.smoothedFreqInit`,
  `Papers.arxiv_2212_13969.smoothedFreqInitNorm`,
  `Papers.arxiv_2212_13969.smoothedTargetProfile`: normalized discrete frequency initial state
  and `[1, 2)` spatial target profile.
* `Papers.arxiv_2212_13969.windowProj`: orthogonal projection onto the dyadic `[1, 2)` window.
* `Papers.arxiv_2212_13969.blockDiagFreqTarget`: exact block-diagonal frequency-space evolution
  operator `exp(-i t (H ⊗ D + H̄ ⊗ I))`.

## Main results

* `Papers.arxiv_2212_13969.discrete_smoothed_kernel_error`: exponential error bound in `1/σ²`,
  `L - t ‖H‖_op`, and `(σ π 2^q / (2 L))²` on `p ∈ [1, 2)`.
* `Papers.arxiv_2212_13969.norm_smoothedTargetProfile_ge`: universal constant lower bound
  `‖smoothedTargetProfile q ℓ σ‖ ≥ 1 / 32`.
* `Papers.arxiv_2212_13969.discrete_schrodingerisation_window_error`: end-to-end `ℓ²` error
  bound on the dyadic post-selection window `[1, 2)`.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset MeasureTheory Complex Set Filter Topology Cslib.Quantum
open scoped Real FourierTransform ComplexOrder

/-! ### Finite `2^q`-point discrete smoothed kernel error bound -/

/-- Finite `2^q`-point discrete frequency sum approximating `W_σ(t, p)` on `freqGrid (2^q) L`. -/
noncomputable def discreteSmoothedKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H Hbar : Matrix ι ι ℂ) (q : ℕ) (L t σ p : ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  ((L : ℂ)⁻¹) •
    ∑ k : Fin (2 ^ q),
      (Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2) / 2) : ℂ) •
        schrodingerisationIntegrand H Hbar t p ((freqGrid (2 ^ q) L k : ℝ) : ℂ)

/-- **Master pointwise discrete Schrödingerisation error bound on `p ∈ [1, 2)`**:
For ANY matrix `A = H + i H̄` with `H ⪰ 0`, `t ≥ 0`, `σ ∈ (0, 1]`, `q ≥ 2`,
`L ≥ t ‖H‖_op + 6`, and `1 ≤ p < 2`:
`‖discreteSmoothedKernel H H̄ q L t σ p - e^{σ²/2 - p} exp(-t A)‖_op ≤
  2 e^{-1 / (2 σ²)} + 16 e^{-(L - t ‖H‖_op - 2) / 2} + 6 e^{-(σ π 2^q / (2 L))² / 2}`. -/
theorem discrete_smoothed_kernel_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : (hermitianPart A).PosSemidef)
    {q : ℕ} (hq : 2 ≤ q) {L t σ p : ℝ} (ht : 0 ≤ t)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hL : t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (hermitianPart A)‖ + 6 ≤ L)
    (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ‖discreteSmoothedKernel (hermitianPart A) (skewHermitianPart A) q L t σ p -
      (Real.exp (σ ^ 2 / 2 - p) : ℂ) •
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A))‖ ≤
      2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) +
      16 * Real.exp (-(L - t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 :=
        ℂ) (hermitianPart A)‖ - 2) / 2) +
      6 * Real.exp (-(σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2) := by
  set H := hermitianPart A
  set Hbar := skewHermitianPart A
  have hHbar : Hbar.IsHermitian := skewHermitianPart_isHermitian A
  have hL6 : 6 ≤ L := by
    have : 0 ≤ t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ := by positivity
    linarith
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  set term : ℤ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun n ↦
    (Real.exp (-(σ ^ 2 * ((n : ℝ) * Real.pi / L) ^ 2) / 2) : ℂ) •
      schrodingerisationIntegrand H Hbar t p (((n : ℝ) * Real.pi / L : ℝ) : ℂ)
  have hterm_sum : Summable term := by
    refine Summable.of_norm_bounded
      (g := fun n : ℤ ↦ (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹)
      (summable_inv_one_add_freq_sq hLpos) fun n ↦ ?_
    dsimp only [term]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (-(σ ^ 2 * ((n : ℝ) * Real.pi / L) ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ((n : ℝ) * Real.pi / L)])
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hexp_le)
      (norm_schrodingerisationIntegrand_real_le hH hHbar ht p _)
  set M_half : ℕ := 2 ^ (q - 1)
  have h2q : 2 ^ q = 2 * M_half := by
    dsimp only [M_half]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set S_win : Finset ℤ := Finset.Ico (-(M_half : ℤ)) (M_half : ℤ)
  have hdisc_eq : discreteSmoothedKernel H Hbar q L t σ p =
      ((L : ℂ)⁻¹) • ∑ n ∈ S_win, term n := by
    unfold discreteSmoothedKernel
    congr 1
    refine Finset.sum_nbij (fun k : Fin (2 ^ q) ↦ (k.val : ℤ) - (M_half : ℤ)) ?_ ?_ ?_ ?_
    · intro k _; simp only [S_win, Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (by omega)
    · intro n hn
      have hn' : -(M_half : ℤ) ≤ n ∧ n < (M_half : ℤ) := Finset.mem_Ico.mp hn
      refine ⟨⟨(n + (M_half : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro k _
      have hfreq : freqGrid (2 ^ q) L k = (((k.val : ℤ) - (M_half : ℤ) : ℤ) : ℝ) * Real.pi / L := by
        rw [freqGrid_apply]
        have hcast : ((2 ^ q : ℕ) : ℝ) / 2 = (M_half : ℝ) := by
          rw [h2q]; push_cast; ring
        rw [hcast]; push_cast; ring
      simp only [term, hfreq]
  -- Split `∑'_{n : ℤ} term n = ∑_{n ∈ S_win} term n + ∑'_{n : ↑((S_win : Set ℤ)ᶜ)} term n`
  have htrunc_split : ((L : ℂ)⁻¹) • (∑' n : ℤ, term n) - discreteSmoothedKernel H Hbar q L t σ p =
      ((L : ℂ)⁻¹) • ∑' n : ↑((S_win : Set ℤ)ᶜ), term n.1 := by
    rw [hdisc_eq, ← smul_sub]
    congr 1
    have hadd := hterm_sum.sum_add_tsum_compl (s := S_win)
    exact (eq_sub_of_add_eq' hadd).symm
  -- Frequency truncation bound
  set R : ℝ := Real.pi * (2 ^ q : ℝ) / (2 * L)
  have htrunc_bound : ‖((L : ℂ)⁻¹) • ∑' n : ↑((S_win : Set ℤ)ᶜ), term n.1‖ ≤
      6 * Real.exp (-(σ * R) ^ 2 / 2) := by
    have hsub_sum : Summable (fun n : ↑((S_win : Set ℤ)ᶜ) ↦ term n.1) :=
      hterm_sum.subtype _
    have hdom_sub : Summable (fun n : ↑((S_win : Set ℤ)ᶜ) ↦
        Real.exp (-(σ * R) ^ 2 / 2) * (1 + ((n.1 : ℝ) * Real.pi / L) ^ 2)⁻¹) :=
      ((summable_inv_one_add_freq_sq hLpos).subtype _).mul_left _
    have hpt : ∀ n : ↑((S_win : Set ℤ)ᶜ),
        ‖term n.1‖ ≤ Real.exp (-(σ * R) ^ 2 / 2) * (1 + ((n.1 : ℝ) * Real.pi / L) ^ 2)⁻¹ := by
      intro ⟨n, hn⟩
      simp only [Set.mem_compl_iff, Finset.mem_coe, S_win, Finset.mem_Ico, not_and_or, not_le,
        not_lt] at hn
      have habs_n : (M_half : ℝ) ≤ |(n : ℝ)| := by
        rcases hn with hlt | hge
        · rw [abs_of_neg (by
            have : (0 : ℤ) ≤ (M_half : ℤ) := Nat.cast_nonneg _
            have : n < 0 := by omega
            exact_mod_cast this)]
          have : (M_half : ℤ) ≤ -n := by omega
          exact_mod_cast this
        · rw [abs_of_nonneg (by
            have : (0 : ℤ) ≤ n := le_trans (Nat.cast_nonneg _) hge
            exact_mod_cast this)]
          exact_mod_cast hge
      have hR_le : R ≤ |(n : ℝ) * Real.pi / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLpos]
        have hM_eq : (M_half : ℝ) = (2 ^ q : ℝ) / 2 := by
          have : ((2 ^ q : ℕ) : ℝ) = 2 * (M_half : ℝ) := by exact_mod_cast h2q
          push_cast at this; linarith
        dsimp only [R]
        rw [show Real.pi * (2 ^ q : ℝ) / (2 * L) = ((2 ^ q : ℝ) / 2) * Real.pi / L by ring,
          ← hM_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habs_n Real.pi_pos.le) hLpos.le
      dsimp only [term]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_)
        (norm_schrodingerisationIntegrand_real_le hH hHbar ht p _) (norm_nonneg _)
        (Real.exp_pos _).le
      have hsq : R ^ 2 ≤ ((n : ℝ) * Real.pi / L) ^ 2 := by
        rw [← sq_abs ((n : ℝ) * Real.pi / L)]
        exact pow_le_pow_left₀ (by have := Real.pi_pos; positivity) hR_le 2
      have : (σ * R) ^ 2 ≤ σ ^ 2 * ((n : ℝ) * Real.pi / L) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg σ)
      linarith
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
    calc
      L⁻¹ * ‖∑' n : ↑((S_win : Set ℤ)ᶜ), term n.1‖
          ≤ L⁻¹ * ∑' n : ↑((S_win : Set ℤ)ᶜ), ‖term n.1‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsub_sum.norm)
              (inv_nonneg.mpr hLpos.le)
      _ ≤ L⁻¹ * ∑' n : ↑((S_win : Set ℤ)ᶜ),
            Real.exp (-(σ * R) ^ 2 / 2) * (1 + ((n.1 : ℝ) * Real.pi / L) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (hsub_sum.norm.tsum_le_tsum hpt hdom_sub)
              (inv_nonneg.mpr hLpos.le)
      _ = L⁻¹ * Real.exp (-(σ * R) ^ 2 / 2) *
            ∑' n : ↑((S_win : Set ℤ)ᶜ), (1 + ((n.1 : ℝ) * Real.pi / L) ^ 2)⁻¹ := by
            rw [tsum_mul_left, mul_assoc]
      _ ≤ L⁻¹ * Real.exp (-(σ * R) ^ 2 / 2) *
            ∑' n : ℤ, (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hcomp := (summable_inv_one_add_freq_sq hLpos).sum_add_tsum_compl (s := S_win)
            have hfin_nn : 0 ≤ ∑ n ∈ S_win, (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹ :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            linarith
      _ ≤ L⁻¹ * Real.exp (-(σ * R) ^ 2 / 2) * (6 * L) :=
            mul_le_mul_of_nonneg_left (tsum_inv_one_add_freq_sq_le hL1) (by positivity)
      _ = 6 * Real.exp (-(σ * R) ^ 2 / 2) := by field_simp [hLpos.ne']
  -- Aliasing bound: `∑'_{m ≠ 0} W_σ(t, p + 2 m L)`
  have hpois := poisson_smoothedKernel hH ht hσ0 hσ1 hLpos p
  set g : ℤ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    fun m ↦ smoothedKernel H Hbar t σ (p + 2 * (m : ℝ) * L)
  have hW_sum : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hgeom : Summable (fun k : ℕ ↦ Real.exp (-L) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    constructor
    · refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦ (4 * Real.exp (-p / 2)) * (Real.exp (-L)) ^ k)
          (hgeom.mul_left _) fun k ↦ ?_
      dsimp only [g]
      have hp1k : 1 ≤ p + 2 * ((k : ℤ) : ℝ) * L := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      refine le_trans (smoothedKernel_right_decay hH ht hσ0 hσ1 hp1k) (le_of_eq ?_)
      rw [← Real.exp_nat_mul, mul_assoc (4 : ℝ), ← Real.exp_add]; congr 2; push_cast; ring
    · refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦
          (4 * Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) / 2)) *
            (Real.exp (-L)) ^ k) (hgeom.mul_left _) fun k ↦ ?_
      dsimp only [g]
      refine le_trans (smoothedKernel_left_decay hH hHbar ht hσ0 hσ1 _) (le_of_eq ?_)
      rw [← Real.exp_nat_mul, mul_assoc (4 : ℝ), ← Real.exp_add]; congr 2; push_cast; ring
  have halias_split :
      (∑' m : ℤ, g m) - g 0 =
      (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, g (-(k + 1 : ℕ) : ℤ)) := by
    have hpos_s : Summable (fun k : ℕ ↦ g k) :=
      (summable_int_iff_summable_nat_and_neg.mp hW_sum).1
    have hneg_s : Summable (fun k : ℕ ↦ g (-(k + 1 : ℕ) : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hW_sum).2.comp_injective Nat.succ_injective
    have h1 := tsum_of_nat_of_neg_add_one hpos_s hneg_s
    have h2 : (∑' k : ℕ, g k) = g 0 + ∑' k : ℕ, g ((k + 1 : ℕ) : ℤ) := by
      simpa using hpos_s.tsum_eq_zero_add
    rw [h1, h2]; abel
  have heL_half : Real.exp (-L) ≤ 1 / 2 := by
    have h1 : Real.log 2 ≤ L := by
      have h2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      linarith
    calc Real.exp (-L) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hgeom_val : (∑' k : ℕ, (Real.exp (-L)) ^ k) ≤ 2 := by
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  set gap : ℝ := L - t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ - 2
  have halias_pos : ‖∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)‖ ≤ 8 * Real.exp (-gap / 2) := by
    have hsum_pos : Summable (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hW_sum).1.comp_injective Nat.succ_injective
    have hdom : Summable (fun k : ℕ ↦ (4 * Real.exp (-gap / 2)) * (Real.exp (-L)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
    have hpt : ∀ k : ℕ,
        ‖g ((k + 1 : ℕ) : ℤ)‖ ≤ (4 * Real.exp (-gap / 2)) * (Real.exp (-L)) ^ k := by
      intro k
      dsimp only [g]
      have hp1k : 1 ≤ p + 2 * (((k + 1 : ℕ) : ℤ) : ℝ) * L := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      refine le_trans (smoothedKernel_right_decay hH ht hσ0 hσ1 hp1k) ?_
      rw [← Real.exp_nat_mul, mul_assoc (4 : ℝ), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have htH : 0 ≤ t * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ := by positivity
      dsimp only [gap]; push_cast; linarith
    calc
      ‖∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)‖
          ≤ ∑' k : ℕ, ‖g ((k + 1 : ℕ) : ℤ)‖ := norm_tsum_le_tsum_norm hsum_pos.norm
      _ ≤ ∑' k : ℕ, (4 * Real.exp (-gap / 2)) * (Real.exp (-L)) ^ k :=
            hsum_pos.norm.tsum_le_tsum hpt hdom
      _ = (4 * Real.exp (-gap / 2)) * ∑' k : ℕ, (Real.exp (-L)) ^ k := tsum_mul_left
      _ ≤ (4 * Real.exp (-gap / 2)) * 2 :=
            mul_le_mul_of_nonneg_left hgeom_val (by positivity)
      _ = 8 * Real.exp (-gap / 2) := by ring
  have halias_neg : ‖∑' k : ℕ, g (-(k + 1 : ℕ) : ℤ)‖ ≤ 8 * Real.exp (-gap / 2) := by
    have hsum_neg : Summable (fun k : ℕ ↦ g (-(k + 1 : ℕ) : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hW_sum).2.comp_injective Nat.succ_injective
    have hdom : Summable (fun k : ℕ ↦ (4 * Real.exp (-gap / 2)) * (Real.exp (-L)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
    have hpt : ∀ k : ℕ,
        ‖g (-(k + 1 : ℕ) : ℤ)‖ ≤ (4 * Real.exp (-gap / 2)) * (Real.exp (-L)) ^ k := by
      intro k
      dsimp only [g]
      refine le_trans (smoothedKernel_left_decay hH hHbar ht hσ0 hσ1 _) ?_
      rw [← Real.exp_nat_mul, mul_assoc (4 : ℝ), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      dsimp only [gap]; push_cast; linarith
    calc
      ‖∑' k : ℕ, g (-(k + 1 : ℕ) : ℤ)‖
          ≤ ∑' k : ℕ, ‖g (-(k + 1 : ℕ) : ℤ)‖ := norm_tsum_le_tsum_norm hsum_neg.norm
      _ ≤ ∑' k : ℕ, (4 * Real.exp (-gap / 2)) * (Real.exp (-L)) ^ k :=
            hsum_neg.norm.tsum_le_tsum hpt hdom
      _ = (4 * Real.exp (-gap / 2)) * ∑' k : ℕ, (Real.exp (-L)) ^ k := tsum_mul_left
      _ ≤ (4 * Real.exp (-gap / 2)) * 2 :=
            mul_le_mul_of_nonneg_left hgeom_val (by positivity)
      _ = 8 * Real.exp (-gap / 2) := by ring
  -- Combine all three error terms via triangle inequality!
  set E_tgt := (Real.exp (σ ^ 2 / 2 - p) : ℂ) •
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A))
  have hg0 : g 0 = smoothedKernel H Hbar t σ p := by simp [g]
  have hdecomp : discreteSmoothedKernel H Hbar q L t σ p - E_tgt =
      (smoothedKernel H Hbar t σ p - E_tgt) +
      ((∑' m : ℤ, g m) - g 0) -
      (((L : ℂ)⁻¹) • (∑' n : ℤ, term n) - discreteSmoothedKernel H Hbar q L t σ p) := by
    rw [hg0, show (∑' m : ℤ, g m) = ((L : ℂ)⁻¹) • (∑' n : ℤ, term n) from hpois.symm]; abel
  have hrec := smoothedKernel_recovery_error hH ht hσ0 hσ1 hp1
  have hrec1 : 2 * Real.exp (-(p ^ 2) / (2 * σ ^ 2)) ≤ 2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  rw [hdecomp]
  calc
    ‖(smoothedKernel H Hbar t σ p - E_tgt) + ((∑' m : ℤ, g m) - g 0) -
        (((L : ℂ)⁻¹) • (∑' n : ℤ, term n) - discreteSmoothedKernel H Hbar q L t σ p)‖
        ≤ ‖(smoothedKernel H Hbar t σ p - E_tgt) + ((∑' m : ℤ, g m) - g 0)‖ +
          ‖((L : ℂ)⁻¹) • (∑' n : ℤ, term n) - discreteSmoothedKernel H Hbar q L t σ p‖ :=
          norm_sub_le _ _
    _ ≤ ‖smoothedKernel H Hbar t σ p - E_tgt‖ + ‖(∑' m : ℤ, g m) - g 0‖ +
        ‖((L : ℂ)⁻¹) • (∑' n : ℤ, term n) - discreteSmoothedKernel H Hbar q L t σ p‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ 2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) +
        (8 * Real.exp (-gap / 2) + 8 * Real.exp (-gap / 2)) +
        6 * Real.exp (-(σ * R) ^ 2 / 2) := by
          rw [halias_split, htrunc_split]
          have h1 : ‖smoothedKernel H Hbar t σ p - E_tgt‖ ≤
              2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) := le_trans hrec hrec1
          have h2 : ‖(∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, g (-(k + 1 : ℕ) : ℤ))‖ ≤
              8 * Real.exp (-gap / 2) + 8 * Real.exp (-gap / 2) :=
            le_trans (norm_add_le _ _) (add_le_add halias_pos halias_neg)
          linarith
    _ = 2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) + 16 * Real.exp (-gap / 2) +
        6 * Real.exp (-(σ * R) ^ 2 / 2) := by ring

/-! ### Discrete `Qubits (m + q)` Schrödingerisation state and `[1, 2)` window error -/

/-- Unnormalized discrete frequency initial profile on `q` qubits:
`wFreq(k) = (2 / (1 + η_k²)) exp(-σ² η_k² / 2)`. -/
noncomputable def smoothedFreqInit (q : ℕ) (L σ : ℝ) : Qubits q :=
  WithLp.toLp 2 fun k : Fin q → Bool ↦
    let η := freqGrid (2 ^ q) L (bitstringEquivFin q k)
    ((2 / (1 + η ^ 2) * Real.exp (-(σ ^ 2 * η ^ 2) / 2) : ℝ) : ℂ)

/-- Unit-normalized discrete frequency initial state `|w̃_0⟩ = wFreq / ‖wFreq‖`. -/
noncomputable def smoothedFreqInitNorm (q : ℕ) (L σ : ℝ) : Qubits q :=
  (((‖smoothedFreqInit q L σ‖⁻¹ : ℝ) : ℂ)) • smoothedFreqInit q L σ

/-- Spatial target profile on the dyadic window `p_j ∈ [1, 2)` (`L = 2^ℓ`, `q ≥ ℓ + 2`):
`v_tgt(j) = (2 L / (√(2^q) * ‖wFreq‖)) * exp(σ² / 2 - p_j)` for `1 ≤ p_j < 2`, and `0` outside. -/
noncomputable def smoothedTargetProfile (q ℓ : ℕ) (σ : ℝ) : Qubits q :=
  let L : ℝ := (2 : ℝ) ^ ℓ
  WithLp.toLp 2 fun j : Fin q → Bool ↦
    let p := spatialGrid (2 ^ q) L (bitstringToNat j)
    if 1 ≤ p ∧ p < 2 then
      (((2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖)) *
        Real.exp (σ ^ 2 / 2 - p) : ℝ) : ℂ)
    else 0

/-- Orthogonal projection `I_m ⊗ P_{[1,2)}` onto the dyadic spatial window `p_j ∈ [1, 2)`. -/
noncomputable def windowProj (m q ℓ : ℕ) : Qubits (m + q) →ₗ[ℂ] Qubits (m + q) :=
  let L : ℝ := (2 : ℝ) ^ ℓ
  { toFun := fun Φ ↦
      WithLp.toLp 2 fun w ↦
        let p := spatialGrid (2 ^ q) L (bitstringToNat (splitBitsEquiv m q w).2)
        if 1 ≤ p ∧ p < 2 then Φ.ofLp w else 0
    map_add' := fun Φ₁ Φ₂ ↦ by
      ext w; dsimp only
      by_cases h : (1 : ℝ) ≤ spatialGrid (2 ^ q) L (bitstringToNat (splitBitsEquiv m q w).2) ∧
          spatialGrid (2 ^ q) L (bitstringToNat (splitBitsEquiv m q w).2) < 2 <;> simp [h]
    map_smul' := fun c Φ ↦ by
      ext w; dsimp only
      by_cases h : (1 : ℝ) ≤ spatialGrid (2 ^ q) L (bitstringToNat (splitBitsEquiv m q w).2) ∧
          spatialGrid (2 ^ q) L (bitstringToNat (splitBitsEquiv m q w).2) < 2 <;> simp [h] }

theorem windowProj_apply (m q ℓ : ℕ) (Φ : Qubits (m + q)) (w : Fin (m + q) → Bool) :
    (windowProj m q ℓ Φ).ofLp w =
      if (1 : ℝ) ≤ spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat (splitBitsEquiv m q w).2) ∧
          spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat (splitBitsEquiv m q w).2) < 2 then
        Φ.ofLp w
      else 0 := by rfl

/-- Exact block-diagonal frequency evolution `Φ ↦ ∑ k, (exp(-i t (η_k H + H̄)) (slice k)) ⊗ |k⟩`,
which agrees with `exp(-i t (H ⊗ₖ diagFreqMatrix (2^q) L + H̄ ⊗ₖ 1))` on `Qubits (m + q)`. -/
noncomputable def blockDiagFreqTarget {m : ℕ}
    (H Hbar : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L t : ℝ) :
    Qubits (m + q) →ₗ[ℂ] Qubits (m + q) :=
  { toFun := fun Φ ↦
      ∑ k : Fin q → Bool,
        let η := freqGrid (2 ^ q) L (bitstringEquivFin q k)
        tensorQubits
          (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((η : ℂ) • H + Hbar)))
            (WithLp.toLp 2 fun x ↦ Φ.ofLp ((splitBitsEquiv m q).symm (x, k))))
          (ket k)
    map_add' := fun Φ₁ Φ₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← tensorQubits_add_left, ← map_add]; congr 2
    map_smul' := fun c Φ ↦ by
      simp only [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← tensorQubits_smul_left, ← map_smul]; congr 2 }

theorem blockDiagFreqTarget_eq_exp_schrodingerised {m : ℕ}
    (H Hbar : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L t : ℝ) :
    let e := splitBitsEquiv m q
    let H_tot : Matrix (Fin (m + q) → Bool) (Fin (m + q) → Bool) ℂ :=
      Matrix.reindex e.symm e.symm
        (schrodingerisedHamiltonian H Hbar
          (Matrix.diagonal fun k : Fin q → Bool ↦
            (freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℂ)))
    ∀ Φ : Qubits (m + q),
      blockDiagFreqTarget H Hbar q L t Φ =
        Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_tot)) Φ := by
  intro e H_tot Φ
  -- Show `(((-i t) • H_tot)^n)` acts slicewise as `(((-i t) • (η_k H + H̄))^n)` on `ψ ⊗ |k⟩`!
  have hpow_slice : ∀ (n : ℕ) (ψ : Qubits m) (k : Fin q → Bool),
      (Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ)
        (((-Complex.I * (t : ℂ)) • H_tot) ^ n)) (tensorQubits ψ (ket k)) =
      tensorQubits
        ((Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (((-Complex.I * (t : ℂ)) •
            (((freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℝ) : ℂ) • H + Hbar)) ^ n)) ψ)
        (ket k) := by
    intro n
    induction n with
    | zero => intro ψ k; simp
    | succ n ih =>
      intro ψ k
      set Mtot := (-Complex.I * (t : ℂ)) • H_tot
      set Mk := (-Complex.I * (t : ℂ)) •
        (((freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℝ) : ℂ) • H + Hbar)
      rw [pow_succ', map_mul]
      change Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ) Mtot
          ((Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ) (Mtot ^ n))
            (tensorQubits ψ (ket k))) = _
      rw [ih ψ k, pow_succ', map_mul]
      change _ = tensorQubits
        ((Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) Mk)
          ((Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (Mk ^ n)) ψ)) (ket k)
      set φ := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (Mk ^ n) ψ
      ext w
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, tensorQubits_ofLp,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ket_apply]
      rw [Fintype.sum_equiv e _
        (fun p : (Fin m → Bool) × (Fin q → Bool) ↦
          Mtot w (e.symm p) * (φ.ofLp p.1 * (if p.2 = k then 1 else 0)))
        (fun z ↦ by
          dsimp only
          rw [Equiv.symm_apply_apply, tensorQubits_ofLp, ket_apply]),
        Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
        by_cases hwk : (e w).2 = k
        · dsimp only [e] at hwk
          simp only [eq_true hwk, ↓reduceIte, mul_one]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          simp only [Mtot, Mk, H_tot, e, Matrix.smul_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
            schrodingerisedHamiltonian_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
            Matrix.diagonal_apply, Matrix.one_apply, hwk, ↓reduceIte, mul_one]
          ring
        · dsimp only [e] at hwk
          simp only [eq_false hwk, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          simp only [Mtot, H_tot, e, Matrix.smul_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
            schrodingerisedHamiltonian_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
            Matrix.diagonal_apply, Matrix.one_apply, eq_false hwk, ↓reduceIte, mul_zero, add_zero,
            smul_zero, zero_mul]
      · intro k' _ hk'; exact Finset.sum_eq_zero fun x _ ↦ by simp [hk']
      · intro h; exact absurd (Finset.mem_univ k) h
  have hexp_slice : ∀ (ψ : Qubits m) (k : Fin q → Bool),
      Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_tot)) (tensorQubits ψ (ket k)) =
      tensorQubits
        (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) •
            (((freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℝ) : ℂ) • H + Hbar))) ψ)
        (ket k) := by
    intro ψ k
    have hT_exp : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι'] (M : Matrix ι' ι' ℂ),
        Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ) (NormedSpace.exp M) =
          NormedSpace.exp (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ) M) := by
      intro ι' _ _ M
      let g := (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ)).symm.toAlgEquiv.toRingHom
      have hcont : Continuous g :=
        (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
          |>.continuous_of_finiteDimensional
      have hmap : g (NormedSpace.exp (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ) M)) =
          NormedSpace.exp (g (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ) M)) := by
        rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
        refine ((NormedSpace.expSeries_summable' (𝕂 := ℂ)
          (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ) M)).hasSum.map g hcont).tsum_eq.symm.trans ?_
        dsimp only [Function.comp_def]
        simp_rw [map_inv_natCast_smul g ℂ ℂ, map_pow]
      have h1 : (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ)).symm
          (NormedSpace.exp (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ) M)) = NormedSpace.exp M := by
        simpa [g] using hmap
      simpa using congrArg (Matrix.toEuclideanCLM (n := ι') (𝕜 := ℂ)) h1.symm
    rw [hT_exp, hT_exp, NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    have hs1 := (NormedSpace.expSeries_summable' (𝕂 := ℂ)
      (Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ)
        ((-Complex.I * (t : ℂ)) • H_tot))).hasSum
    have hs2 := (NormedSpace.expSeries_summable' (𝕂 := ℂ)
      (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        ((-Complex.I * (t : ℂ)) •
          (((freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℝ) : ℂ) • H + Hbar)))).hasSum
    let ev1 := ContinuousLinearMap.apply ℂ (Qubits (m + q)) (tensorQubits ψ (ket k))
    let ev2 := ContinuousLinearMap.apply ℂ (Qubits m) ψ
    let tenK : Qubits m →ₗ[ℂ] Qubits (m + q) :=
      { toFun := fun u ↦ tensorQubits u (ket k)
        map_add' := fun u₁ u₂ ↦ tensorQubits_add_left u₁ u₂ (ket k)
        map_smul' := fun c u ↦ tensorQubits_smul_left c u (ket k) }
    have h1 := (hs1.map ev1 ev1.continuous).tsum_eq
    have h2 := ((hs2.map ev2 ev2.continuous).map tenK tenK.continuous_of_finiteDimensional).tsum_eq
    change ev1 _ = tenK (ev2 _)
    rw [← h1, ← h2]
    congr 1; funext n
    change (((n.factorial : ℂ)⁻¹) •
        (Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ)
          ((-Complex.I * (t : ℂ)) • H_tot) ^ n)) (tensorQubits ψ (ket k)) =
      tensorQubits ((((n.factorial : ℂ)⁻¹) •
        (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          ((-Complex.I * (t : ℂ)) •
            (((freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℝ) : ℂ) • H + Hbar)) ^ n)) ψ)
        (ket k)
    rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
      tensorQubits_smul_left, ← map_pow, ← map_pow, hpow_slice n ψ k]
  -- Decompose `Φ = ∑ k, (slice k) ⊗ |k⟩`
  let slice : (Fin q → Bool) → Qubits m := fun k ↦
    WithLp.toLp 2 fun x ↦ Φ.ofLp (e.symm (x, k))
  have hΦ : Φ = ∑ k : Fin q → Bool, tensorQubits (slice k) (ket k) := by
    ext w
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [tensorQubits_ofLp, ket_apply]
    rw [Finset.sum_eq_single (splitBitsEquiv m q w).2]
    · simp only [↓reduceIte, mul_one, slice]
      exact congrArg Φ.ofLp (Equiv.symm_apply_apply (splitBitsEquiv m q) w).symm
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [hΦ]
  rw [map_sum]
  dsimp only [blockDiagFreqTarget, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun k _ ↦ (hexp_slice (slice k) k).symm

/-- Universal lower and upper bounds on `‖smoothedFreqInit q L σ‖`:
for `L ≥ 4`, `q ≥ 2`, `2^q ≥ 2 L`, and `σ ∈ (0, 1]`,
`√(L / 12) ≤ ‖smoothedFreqInit q L σ‖ ≤ √(24 L)`. -/
theorem norm_smoothedFreqInit_bounds {q : ℕ} (hq : 2 ≤ q) {L σ : ℝ}
    (hL : 4 ≤ L) (hN : 2 * L ≤ (2 ^ q : ℝ)) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    Real.sqrt (L / 12) ≤ ‖smoothedFreqInit q L σ‖ ∧
    ‖smoothedFreqInit q L σ‖ ≤ Real.sqrt (24 * L) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set M_half : ℕ := 2 ^ (q - 1)
  have h2q : 2 ^ q = 2 * M_half := by
    dsimp only [M_half]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsq_eq : ‖smoothedFreqInit q L σ‖ ^ 2 =
      ∑ k : Fin (2 ^ q),
        (2 / (1 + (freqGrid (2 ^ q) L k) ^ 2)) ^ 2 *
          Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2)) := by
    rw [EuclideanSpace.norm_sq_eq,
      Fintype.sum_equiv (bitstringEquivFin q) _
        (fun k : Fin (2 ^ q) ↦
          (2 / (1 + (freqGrid (2 ^ q) L k) ^ 2)) ^ 2 *
            Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2))) _]
    intro k
    dsimp only [smoothedFreqInit]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hub_sq : ‖smoothedFreqInit q L σ‖ ^ 2 ≤ 24 * L := by
    rw [hsq_eq]
    have hle1 : ∑ k : Fin (2 ^ q),
        (2 / (1 + (freqGrid (2 ^ q) L k) ^ 2)) ^ 2 *
          Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2)) ≤
        ∑ k : Fin (2 ^ q), 4 * (1 + (freqGrid (2 ^ q) L k) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hexp1 : Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg (freqGrid (2 ^ q) L k)])
      have hden1 : 1 ≤ 1 + (freqGrid (2 ^ q) L k) ^ 2 := by
        linarith [sq_nonneg (freqGrid (2 ^ q) L k)]
      have hsq1 : (1 + (freqGrid (2 ^ q) L k) ^ 2)⁻¹ ^ 2 ≤ (1 + (freqGrid (2 ^ q) L k) ^ 2)⁻¹ := by
        have hpos : 0 ≤ (1 + (freqGrid (2 ^ q) L k) ^ 2)⁻¹ := by positivity
        have hle : (1 + (freqGrid (2 ^ q) L k) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden1
        nlinarith
      calc
        (2 / (1 + (freqGrid (2 ^ q) L k) ^ 2)) ^ 2 *
            Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2))
            ≤ (2 / (1 + (freqGrid (2 ^ q) L k) ^ 2)) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = 4 * (1 + (freqGrid (2 ^ q) L k) ^ 2)⁻¹ ^ 2 := by
          rw [mul_one, div_eq_mul_inv, mul_pow]; norm_num
        _ ≤ 4 * (1 + (freqGrid (2 ^ q) L k) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsq1 (by norm_num)
    refine le_trans hle1 ?_
    rw [← Finset.mul_sum]
    set S_win : Finset ℤ := Finset.Ico (-(M_half : ℤ)) (M_half : ℤ)
    have hsum_eq : ∑ k : Fin (2 ^ q), (1 + (freqGrid (2 ^ q) L k) ^ 2)⁻¹ =
        ∑ n ∈ S_win, (1 + ((n : ℝ) * Real.pi / L) ^ 2)⁻¹ := by
      refine Finset.sum_nbij (fun k : Fin (2 ^ q) ↦ (k.val : ℤ) - (M_half : ℤ)) ?_ ?_ ?_ ?_
      · intro k _; simp only [S_win, Finset.mem_Ico]; omega
      · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (by omega)
      · intro n hn
        have hn' : -(M_half : ℤ) ≤ n ∧ n < (M_half : ℤ) := Finset.mem_Ico.mp hn
        exact ⟨⟨(n + (M_half : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro k _
        have hfreq : freqGrid (2 ^ q) L k =
            (((k.val : ℤ) - (M_half : ℤ) : ℤ) : ℝ) * Real.pi / L := by
          rw [freqGrid_apply]
          have hcast : ((2 ^ q : ℕ) : ℝ) / 2 = (M_half : ℝ) := by rw [h2q]; push_cast; ring
          rw [hcast]; push_cast; ring
        rw [hfreq]
    rw [hsum_eq]
    have hle_tsum :=
      (summable_inv_one_add_freq_sq hLpos).sum_le_tsum S_win (fun _ _ ↦ by positivity)
    linarith [tsum_inv_one_add_freq_sq_le hL1]
  have hlb_sq : L / 12 ≤ ‖smoothedFreqInit q L σ‖ ^ 2 := by
    rw [hsq_eq]
    set K_lo : ℕ := Nat.floor (L / Real.pi)
    have hK_lt_M : K_lo < M_half := by
      have h1 : (K_lo : ℝ) ≤ L / Real.pi := Nat.floor_le (by have := Real.pi_pos; positivity)
      have h2 : L / Real.pi < (M_half : ℝ) := by
        have hM_eq : 2 * (M_half : ℝ) = (2 ^ q : ℝ) := by
          have : ((2 ^ q : ℕ) : ℝ) = 2 * (M_half : ℝ) := by exact_mod_cast h2q
          push_cast at this; exact this.symm
        have hpi1 : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
        have : L / Real.pi < L := (div_lt_iff₀ Real.pi_pos).mpr (by nlinarith)
        linarith
      exact_mod_cast lt_of_le_of_lt h1 h2
    let idxFin : ℕ → Fin (2 ^ q) := fun r ↦ ⟨M_half + min r K_lo, by omega⟩
    let S_lo : Finset (Fin (2 ^ q)) := (Finset.range (K_lo + 1)).image idxFin
    have hinj_lo : Set.InjOn idxFin (Finset.range (K_lo + 1) : Set ℕ) := by
      intro a ha b hb heq
      have ha' : a ≤ K_lo := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' : b ≤ K_lo := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hval := congrArg Fin.val heq
      dsimp only [idxFin] at hval
      rw [min_eq_left ha', min_eq_left hb'] at hval
      omega
    have hcard_lo : S_lo.card = K_lo + 1 := by
      rw [Finset.card_image_of_injOn hinj_lo, Finset.card_range]
    have hterm_ge : ∀ k ∈ S_lo,
        (1 / 3 : ℝ) ≤ (2 / (1 + (freqGrid (2 ^ q) L k) ^ 2)) ^ 2 *
          Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2)) := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hr_le : r ≤ K_lo := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hη_eq : freqGrid (2 ^ q) L (idxFin r) = (r : ℝ) * Real.pi / L := by
        rw [freqGrid_apply]
        have hcast : ((2 ^ q : ℕ) : ℝ) / 2 = (M_half : ℝ) := by rw [h2q]; push_cast; ring
        dsimp only [idxFin]
        rw [min_eq_left hr_le, hcast]; push_cast; ring
      have hη_nn : 0 ≤ freqGrid (2 ^ q) L (idxFin r) := by
        rw [hη_eq]; have := Real.pi_pos; positivity
      have hη_le1 : freqGrid (2 ^ q) L (idxFin r) ≤ 1 := by
        rw [hη_eq, div_le_one hLpos]
        have hrK : (r : ℝ) ≤ L / Real.pi :=
          le_trans (by exact_mod_cast hr_le) (Nat.floor_le (by have := Real.pi_pos; positivity))
        exact (le_div_iff₀ Real.pi_pos).mp hrK
      have hsq_le1 : (freqGrid (2 ^ q) L (idxFin r)) ^ 2 ≤ 1 := by nlinarith
      have hfac1 : (1 : ℝ) ≤ (2 / (1 + (freqGrid (2 ^ q) L (idxFin r)) ^ 2)) ^ 2 := by
        have h1 : 1 ≤ 2 / (1 + (freqGrid (2 ^ q) L (idxFin r)) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith
      have hfac2 : (1 / 3 : ℝ) ≤ Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L (idxFin r)) ^ 2)) := by
        have h1 : σ ^ 2 * (freqGrid (2 ^ q) L (idxFin r)) ^ 2 ≤ 1 := by
          have : σ ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have hinv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he3
        exact le_trans hinv (Real.exp_le_exp.mpr (by linarith))
      nlinarith
    have hK_ge : L / 4 ≤ ((K_lo + 1 : ℕ) : ℝ) := by
      have h1 : L / Real.pi < (K_lo : ℝ) + 1 := Nat.lt_floor_add_one (L / Real.pi)
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h2 : L / 4 ≤ L / Real.pi := div_le_div_of_nonneg_left hLpos.le Real.pi_pos hpi4.le
      push_cast; linarith
    calc
      L / 12 = (L / 4) * (1 / 3) := by ring
      _ ≤ ((K_lo + 1 : ℕ) : ℝ) * (1 / 3) := by linarith
      _ = ∑ _k ∈ S_lo, (1 / 3 : ℝ) := by rw [Finset.sum_const, hcard_lo, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S_lo, (2 / (1 + (freqGrid (2 ^ q) L k) ^ 2)) ^ 2 *
            Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2)) := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ k : Fin (2 ^ q), (2 / (1 + (freqGrid (2 ^ q) L k) ^ 2)) ^ 2 *
            Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
  constructor
  · have hsq : Real.sqrt (L / 12) ^ 2 ≤ ‖smoothedFreqInit q L σ‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact hlb_sq
    nlinarith [Real.sqrt_nonneg (L / 12), norm_nonneg (smoothedFreqInit q L σ)]
  · have hsq : ‖smoothedFreqInit q L σ‖ ^ 2 ≤ Real.sqrt (24 * L) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact hub_sq
    nlinarith [Real.sqrt_nonneg (24 * L), norm_nonneg (smoothedFreqInit q L σ)]

theorem norm_smoothedFreqInitNorm {q : ℕ} (hq : 2 ≤ q) {L σ : ℝ} (hL : 4 ≤ L)
    (hN : 2 * L ≤ (2 ^ q : ℝ)) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ‖smoothedFreqInitNorm q L σ‖ = 1 := by
  have hlo := (norm_smoothedFreqInit_bounds hq hL hN hσ0 hσ1).1
  have hf_pos : 0 < ‖smoothedFreqInit q L σ‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hlo
  unfold smoothedFreqInitNorm
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
    inv_mul_cancel₀ hf_pos.ne']

/-- Universal lower bound `1 / 32 ≤ ‖smoothedTargetProfile q ℓ σ‖` on the `[1, 2)` spatial window
(`ℓ ≥ 2`, `q ≥ ℓ + 2`, `σ ∈ (0, 1]`). -/
theorem norm_smoothedTargetProfile_ge {q ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hq : ℓ + 2 ≤ q)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (1 / 32 : ℝ) ≤ ‖smoothedTargetProfile q ℓ σ‖ := by
  set L : ℝ := (2 : ℝ) ^ ℓ
  have hL4 : 4 ≤ L := by
    dsimp only [L]
    have h2 : 4 ≤ 2 ^ ℓ := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hℓ)
    exact_mod_cast h2
  have hLpos : 0 < L := by linarith
  have hN_ge : 2 * L ≤ (2 ^ q : ℝ) := by
    dsimp only [L]
    have h1 : 2 ^ (ℓ + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (2 ^ (ℓ + 1) : ℝ) ≤ (2 ^ q : ℝ) := by exact_mod_cast h1
    rw [pow_succ'] at h2; exact h2
  obtain ⟨hlo_f, hhi_f⟩ := norm_smoothedFreqInit_bounds (by omega) hL4 hN_ge hσ0 hσ1
  have hf_pos : 0 < ‖smoothedFreqInit q L σ‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hlo_f
  set S_j : Finset (Fin q → Bool) := Finset.univ.filter fun j ↦
    (1 : ℝ) ≤ spatialGrid (2 ^ q) L (bitstringToNat j) ∧
    spatialGrid (2 ^ q) L (bitstringToNat j) < 2
  set lo : ℕ := q - 1 - ℓ
  have hcard_Sj : S_j.card = 2 ^ lo := by
    have hbij : S_j = (Finset.Ico (2 ^ (q - 1) + 2 ^ lo) (2 ^ (q - 1) + 2 ^ (lo + 1))).image
        (fun n ↦ (bitstringEquivFin q).symm ⟨min n (2 ^ q - 1), by
          have : 0 < 2 ^ q := Nat.two_pow_pos q; omega⟩) := by
      ext j
      simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_Ico]
      rw [← dyadicInterval_iff (by omega) hq j]
      have hgrid : (∀ i : Fin (ℓ + 1), j (dyadicPrefixWires q ℓ hq i) = dyadicIntervalPat ℓ i) ↔
          (2 ^ (q - 1) + 2 ^ lo ≤ bitstringToNat j ∧
            bitstringToNat j < 2 ^ (q - 1) + 2 ^ (lo + 1)) := by
        rw [dyadicInterval_iff (by omega) hq j, spatialGrid_apply]
        have hscale : (2 * (2 : ℝ) ^ ℓ / ((2 ^ q : ℕ) : ℝ)) = ((2 : ℝ) ^ lo)⁻¹ := by
          push_cast
          have hexp : (2 : ℝ) ^ q = (2 : ℝ) * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ lo := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [hexp]; field_simp
        have hL_eq : (2 : ℝ) ^ ℓ = (2 ^ (q - 1) : ℝ) * ((2 : ℝ) ^ lo)⁻¹ := by
          have hexp : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ lo := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]; field_simp
        have hgrid_eq : -((2 : ℝ) ^ ℓ) +
            (bitstringToNat j : ℝ) * (2 * (2 : ℝ) ^ ℓ / ((2 ^ q : ℕ) : ℝ)) =
            ((bitstringToNat j : ℝ) - (2 ^ (q - 1) : ℝ)) / (2 : ℝ) ^ lo := by
          rw [hscale, hL_eq]; ring
        rw [hgrid_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ lo),
          div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ lo), one_mul]
        have h2lo1 : (2 : ℝ) * (2 : ℝ) ^ lo = ((2 ^ (lo + 1) : ℕ) : ℝ) := by
          push_cast; rw [pow_succ]; ring
        rw [h2lo1]
        constructor
        · rintro ⟨h1, h2⟩
          push_cast at h2
          have h1' : ((2 ^ (q - 1) + 2 ^ lo : ℕ) : ℝ) ≤ (bitstringToNat j : ℝ) := by
            push_cast; linarith
          have h2' : (bitstringToNat j : ℝ) < ((2 ^ (q - 1) + 2 ^ (lo + 1) : ℕ) : ℝ) := by
            push_cast; linarith
          exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
        · rintro ⟨h1, h2⟩
          have h1' : ((2 ^ (q - 1) + 2 ^ lo : ℕ) : ℝ) ≤ (bitstringToNat j : ℝ) := by
            exact_mod_cast h1
          have h2' : (bitstringToNat j : ℝ) < ((2 ^ (q - 1) + 2 ^ (lo + 1) : ℕ) : ℝ) := by
            exact_mod_cast h2
          push_cast at h1' h2'
          refine ⟨by linarith, ?_⟩
          push_cast; linarith
      rw [hgrid]
      have hbound_top : 2 ^ (q - 1) + 2 ^ (lo + 1) ≤ 2 ^ q := by
        have h1 : 2 ^ (lo + 1) ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ q = 2 ^ (q - 1) + 2 ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [pow_succ]; ring
        omega
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨bitstringToNat j, ⟨h1, h2⟩, ?_⟩
        have hmin : min (bitstringToNat j) (2 ^ q - 1) = bitstringToNat j := min_eq_left (by omega)
        have hfin : (⟨min (bitstringToNat j) (2 ^ q - 1), by omega⟩ : Fin (2 ^ q)) =
            bitstringEquivFin q j := Fin.ext (by rw [bitstringEquivFin_apply_val]; exact hmin)
        rw [hfin, Equiv.symm_apply_apply]
      · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
        have hmin : min n (2 ^ q - 1) = n := min_eq_left (by omega)
        have hval : bitstringToNat ((bitstringEquivFin q).symm ⟨min n (2 ^ q - 1), by omega⟩) =
          n := by
          rw [← bitstringEquivFin_apply_val, Equiv.apply_symm_apply]
          exact hmin
        rw [hval]; exact ⟨h1, h2⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Nat.card_Ico, Nat.add_sub_add_left, pow_succ, mul_two, Nat.add_sub_cancel]
    · intro a ha b hb heq
      have ha' := Finset.mem_Ico.mp ha
      have hb' := Finset.mem_Ico.mp hb
      have hbound_top : 2 ^ (q - 1) + 2 ^ (lo + 1) ≤ 2 ^ q := by
        have h1 : 2 ^ (lo + 1) ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ q = 2 ^ (q - 1) + 2 ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [pow_succ]; ring
        omega
      have h1 := congrArg Fin.val ((bitstringEquivFin q).symm.injective heq)
      dsimp only at h1
      rw [min_eq_left (by omega), min_eq_left (by omega)] at h1
      exact h1
  have hsq_ge : (1 / 32 : ℝ) ^ 2 ≤ ‖smoothedTargetProfile q ℓ σ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_eq : ∑ j : Fin q → Bool, ‖(smoothedTargetProfile q ℓ σ).ofLp j‖ ^ 2 =
        ∑ j ∈ S_j,
          (2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖)) ^ 2 *
            Real.exp (σ ^ 2 - 2 * spatialGrid (2 ^ q) L (bitstringToNat j)) := by
      dsimp only [S_j]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [smoothedTargetProfile]
      by_cases hj : (1 : ℝ) ≤ spatialGrid (2 ^ q) L (bitstringToNat j) ∧
          spatialGrid (2 ^ q) L (bitstringToNat j) < 2
      · dsimp only [L] at hj ⊢
        simp only [eq_true hj, ↓reduceIte, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity), mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      · dsimp only [L] at hj ⊢
        simp [hj]
    rw [hsum_eq]
    have hexp_ge : ∀ j ∈ S_j, (1 / 81 : ℝ) ≤
        Real.exp (σ ^ 2 - 2 * spatialGrid (2 ^ q) L (bitstringToNat j)) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have h1 : (-4 : ℝ) ≤ σ ^ 2 - 2 * spatialGrid (2 ^ q) L (bitstringToNat j) := by
        nlinarith [sq_nonneg σ]
      have he4 : Real.exp 4 ≤ 81 := by
        have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h4 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 4
        rw [← hpow] at h4
        norm_num at h4; exact h4
      have hinv : (1 / 81 : ℝ) ≤ Real.exp (-4) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 4) he4
      exact le_trans hinv (Real.exp_le_exp.mpr h1)
    have h2lo_eq : ((2 ^ lo : ℕ) : ℝ) = ((2 ^ q : ℕ) : ℝ) / (2 * L) := by
      dsimp only [L]
      have hexp : 2 ^ q = 2 * 2 ^ ℓ * 2 ^ lo := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hcast : ((2 ^ q : ℕ) : ℝ) = 2 * (2 : ℝ) ^ ℓ * ((2 ^ lo : ℕ) : ℝ) := by
        exact_mod_cast hexp
      field_simp [hLpos.ne']; linarith
    have hcoeff_ge : 4 * L ^ 2 / (((2 ^ q : ℕ) : ℝ) * (24 * L)) ≤
        (2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hsq_le : ‖smoothedFreqInit q L σ‖ ^ 2 ≤ 24 * L := by
        have := pow_le_pow_left₀ (norm_nonneg _) hhi_f 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have hnum : (2 : ℝ) ^ 2 * L ^ 2 = 4 * L ^ 2 := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsq_le (by positivity))
    calc
      (1 / 32 : ℝ) ^ 2 ≤ (1 / 972 : ℝ) := by norm_num
      _ = (4 * L ^ 2 / (((2 ^ q : ℕ) : ℝ) * (24 * L))) * (((2 ^ q : ℕ) : ℝ) / (2 * L)) *
            (1 / 81) := by field_simp [hLpos.ne']; ring
      _ = ((2 ^ lo : ℕ) : ℝ) *
            ((4 * L ^ 2 / (((2 ^ q : ℕ) : ℝ) * (24 * L))) * (1 / 81)) := by
            rw [h2lo_eq]; ring
      _ ≤ ∑ _j ∈ S_j, (4 * L ^ 2 / (((2 ^ q : ℕ) : ℝ) * (24 * L))) * (1 / 81) := by
            rw [Finset.sum_const, hcard_Sj, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S_j,
            (2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖)) ^ 2 *
              Real.exp (σ ^ 2 - 2 * spatialGrid (2 ^ q) L (bitstringToNat j)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact mul_le_mul hcoeff_ge (hexp_ge j hj) (by positivity) (by positivity)
  nlinarith [norm_nonneg (smoothedTargetProfile q ℓ σ)]

/-- **End-to-end discrete Schrödingerisation `ℓ²` approximation theorem on `[1, 2)`**:
Given any non-commuting `A = H + i H̄` on `m` qubits with `H ⪰ 0`, `t ≥ 0`, `σ ∈ (0, 1]`,
`ℓ ≥ 2` (`L = 2^ℓ ≥ t ‖H‖_op + 6`), `q ≥ ℓ + 2`, applying `(I ⊗ F_centered⁻¹) ∘ U_freq` to
`u₀ ⊗ |w̃_0⟩` and projecting onto the dyadic window `p_j ∈ [1, 2)` approximates
`(exp(-t A) u₀) ⊗ |v_tgt⟩` within `5 * η_pt * ‖u₀‖`! -/
theorem discrete_schrodingerisation_window_error {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {m q ℓ : ℕ} {A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hH : (hermitianPart A).PosSemidef)
    (hℓ : 2 ≤ ℓ) (hq : ℓ + 2 ≤ q) {t σ : ℝ} (ht : 0 ≤ t) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hL : t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (hermitianPart A)‖ + 6 ≤
      (2 : ℝ) ^ ℓ)
    (u₀ : Qubits m) :
    let L : ℝ := (2 : ℝ) ^ ℓ
    let F_inv : OracleCircuit oracles (m + q) :=
      OracleCircuit.mapWires (Fin.natAddEmb m)
        (OracleCircuit.inv hInv (centeredQftCircuit q (by omega)))
    let w_disc : Qubits (m + q) :=
      OracleCircuit.eval F_inv
        (blockDiagFreqTarget (hermitianPart A) (skewHermitianPart A) q L t
          (tensorQubits u₀ (smoothedFreqInitNorm q L σ)))
    let η_pt : ℝ :=
      2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) +
      16 * Real.exp (-(L - t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        (hermitianPart A)‖ - 2) / 2) +
      6 * Real.exp (-(σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2)
    ‖windowProj m q ℓ w_disc -
      tensorQubits
        (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)
        (smoothedTargetProfile q ℓ σ)‖ ≤ 5 * η_pt * ‖u₀‖ := by
  intro L F_inv w_disc η_pt
  set H := hermitianPart A
  set Hbar := skewHermitianPart A
  have hL4 : 4 ≤ L := by
    dsimp only [L]
    have h2 : 4 ≤ 2 ^ ℓ := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hℓ)
    exact_mod_cast h2
  have hLpos : 0 < L := by linarith
  have hN_ge : 2 * L ≤ (2 ^ q : ℝ) := by
    dsimp only [L]
    have h1 : 2 ^ (ℓ + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (2 ^ (ℓ + 1) : ℝ) ≤ (2 ^ q : ℝ) := by exact_mod_cast h1
    rw [pow_succ'] at h2; exact h2
  obtain ⟨hlo_f, _⟩ := norm_smoothedFreqInit_bounds (by omega) hL4 hN_ge hσ0 hσ1
  have hf_pos : 0 < ‖smoothedFreqInit q L σ‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hlo_f
  -- Compute `w_disc` slicewise at each `j : Fin q → Bool`!
  have hslice_wdisc : ∀ j : Fin q → Bool,
      (WithLp.toLp 2 fun x : Fin m → Bool ↦ w_disc.ofLp ((splitBitsEquiv m q).symm (x, j))) =
      (((2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖) : ℝ) : ℂ)) •
        discreteSmoothedKernel H Hbar q L t σ (spatialGrid (2 ^ q) L (bitstringToNat j)) u₀ := by
    intro j
    -- Expand `blockDiagFreqTarget` on `tensorQubits u₀ (smoothedFreqInitNorm q L σ)`
    have hfreq_act :
        blockDiagFreqTarget H Hbar q L t (tensorQubits u₀ (smoothedFreqInitNorm q L σ)) =
        ∑ k : Fin q → Bool,
          (smoothedFreqInitNorm q L σ).ofLp k •
            tensorQubits
              (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                (NormedSpace.exp ((-Complex.I * (t : ℂ)) •
                  (((freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℝ) : ℂ) • H + Hbar))) u₀)
              (ket k) := by
      dsimp only [blockDiagFreqTarget, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hvec : (WithLp.toLp 2 fun x : Fin m → Bool ↦
            (tensorQubits u₀ (smoothedFreqInitNorm q L σ)).ofLp ((splitBitsEquiv m q).symm (x,
              k))) =
          (smoothedFreqInitNorm q L σ).ofLp k • u₀ := by
        ext x
        rw [tensorQubits_ofLp, Equiv.apply_symm_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, mul_comm]
      rw [hvec, map_smul, tensorQubits_smul_left]
    ext x
    dsimp only [w_disc, F_inv]
    rw [hfreq_act, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [map_smul, eval_mapWires_natAddEmb, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      tensorQubits_ofLp, Equiv.apply_symm_apply,
      centeredQftCircuit_inv_eval_ket hInv (q := q) (by omega) hLpos.ne']
    unfold discreteSmoothedKernel
    rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.mul_sum, Finset.mul_sum]
    rw [Fintype.sum_equiv (bitstringEquivFin q) _
      (fun k : Fin (2 ^ q) ↦
        (((2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖) : ℝ) : ℂ)) *
        (((L : ℂ)⁻¹) *
          (((Real.exp (-(σ ^ 2 * (freqGrid (2 ^ q) L k) ^ 2) / 2) : ℂ) •
            schrodingerisationIntegrand H Hbar t (spatialGrid (2 ^ q) L (bitstringToNat j))
              ((freqGrid (2 ^ q) L k : ℝ) : ℂ)) u₀).ofLp x)) _]
    intro k
    set η := freqGrid (2 ^ q) L (bitstringEquivFin q k)
    set pj := spatialGrid (2 ^ q) L (bitstringToNat j)
    have hnorm_at : (smoothedFreqInitNorm q L σ).ofLp k =
        ((‖smoothedFreqInit q L σ‖⁻¹ : ℝ) : ℂ) *
          (((2 / (1 + η ^ 2)) * Real.exp (-(σ ^ 2 * η ^ 2) / 2) : ℝ) : ℂ) := by
      rw [smoothedFreqInitNorm, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
    rw [hnorm_at, FunLike.coe_smul, Pi.smul_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, schrodingerisationIntegrand_apply,
      FunLike.coe_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hexp_eq : Complex.exp (-Complex.I * ((η * pj : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (η : ℂ) * (pj : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
    have h2q : (Real.sqrt ((2 ^ q : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfC : (‖smoothedFreqInit q L σ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
    have h1η : (1 + (η : ℂ) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < 1 + η ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hη1 : ((η : ℂ) ^ 2 + 1) ≠ 0 := by rw [add_comm]; exact h1η
    push_cast
    field_simp [hLC, h2q, hfC, h1η, hη1]
    ring
  -- Sum squared slice errors over `j ∈ S_j` (`|S_j| = 2^lo = 2^q / (2 L)`)
  set lo : ℕ := q - 1 - ℓ
  set S_j : Finset (Fin q → Bool) := Finset.univ.filter fun j ↦
    (1 : ℝ) ≤ spatialGrid (2 ^ q) L (bitstringToNat j) ∧
    spatialGrid (2 ^ q) L (bitstringToNat j) < 2
  have hcard_Sj : (S_j.card : ℝ) = ((2 ^ q : ℕ) : ℝ) / (2 * L) := by
    have hcard : S_j.card = 2 ^ lo := by
      have hbij : S_j = (Finset.Ico (2 ^ (q - 1) + 2 ^ lo) (2 ^ (q - 1) + 2 ^ (lo + 1))).image
          (fun n ↦ (bitstringEquivFin q).symm ⟨min n (2 ^ q - 1), by
            have : 0 < 2 ^ q := Nat.two_pow_pos q; omega⟩) := by
        ext j
        simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Ico]
        have hgrid : ((1 : ℝ) ≤ spatialGrid (2 ^ q) L (bitstringToNat j) ∧
            spatialGrid (2 ^ q) L (bitstringToNat j) < 2) ↔
            (2 ^ (q - 1) + 2 ^ lo ≤ bitstringToNat j ∧
              bitstringToNat j < 2 ^ (q - 1) + 2 ^ (lo + 1)) := by
          dsimp only [L]
          rw [spatialGrid_apply]
          have hscale : (2 * (2 : ℝ) ^ ℓ / ((2 ^ q : ℕ) : ℝ)) = ((2 : ℝ) ^ lo)⁻¹ := by
            push_cast
            have hexp : (2 : ℝ) ^ q = (2 : ℝ) * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ lo := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            rw [hexp]; field_simp
          have hL_eq : (2 : ℝ) ^ ℓ = (2 ^ (q - 1) : ℝ) * ((2 : ℝ) ^ lo)⁻¹ := by
            have hexp : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ lo := by
              rw [← pow_add]; congr 1; omega
            rw [hexp]; field_simp
          have hgrid_eq : -((2 : ℝ) ^ ℓ) +
              (bitstringToNat j : ℝ) * (2 * (2 : ℝ) ^ ℓ / ((2 ^ q : ℕ) : ℝ)) =
              ((bitstringToNat j : ℝ) - (2 ^ (q - 1) : ℝ)) / (2 : ℝ) ^ lo := by
            rw [hscale, hL_eq]; ring
          rw [hgrid_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ lo),
            div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ lo), one_mul]
          have h2lo1 : (2 : ℝ) * (2 : ℝ) ^ lo = ((2 ^ (lo + 1) : ℕ) : ℝ) := by
            push_cast; rw [pow_succ]; ring
          rw [h2lo1]
          constructor
          · rintro ⟨h1, h2⟩
            push_cast at h2
            have h1' : ((2 ^ (q - 1) + 2 ^ lo : ℕ) : ℝ) ≤ (bitstringToNat j : ℝ) := by
              push_cast; linarith
            have h2' : (bitstringToNat j : ℝ) < ((2 ^ (q - 1) + 2 ^ (lo + 1) : ℕ) : ℝ) := by
              push_cast; linarith
            exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
          · rintro ⟨h1, h2⟩
            have h1' : ((2 ^ (q - 1) + 2 ^ lo : ℕ) : ℝ) ≤ (bitstringToNat j : ℝ) := by
              exact_mod_cast h1
            have h2' : (bitstringToNat j : ℝ) < ((2 ^ (q - 1) + 2 ^ (lo + 1) : ℕ) : ℝ) := by
              exact_mod_cast h2
            push_cast at h1' h2'
            refine ⟨by linarith, ?_⟩
            push_cast; linarith
        rw [hgrid]
        have hbound_top : 2 ^ (q - 1) + 2 ^ (lo + 1) ≤ 2 ^ q := by
          have h1 : 2 ^ (lo + 1) ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ q = 2 ^ (q - 1) + 2 ^ (q - 1) := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega]
            rw [pow_succ]; ring
          omega
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨bitstringToNat j, ⟨h1, h2⟩, ?_⟩
          have hmin : min (bitstringToNat j) (2 ^ q - 1) = bitstringToNat j :=
            min_eq_left (by omega)
          have hfin : (⟨min (bitstringToNat j) (2 ^ q - 1), by omega⟩ : Fin (2 ^ q)) =
              bitstringEquivFin q j := Fin.ext (by rw [bitstringEquivFin_apply_val]; exact hmin)
          rw [hfin, Equiv.symm_apply_apply]
        · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
          have hmin : min n (2 ^ q - 1) = n := min_eq_left (by omega)
          have hval : bitstringToNat ((bitstringEquivFin q).symm ⟨min n (2 ^ q - 1), by omega⟩) =
            n := by
            rw [← bitstringEquivFin_apply_val, Equiv.apply_symm_apply]
            exact hmin
          rw [hval]; exact ⟨h1, h2⟩
      rw [hbij, Finset.card_image_of_injOn]
      · rw [Nat.card_Ico, Nat.add_sub_add_left, pow_succ, mul_two, Nat.add_sub_cancel]
      · intro a ha b hb heq
        have ha' := Finset.mem_Ico.mp ha
        have hb' := Finset.mem_Ico.mp hb
        have hbound_top : 2 ^ (q - 1) + 2 ^ (lo + 1) ≤ 2 ^ q := by
          have h1 : 2 ^ (lo + 1) ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ q = 2 ^ (q - 1) + 2 ^ (q - 1) := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega]
            rw [pow_succ]; ring
          omega
        have h1 := congrArg Fin.val ((bitstringEquivFin q).symm.injective heq)
        dsimp only at h1
        rw [min_eq_left (by omega), min_eq_left (by omega)] at h1
        exact h1
    rw [hcard]
    dsimp only [L]
    have hexp : 2 ^ q = 2 * 2 ^ ℓ * 2 ^ lo := by rw [← pow_succ', ← pow_add]; congr 1; omega
    have hcast : ((2 ^ q : ℕ) : ℝ) = 2 * (2 : ℝ) ^ ℓ * ((2 ^ lo : ℕ) : ℝ) := by exact_mod_cast hexp
    field_simp [hLpos.ne']; linarith
  have hsq_bound : ‖windowProj m q ℓ w_disc -
      tensorQubits
        (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)
        (smoothedTargetProfile q ℓ σ)‖ ^ 2 ≤ (5 * η_pt * ‖u₀‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,
      Fintype.sum_equiv (splitBitsEquiv m q) _
        (fun p : (Fin m → Bool) × (Fin q → Bool) ↦
          ‖(windowProj m q ℓ w_disc -
            tensorQubits
              (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)
              (smoothedTargetProfile q ℓ σ)).ofLp ((splitBitsEquiv m q).symm p)‖ ^ 2)
        (fun w ↦ by simp),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ j : Fin q → Bool,
        ∑ x : Fin m → Bool,
          ‖(windowProj m q ℓ w_disc -
            tensorQubits
              (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)
              (smoothedTargetProfile q ℓ σ)).ofLp ((splitBitsEquiv m q).symm (x, j))‖ ^ 2 ≤
        if j ∈ S_j then
          (2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖)) ^ 2 *
            (η_pt * ‖u₀‖) ^ 2
        else 0 := by
      intro j
      by_cases hj : j ∈ S_j
      · have hj' := (Finset.mem_filter.mp hj).2
        simp only [eq_true hj, ↓reduceIte]
        set c := 2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖)
        set pj := spatialGrid (2 ^ q) L (bitstringToNat j)
        have hvec_eq : (WithLp.toLp 2 fun x : Fin m → Bool ↦
            (windowProj m q ℓ w_disc -
              tensorQubits
                (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                  (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)
                (smoothedTargetProfile q ℓ σ)).ofLp ((splitBitsEquiv m q).symm (x, j))) =
            (c : ℂ) •
              ((discreteSmoothedKernel H Hbar q L t σ pj -
                (Real.exp (σ ^ 2 / 2 - pj) : ℂ) •
                  Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                    (NormedSpace.exp ((-(t : ℂ)) • A))) u₀) := by
          ext x
          dsimp only
          rw [WithLp.ofLp_sub, Pi.sub_apply]
          dsimp only [windowProj, LinearMap.coe_mk, AddHom.coe_mk]
          rw [tensorQubits_ofLp, Equiv.apply_symm_apply]
          dsimp only [smoothedTargetProfile]
          have hj'' : (1 : ℝ) ≤ spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) ∧
              spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) < 2 := hj'
          simp only [eq_true hj'', ↓reduceIte]
          have h1 := congrFun (congrArg WithLp.ofLp (hslice_wdisc j)) x
          dsimp only at h1
          rw [h1, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
            Pi.smul_apply, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul]
          dsimp only [c, pj, L]
          push_cast; ring
        have hnorm_eq : ∑ x : Fin m → Bool,
            ‖(windowProj m q ℓ w_disc -
              tensorQubits
                (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                  (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)
                (smoothedTargetProfile q ℓ σ)).ofLp ((splitBitsEquiv m q).symm (x, j))‖ ^ 2 =
            ‖(c : ℂ) •
              ((discreteSmoothedKernel H Hbar q L t σ pj -
                (Real.exp (σ ^ 2 / 2 - pj) : ℂ) •
                  Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                    (NormedSpace.exp ((-(t : ℂ)) • A))) u₀)‖ ^ 2 := by
          rw [← hvec_eq, EuclideanSpace.norm_sq_eq]
        rw [hnorm_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
        have hop := discrete_smoothed_kernel_error hH (q := q) (by omega) ht hσ0 hσ1 hL hj'.1 hj'.2
        have hle : ‖(discreteSmoothedKernel H Hbar q L t σ pj -
            (Real.exp (σ ^ 2 / 2 - pj) : ℂ) •
              Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                (NormedSpace.exp ((-(t : ℂ)) • A))) u₀‖ ≤ η_pt * ‖u₀‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right hop (norm_nonneg u₀))
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      · simp only [eq_false hj, ↓reduceIte]
        have hzero : ∀ x : Fin m → Bool,
            (windowProj m q ℓ w_disc -
              tensorQubits
                (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                  (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)
                (smoothedTargetProfile q ℓ σ)).ofLp ((splitBitsEquiv m q).symm (x, j)) = 0 := by
          intro x
          have hnot : ¬ ((1 : ℝ) ≤ spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) ∧
              spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) < 2) := by
            simpa [S_j, L] using hj
          rw [WithLp.ofLp_sub, Pi.sub_apply]
          dsimp only [windowProj, LinearMap.coe_mk, AddHom.coe_mk]
          rw [tensorQubits_ofLp, Equiv.apply_symm_apply]
          dsimp only [smoothedTargetProfile]
          simp [hnot]
        exact le_of_eq (Finset.sum_eq_zero fun x _ ↦ by
          rw [hzero x, norm_zero, zero_pow (by norm_num)])
    calc
      ∑ j : Fin q → Bool, ∑ x : Fin m → Bool, _
          ≤ ∑ j : Fin q → Bool,
              if j ∈ S_j then
                (2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖)) ^ 2 *
                  (η_pt * ‖u₀‖) ^ 2
              else 0 := Finset.sum_le_sum fun j _ ↦ hinner j
      _ = (S_j.card : ℝ) *
            ((2 * L / (Real.sqrt ((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖)) ^ 2 *
              (η_pt * ‖u₀‖) ^ 2) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
      _ = (((2 ^ q : ℕ) : ℝ) / (2 * L)) *
            (4 * L ^ 2 / (((2 ^ q : ℕ) : ℝ) * ‖smoothedFreqInit q L σ‖ ^ 2)) *
              (η_pt * ‖u₀‖) ^ 2 := by
            rw [hcard_Sj, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ = (2 * L / ‖smoothedFreqInit q L σ‖ ^ 2) * (η_pt * ‖u₀‖) ^ 2 := by
            congr 1; field_simp [hLpos.ne', hf_pos.ne']; ring
      _ ≤ 24 * (η_pt * ‖u₀‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hsq_ge : L / 12 ≤ ‖smoothedFreqInit q L σ‖ ^ 2 := by
              have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo_f 2
              rwa [Real.sq_sqrt (by positivity)] at this
            rw [div_le_iff₀ (pow_pos hf_pos 2)]
            linarith
      _ ≤ (5 * η_pt * ‖u₀‖) ^ 2 := by
            have : (5 * η_pt * ‖u₀‖) ^ 2 = 25 * (η_pt * ‖u₀‖) ^ 2 := by ring
            nlinarith [sq_nonneg (η_pt * ‖u₀‖)]
  have hη_nn : 0 ≤ η_pt := by dsimp only [η_pt]; positivity
  nlinarith [norm_nonneg (windowProj m q ℓ w_disc -
    tensorQubits
      (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)
      (smoothedTargetProfile q ℓ σ)), mul_nonneg hη_nn (norm_nonneg u₀)]

end Papers.arxiv_2212_13969

