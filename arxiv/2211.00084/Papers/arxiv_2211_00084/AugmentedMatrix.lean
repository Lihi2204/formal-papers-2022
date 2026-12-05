module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AugmentedMatrix
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2211_00084.SemilinearODE

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Al-Mohy–Higham Augmented Matrix Exponential Formulation (Section 2.1)

Formalization of the augmented block-matrix exponential formulation (`eq_matrix_ampli`) from
Section 2.1 of Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`), verified under standard Lean
axioms, including:

1. The nilpotent upper-shift matrix `upperShiftMatrix`, terminal basis vector `lastBasisVec`,
   augmented block matrix `tildeH`, and reversed-column Taylor forcing matrix
   `taylorForcingMatrix`.
2. Exact block-power and exponential identities proving that the top block of
   $\exp((t - t_0)\tilde{H})[u_0; e_p]$ equals the Duhamel solution for polynomial forcing
   (`exp_tildeH_mulVec_eq_duhamel`) and advances time steps $t_k = t_{k-1} + \Delta t$
   (`exp_dt_tildeH_step`).
3. Direct bridges to `NumericalAnalysis.augmentedBlockMatrix` and
   `NumericalAnalysis.extractBlockVec_exp_smul_augmentedBlockMatrix_zero` on complex and real
   systems.
4. Separation witness `tildeH_leftToRight_ne_duhamel` confirming that the forcing columns must be
   reversed as $[c_{p-1}, \dots, c_0]$.

## Main declarations

- `Papers.arxiv_2211_00084.upperShiftMatrix`, `Papers.arxiv_2211_00084.lastBasisVec`,
  `Papers.arxiv_2211_00084.tildeH`, `Papers.arxiv_2211_00084.taylorForcingMatrix`.
- `Papers.arxiv_2211_00084.exp_tildeH_mulVec_eq_duhamel`,
  `Papers.arxiv_2211_00084.exp_dt_tildeH_step`.
- `Papers.arxiv_2211_00084.exp_tildeH_eq_extractBlockVec_augmentedBlockMatrix`,
  `Papers.arxiv_2211_00084.exp_tildeH_ofReal_eq_ofReal_extractBlockVec_augmentedBlockMatrix`.
- `Papers.arxiv_2211_00084.tildeH_leftToRight_ne_duhamel`.

## Source correspondence

- `manuscript_Faber_polynomials.tex` (Section 2.1, ll. 138–158):
  - `\label{eq_matrix_ampli}`: `upperShiftMatrix`, `lastBasisVec`, `tildeH`,
    `taylorForcingMatrix` (placing Taylor forcing columns in reverse Al-Mohy–Higham order
    $[c_{p-1}, \dots, c_0]$ so $J_{p-1}^k e_p$ selects $c_k$), `exp_tildeH_mulVec_eq_duhamel`,
    `exp_dt_tildeH_step`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped Matrix Topology

namespace Papers.arxiv_2211_00084

/-! ### Al-Mohy–Higham Augmented Matrix Formulation -/

section AugmentedMatrix

/-- Nilpotent upper-shift matrix $J_{p-1} \in \mathbb{C}^{p \times p}$ with $1$ on the
superdiagonal `(i : ℕ) + 1 = (j : ℕ)` and $0$ elsewhere. -/
def upperShiftMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- Definitional unfolding of `upperShiftMatrix`. -/
theorem upperShiftMatrix_def (p : ℕ) :
    upperShiftMatrix p =
      Matrix.of fun (i j : Fin p) ↦ if (i : ℕ) + 1 = (j : ℕ) then (1 : ℂ) else 0 := rfl

/-- Entrywise evaluation of `upperShiftMatrix`. -/
@[simp, grind =]
theorem upperShiftMatrix_apply (p : ℕ) (i j : Fin p) :
    upperShiftMatrix p i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

/-- Terminal standard basis vector $e_p \in \mathbb{C}^p$ having $1$ in its last entry
`(i : ℕ) + 1 = p` and $0$ elsewhere. -/
def lastBasisVec (p : ℕ) : Fin p → ℂ :=
  fun i ↦ if (i : ℕ) + 1 = p then 1 else 0

/-- Definitional unfolding of `lastBasisVec`. -/
theorem lastBasisVec_def (p : ℕ) :
    lastBasisVec p = fun i : Fin p ↦ if (i : ℕ) + 1 = p then (1 : ℂ) else 0 := rfl

/-- Entrywise evaluation of `lastBasisVec`. -/
@[simp, grind =]
theorem lastBasisVec_apply (p : ℕ) (i : Fin p) :
    lastBasisVec p i = if (i : ℕ) + 1 = p then 1 else 0 := rfl

/-- Augmented block matrix
$\tilde{H} = \begin{pmatrix} H & W \\ 0 & J_{p-1} \end{pmatrix} \in
\mathbb{C}^{(n \oplus \mathrm{Fin}\,p) \times (n \oplus \mathrm{Fin}\,p)}$. -/
def tildeH {n : Type*} {p : ℕ} (H : Matrix n n ℂ) (W : Matrix n (Fin p) ℂ) :
    Matrix (n ⊕ Fin p) (n ⊕ Fin p) ℂ :=
  Matrix.fromBlocks H W 0 (upperShiftMatrix p)

/-- Definitional unfolding of `tildeH`. -/
theorem tildeH_def {n : Type*} {p : ℕ} (H : Matrix n n ℂ) (W : Matrix n (Fin p) ℂ) :
    tildeH H W = Matrix.fromBlocks H W 0 (upperShiftMatrix p) := rfl

@[simp, grind =]
theorem tildeH_inl_inl {n : Type*} {p : ℕ} (H : Matrix n n ℂ) (W : Matrix n (Fin p) ℂ)
    (i j : n) : tildeH H W (Sum.inl i) (Sum.inl j) = H i j := rfl

@[simp, grind =]
theorem tildeH_inl_inr {n : Type*} {p : ℕ} (H : Matrix n n ℂ) (W : Matrix n (Fin p) ℂ)
    (i : n) (j : Fin p) : tildeH H W (Sum.inl i) (Sum.inr j) = W i j := rfl

@[simp, grind =]
theorem tildeH_inr_inl {n : Type*} {p : ℕ} (H : Matrix n n ℂ) (W : Matrix n (Fin p) ℂ)
    (i : Fin p) (j : n) : tildeH H W (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem tildeH_inr_inr {n : Type*} {p : ℕ} (H : Matrix n n ℂ) (W : Matrix n (Fin p) ℂ)
    (i j : Fin p) : tildeH H W (Sum.inr i) (Sum.inr j) = upperShiftMatrix p i j := rfl

/-- Taylor forcing matrix $W = [c_{p-1}, \dots, c_0] \in \mathbb{C}^{n \times p}$ storing the
Taylor coefficient vectors in reversed column order so that column `j` holds $c_{p - 1 - j}$. -/
def taylorForcingMatrix {n : Type*} {p : ℕ} (c : Fin p → n → ℂ) : Matrix n (Fin p) ℂ :=
  Matrix.of fun i j ↦ c ⟨p - 1 - (j : ℕ), by omega⟩ i

/-- Definitional unfolding of `taylorForcingMatrix`. -/
theorem taylorForcingMatrix_def {n : Type*} {p : ℕ} (c : Fin p → n → ℂ) :
    taylorForcingMatrix c =
      Matrix.of fun (i : n) (j : Fin p) ↦ c ⟨p - 1 - (j : ℕ), by omega⟩ i := rfl

/-- Entrywise evaluation of `taylorForcingMatrix`. -/
@[simp, grind =]
theorem taylorForcingMatrix_apply {n : Type*} {p : ℕ} (c : Fin p → n → ℂ) (i : n) (j : Fin p) :
    taylorForcingMatrix c i j = c ⟨p - 1 - (j : ℕ), by omega⟩ i := rfl

private theorem upperShiftMatrix_pow_mulVec_lastBasisVec (p k : ℕ) (r : Fin p) :
    ((upperShiftMatrix p) ^ k *ᵥ lastBasisVec p) r =
      if (r : ℕ) + k + 1 = p then 1 else 0 := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, upperShiftMatrix_apply]
    have hsum : (∑ j : Fin p, (if (r : ℕ) + 1 = (j : ℕ) then (1 : ℂ) else 0) *
          ((upperShiftMatrix p ^ k *ᵥ lastBasisVec p) j)) =
        if (r : ℕ) + (k + 1) + 1 = p then 1 else 0 := by
      by_cases hlt : (r : ℕ) + 1 < p
      · let j₀ : Fin p := ⟨(r : ℕ) + 1, hlt⟩
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left (rfl : (r : ℕ) + 1 = (j₀ : ℕ)), one_mul, ih j₀]
          simp [j₀, show (r : ℕ) + 1 + k + 1 = (r : ℕ) + (k + 1) + 1 by omega]
        · intro j _ hj
          have hne : (r : ℕ) + 1 ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
          simp [hne]
        · intro hj₀; exact (hj₀ (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · rw [ite_eq_right (by omega)]
        · intro j _
          have hne : (r : ℕ) + 1 ≠ (j : ℕ) := by omega
          simp [hne]
    exact hsum

private theorem taylorForcingMatrix_mulVec_upperShift_pow_lastBasisVec {n : Type*} {p : ℕ}
    (c : Fin p → n → ℂ) (k : ℕ) :
    taylorForcingMatrix c *ᵥ ((upperShiftMatrix p) ^ k *ᵥ lastBasisVec p) =
      if hk : k < p then c ⟨k, hk⟩ else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, taylorForcingMatrix_apply]
  by_cases hk : k < p
  · rw [dite_eq_left hk]
    let j₀ : Fin p := ⟨p - 1 - k, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀ := upperShiftMatrix_pow_mulVec_lastBasisVec p k j₀
      rw [Matrix.mulVec, dotProduct] at hj₀
      rw [hj₀, ite_eq_left (by dsimp [j₀]; omega), mul_one]
      congr 1; ext; change p - 1 - (j₀ : ℕ) = k; dsimp [j₀]; omega
    · intro j _ hj
      have hne : ¬ (j : ℕ) + k + 1 = p := fun heq ↦ hj (Fin.ext (by dsimp [j₀]; omega))
      have hjv := upperShiftMatrix_pow_mulVec_lastBasisVec p k j
      rw [Matrix.mulVec, dotProduct] at hjv
      rw [hjv, ite_eq_right hne, mul_zero]
    · intro hj₀; exact (hj₀ (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk]
    rw [Finset.sum_eq_zero]
    · rfl
    · intro j _
      have hne : ¬ (j : ℕ) + k + 1 = p := by omega
      have hjv := upperShiftMatrix_pow_mulVec_lastBasisVec p k j
      rw [Matrix.mulVec, dotProduct] at hjv
      rw [hjv, ite_eq_right hne, mul_zero]

private theorem tildeH_pow_mulVec_inr {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (H : Matrix n n ℂ) (W : Matrix n (Fin p) ℂ) (u₀ : n → ℂ) (v : Fin p → ℂ) (k : ℕ) :
    ((tildeH H W) ^ k *ᵥ Sum.elim u₀ v) ∘ Sum.inr = (upperShiftMatrix p) ^ k *ᵥ v := by
  induction k with
  | zero => ext r; simp
  | succ k ih =>
    ext r
    rw [pow_succ', ← Matrix.mulVec_mulVec, Function.comp_apply, tildeH_def,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_inr]
    change (upperShiftMatrix p *ᵥ ((tildeH H W ^ k *ᵥ Sum.elim u₀ v) ∘ Sum.inr)) r = _
    rw [ih, Matrix.mulVec_mulVec, ← pow_succ']

private theorem tildeH_pow_mulVec_inl {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (H : Matrix n n ℂ) (c : Fin p → n → ℂ) (u₀ : n → ℂ) (k : ℕ) :
    ((tildeH H (taylorForcingMatrix c)) ^ k *ᵥ Sum.elim u₀ (lastBasisVec p)) ∘ Sum.inl =
      H ^ k *ᵥ u₀ +
        ∑ j : Fin p, if (j : ℕ) < k then H ^ (k - 1 - (j : ℕ)) *ᵥ c j else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        ((tildeH H (taylorForcingMatrix c)) ^ (k + 1) *ᵥ
            Sum.elim u₀ (lastBasisVec p)) ∘ Sum.inl =
          H *ᵥ (((tildeH H (taylorForcingMatrix c)) ^ k *ᵥ
              Sum.elim u₀ (lastBasisVec p)) ∘ Sum.inl) +
            taylorForcingMatrix c *ᵥ (((tildeH H (taylorForcingMatrix c)) ^ k *ᵥ
              Sum.elim u₀ (lastBasisVec p)) ∘ Sum.inr) := by
      ext i
      rw [pow_succ', ← Matrix.mulVec_mulVec, Function.comp_apply, tildeH_def,
        Matrix.fromBlocks_mulVec, Sum.elim_inl]
    rw [hstep, ih, tildeH_pow_mulVec_inr, taylorForcingMatrix_mulVec_upperShift_pow_lastBasisVec,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum, add_assoc]
    congr 1
    have hterm : (∑ j : Fin p,
          H *ᵥ (if (j : ℕ) < k then H ^ (k - 1 - (j : ℕ)) *ᵥ c j else 0)) +
        (if hk : k < p then c ⟨k, hk⟩ else 0) =
        ∑ j : Fin p, if (j : ℕ) < k + 1 then H ^ (k + 1 - 1 - (j : ℕ)) *ᵥ c j else 0 := by
      have hite (j : Fin p) :
          H *ᵥ (if (j : ℕ) < k then H ^ (k - 1 - (j : ℕ)) *ᵥ c j else 0) =
            if (j : ℕ) < k then H ^ (k - (j : ℕ)) *ᵥ c j else 0 := by
        split_ifs with hjk
        · rw [Matrix.mulVec_mulVec, ← pow_succ', show k - 1 - (j : ℕ) + 1 = k - (j : ℕ) by omega]
        · rw [Matrix.mulVec_zero]
      simp_rw [hite]
      by_cases hk : k < p
      · rw [dite_eq_left hk]
        let j₀ : Fin p := ⟨k, hk⟩
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
        have hj₀_left : (if (j₀ : ℕ) < k then H ^ (k - (j₀ : ℕ)) *ᵥ c j₀ else 0) = 0 :=
          ite_eq_right (by dsimp [j₀]; omega)
        have hj₀_right :
            (if (j₀ : ℕ) < k + 1 then H ^ (k + 1 - 1 - (j₀ : ℕ)) *ᵥ c j₀ else 0) = c j₀ := by
          rw [ite_eq_left (by dsimp [j₀]; omega),
            show k + 1 - 1 - (j₀ : ℕ) = 0 by dsimp [j₀]; omega, pow_zero, Matrix.one_mulVec]
        rw [hj₀_left, add_zero, hj₀_right]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : (j : ℕ) ≠ k := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        by_cases hjk : (j : ℕ) < k
        · rw [ite_eq_left hjk, ite_eq_left (Nat.lt_succ_of_lt hjk),
            show k + 1 - 1 - (j : ℕ) = k - (j : ℕ) by omega]
        · rw [ite_eq_right hjk, ite_eq_right (by omega)]
      · rw [dite_eq_right hk, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : (j : ℕ) ≠ k := fun heq ↦ hk (heq ▸ j.isLt)
        by_cases hjk : (j : ℕ) < k
        · rw [ite_eq_left hjk, ite_eq_left (Nat.lt_succ_of_lt hjk),
            show k + 1 - 1 - (j : ℕ) = k - (j : ℕ) by omega]
        · rw [ite_eq_right hjk, ite_eq_right (by omega)]
    exact hterm

/-- **Al-Mohy–Higham Augmented Matrix Exponential Formula**:
for any complex matrix $H$, initial vector $u_0$, Taylor coefficient vectors $c_0, \dots,
c_{p-1}$, and times $t_0, t \in \mathbb{R}$, projecting
$\exp((t - t_0)\tilde{H})\begin{bmatrix}u_0\\e_p\end{bmatrix}$ onto its top block reproduces the
exact Duhamel solution for polynomial forcing $\sum_{j=0}^{p-1} \frac{(\tau - t_0)^j}{j!} c_j$. -/
theorem exp_tildeH_mulVec_eq_duhamel {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (H : Matrix n n ℂ) (u₀ : n → ℂ) (c : Fin p → n → ℂ) (t₀ t : ℝ) :
    ((NormedSpace.exp ((t - t₀) • tildeH H (taylorForcingMatrix c)) *ᵥ
        Sum.elim u₀ (lastBasisVec p)) ∘ Sum.inl) =
      NormedSpace.exp ((t - t₀) • H) *ᵥ u₀ +
        ∫ τ in t₀..t,
          NormedSpace.exp ((t - τ) • H) *ᵥ
            (∑ j : Fin p, ((τ - t₀) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) := by
  rw [duhamelComplexPolyForcing_eq]
  set dt : ℝ := t - t₀
  set M := tildeH H (taylorForcingMatrix c)
  set v := Sum.elim u₀ (lastBasisVec p)
  have hM := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum 0 (dt • M) v
  rw [NumericalAnalysis.matrix_phiSeries_zero] at hM
  let proj : (n ⊕ Fin p → ℂ) →+ (n → ℂ) :=
    { toFun := fun w ↦ w ∘ Sum.inl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hproj : Continuous proj := continuous_pi fun i ↦ continuous_apply (Sum.inl i)
  have hsumL := hM.map proj hproj
  have hterm (k : ℕ) :
      proj (((k + 0).factorial : ℚ)⁻¹ • ((dt • M) ^ k *ᵥ v)) =
        ((k.factorial : ℚ)⁻¹) • (dt ^ k • (H ^ k *ᵥ u₀)) +
          ∑ j : Fin p, if (j : ℕ) < k then
            ((k.factorial : ℚ)⁻¹) • (dt ^ k • (H ^ (k - 1 - (j : ℕ)) *ᵥ c j)) else 0 := by
    change ((((k + 0).factorial : ℚ)⁻¹) • ((dt • M) ^ k *ᵥ v)) ∘ Sum.inl = _
    rw [add_zero, smul_pow, Matrix.smul_mulVec]
    have hcomp : (((k.factorial : ℚ)⁻¹) • (dt ^ k • (M ^ k *ᵥ v))) ∘ Sum.inl =
        ((k.factorial : ℚ)⁻¹) • (dt ^ k • ((M ^ k *ᵥ v) ∘ Sum.inl)) := rfl
    rw [hcomp, tildeH_pow_mulVec_inl, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hcongr : (fun k : ℕ ↦ proj (((k + 0).factorial : ℚ)⁻¹ • ((dt • M) ^ k *ᵥ v))) =
      fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (dt ^ k • (H ^ k *ᵥ u₀)) +
        ∑ j : Fin p, if (j : ℕ) < k then
          ((k.factorial : ℚ)⁻¹) • (dt ^ k • (H ^ (k - 1 - (j : ℕ)) *ᵥ c j)) else 0 :=
    funext hterm
  rw [Function.comp_def] at hsumL
  change HasSum (fun k ↦ proj (((k + 0).factorial : ℚ)⁻¹ • ((dt • M) ^ k *ᵥ v)))
    ((NormedSpace.exp (dt • M) *ᵥ v) ∘ Sum.inl) at hsumL
  rw [hcongr] at hsumL
  have h0 : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (dt ^ k • (H ^ k *ᵥ u₀)))
      (NormedSpace.exp (dt • H) *ᵥ u₀) := by
    have hH := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum 0 (dt • H) u₀
    rw [NumericalAnalysis.matrix_phiSeries_zero] at hH
    simpa only [add_zero, smul_pow, Matrix.smul_mulVec] using hH
  have hj (j : Fin p) :
      HasSum (fun k : ℕ ↦ if (j : ℕ) < k then
          ((k.factorial : ℚ)⁻¹) • (dt ^ k • (H ^ (k - 1 - (j : ℕ)) *ᵥ c j)) else 0)
        ((dt ^ ((j : ℕ) + 1)) • (NumericalAnalysis.phiSeries ((j : ℕ) + 1) (dt • H) *ᵥ c j)) := by
    rw [← hasSum_nat_add_iff' ((j : ℕ) + 1)]
    have hprefix : ∑ k ∈ Finset.range ((j : ℕ) + 1),
        (if (j : ℕ) < k then
          ((k.factorial : ℚ)⁻¹) • (dt ^ k • (H ^ (k - 1 - (j : ℕ)) *ᵥ c j)) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        ite_eq_right (not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    rw [hprefix, sub_zero]
    have hphi := (NumericalAnalysis.matrix_phiSeries_mulVec_hasSum ((j : ℕ) + 1) (dt • H)
      (c j)).const_smul (dt ^ ((j : ℕ) + 1))
    refine hphi.congr_fun fun r ↦ ?_
    rw [ite_eq_left (by omega), show r + ((j : ℕ) + 1) - 1 - (j : ℕ) = r by omega, smul_pow,
      Matrix.smul_mulVec, pow_add, mul_comm (dt ^ r) (dt ^ ((j : ℕ) + 1)), mul_smul, smul_comm]
  exact hsumL.unique (h0.add (hasSum_sum fun j _ ↦ hj j))

/-- Time-step recurrence at $t_k = t_{k-1} + \Delta t$: when $u$ solves the complex semilinear ODE
with Taylor-polynomial forcing expanded around $t_{k-1}$, advancing by $\Delta t$ is given by the
top block of $\exp(\Delta t\,\tilde{H}) \begin{bmatrix} u(t_{k-1}) \\ e_p \end{bmatrix}$. -/
theorem exp_dt_tildeH_step {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (H : Matrix n n ℂ) (c : Fin p → n → ℂ) {u : ℝ → n → ℂ} (tPrev dt : ℝ)
    (hu : IsComplexSemilinearODESolution H
      (fun τ _ ↦ ∑ j : Fin p, ((τ - tPrev) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) u) :
    u (tPrev + dt) =
      ((NormedSpace.exp (dt • tildeH H (taylorForcingMatrix c)) *ᵥ
        Sum.elim (u tPrev) (lastBasisVec p)) ∘ Sum.inl) := by
  have hf : Continuous fun s : ℝ ↦
      ∑ j : Fin p, ((s - tPrev) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j :=
    continuous_finsetSum _ fun j _ ↦
      (((continuous_id.sub continuous_const).pow (j : ℕ)).div_const _).smul continuous_const
  have hduh := (isComplexSemilinearODESolution_iff_duhamel hf).mp hu |>.2 tPrev (tPrev + dt)
  have hexp := exp_tildeH_mulVec_eq_duhamel H (u tPrev) c tPrev (tPrev + dt)
  simp only [add_sub_cancel_left] at hduh hexp
  exact hduh.trans hexp.symm

end AugmentedMatrix

/-! ### Bridges to `NumericalAnalysis.augmentedBlockMatrix` -/

section AugmentedBridge

/-- Bridge on complex systems: the top block of
$\exp(\Delta t\,\tilde{H}) \begin{bmatrix} u_0 \\ e_p \end{bmatrix}$ agrees identically with
`NumericalAnalysis.extractBlockVec` applied to `NumericalAnalysis.augmentedBlockMatrix`. -/
theorem exp_tildeH_eq_extractBlockVec_augmentedBlockMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (H : Matrix n n ℂ) (dt : ℝ) (u₀ : n → ℂ) (c : Fin p → n → ℂ) :
    ((NormedSpace.exp (dt • tildeH H (taylorForcingMatrix c)) *ᵥ
        Sum.elim u₀ (lastBasisVec p)) ∘ Sum.inl) =
      NumericalAnalysis.extractBlockVec
        (NormedSpace.exp ((dt : ℂ) • NumericalAnalysis.augmentedBlockMatrix (p := p) H) *ᵥ
          NumericalAnalysis.stackBlockVec u₀ c) 0 := by
  have h1 := exp_tildeH_mulVec_eq_duhamel H u₀ c 0 dt
  rw [duhamelComplexPolyForcing_eq H p 0 dt c] at h1
  simp only [sub_zero] at h1
  rw [h1, NumericalAnalysis.extractBlockVec_exp_smul_augmentedBlockMatrix_zero]
  have hsmul_H : (dt : ℂ) • H = dt • H := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul_H]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext i
  simp [Complex.real_smul]

private theorem exp_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    NormedSpace.exp (M.map Complex.ofReal) = (NormedSpace.exp M).map Complex.ofReal := by
  let f : Matrix n n ℝ →+* Matrix n n ℂ :=
    { toFun := fun A ↦ A.map Complex.ofReal
      map_one' := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      map_mul' := fun A B ↦ by ext i j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp }
  have hf : Continuous f := continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  have hM := (NumericalAnalysis.hasSum_matrix_phiSeries 0 M).map f.toAddMonoidHom hf
  rw [NumericalAnalysis.matrix_phiSeries_zero] at hM
  have hM' := NumericalAnalysis.hasSum_matrix_phiSeries 0 (M.map Complex.ofReal)
  rw [NumericalAnalysis.matrix_phiSeries_zero] at hM'
  refine hM'.unique ?_
  have hcongr : (fun k : ℕ ↦ ((k + 0).factorial : ℚ)⁻¹ • (M.map Complex.ofReal) ^ k) =
      ⇑f.toAddMonoidHom ∘ fun k : ℕ ↦ ((k + 0).factorial : ℚ)⁻¹ • M ^ k := by
    funext k
    change ((k + 0).factorial : ℚ)⁻¹ • (f M) ^ k = f (((k + 0).factorial : ℚ)⁻¹ • M ^ k)
    rw [← map_pow]
    ext i j
    simp [f, Rat.smul_def]
  rw [hcongr]
  exact hM

private theorem phiSeries_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (j : ℕ) (M : Matrix n n ℝ) :
    NumericalAnalysis.phiSeries j (M.map Complex.ofReal) =
      (NumericalAnalysis.phiSeries j M).map Complex.ofReal := by
  let f : Matrix n n ℝ →+ Matrix n n ℂ :=
    { toFun := fun A ↦ A.map Complex.ofReal
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp }
  have hf : Continuous f := continuous_pi fun i ↦ continuous_pi fun r ↦
    Complex.continuous_ofReal.comp (continuous_id.matrix_elem i r)
  have hM := (NumericalAnalysis.hasSum_matrix_phiSeries j M).map f hf
  have hM' := NumericalAnalysis.hasSum_matrix_phiSeries j (M.map Complex.ofReal)
  refine hM'.unique ?_
  have hpow (k : ℕ) : (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal := by
    induction k with
    | zero =>
      ext i r
      by_cases h : i = r <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i r; simp [Matrix.mul_apply]
  have hcongr : (fun k : ℕ ↦ ((k + j).factorial : ℚ)⁻¹ • (M.map Complex.ofReal) ^ k) =
      ⇑f ∘ fun k : ℕ ↦ ((k + j).factorial : ℚ)⁻¹ • M ^ k := by
    funext k
    rw [hpow]
    ext i r
    simp [f, Rat.smul_def]
  rw [hcongr]
  exact hM

/-- Bridge on real linear systems: embedding a real matrix $L$, state $u_0$, and Taylor
coefficients $c_0, \dots, c_{p-1}$ into $\mathbb{C}$ reproduces the real
`NumericalAnalysis.extractBlockVec_exp_smul_augmentedBlockMatrix_zero` update entrywise. -/
theorem exp_tildeH_ofReal_eq_ofReal_extractBlockVec_augmentedBlockMatrix
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (L : Matrix n n ℝ) (dt : ℝ) (u₀ : n → ℝ) (c : Fin p → n → ℝ) :
    ((NormedSpace.exp
        (dt • tildeH (L.map Complex.ofReal)
          (taylorForcingMatrix (fun j i ↦ (c j i : ℂ)))) *ᵥ
        Sum.elim (fun i ↦ (u₀ i : ℂ)) (lastBasisVec p)) ∘ Sum.inl) =
      fun i ↦
        ((NumericalAnalysis.extractBlockVec
          (NormedSpace.exp (dt • NumericalAnalysis.augmentedBlockMatrix (p := p) L) *ᵥ
            (NumericalAnalysis.stackBlockVec u₀ c : Fin (p + 1) × n → ℝ)) 0 i : ℝ) : ℂ) := by
  have hcplx := exp_tildeH_eq_extractBlockVec_augmentedBlockMatrix
    (L.map Complex.ofReal) dt (fun i ↦ (u₀ i : ℂ)) (fun j i ↦ (c j i : ℂ))
  have hreal := NumericalAnalysis.extractBlockVec_exp_smul_augmentedBlockMatrix_zero
    (𝕜 := ℝ) p dt L u₀ c
  rw [hcplx, NumericalAnalysis.extractBlockVec_exp_smul_augmentedBlockMatrix_zero, hreal]
  have hsmul_L : (dt : ℂ) • L.map Complex.ofReal = (dt • L).map Complex.ofReal := by
    ext i j; simp
  rw [hsmul_L, exp_map_ofReal]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Matrix.mulVec, dotProduct,
    Matrix.map_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [phiSeries_map_ofReal]
  simp

end AugmentedBridge

/-! ### Column-Order Separation Witness -/

section Witness

/-- Column-order separation witness ($p = 2$, $H = 0$, $t - t_0 = 1$): assembling $W$ in
left-to-right order $[c_0, c_1]$ instead of the reversed column order $[c_1, c_0]$ strictly
disagrees with the Duhamel integral whenever $c_0 \ne c_1$. -/
theorem tildeH_leftToRight_ne_duhamel {n : Type*} [Fintype n] [DecidableEq n]
    (u₀ : n → ℂ) {c₀ c₁ : n → ℂ} (hc : c₀ ≠ c₁) {t₀ t : ℝ} (ht : t - t₀ = 1) :
    ((NormedSpace.exp
        ((t - t₀) • tildeH (0 : Matrix n n ℂ)
          (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then c₀ i else c₁ i)) *ᵥ
        Sum.elim u₀ (lastBasisVec 2)) ∘ Sum.inl) ≠
      NormedSpace.exp ((t - t₀) • (0 : Matrix n n ℂ)) *ᵥ u₀ +
        ∫ τ in t₀..t,
          NormedSpace.exp ((t - τ) • (0 : Matrix n n ℂ)) *ᵥ
            (∑ j : Fin 2,
              ((τ - t₀) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • (![c₀, c₁] j)) := by
  let Wlr : Matrix n (Fin 2) ℂ := Matrix.of fun i (j : Fin 2) ↦ if j = 0 then c₀ i else c₁ i
  have hWlr : Wlr = taylorForcingMatrix ![c₁, c₀] := by
    ext i j
    fin_cases j <;> simp [Wlr]
  rw [show (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then c₀ i else c₁ i) = Wlr from rfl, hWlr,
    exp_tildeH_mulVec_eq_duhamel, duhamelComplexPolyForcing_eq, duhamelComplexPolyForcing_eq, ht]
  simp only [one_smul, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, one_pow,
    Matrix.cons_val_zero, Matrix.cons_val_one, NumericalAnalysis.phiSeries_apply_zero,
    Nat.factorial, Matrix.smul_mulVec, Matrix.one_mulVec]
  intro heq
  have hdiff : ((2 : ℚ)⁻¹ • c₀ + c₁) - (c₀ + (2 : ℚ)⁻¹ • c₁) = 0 := by
    have hsub := congrArg (fun v ↦ v - (NormedSpace.exp (0 : Matrix n n ℂ) *ᵥ u₀ +
      (c₀ + (2 : ℚ)⁻¹ • c₁))) heq
    simpa [sub_self, add_comm, add_left_comm, add_assoc] using hsub
  have hc_eq : c₀ = c₁ := by
    ext i
    have hi := congrFun hdiff i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Rat.smul_def,
      Rat.cast_inv, Rat.cast_ofNat] at hi
    linear_combination -2 * hi
  exact hc hc_eq

end Witness

end Papers.arxiv_2211_00084
