module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Alexander Gasnikov,
   and Martin Takáč, "Effects of momentum scaling for SGD", arXiv:2210.11869 (v1),
   https://arxiv.org/abs/2210.11869. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2210_11869.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Preconditioner Inexactness Bounds, Variance Penalty, and Self-Concordance

Formalization of the preconditioner inexactness relations, momentum scaling bounds, dual-norm
variance transition estimates, diagonal curvature-ratio bounds, and diagonal strong
self-concordance propagation from Section 2 (`short_sections/onestep.tex`) and Appendix B.1–B.4
(`short_sections/omitted_proofs.tex`) of Dmitry A. Pasechnyuk, Alexander Gasnikov, and Martin
Takáč, *"Effects of momentum scaling for SGD"* (`arXiv:2210.11869v1`).

## Main declarations

* `IsScaledHessianBounded`, `IsPrecondRelBounded`,
  `tightDelta`, `tightDeltaPlus`, `tightDeltaMinus`:
  inexactness predicates and tight spectral thresholds, with
  `isScaledHessianBounded_iff_forall_eigenvalue_mul_inv_le`,
  `tightDelta_le_iff`, `tightDeltaPlus_le_iff`, and
  `tightDeltaMinus_le_iff`.
* `isScaledHessianBounded_momentumPrecondStep_of_lt_one`,
  `isScaledHessianBounded_momentumPrecondStep`,
  `tightDelta_momentumPrecondStep_le`,
  `tightDelta_hessianMatrix_momentumPrecondStep_le`: scaled-Hessian inexactness
  bounds under `momentumPrecondStep` in symmetric positive-definite generality.
* `exists_variance_prop_index_shift_counterexample`,
  `precondDualNorm_momentumPrecondStep_sq_le_div`,
  `precondDualNorm_momentumPrecondStep_sq_le`,
  `precondDualNorm_momentumPrecondStep_sq_le_of_step_rel`: counterexample to the
  index-shifted variance inequality and both repaired positive-definite dual-norm bounds.
* `isPrecondRelBounded_momentumPrecondStep_diagonal`,
  `tightDeltaPlus_and_tightDeltaMinus_momentumPrecondStep_diagonal_le`,
  `max_tightDelta_momentumPrecondStep_isotropic_eq`,
  `precondDualNorm_momentumPrecondStep_sq_le_of_precondKappa`: diagonal
  curvature-ratio bounds, exact isotropic/one-dimensional identities, and variance corollary.
* `IsDiagStrongSelfConcordant`,
  `hessianDiag_loewnerLE_of_isDiagStrongSelfConcordant`,
  `exists_delta_concordance_prop_counterexample`,
  `loewnerLE_momentumPrecondStep_of_isDiagStrongSelfConcordant`,
  `tightDeltaPlus_momentumPrecondStep_le_of_isDiagStrongSelfConcordant`,
  `exists_anisotropic_inexactness_benchmark`: diagonal strong self-concordance,
  Rodomanov–Nesterov lemma, counterexample, repaired recurrence, and anisotropic `Fin 2` witness.

## Source correspondence

Formalizes Section 2 and Appendix B.1–B.4 of `arXiv:2210.11869v1`:

* `short_sections/onestep.tex` (lines 32, 39, 53): `IsScaledHessianBounded`,
  `isScaledHessianBounded_iff_forall_eigenvalue_mul_inv_le`,
  `IsPrecondRelBounded`, `tightDelta`, `tightDeltaPlus`,
  `tightDeltaMinus`.
* `short_sections/onestep.tex` (`\label{Delta}`, lines 56–61) &
  `short_sections/omitted_proofs.tex` (lines 1–25):
  `isScaledHessianBounded_momentumPrecondStep_of_lt_one`,
  `tightDelta_momentumPrecondStep_le_of_lt_one`,
  `posDef_and_loewnerLE_momentumPrecondStep_of_min_lt_one`,
  `isScaledHessianBounded_momentumPrecondStep`,
  `tightDelta_momentumPrecondStep_le`,
  `isScaledHessianBounded_hessianMatrix_momentumPrecondStep`,
  `tightDelta_hessianMatrix_momentumPrecondStep_le`.
* `short_sections/onestep.tex` (`\label{variance}`, lines 65–67) &
  `short_sections/omitted_proofs.tex` (lines 26–43):
  `exists_variance_prop_index_shift_counterexample`,
  `precondDualNorm_momentumPrecondStep_sq_le_div`,
  `precondDualNorm_momentumPrecondStep_sq_le`,
  `precondDualNorm_momentumPrecondStep_sq_le_of_step_rel`.
* `short_sections/onestep.tex` (`\label{delta_convex}`, lines 71–74) &
  `short_sections/omitted_proofs.tex` (lines 45–51, 74):
  `isPrecondRelBounded_momentumPrecondStep_diagonal`,
  `tightDeltaPlus_and_tightDeltaMinus_momentumPrecondStep_diagonal_le`,
  `max_tightDelta_momentumPrecondStep_isotropic_eq`,
  `tightDeltaPlus_momentumPrecondStep_isotropic_eq`,
  `tightDeltaMinus_momentumPrecondStep_isotropic_eq`,
  `max_tightDelta_momentumPrecondStep_fin_one_eq`,
  `precondDualNorm_momentumPrecondStep_sq_le_of_precondKappa`.
* `short_sections/onestep.tex` (`\label{delta_concordance}`, lines 75–81) &
  `short_sections/omitted_proofs.tex` (lines 52–68):
  `IsDiagStrongSelfConcordant`,
  `hessianDiag_loewnerLE_of_isDiagStrongSelfConcordant`,
  `exists_delta_concordance_prop_counterexample`,
  `loewnerLE_momentumPrecondStep_of_isDiagStrongSelfConcordant`,
  `tightDeltaPlus_momentumPrecondStep_le_of_isDiagStrongSelfConcordant`,
  `exists_anisotropic_inexactness_benchmark`.

## Formalization notes

Two statement discrepancies in `arXiv:2210.11869v1` are documented with verified counterexamples on
`EuclideanSpace ℝ (Fin 2)` and repaired theorems (see `Papers/arxiv_2210_11869/README.md`):

1. **Cross-step index shift in the dual-norm variance bound** (`short_sections/onestep.tex`,
lines 65–67; `short_sections/omitted_proofs.tex`, line 30): the printed
   bound uses $\delta_t^+$ (relating $P_t$ to $d_t$), whereas $P_{t+1}$ updates toward $d_{t+1}$;
   line 30 writes $P_t d_t^{-1}$ in place of $P_t d_{t+1}^{-1}$. When curvature drops across a
   step, $\|s\|_{P_{t+1}}^{*2}$ can exceed the $\delta_t^+$-based bound
   (`exists_variance_prop_index_shift_counterexample`). The proof holds verbatim when
   $\delta^+$ bounds $P_t$ relative to $d_{t+1}$
   (`precondDualNorm_momentumPrecondStep_sq_le`), or with $\beta_{t+1} /
   \delta_{t+1}^+$ in the denominator when expressed via $P_{t+1} \preccurlyeq
   (1 + \delta_{t+1}^+) d_{t+1}$
   (`precondDualNorm_momentumPrecondStep_sq_le_of_step_rel`).
2. **Step-norm conversion and constant term in the self-concordant recurrence**
   (`short_sections/onestep.tex`, lines 75–81;
   `short_sections/omitted_proofs.tex`, lines 64–66): bounding $\|x_{t+1} - x_t\|_{d_t}$ via
   $\|x_{t+1} - x_t\|_{P_t} = \eta_t \|g_t\|_{P_t}^*$ uses $(1 - \delta_t^-) d_t \preccurlyeq P_t$
   (yielding $1 / \sqrt{1 - \delta_t^-}$ rather than $\sqrt{1 + \delta_t^+}$), and expanding
   $(1 + \delta_t^+)(1 + r) - 1$ gives $\delta_t^+ + (1 + \delta_t^+) r$ without an extra $-1$.
   Even on $f(x) = \frac{1}{4} \|x\|^2$ (`N = 1`, `P_0 = I`), the printed bound is strictly below
   `tightDeltaPlus P₁ d₁` (`exists_delta_concordance_prop_counterexample`). Repaired
   bounds are proved in `loewnerLE_momentumPrecondStep_of_isDiagStrongSelfConcordant`
   and `tightDeltaPlus_momentumPrecondStep_le_of_isDiagStrongSelfConcordant`.
-/

@[expose] public section

open InnerProductSpace
open scoped Matrix

namespace Papers.arxiv_2210_11869

open Optimization

/-! ### Inexactness Predicates and Tight Spectral Thresholds -/

section InexactnessPredicates

variable {n : ℕ}

/-- **Scaled-Hessian Loewner upper bound** $H \preccurlyeq (1 + \Delta) P$ measuring the upper
spectral inexactness $\Delta$ of a preconditioner `P` relative to a curvature matrix `H`. -/
def IsScaledHessianBounded (H P : Matrix (Fin n) (Fin n) ℝ) (Δ : ℝ) : Prop :=
  LoewnerLE H ((1 + Δ) • P)

theorem isScaledHessianBounded_def (H P : Matrix (Fin n) (Fin n) ℝ) (Δ : ℝ) :
    IsScaledHessianBounded H P Δ = LoewnerLE H ((1 + Δ) • P) := rfl

@[simp, grind =]
theorem isScaledHessianBounded_iff {H P : Matrix (Fin n) (Fin n) ℝ} {Δ : ℝ} :
    IsScaledHessianBounded H P Δ ↔ LoewnerLE H ((1 + Δ) • P) := Iff.rfl

/-- Spectral equivalence between `IsScaledHessianBounded H P Δ` and the eigenvalue upper bound
$\mu \le 1 + \Delta$ on all real eigenvalues $\mu$ of $H P^{-1}$ when `H` is symmetric and `P` is
positive definite (`n ≠ 0`). -/
theorem isScaledHessianBounded_iff_forall_eigenvalue_mul_inv_le [NeZero n]
    {H P : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hP : P.PosDef) (Δ : ℝ) :
    IsScaledHessianBounded H P Δ ↔
      ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → (H * P⁻¹) *ᵥ v = μ • v → μ ≤ 1 + Δ := by
  rw [isScaledHessianBounded_iff]
  exact loewnerLE_smul_iff_forall_eigenvalue_mul_inv_le hH hP (1 + Δ)

/-- Monotonicity of `IsScaledHessianBounded H P Δ` in `Δ` when `P` is positive semidefinite. -/
theorem IsScaledHessianBounded.mono {H P : Matrix (Fin n) (Fin n) ℝ} {Δ₁ Δ₂ : ℝ}
    (h : IsScaledHessianBounded H P Δ₁) (hP : P.PosSemidef) (hle : Δ₁ ≤ Δ₂) :
    IsScaledHessianBounded H P Δ₂ := by
  rw [isScaledHessianBounded_iff] at h ⊢
  refine h.trans ?_
  rw [loewnerLE_iff, ← sub_smul, show (1 + Δ₂) - (1 + Δ₁) = Δ₂ - Δ₁ by ring]
  exact hP.smul (sub_nonneg.mpr hle)

/-- **Two-sided relative preconditioner bound**
$(1 - \delta^-) d \preccurlyeq P \preccurlyeq (1 + \delta^+) d$ relating `P` to `d`. -/
def IsPrecondRelBounded (P d : Matrix (Fin n) (Fin n) ℝ) (δ_minus δ_plus : ℝ) : Prop :=
  LoewnerLE ((1 - δ_minus) • d) P ∧ LoewnerLE P ((1 + δ_plus) • d)

theorem isPrecondRelBounded_def (P d : Matrix (Fin n) (Fin n) ℝ) (δ_minus δ_plus : ℝ) :
    IsPrecondRelBounded P d δ_minus δ_plus =
      (LoewnerLE ((1 - δ_minus) • d) P ∧ LoewnerLE P ((1 + δ_plus) • d)) := rfl

@[simp, grind =]
theorem isPrecondRelBounded_iff {P d : Matrix (Fin n) (Fin n) ℝ} {δ_minus δ_plus : ℝ} :
    IsPrecondRelBounded P d δ_minus δ_plus ↔
      LoewnerLE ((1 - δ_minus) • d) P ∧ LoewnerLE P ((1 + δ_plus) • d) := Iff.rfl

/-- Monotonicity of `IsPrecondRelBounded P d δ_minus δ_plus` when `d` is positive semidefinite. -/
theorem IsPrecondRelBounded.mono {P d : Matrix (Fin n) (Fin n) ℝ}
    {δ_m₁ δ_m₂ δ_p₁ δ_p₂ : ℝ} (h : IsPrecondRelBounded P d δ_m₁ δ_p₁) (hd : d.PosSemidef)
    (hm : δ_m₁ ≤ δ_m₂) (hp : δ_p₁ ≤ δ_p₂) :
    IsPrecondRelBounded P d δ_m₂ δ_p₂ := by
  rw [isPrecondRelBounded_iff] at h ⊢
  refine ⟨?_, IsScaledHessianBounded.mono h.2 hd hp⟩
  refine LoewnerLE.trans ?_ h.1
  rw [loewnerLE_iff, ← sub_smul, show (1 - δ_m₁) - (1 - δ_m₂) = δ_m₂ - δ_m₁ by ring]
  exact hd.smul (sub_nonneg.mpr hm)

/-- **Tight (minimal) upper spectral inexactness**
$\Delta_{\min}(H, P) = \inf \{ \Delta \in \mathbb{R} \mid H \preccurlyeq (1 + \Delta) P \}$. -/
noncomputable def tightDelta (H P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {Δ : ℝ | LoewnerLE H ((1 + Δ) • P)}

theorem tightDelta_def (H P : Matrix (Fin n) (Fin n) ℝ) :
    tightDelta H P = sInf {Δ : ℝ | LoewnerLE H ((1 + Δ) • P)} := rfl

/-- **Tight (minimal) relative upper preconditioner inexactness**
$\delta^+_{\min}(P, d) = \inf \{ \delta \in \mathbb{R} \mid P \preccurlyeq (1 + \delta) d \}$. -/
noncomputable def tightDeltaPlus (P d : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {δ : ℝ | LoewnerLE P ((1 + δ) • d)}

theorem tightDeltaPlus_def (P d : Matrix (Fin n) (Fin n) ℝ) :
    tightDeltaPlus P d = sInf {δ : ℝ | LoewnerLE P ((1 + δ) • d)} := rfl

/-- `tightDeltaPlus P d` coincides with `tightDelta P d`. -/
theorem tightDeltaPlus_eq_tightDelta (P d : Matrix (Fin n) (Fin n) ℝ) :
    tightDeltaPlus P d = tightDelta P d := rfl

/-- **Tight (minimal) relative lower preconditioner inexactness**
$\delta^-_{\min}(P, d) = \inf \{ \delta \in \mathbb{R} \mid (1 - \delta) d \preccurlyeq P \}$. -/
noncomputable def tightDeltaMinus (P d : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {δ : ℝ | LoewnerLE ((1 - δ) • d) P}

theorem tightDeltaMinus_def (P d : Matrix (Fin n) (Fin n) ℝ) :
    tightDeltaMinus P d = sInf {δ : ℝ | LoewnerLE ((1 - δ) • d) P} := rfl

private lemma loewnerLE_one_sub_iff_neg (P d : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    LoewnerLE ((1 - δ) • d) P ↔ LoewnerLE (-P) ((1 + (δ - 2)) • d) := by
  rw [loewnerLE_iff, loewnerLE_iff]
  convert Iff.rfl using 2
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

end InexactnessPredicates

section TightThresholds

variable {n : ℕ} [NeZero n]

private lemma bddBelow_and_nonempty_upperSet {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) :
    BddBelow {δ : ℝ | LoewnerLE A ((1 + δ) • B)} ∧
      {δ : ℝ | LoewnerLE A ((1 + δ) • B)}.Nonempty := by
  have hB_symm : B.IsSymm := hB.isHermitian.isSymm
  refine ⟨?_, ?_⟩
  · let v₀ : Fin n → ℝ := Pi.single 0 1
    have hv₀ : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congr_fun h0 0
    have hq₀ : 0 < dotProduct v₀ (B *ᵥ v₀) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv₀
    refine ⟨dotProduct v₀ (A *ᵥ v₀) / dotProduct v₀ (B *ᵥ v₀) - 1, fun δ hδ ↦ ?_⟩
    have hle := (loewnerLE_iff_dotProduct_mulVec_le hA (hB_symm.smul (1 + δ))).mp hδ v₀
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hle
    linarith [(div_le_iff₀ hq₀).mpr hle]
  · let M : ℝ := max hA.maxEigenvalue 0
    let μ : ℝ := hB_symm.minEigenvalue
    have hμ : 0 < μ := by
      obtain ⟨v, hv1, heig⟩ := hB_symm.exists_unit_eigenvector_minEigenvalue
      have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
      have hpos : 0 < dotProduct v (B *ᵥ v) := by
        simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv0
      rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos
    refine ⟨M / μ - 1, ?_⟩
    rw [Set.mem_ofPred_eq,
      loewnerLE_iff_dotProduct_mulVec_le hA (hB_symm.smul (1 + (M / μ - 1)))]
    intro v
    have hv2 : 0 ≤ dotProduct v v := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg v
    calc dotProduct v (A *ᵥ v)
        ≤ hA.maxEigenvalue * dotProduct v v := hA.dotProduct_mulVec_le_maxEigenvalue_mul v
      _ ≤ M * dotProduct v v := mul_le_mul_of_nonneg_right (le_max_left _ _) hv2
      _ = (M / μ) * (μ * dotProduct v v) := by field_simp [hμ.ne']
      _ ≤ (M / μ) * dotProduct v (B *ᵥ v) :=
          mul_le_mul_of_nonneg_left (hB_symm.minEigenvalue_mul_dotProduct_le v)
            (div_nonneg (le_max_right _ _) hμ.le)
      _ = dotProduct v (((1 + (M / μ - 1)) • B) *ᵥ v) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- Attainment of `tightDelta`: when `H` is symmetric and `P` is positive definite
(`n ≠ 0`), `IsScaledHessianBounded H P (tightDelta H P)` holds. -/
theorem isScaledHessianBounded_tightDelta {H P : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hP : P.PosDef) :
    IsScaledHessianBounded H P (tightDelta H P) := by
  have ⟨_, hne⟩ := bddBelow_and_nonempty_upperSet hH hP
  have hP_symm : P.IsSymm := hP.isHermitian.isSymm
  rw [isScaledHessianBounded_iff,
    loewnerLE_iff_dotProduct_mulVec_le hH (hP_symm.smul (1 + tightDelta H P))]
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · have hq : 0 < dotProduct v (P *ᵥ v) := by
      simpa only [star_trivial] using hP.dotProduct_mulVec_pos hv
    have hle_inf : dotProduct v (H *ᵥ v) / dotProduct v (P *ᵥ v) - 1 ≤ tightDelta H P := by
      rw [tightDelta_def]
      refine le_csInf hne fun Δ hΔ ↦ ?_
      have hle := (loewnerLE_iff_dotProduct_mulVec_le hH (hP_symm.smul (1 + Δ))).mp hΔ v
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hle
      linarith [(div_le_iff₀ hq).mpr hle]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact (div_le_iff₀ hq).mp (by linarith)

/-- Galois characterization of `tightDelta`: for symmetric `H` and positive-definite
`P` (`n ≠ 0`), `tightDelta H P ≤ Δ` if and only if `IsScaledHessianBounded H P Δ`. -/
theorem tightDelta_le_iff {H P : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hP : P.PosDef) {Δ : ℝ} :
    tightDelta H P ≤ Δ ↔ IsScaledHessianBounded H P Δ :=
  ⟨fun hle ↦ (isScaledHessianBounded_tightDelta hH hP).mono hP.posSemidef hle,
    fun hΔ ↦ csInf_le (bddBelow_and_nonempty_upperSet hH hP).1 hΔ⟩

/-- Attainment of `tightDeltaPlus`: for symmetric `P` and positive-definite `d`
(`n ≠ 0`), `LoewnerLE P ((1 + tightDeltaPlus P d) • d)`. -/
theorem loewnerLE_tightDeltaPlus {P d : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hd : d.PosDef) :
    LoewnerLE P ((1 + tightDeltaPlus P d) • d) := by
  rw [tightDeltaPlus_eq_tightDelta, ← isScaledHessianBounded_iff]
  exact isScaledHessianBounded_tightDelta hP hd

/-- Galois characterization of `tightDeltaPlus`: for symmetric `P` and
positive-definite `d` (`n ≠ 0`), `tightDeltaPlus P d ≤ δ ↔ LoewnerLE P ((1 + δ) • d)`. -/
theorem tightDeltaPlus_le_iff {P d : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hd : d.PosDef) {δ : ℝ} :
    tightDeltaPlus P d ≤ δ ↔ LoewnerLE P ((1 + δ) • d) := by
  rw [tightDeltaPlus_eq_tightDelta, ← isScaledHessianBounded_iff]
  exact tightDelta_le_iff hP hd

private lemma tightDeltaMinus_eq_tightDelta_neg_add_two {P d : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hd : d.PosDef) :
    tightDeltaMinus P d = tightDelta (-P) d + 2 := by
  have hneg : (-P).IsSymm := hP.neg
  have ⟨hbdd, hne⟩ := bddBelow_and_nonempty_upperSet hneg hd
  rw [tightDeltaMinus_def, tightDelta_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀⟩ := hne
    have hbdd_m : BddBelow {δ : ℝ | LoewnerLE ((1 - δ) • d) P} := by
      refine ⟨sInf {Δ : ℝ | LoewnerLE (-P) ((1 + Δ) • d)} + 2, fun δ hδ ↦ ?_⟩
      have hmem : δ - 2 ∈ {Δ : ℝ | LoewnerLE (-P) ((1 + Δ) • d)} :=
        (loewnerLE_one_sub_iff_neg P d δ).mp hδ
      linarith [csInf_le hbdd hmem]
    have hmem_inf : tightDelta (-P) d + 2 ∈ {δ : ℝ | LoewnerLE ((1 - δ) • d) P} := by
      rw [Set.mem_ofPred_eq, loewnerLE_one_sub_iff_neg, add_sub_cancel_right]
      exact isScaledHessianBounded_tightDelta hneg hd
    exact csInf_le hbdd_m hmem_inf
  · have hne_m : {δ : ℝ | LoewnerLE ((1 - δ) • d) P}.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨x₀ + 2, ?_⟩
      rw [Set.mem_ofPred_eq, loewnerLE_one_sub_iff_neg, add_sub_cancel_right]
      exact hx₀
    refine le_csInf hne_m fun δ hδ ↦ ?_
    have hmem : δ - 2 ∈ {Δ : ℝ | LoewnerLE (-P) ((1 + Δ) • d)} :=
      (loewnerLE_one_sub_iff_neg P d δ).mp hδ
    linarith [csInf_le hbdd hmem]

/-- Attainment of `tightDeltaMinus`: for symmetric `P` and positive-definite `d`
(`n ≠ 0`), `LoewnerLE ((1 - tightDeltaMinus P d) • d) P`. -/
theorem loewnerLE_tightDeltaMinus {P d : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hd : d.PosDef) :
    LoewnerLE ((1 - tightDeltaMinus P d) • d) P := by
  rw [loewnerLE_one_sub_iff_neg, tightDeltaMinus_eq_tightDelta_neg_add_two hP hd,
    add_sub_cancel_right]
  exact isScaledHessianBounded_tightDelta hP.neg hd

/-- Galois characterization of `tightDeltaMinus`: for symmetric `P` and
positive-definite `d` (`n ≠ 0`), `tightDeltaMinus P d ≤ δ ↔ LoewnerLE ((1 - δ) • d) P`. -/
theorem tightDeltaMinus_le_iff {P d : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hd : d.PosDef) {δ : ℝ} :
    tightDeltaMinus P d ≤ δ ↔ LoewnerLE ((1 - δ) • d) P := by
  rw [tightDeltaMinus_eq_tightDelta_neg_add_two hP hd, loewnerLE_one_sub_iff_neg,
    ← isScaledHessianBounded_iff, ← tightDelta_le_iff hP.neg hd]
  constructor <;> intro h <;> linarith

/-- Tight two-sided relative preconditioner bound: for symmetric `P` and positive-definite `d`
(`n ≠ 0`), `IsPrecondRelBounded P d (tightDeltaMinus P d) (tightDeltaPlus P d)`. -/
theorem isPrecondRelBounded_tightDeltaMinus_tightDeltaPlus {P d : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hd : d.PosDef) :
    IsPrecondRelBounded P d (tightDeltaMinus P d) (tightDeltaPlus P d) :=
  ⟨loewnerLE_tightDeltaMinus hP hd, loewnerLE_tightDeltaPlus hP hd⟩

/-- Diagonal formula for `tightDeltaPlus`: when `q` has strictly positive entries,
`tightDeltaPlus (Matrix.diagonal p) (Matrix.diagonal q) = max_i (p i / q i - 1)`. -/
theorem tightDeltaPlus_diagonal {p q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    tightDeltaPlus (Matrix.diagonal p) (Matrix.diagonal q) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ p i / q i - 1 := by
  have hP : (Matrix.diagonal p).IsSymm := Matrix.isSymm_diagonal p
  have hd : (Matrix.diagonal q).PosDef := Matrix.posDef_diagonal_iff.mpr hq
  refine le_antisymm ?_ ?_
  · rw [tightDeltaPlus_le_iff hP hd, ← Matrix.diagonal_smul, loewnerLE_diagonal_iff]
    intro i
    have hle := Finset.le_sup' (fun j ↦ p j / q j - 1) (Finset.mem_univ i)
    simpa only [Pi.smul_apply, smul_eq_mul] using (div_le_iff₀ (hq i)).mp (by linarith)
  · rw [Finset.sup'_le_iff]
    intro i _
    have hloew := loewnerLE_tightDeltaPlus hP hd
    rw [← Matrix.diagonal_smul, loewnerLE_diagonal_iff] at hloew
    have hi : p i ≤ (1 + tightDeltaPlus (Matrix.diagonal p) (Matrix.diagonal q)) * q i := hloew i
    linarith [(div_le_iff₀ (hq i)).mpr hi]

/-- Diagonal formula for `tightDeltaMinus`: when `q` has strictly positive entries,
`tightDeltaMinus (Matrix.diagonal p) (Matrix.diagonal q) = max_i (1 - p i / q i)`. -/
theorem tightDeltaMinus_diagonal {p q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    tightDeltaMinus (Matrix.diagonal p) (Matrix.diagonal q) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ 1 - p i / q i := by
  have hP : (Matrix.diagonal p).IsSymm := Matrix.isSymm_diagonal p
  have hd : (Matrix.diagonal q).PosDef := Matrix.posDef_diagonal_iff.mpr hq
  refine le_antisymm ?_ ?_
  · rw [tightDeltaMinus_le_iff hP hd, ← Matrix.diagonal_smul, loewnerLE_diagonal_iff]
    intro i
    have hle := Finset.le_sup' (fun j ↦ 1 - p j / q j) (Finset.mem_univ i)
    simpa only [Pi.smul_apply, smul_eq_mul] using (le_div_iff₀ (hq i)).mp (by linarith)
  · rw [Finset.sup'_le_iff]
    intro i _
    have hloew := loewnerLE_tightDeltaMinus hP hd
    rw [← Matrix.diagonal_smul, loewnerLE_diagonal_iff] at hloew
    have hi : (1 - tightDeltaMinus (Matrix.diagonal p) (Matrix.diagonal q)) * q i ≤ p i := hloew i
    linarith [(le_div_iff₀ (hq i)).mpr hi]

end TightThresholds

/-! ### Scaled-Hessian Inexactness Propagation under Momentum Preconditioning -/

section ScaledHessianBound

variable {n : ℕ}

/-- Lower Loewner bound `(1 - β) d ≼ momentumPrecondStep β P_prev d` whenever `0 ≤ β` and `P_prev`
is positive semidefinite. -/
theorem loewnerLE_momentumPrecondStep_of_posSemidef {β : ℝ} (hβ0 : 0 ≤ β)
    {P_prev : Matrix (Fin n) (Fin n) ℝ} (hP_prev : P_prev.PosSemidef)
    (d : Matrix (Fin n) (Fin n) ℝ) :
    LoewnerLE ((1 - β) • d) (momentumPrecondStep β P_prev d) := by
  rw [loewnerLE_iff, momentumPrecondStep_def, add_sub_cancel_right]
  exact hP_prev.smul hβ0

/-- Intermediate scaled-Hessian bound neglecting the Woodbury correction term: if `0 ≤ β < 1`,
`P_prev` is positive semidefinite, `0 ≤ 1 + σ`, and `LoewnerLE H ((1 + σ) • d)`, then
`IsScaledHessianBounded H (momentumPrecondStep β P_prev d) ((1 + σ) / (1 - β) - 1)`. -/
theorem isScaledHessianBounded_momentumPrecondStep_of_lt_one {β σ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {H P_prev d : Matrix (Fin n) (Fin n) ℝ}
    (hP_prev : P_prev.PosSemidef) (hσ : 0 ≤ 1 + σ) (hH_d : LoewnerLE H ((1 + σ) • d)) :
    IsScaledHessianBounded H (momentumPrecondStep β P_prev d) ((1 + σ) / (1 - β) - 1) := by
  have hc : 0 < 1 - β := sub_pos.mpr hβ1
  have hlo := (loewnerLE_momentumPrecondStep_of_posSemidef hβ0 hP_prev d).smul
    (div_nonneg hσ hc.le)
  rw [smul_smul, div_mul_cancel₀ _ hc.ne'] at hlo
  rw [isScaledHessianBounded_iff, show 1 + ((1 + σ) / (1 - β) - 1) = (1 + σ) / (1 - β) by ring]
  exact hH_d.trans hlo

/-- Tight spectral form of the intermediate scaled-Hessian bound when `0 ≤ β < 1`, `P_prev` is
positive semidefinite, `d` is positive definite, and `H` is symmetric (`n ≠ 0`). -/
theorem tightDelta_momentumPrecondStep_le_of_lt_one [NeZero n] {β σ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {H P_prev d : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hP_prev : P_prev.PosSemidef) (hd : d.PosDef)
    (hσ : 0 ≤ 1 + σ) (hH_d : LoewnerLE H ((1 + σ) • d)) :
    tightDelta H (momentumPrecondStep β P_prev d) ≤ (1 + σ) / (1 - β) - 1 := by
  rw [tightDelta_le_iff hH (posDef_momentumPrecondStep_of_lt_one hβ0 hβ1 hP_prev hd)]
  exact isScaledHessianBounded_momentumPrecondStep_of_lt_one hβ0 hβ1 hP_prev hσ hH_d

/-- Positive definiteness and unified lower Loewner bound for `P := momentumPrecondStep β P_prev d`
under `0 ≤ β`, `P_prev.PosSemidef`, `d.PosDef`, `LoewnerLE ((1 - δ_minus) • d) P`, and
`min δ_minus β < 1`. -/
theorem posDef_and_loewnerLE_momentumPrecondStep_of_min_lt_one {β δ_minus : ℝ}
    (hβ0 : 0 ≤ β) (hmin : min δ_minus β < 1) {P_prev d : Matrix (Fin n) (Fin n) ℝ}
    (hP_prev : P_prev.PosSemidef) (hd : d.PosDef)
    (hδ : LoewnerLE ((1 - δ_minus) • d) (momentumPrecondStep β P_prev d)) :
    (momentumPrecondStep β P_prev d).PosDef ∧
      LoewnerLE ((1 - min δ_minus β) • d) (momentumPrecondStep β P_prev d) := by
  have hlo : LoewnerLE ((1 - min δ_minus β) • d) (momentumPrecondStep β P_prev d) := by
    rcases le_total δ_minus β with hle | hle
    · rwa [min_eq_left hle]
    · rw [min_eq_right hle]
      exact loewnerLE_momentumPrecondStep_of_posSemidef hβ0 hP_prev d
  have hc : 0 < 1 - min δ_minus β := sub_pos.mpr hmin
  have hpd : ((momentumPrecondStep β P_prev d - (1 - min δ_minus β) • d) +
      (1 - min δ_minus β) • d).PosDef :=
    Matrix.PosDef.posSemidef_add (loewnerLE_iff.mp hlo) (hd.smul hc)
  rw [sub_add_cancel] at hpd
  exact ⟨hpd, hlo⟩

/-- **Scaled-Hessian inexactness bound under momentum preconditioning**: for `0 ≤ β`,
positive-semidefinite `P_prev`, positive-definite `d`, `0 ≤ 1 + σ`,
`LoewnerLE H ((1 + σ) • d)`, and
`LoewnerLE ((1 - δ_minus) • d) (momentumPrecondStep β P_prev d)` with `min δ_minus β < 1`,
`IsScaledHessianBounded H (momentumPrecondStep β P_prev d) ((1 + σ) / (1 - min δ_minus β) - 1)`. -/
theorem isScaledHessianBounded_momentumPrecondStep {β δ_minus σ : ℝ}
    (hβ0 : 0 ≤ β) (hmin : min δ_minus β < 1) {H P_prev d : Matrix (Fin n) (Fin n) ℝ}
    (hP_prev : P_prev.PosSemidef) (hd : d.PosDef)
    (hδ : LoewnerLE ((1 - δ_minus) • d) (momentumPrecondStep β P_prev d))
    (hσ : 0 ≤ 1 + σ) (hH_d : LoewnerLE H ((1 + σ) • d)) :
    IsScaledHessianBounded H (momentumPrecondStep β P_prev d)
      ((1 + σ) / (1 - min δ_minus β) - 1) := by
  have hc : 0 < 1 - min δ_minus β := sub_pos.mpr hmin
  have ⟨_, hlo⟩ := posDef_and_loewnerLE_momentumPrecondStep_of_min_lt_one hβ0 hmin hP_prev hd hδ
  have hscaled := hlo.smul (div_nonneg hσ hc.le)
  rw [smul_smul, div_mul_cancel₀ _ hc.ne'] at hscaled
  rw [isScaledHessianBounded_iff,
    show 1 + ((1 + σ) / (1 - min δ_minus β) - 1) = (1 + σ) / (1 - min δ_minus β) by ring]
  exact hH_d.trans hscaled

/-- Tight spectral form of the momentum-preconditioned scaled-Hessian bound: for `n ≠ 0` and
symmetric `H`, `tightDelta H (momentumPrecondStep β P_prev d) ≤ (1 + σ) / (1 - min δ_minus β) - 1`.
-/
theorem tightDelta_momentumPrecondStep_le [NeZero n] {β δ_minus σ : ℝ}
    (hβ0 : 0 ≤ β) (hmin : min δ_minus β < 1) {H P_prev d : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hP_prev : P_prev.PosSemidef) (hd : d.PosDef)
    (hδ : LoewnerLE ((1 - δ_minus) • d) (momentumPrecondStep β P_prev d))
    (hσ : 0 ≤ 1 + σ) (hH_d : LoewnerLE H ((1 + σ) • d)) :
    tightDelta H (momentumPrecondStep β P_prev d) ≤
      (1 + σ) / (1 - min δ_minus β) - 1 := by
  have ⟨hP_pd, _⟩ := posDef_and_loewnerLE_momentumPrecondStep_of_min_lt_one hβ0 hmin hP_prev hd hδ
  rw [tightDelta_le_iff hH hP_pd]
  exact isScaledHessianBounded_momentumPrecondStep hβ0 hmin hP_prev hd hδ hσ hH_d

/-- Specialization of `isScaledHessianBounded_momentumPrecondStep` to the coordinate
Hessian `hessianMatrix f x_t`. -/
theorem isScaledHessianBounded_hessianMatrix_momentumPrecondStep
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x_t : EuclideanSpace ℝ (Fin n)} {β δ_minus σ : ℝ}
    (hβ0 : 0 ≤ β) (hmin : min δ_minus β < 1) {P_prev d : Matrix (Fin n) (Fin n) ℝ}
    (hP_prev : P_prev.PosSemidef) (hd : d.PosDef)
    (hδ : LoewnerLE ((1 - δ_minus) • d) (momentumPrecondStep β P_prev d))
    (hσ : 0 ≤ 1 + σ) (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • d)) :
    IsScaledHessianBounded (hessianMatrix f x_t) (momentumPrecondStep β P_prev d)
      ((1 + σ) / (1 - min δ_minus β) - 1) :=
  isScaledHessianBounded_momentumPrecondStep hβ0 hmin hP_prev hd hδ hσ hH_d

/-- Specialization of `tightDelta_momentumPrecondStep_le` to `hessianMatrix f x_t`
when `f` is $C^2$ at `x_t` (`n ≠ 0`). -/
theorem tightDelta_hessianMatrix_momentumPrecondStep_le [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x_t : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x_t) {β δ_minus σ : ℝ}
    (hβ0 : 0 ≤ β) (hmin : min δ_minus β < 1) {P_prev d : Matrix (Fin n) (Fin n) ℝ}
    (hP_prev : P_prev.PosSemidef) (hd : d.PosDef)
    (hδ : LoewnerLE ((1 - δ_minus) • d) (momentumPrecondStep β P_prev d))
    (hσ : 0 ≤ 1 + σ) (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • d)) :
    tightDelta (hessianMatrix f x_t) (momentumPrecondStep β P_prev d) ≤
      (1 + σ) / (1 - min δ_minus β) - 1 :=
  tightDelta_momentumPrecondStep_le hβ0 hmin (isSymm_hessianMatrix hf) hP_prev hd hδ hσ hH_d

end ScaledHessianBound

/-! ### Planar Calculus Infrastructure for Concrete `Fin 2` Models -/

section PlanarCalculus

private noncomputable def planarCoord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma planarCoord_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoord i x = x.ofLp i := by
  simp [planarCoord, EuclideanSpace.inner_single_left]

private noncomputable def planarModel (φ₀ φ₁ : ℝ → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  φ₀ (x.ofLp 0) + φ₁ (x.ofLp 1) + c * x.ofLp 0 * x.ofLp 1

private lemma contDiff_and_derivatives_planarModel {φ₀ φ₀' φ₀'' φ₁ φ₁' φ₁'' : ℝ → ℝ}
    (hφ₀ : ContDiff ℝ ⊤ φ₀) (hφ₁ : ContDiff ℝ ⊤ φ₁)
    (hd₀ : ∀ t, HasDerivAt φ₀ (φ₀' t) t) (hdd₀ : ∀ t, HasDerivAt φ₀' (φ₀'' t) t)
    (hd₁ : ∀ t, HasDerivAt φ₁ (φ₁' t) t) (hdd₁ : ∀ t, HasDerivAt φ₁' (φ₁'' t) t) (c : ℝ) :
    ContDiff ℝ ⊤ (planarModel φ₀ φ₁ c) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        gradient (planarModel φ₀ φ₁ c) x =
          (φ₀' (x.ofLp 0) + c * x.ofLp 1) • EuclideanSpace.single 0 (1 : ℝ) +
            (φ₁' (x.ofLp 1) + c * x.ofLp 0) • EuclideanSpace.single 1 (1 : ℝ)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        hessianMatrix (planarModel φ₀ φ₁ c) x =
          Matrix.of fun i j ↦
            if i = 0 then if j = 0 then φ₀'' (x.ofLp 0) else c
            else if j = 0 then c else φ₁'' (x.ofLp 1)) := by
  have heq : planarModel φ₀ φ₁ c = fun x ↦
      (φ₀ ∘ planarCoord 0) x + (φ₁ ∘ planarCoord 1) x +
        (c * planarCoord 0 x) * planarCoord 1 x := by
    ext x
    simp [planarModel, planarCoord_apply]
  have hcd : ContDiff ℝ ⊤ (planarModel φ₀ φ₁ c) := by
    rw [heq]
    exact ((hφ₀.comp (planarCoord 0).contDiff).add (hφ₁.comp (planarCoord 1).contDiff)).add
      ((contDiff_const.mul (planarCoord 0).contDiff).mul (planarCoord 1).contDiff)
  have hfderiv1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (planarModel φ₀ φ₁ c)
        ((φ₀' (x.ofLp 0) + c * x.ofLp 1) • planarCoord 0 +
          (φ₁' (x.ofLp 1) + c * x.ofLp 0) • planarCoord 1) x := fun x ↦ by
    rw [heq]
    have ht₀ : HasFDerivAt (φ₀ ∘ planarCoord 0) (φ₀' (planarCoord 0 x) • planarCoord 0) x :=
      (hd₀ (planarCoord 0 x)).comp_hasFDerivAt x (planarCoord 0).hasFDerivAt
    have ht₁ : HasFDerivAt (φ₁ ∘ planarCoord 1) (φ₁' (planarCoord 1 x) • planarCoord 1) x :=
      (hd₁ (planarCoord 1 x)).comp_hasFDerivAt x (planarCoord 1).hasFDerivAt
    have hbil := ((planarCoord 0).hasFDerivAt.const_mul c).mul (planarCoord 1).hasFDerivAt (x := x)
    convert (ht₀.add ht₁).add hbil using 1
    ext v
    simp only [add_apply, smul_apply, planarCoord_apply, smul_eq_mul]
    ring
  have hfderiv_eq : fderiv ℝ (planarModel φ₀ φ₁ c) = fun x ↦
      ((φ₀' ∘ planarCoord 0) x + c * planarCoord 1 x) • planarCoord 0 +
        ((φ₁' ∘ planarCoord 1) x + c * planarCoord 0 x) • planarCoord 1 := by
    ext x v
    rw [(hfderiv1 x).fderiv]
    simp [planarCoord_apply]
  refine ⟨hcd, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, (hfderiv1 x).fderiv, map_add, map_smul, map_smul]
    ext v
    simp [planarCoord]
  · ext i j
    rw [hessianMatrix_apply, iteratedFDeriv_two_apply, Matrix.of_apply]
    have hc₀ : HasFDerivAt (fun y ↦ (φ₀' ∘ planarCoord 0) y + c * planarCoord 1 y)
        (φ₀'' (planarCoord 0 x) • planarCoord 0 + c • planarCoord 1) x :=
      ((hdd₀ (planarCoord 0 x)).comp_hasFDerivAt x (planarCoord 0).hasFDerivAt).add
        ((planarCoord 1).hasFDerivAt.const_mul c)
    have hc₁ : HasFDerivAt (fun y ↦ (φ₁' ∘ planarCoord 1) y + c * planarCoord 0 y)
        (φ₁'' (planarCoord 1 x) • planarCoord 1 + c • planarCoord 0) x :=
      ((hdd₁ (planarCoord 1 x)).comp_hasFDerivAt x (planarCoord 1).hasFDerivAt).add
        ((planarCoord 0).hasFDerivAt.const_mul c)
    have hfd2 : HasFDerivAt (fderiv ℝ (planarModel φ₀ φ₁ c))
        ((φ₀'' (planarCoord 0 x) • planarCoord 0 + c • planarCoord 1).smulRight (planarCoord 0) +
          (φ₁'' (planarCoord 1 x) • planarCoord 1 + c • planarCoord 0).smulRight (planarCoord 1))
        x := by
      rw [hfderiv_eq]
      exact (hc₀.smul_const (planarCoord 0)).add (hc₁.smul_const (planarCoord 1))
    rw [hfd2.fderiv]
    fin_cases i <;> fin_cases j <;>
      simp [planarCoord, EuclideanSpace.inner_single_left]

private lemma hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
  simpa only [mul_one] using hid.const_mul c

private lemma hasDerivAt_sq (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
  convert hid.mul hid using 1
  · ext u; simp [sq]
  · ring

private lemma precondDualNorm_diagonal_sq {k : ℕ} {p : Fin k → ℝ} (hp : ∀ i, 0 < p i)
    (s : EuclideanSpace ℝ (Fin k)) :
    precondDualNorm (Matrix.diagonal p) s ^ 2 = ∑ i : Fin k, (s.ofLp i) ^ 2 / p i := by
  have hP : (Matrix.diagonal p).PosDef := Matrix.posDef_diagonal_iff.mpr hp
  have hinv : (Matrix.diagonal p)⁻¹ = Matrix.diagonal (fun i ↦ (p i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 1
    exact congr_arg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hp i).ne')
  rw [sq_precondDualNorm hP, precondQuad_def, hinv]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end PlanarCalculus

/-! ### Dual-Norm Variance Transition Penalty: Counterexample and Repaired Bounds -/

section VariancePenalty

/-- **Counterexample to the index-shifted variance inequality**: on `EuclideanSpace ℝ (Fin 2)`,
there exist a $C^\infty$ strongly convex objective `f` whose Hessian is everywhere diagonal and
positive definite (`hessianMatrix f x = hessianDiag f x`), initial iterate `x₀ = 0`, canonical
initial preconditioner `P₀ = 1`, exact gradient `g₀ = gradient f x₀`, step size `η₀ > 0`, momentum
weight `β₁ = 1 / 2 ∈ (0, 1)`, and vector `s` such that `P₀` and `d₀ = hessianDiag f x₀` satisfy
`IsPrecondRelBounded P₀ d₀ 0 δ₀_plus` with `δ₀_plus = tightDeltaPlus P₀ d₀ > 0`, while the updated
preconditioner `P₁ = momentumPrecondStep β₁ P₀ (hessianDiag f (scaledSgdStep x₀ η₀ P₀ g₀))`
violates
`precondDualNorm P₁ s ^ 2 ≤ (1 + (1 - β₁) / (1 / δ₀_plus + β₁)) * precondDualNorm P₀ s ^ 2`. -/
theorem exists_variance_prop_index_shift_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (η₀ β₁ : ℝ) (s : EuclideanSpace ℝ (Fin 2)),
      let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let x₁ := scaledSgdStep x₀ η₀ P₀ (gradient f x₀)
      let P₁ := momentumPrecondStep β₁ P₀ (hessianDiag f x₁)
      let δ₀_plus := tightDeltaPlus P₀ (hessianDiag f x₀)
      ContDiff ℝ ⊤ f ∧
      StrongConvexOn Set.univ (1 / 100) f ∧
      (∀ x, hessianMatrix f x = hessianDiag f x ∧ (hessianMatrix f x).PosDef) ∧
      0 < η₀ ∧
      β₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < δ₀_plus ∧
      IsPrecondRelBounded P₀ (hessianDiag f x₀) 0 δ₀_plus ∧
      (1 + (1 - β₁) / (1 / δ₀_plus + β₁)) * precondDualNorm P₀ s ^ 2 <
        precondDualNorm P₁ s ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ (1 / 200 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * Real.exp t
  let φ' : ℝ → ℝ := fun t ↦ (1 / 100 : ℝ) * t + (1 / 2 : ℝ) * Real.exp t
  let φ'' : ℝ → ℝ := fun t ↦ (1 / 100 : ℝ) + (1 / 2 : ℝ) * Real.exp t
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (1 / 200 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * (Real.exp (x.ofLp 0) + Real.exp (x.ofLp 1))
  have hf_eq : f = planarModel φ φ 0 := by
    ext x
    simp only [f, planarModel, φ, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul Real.contDiff_exp)
  have hdφ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    convert ((hasDerivAt_sq t).const_mul (1 / 200 : ℝ)).add
      ((Real.hasDerivAt_exp t).const_mul (1 / 2 : ℝ)) using 1
    dsimp only [φ']
    ring
  have hddφ : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦
    (hasDerivAt_const_mul_id (1 / 100 : ℝ) t).add
      ((Real.hasDerivAt_exp t).const_mul (1 / 2 : ℝ))
  obtain ⟨hcd_pm, hgrad_pm, hhess_pm⟩ :=
    contDiff_and_derivatives_planarModel hφ_cd hφ_cd hdφ hddφ hdφ hddφ 0
  have hhess_diag : ∀ x, hessianMatrix f x = Matrix.diagonal fun i : Fin 2 ↦ φ'' (x.ofLp i) := by
    intro x; rw [hf_eq, hhess_pm x]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hd_eq : ∀ x, hessianDiag f x = Matrix.diagonal fun i : Fin 2 ↦ φ'' (x.ofLp i) := by
    intro x; rw [hessianDiag_def, hhess_diag x]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hP0 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal fun _ ↦ (1 : ℝ) :=
    Matrix.diagonal_one.symm
  have hd0 : hessianDiag f 0 = Matrix.diagonal fun _ : Fin 2 ↦ (51 / 100 : ℝ) := by
    rw [hd_eq 0]; congr 1; ext i; simp [φ'']; norm_num
  have hδ0 : tightDeltaPlus (1 : Matrix (Fin 2) (Fin 2) ℝ) (hessianDiag f 0) = 49 / 51 := by
    rw [hP0, hd0, tightDeltaPlus_diagonal (fun _ ↦ by norm_num), Finset.sup'_const]; norm_num
  refine ⟨f, 0, 20, 1 / 2, EuclideanSpace.single 0 1, hf_eq ▸ hcd_pm, ?_, ?_,
    by norm_num, ⟨by norm_num, by norm_num⟩, by linarith, ?_, ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hsub : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - (1 / 100 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun x ↦ (1 / 2 : ℝ) • (Real.exp (planarCoord 0 x) + Real.exp (planarCoord 1 x)) := by
      ext x; simp only [f, planarCoord_apply, smul_eq_mul]; ring
    rw [hsub]
    exact ((convexOn_exp.comp_linearMap (planarCoord 0).toLinearMap).add
      (convexOn_exp.comp_linearMap (planarCoord 1).toLinearMap)).smul (by norm_num)
  · intro x
    rw [hhess_diag x, hd_eq x]
    exact ⟨rfl, Matrix.posDef_diagonal_iff.mpr fun i ↦ by dsimp only [φ'']; positivity⟩
  · rw [isPrecondRelBounded_iff, hδ0, hP0, hd0, sub_zero, one_smul, ← Matrix.diagonal_smul,
      loewnerLE_diagonal_iff, loewnerLE_diagonal_iff]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · let x₁ : EuclideanSpace ℝ (Fin 2) := scaledSgdStep 0 20 1 (gradient f 0)
    have hx₁_0 : x₁.ofLp 0 = -10 := by
      simp only [x₁, scaledSgdStep_def, inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp, zero_sub,
        WithLp.ofLp_neg, WithLp.ofLp_smul, hf_eq, hgrad_pm 0]
      simp [φ']
      norm_num
    have hexp_neg10 : Real.exp (-10 : ℝ) < 1 / 50 := by
      have hexp10 : (243 : ℝ) ≤ Real.exp 10 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        calc (243 : ℝ) = 3 ^ 5 := by norm_num
          _ ≤ (Real.exp 2) ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 10) (by norm_num)]
      linarith
    let p₁ : Fin 2 → ℝ := fun i ↦ (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * φ'' (x₁.ofLp i)
    have hp₁_pos : ∀ i, 0 < p₁ i := fun i ↦ by dsimp only [p₁, φ'']; positivity
    have hP₁_eq : momentumPrecondStep (1 / 2) 1 (hessianDiag f x₁) = Matrix.diagonal p₁ := by
      rw [hP0, hd_eq x₁, momentumPrecondStep_diagonal]
    have hp₁_0_lt : p₁ 0 < 51 / 100 := by
      dsimp only [p₁, φ'']; rw [hx₁_0]; linarith
    have hnorm0 : precondDualNorm 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ^ 2 = 1 := by
      rw [precondDualNorm_one, PiLp.norm_single, norm_one, one_pow]
    have hnorm1 : precondDualNorm (momentumPrecondStep (1 / 2) 1 (hessianDiag f x₁))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ^ 2 = 1 / p₁ 0 := by
      rw [hP₁_eq, precondDualNorm_diagonal_sq hp₁_pos, Fin.sum_univ_two]
      simp
    have hgt : (100 / 51 : ℝ) < 1 / p₁ 0 := by
      rw [div_lt_div_iff₀ (by norm_num) (hp₁_pos 0)]; linarith
    rw [hδ0, hnorm0, hnorm1]
    linarith

section RepairedVariance

variable {n : ℕ}

/-- **Repaired dual-norm variance transition bound (ratio form)**: for positive-definite `P_t` and
`d_next`, momentum weight `β ∈ [0, 1]`, and `0 ≤ δ_plus` such that
`LoewnerLE P_t ((1 + δ_plus) • d_next)`, setting
`P_next := momentumPrecondStep β P_t d_next`,
every `s : EuclideanSpace ℝ (Fin n)` satisfies
`precondDualNorm P_next s ^ 2 ≤ ((1 + δ_plus) / (1 + β * δ_plus)) * precondDualNorm P_t s ^ 2`. -/
theorem precondDualNorm_momentumPrecondStep_sq_le_div
    {P_t d_next : Matrix (Fin n) (Fin n) ℝ} (hP : P_t.PosDef) (hd : d_next.PosDef)
    {β δ_plus : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ0 : 0 ≤ δ_plus)
    (hrel : LoewnerLE P_t ((1 + δ_plus) • d_next)) (s : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm (momentumPrecondStep β P_t d_next) s ^ 2 ≤
      ((1 + δ_plus) / (1 + β * δ_plus)) * precondDualNorm P_t s ^ 2 := by
  have h1δ : 0 < 1 + δ_plus := by linarith
  have h1βδ : 0 < 1 + β * δ_plus := by positivity
  have hd_lo : LoewnerLE (((1 - β) / (1 + δ_plus)) • P_t) ((1 - β) • d_next) := by
    have hinv := hrel.smul (div_nonneg (sub_nonneg.mpr hβ1) h1δ.le)
    rwa [smul_smul, div_mul_cancel₀ _ h1δ.ne'] at hinv
  have hP_lo : LoewnerLE (((1 + β * δ_plus) / (1 + δ_plus)) • P_t)
      (momentumPrecondStep β P_t d_next) := by
    rw [momentumPrecondStep_def,
      show (1 + β * δ_plus) / (1 + δ_plus) = β + (1 - β) / (1 + δ_plus) by
        field_simp [h1δ.ne']; ring,
      add_smul]
    exact (LoewnerLE.refl (β • P_t)).add hd_lo
  have hbound := precondDualNorm_sq_le_of_loewnerLE (div_pos h1βδ h1δ) hP
    (posDef_momentumPrecondStep hβ0 hβ1 hP hd) hP_lo s
  rwa [inv_div] at hbound

/-- **Repaired dual-norm variance transition bound (reciprocal form)**: under the hypotheses of
`precondDualNorm_momentumPrecondStep_sq_le_div` with `0 < δ_plus`,
`precondDualNorm P_next s ^ 2 ≤ (1 + (1 - β) / (1 / δ_plus + β)) * precondDualNorm P_t s ^ 2`. -/
theorem precondDualNorm_momentumPrecondStep_sq_le
    {P_t d_next : Matrix (Fin n) (Fin n) ℝ} (hP : P_t.PosDef) (hd : d_next.PosDef)
    {β δ_plus : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ : 0 < δ_plus)
    (hrel : LoewnerLE P_t ((1 + δ_plus) • d_next)) (s : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm (momentumPrecondStep β P_t d_next) s ^ 2 ≤
      (1 + (1 - β) / (1 / δ_plus + β)) * precondDualNorm P_t s ^ 2 := by
  have h1βδ : 0 < 1 + β * δ_plus := by positivity
  have hrecip : 0 < 1 / δ_plus + β := by positivity
  have hcoeff : (1 + δ_plus) / (1 + β * δ_plus) = 1 + (1 - β) / (1 / δ_plus + β) := by
    field_simp [h1βδ.ne', hrecip.ne', hδ.ne']; ring
  rw [← hcoeff]
  exact precondDualNorm_momentumPrecondStep_sq_le_div hP hd hβ0 hβ1 hδ.le hrel s

/-- **Repaired dual-norm variance transition bound in terms of post-step inexactness**: if `P_t`
and `d_next` are positive definite, `0 < β ≤ 1`, `0 < δ_next_plus`, and
`LoewnerLE (momentumPrecondStep β P_t d_next) ((1 + δ_next_plus) • d_next)`, then
`precondDualNorm (momentumPrecondStep β P_t d_next) s ^ 2 ≤
  (1 + (1 - β) / (β / δ_next_plus + β)) * precondDualNorm P_t s ^ 2`. -/
theorem precondDualNorm_momentumPrecondStep_sq_le_of_step_rel
    {P_t d_next : Matrix (Fin n) (Fin n) ℝ} (hP : P_t.PosDef) (hd : d_next.PosDef)
    {β δ_next_plus : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ_next_plus)
    (hrel : LoewnerLE (momentumPrecondStep β P_t d_next) ((1 + δ_next_plus) • d_next))
    (s : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm (momentumPrecondStep β P_t d_next) s ^ 2 ≤
      (1 + (1 - β) / (β / δ_next_plus + β)) * precondDualNorm P_t s ^ 2 := by
  have hβ_lo : LoewnerLE (β • P_t) ((β + δ_next_plus) • d_next) := by
    rw [loewnerLE_iff, momentumPrecondStep_def] at hrel
    rw [loewnerLE_iff]
    convert hrel using 1
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPt_lo : LoewnerLE P_t ((1 + δ_next_plus / β) • d_next) := by
    have hscaled := hβ_lo.smul (inv_nonneg.mpr hβ0.le)
    rwa [smul_smul, inv_mul_cancel₀ hβ0.ne', one_smul, smul_smul,
      show β⁻¹ * (β + δ_next_plus) = 1 + δ_next_plus / β by field_simp [hβ0.ne']] at hscaled
  have hbound := precondDualNorm_momentumPrecondStep_sq_le hP hd hβ0.le hβ1
    (div_pos hδ hβ0) hPt_lo s
  rwa [one_div_div] at hbound

end RepairedVariance

end VariancePenalty

/-! ### Diagonal Curvature-Ratio Inexactness Bounds -/

section DiagonalCurvatureBounds

/-- Scaling contraction of `IsPrecondRelBounded` under `momentumPrecondStep` (`0 ≤ β`): if
`IsPrecondRelBounded P_t d_next δ_m δ_p`, then
`IsPrecondRelBounded (momentumPrecondStep β P_t d_next) d_next (β * δ_m) (β * δ_p)`. -/
theorem isPrecondRelBounded_momentumPrecondStep {n : ℕ}
    {P_t d_next : Matrix (Fin n) (Fin n) ℝ} {β δ_m δ_p : ℝ}
    (hβ0 : 0 ≤ β) (hrel : IsPrecondRelBounded P_t d_next δ_m δ_p) :
    IsPrecondRelBounded (momentumPrecondStep β P_t d_next) d_next (β * δ_m) (β * δ_p) := by
  rw [isPrecondRelBounded_iff] at hrel ⊢
  rw [momentumPrecondStep_def]
  refine ⟨?_, ?_⟩
  · have hlo := (hrel.1.smul hβ0).add (LoewnerLE.refl ((1 - β) • d_next))
    rwa [smul_smul, ← add_smul, show β * (1 - δ_m) + (1 - β) = 1 - β * δ_m by ring] at hlo
  · have hhi := (hrel.2.smul hβ0).add (LoewnerLE.refl ((1 - β) • d_next))
    rwa [smul_smul, ← add_smul, show β * (1 + δ_p) + (1 - β) = 1 + β * δ_p by ring] at hhi

section NonemptyDim

variable {n : ℕ} [NeZero n]

/-- Two-sided relative bound `IsPrecondRelBounded P_t d_next (precondChi P_t d_next)
(precondKappa P_t d_next)` for positive-definite diagonal matrices `P_t = Matrix.diagonal p_diag`
and `d_next = Matrix.diagonal d_diag`. -/
theorem isPrecondRelBounded_diagonal_precondChi_precondKappa
    {p_diag d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_diag i) (hd : ∀ i, 0 < d_diag i) :
    IsPrecondRelBounded (Matrix.diagonal p_diag) (Matrix.diagonal d_diag)
      (precondChi (Matrix.diagonal p_diag) (Matrix.diagonal d_diag))
      (precondKappa (Matrix.diagonal p_diag) (Matrix.diagonal d_diag)) := by
  let P_t := Matrix.diagonal p_diag
  let d_next := Matrix.diagonal d_diag
  have hP_pos : ∀ i, 0 < P_t i i := fun i ↦ by simpa [P_t] using hp i
  have hd_pos : ∀ i, 0 < d_next i i := fun i ↦ by simpa [d_next] using hd i
  rw [isPrecondRelBounded_iff, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    loewnerLE_diagonal_iff, loewnerLE_diagonal_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hchi : 1 - precondChi P_t d_next ≤ diagMin P_t / diagMax d_next := by
      linarith [one_sub_div_le_precondChi P_t d_next]
    have hmin : diagMin P_t ≤ p_diag i := by simpa [P_t] using diagMin_le P_t i
    have hmax : d_diag i ≤ diagMax d_next := by simpa [d_next] using le_diagMax d_next i
    exact (le_div_iff₀ (hd i)).mp (hchi.trans (div_le_div₀ (hp i).le hmin (hd i) hmax))
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hkappa : diagMax P_t / diagMin d_next ≤ 1 + precondKappa P_t d_next := by
      linarith [div_sub_one_le_precondKappa P_t d_next]
    have hmax : p_diag i ≤ diagMax P_t := by simpa [P_t] using le_diagMax P_t i
    have hmin : diagMin d_next ≤ d_diag i := by simpa [d_next] using diagMin_le d_next i
    exact (div_le_iff₀ (hd i)).mp
      ((div_le_div₀ (diagMax_pos hP_pos).le hmax (diagMin_pos hd_pos) hmin).trans hkappa)

/-- **Diagonal curvature-ratio relative bound under momentum preconditioning**: for positive
diagonal vectors `p_diag` and `d_diag` and `0 ≤ β`, setting `P_t = Matrix.diagonal p_diag` and
`d_next = Matrix.diagonal d_diag`, `momentumPrecondStep β P_t d_next` satisfies
`IsPrecondRelBounded (momentumPrecondStep β P_t d_next) d_next
  (β * precondChi P_t d_next) (β * precondKappa P_t d_next)`. -/
theorem isPrecondRelBounded_momentumPrecondStep_diagonal
    {p_diag d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_diag i) (hd : ∀ i, 0 < d_diag i)
    {β : ℝ} (hβ0 : 0 ≤ β) :
    IsPrecondRelBounded
      (momentumPrecondStep β (Matrix.diagonal p_diag) (Matrix.diagonal d_diag))
      (Matrix.diagonal d_diag)
      (β * precondChi (Matrix.diagonal p_diag) (Matrix.diagonal d_diag))
      (β * precondKappa (Matrix.diagonal p_diag) (Matrix.diagonal d_diag)) :=
  isPrecondRelBounded_momentumPrecondStep hβ0
    (isPrecondRelBounded_diagonal_precondChi_precondKappa hp hd)

/-- Tight spectral upper and lower curvature-ratio bounds for diagonal momentum preconditioning:
`tightDeltaPlus P_next d_next ≤ β * precondKappa P_t d_next` and
`tightDeltaMinus P_next d_next ≤ β * precondChi P_t d_next`. -/
theorem tightDeltaPlus_and_tightDeltaMinus_momentumPrecondStep_diagonal_le
    {p_diag d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_diag i) (hd : ∀ i, 0 < d_diag i)
    {β : ℝ} (hβ0 : 0 ≤ β) :
    tightDeltaPlus (momentumPrecondStep β (Matrix.diagonal p_diag) (Matrix.diagonal d_diag))
        (Matrix.diagonal d_diag) ≤
      β * precondKappa (Matrix.diagonal p_diag) (Matrix.diagonal d_diag) ∧
    tightDeltaMinus (momentumPrecondStep β (Matrix.diagonal p_diag) (Matrix.diagonal d_diag))
        (Matrix.diagonal d_diag) ≤
      β * precondChi (Matrix.diagonal p_diag) (Matrix.diagonal d_diag) := by
  have hP_symm : (momentumPrecondStep β (Matrix.diagonal p_diag) (Matrix.diagonal d_diag)).IsSymm :=
    isSymm_momentumPrecondStep β (Matrix.isSymm_diagonal p_diag) (Matrix.isSymm_diagonal d_diag)
  have hd_pd : (Matrix.diagonal d_diag).PosDef := Matrix.posDef_diagonal_iff.mpr hd
  have hrel := isPrecondRelBounded_momentumPrecondStep_diagonal hp hd hβ0
  rw [isPrecondRelBounded_iff] at hrel
  exact ⟨(tightDeltaPlus_le_iff hP_symm hd_pd).mpr hrel.2,
    (tightDeltaMinus_le_iff hP_symm hd_pd).mpr hrel.1⟩

/-- Exact isotropic identity for the nonnegative parts of `tightDeltaPlus` and `tightDeltaMinus`:
for constant diagonals `c₁` and `c₂ > 0` and `0 ≤ β`,
`max (tightDeltaPlus P_next d_next) 0 = β * precondKappa P_t d_next` and
`max (tightDeltaMinus P_next d_next) 0 = β * precondChi P_t d_next`. -/
theorem max_tightDelta_momentumPrecondStep_isotropic_eq
    (c₁ : ℝ) {c₂ β : ℝ} (hc₂ : 0 < c₂) (hβ0 : 0 ≤ β) :
    let P_t : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ c₁
    let d_next : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ c₂
    let P_next := momentumPrecondStep β P_t d_next
    max (tightDeltaPlus P_next d_next) 0 = β * precondKappa P_t d_next ∧
      max (tightDeltaMinus P_next d_next) 0 = β * precondChi P_t d_next := by
  dsimp only
  have hmaxP : diagMax (Matrix.diagonal fun _ : Fin n ↦ c₁) = c₁ := by simp [diagMax_def]
  have hminP : diagMin (Matrix.diagonal fun _ : Fin n ↦ c₁) = c₁ := by simp [diagMin_def]
  have hmaxd : diagMax (Matrix.diagonal fun _ : Fin n ↦ c₂) = c₂ := by simp [diagMax_def]
  have hmind : diagMin (Matrix.diagonal fun _ : Fin n ↦ c₂) = c₂ := by simp [diagMin_def]
  rw [momentumPrecondStep_diagonal, tightDeltaPlus_diagonal (fun _ ↦ hc₂),
    tightDeltaMinus_diagonal (fun _ ↦ hc₂), precondKappa_def, precondChi_def,
    hmaxP, hminP, hmaxd, hmind, Finset.sup'_const, Finset.sup'_const,
    show (β * c₁ + (1 - β) * c₂) / c₂ - 1 = β * (c₁ / c₂ - 1) by field_simp [hc₂.ne']; ring,
    show 1 - (β * c₁ + (1 - β) * c₂) / c₂ = β * (1 - c₁ / c₂) by field_simp [hc₂.ne']; ring,
    mul_max_of_nonneg _ _ hβ0, mul_max_of_nonneg _ _ hβ0, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Exact isotropic equality `tightDeltaPlus P_next d_next = β * precondKappa P_t d_next` when
`0 < c₂ ≤ c₁` and `0 ≤ β`. -/
theorem tightDeltaPlus_momentumPrecondStep_isotropic_eq
    {c₁ c₂ β : ℝ} (hc₂ : 0 < c₂) (hle : c₂ ≤ c₁) (hβ0 : 0 ≤ β) :
    let P_t : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ c₁
    let d_next : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ c₂
    tightDeltaPlus (momentumPrecondStep β P_t d_next) d_next = β * precondKappa P_t d_next := by
  have hmax := (max_tightDelta_momentumPrecondStep_isotropic_eq (n := n) c₁ hc₂ hβ0).1
  dsimp only at hmax ⊢
  have hnonneg : 0 ≤ tightDeltaPlus
      (momentumPrecondStep β (Matrix.diagonal fun _ : Fin n ↦ c₁)
        (Matrix.diagonal fun _ : Fin n ↦ c₂))
      (Matrix.diagonal fun _ : Fin n ↦ c₂) := by
    rw [momentumPrecondStep_diagonal, tightDeltaPlus_diagonal (fun _ ↦ hc₂), Finset.sup'_const,
      show (β * c₁ + (1 - β) * c₂) / c₂ - 1 = β * (c₁ / c₂ - 1) by field_simp [hc₂.ne']; ring]
    exact mul_nonneg hβ0 (sub_nonneg.mpr ((one_le_div hc₂).mpr hle))
  rwa [max_eq_left hnonneg] at hmax

/-- Exact isotropic equality `tightDeltaMinus P_next d_next = β * precondChi P_t d_next` when
`0 < c₁ ≤ c₂` and `0 ≤ β`. -/
theorem tightDeltaMinus_momentumPrecondStep_isotropic_eq
    {c₁ c₂ β : ℝ} (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) (hβ0 : 0 ≤ β) :
    let P_t : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ c₁
    let d_next : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ c₂
    tightDeltaMinus (momentumPrecondStep β P_t d_next) d_next = β * precondChi P_t d_next := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hle
  have hmax := (max_tightDelta_momentumPrecondStep_isotropic_eq (n := n) c₁ hc₂ hβ0).2
  dsimp only at hmax ⊢
  have hnonneg : 0 ≤ tightDeltaMinus
      (momentumPrecondStep β (Matrix.diagonal fun _ : Fin n ↦ c₁)
        (Matrix.diagonal fun _ : Fin n ↦ c₂))
      (Matrix.diagonal fun _ : Fin n ↦ c₂) := by
    rw [momentumPrecondStep_diagonal, tightDeltaMinus_diagonal (fun _ ↦ hc₂), Finset.sup'_const,
      show 1 - (β * c₁ + (1 - β) * c₂) / c₂ = β * (1 - c₁ / c₂) by field_simp [hc₂.ne']; ring]
    exact mul_nonneg hβ0 (sub_nonneg.mpr ((div_le_one hc₂).mpr hle))
  rwa [max_eq_left hnonneg] at hmax

/-- Combined diagonal dual-norm variance bound in terms of `precondKappa`: for
diagonal positive-definite `P_t` and `d_next` (`n ≠ 0`) and `β_next ∈ [0, 1]`, setting
`P_next := momentumPrecondStep β_next P_t d_next`,
`precondDualNorm P_next s ^ 2 ≤ ((1 + κ) / (1 + β_next * κ)) * precondDualNorm P_t s ^ 2`
(where `κ = precondKappa P_t d_next`), and when `0 < κ`,
`precondDualNorm P_next s ^ 2 ≤ (1 + (1 - β_next) / (1 / κ + β_next)) * precondDualNorm P_t s ^ 2`.
-/
theorem precondDualNorm_momentumPrecondStep_sq_le_of_precondKappa
    {P_t d_next : Matrix (Fin n) (Fin n) ℝ}
    (hP_diag : P_t.IsDiag) (hP_pd : P_t.PosDef)
    (hd_diag : d_next.IsDiag) (hd_pd : d_next.PosDef)
    {β_next : ℝ} (hβ0 : 0 ≤ β_next) (hβ1 : β_next ≤ 1)
    (s : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm (momentumPrecondStep β_next P_t d_next) s ^ 2 ≤
      ((1 + precondKappa P_t d_next) / (1 + β_next * precondKappa P_t d_next)) *
        precondDualNorm P_t s ^ 2 ∧
    (0 < precondKappa P_t d_next →
      precondDualNorm (momentumPrecondStep β_next P_t d_next) s ^ 2 ≤
        (1 + (1 - β_next) / (1 / precondKappa P_t d_next + β_next)) *
          precondDualNorm P_t s ^ 2) := by
  have hP_eq : Matrix.diagonal P_t.diag = P_t := hP_diag.diagonal_diag
  have hd_eq : Matrix.diagonal d_next.diag = d_next := hd_diag.diagonal_diag
  have hp_pos : ∀ i, 0 < P_t.diag i := Matrix.posDef_diagonal_iff.mp (hP_eq.symm ▸ hP_pd)
  have hd_pos : ∀ i, 0 < d_next.diag i := Matrix.posDef_diagonal_iff.mp (hd_eq.symm ▸ hd_pd)
  have hrel : LoewnerLE P_t ((1 + precondKappa P_t d_next) • d_next) := by
    have h := (isPrecondRelBounded_diagonal_precondChi_precondKappa hp_pos hd_pos).2
    rwa [hP_eq, hd_eq] at h
  exact ⟨precondDualNorm_momentumPrecondStep_sq_le_div hP_pd hd_pd hβ0 hβ1
      (precondKappa_nonneg P_t d_next) hrel s,
    fun hκ ↦ precondDualNorm_momentumPrecondStep_sq_le hP_pd hd_pd hβ0 hβ1 hκ hrel s⟩

end NonemptyDim

/-- One-dimensional (`n = 1`) exact equality for the nonnegative parts of `tightDeltaPlus` and
`tightDeltaMinus`, together with direct equality under the natural monotonicity regimes
`d_diag 0 ≤ p_diag 0` and `p_diag 0 ≤ d_diag 0`. -/
theorem max_tightDelta_momentumPrecondStep_fin_one_eq
    {p_diag d_diag : Fin 1 → ℝ} (hp : 0 < p_diag 0) (hd : 0 < d_diag 0)
    {β : ℝ} (hβ0 : 0 ≤ β) :
    let P_t := Matrix.diagonal p_diag
    let d_next := Matrix.diagonal d_diag
    let P_next := momentumPrecondStep β P_t d_next
    max (tightDeltaPlus P_next d_next) 0 = β * precondKappa P_t d_next ∧
      max (tightDeltaMinus P_next d_next) 0 = β * precondChi P_t d_next ∧
      (d_diag 0 ≤ p_diag 0 → tightDeltaPlus P_next d_next = β * precondKappa P_t d_next) ∧
      (p_diag 0 ≤ d_diag 0 → tightDeltaMinus P_next d_next = β * precondChi P_t d_next) := by
  have hp_eq : p_diag = fun _ : Fin 1 ↦ p_diag 0 := funext fun i ↦ congrArg p_diag (Fin.eq_zero i)
  have hd_eq : d_diag = fun _ : Fin 1 ↦ d_diag 0 := funext fun i ↦ congrArg d_diag (Fin.eq_zero i)
  dsimp only
  rw [hp_eq, hd_eq]
  exact ⟨(max_tightDelta_momentumPrecondStep_isotropic_eq (n := 1) (p_diag 0) hd hβ0).1,
    (max_tightDelta_momentumPrecondStep_isotropic_eq (n := 1) (p_diag 0) hd hβ0).2,
    fun hle ↦ tightDeltaPlus_momentumPrecondStep_isotropic_eq (n := 1) hd hle hβ0,
    fun hle ↦ tightDeltaMinus_momentumPrecondStep_isotropic_eq (n := 1) hp hle hβ0⟩

end DiagonalCurvatureBounds

/-! ### Diagonal Strong Self-Concordance and Preconditioner Propagation -/

section SelfConcordance

variable {n : ℕ}

/-- **Diagonal strong self-concordance** (`N`-strong self-concordance on diagonal Hessians): for
all `x, y, z, w : EuclideanSpace ℝ (Fin n)`,
`hessianDiag f y - hessianDiag f x ≼ (N * precondNorm (hessianDiag f z) (y - x)) • hessianDiag f w`.
-/
def IsDiagStrongSelfConcordant (f : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) : Prop :=
  ∀ x y z w : EuclideanSpace ℝ (Fin n),
    LoewnerLE (hessianDiag f y - hessianDiag f x)
      ((N * precondNorm (hessianDiag f z) (y - x)) • hessianDiag f w)

theorem isDiagStrongSelfConcordant_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) :
    IsDiagStrongSelfConcordant f N =
      ∀ x y z w : EuclideanSpace ℝ (Fin n),
        LoewnerLE (hessianDiag f y - hessianDiag f x)
          ((N * precondNorm (hessianDiag f z) (y - x)) • hessianDiag f w) := rfl

@[simp, grind =]
theorem isDiagStrongSelfConcordant_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {N : ℝ} :
    IsDiagStrongSelfConcordant f N ↔
      ∀ x y z w : EuclideanSpace ℝ (Fin n),
        LoewnerLE (hessianDiag f y - hessianDiag f x)
          ((N * precondNorm (hessianDiag f z) (y - x)) • hessianDiag f w) := Iff.rfl

/-- **Rodomanov–Nesterov diagonal Hessian sandwich lemma**: if `f` satisfies
`IsDiagStrongSelfConcordant f N` with `0 ≤ N`, then for all `x, y : EuclideanSpace ℝ (Fin n)`,
`(1 / (1 + N * precondNorm (hessianDiag f x) (y - x))) • hessianDiag f x ≼ hessianDiag f y` and
`hessianDiag f y ≼ (1 + N * precondNorm (hessianDiag f x) (y - x)) • hessianDiag f x`. -/
theorem hessianDiag_loewnerLE_of_isDiagStrongSelfConcordant
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {N : ℝ}
    (hf : IsDiagStrongSelfConcordant f N) (hN : 0 ≤ N)
    (x y : EuclideanSpace ℝ (Fin n)) :
    LoewnerLE ((1 / (1 + N * precondNorm (hessianDiag f x) (y - x))) •
        hessianDiag f x) (hessianDiag f y) ∧
      LoewnerLE (hessianDiag f y)
        ((1 + N * precondNorm (hessianDiag f x) (y - x)) • hessianDiag f x) := by
  let r : ℝ := N * precondNorm (hessianDiag f x) (y - x)
  have h1r_pos : 0 < 1 + r := by
    linarith [mul_nonneg hN (precondNorm_nonneg (hessianDiag f x) (y - x))]
  refine ⟨?_, ?_⟩
  · have hswap := hf y x x y
    rw [show x - y = -(y - x) by abel, precondNorm_neg] at hswap
    have hdx_le : LoewnerLE (hessianDiag f x) ((1 + r) • hessianDiag f y) := by
      rw [loewnerLE_iff] at hswap ⊢
      convert hswap using 1; rw [add_smul, one_smul]; abel
    have hscaled := hdx_le.smul (one_div_nonneg.mpr h1r_pos.le)
    rwa [smul_smul, one_div_mul_cancel h1r_pos.ne', one_smul] at hscaled
  · have hxy := hf x y x x
    rw [loewnerLE_iff] at hxy ⊢
    convert hxy using 1; rw [add_smul, one_smul]; abel

/-- **Counterexample to the printed self-concordant recurrence**: on `EuclideanSpace ℝ (Fin 2)`
with `f x = (1 / 4) * ‖x‖ ^ 2`, `f` is $C^\infty$, `(1 / 2)`-strongly convex, and satisfies
`IsDiagStrongSelfConcordant f 1` (`N = 1 > 0`); yet for `P₀ = 1`, `x₀ = (1 / 10, 0)`,
`g₀ = gradient f x₀ ≠ 0`, `η₀ = 1 > 0`, `β₁ = 1 / 2 ∈ (0, 1)`, and
`δ₀_plus = tightDeltaPlus P₀ (hessianDiag f x₀) = 1`, every `δ₁_plus` satisfying
`LoewnerLE P₁ ((1 + δ₁_plus) • d₁)` (in particular `tightDeltaPlus P₁ d₁ = 1 / 2`)
strictly exceeds
`β₁ * max (δ₀_plus + δ₀_plus * √(1 + δ₀_plus) * 1 * η₀ * precondDualNorm P₀ g₀ - 1) 0`. -/
theorem exists_delta_concordance_prop_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (η₀ β₁ : ℝ),
      let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let g₀ := gradient f x₀
      let x₁ := scaledSgdStep x₀ η₀ P₀ g₀
      let d₀ := hessianDiag f x₀
      let d₁ := hessianDiag f x₁
      let P₁ := momentumPrecondStep β₁ P₀ d₁
      let δ₀_plus := tightDeltaPlus P₀ d₀
      ContDiff ℝ ⊤ f ∧
      StrongConvexOn Set.univ (1 / 2) f ∧
      IsDiagStrongSelfConcordant f 1 ∧
      (∀ x, hessianMatrix f x = hessianDiag f x ∧ (hessianMatrix f x).PosDef) ∧
      g₀ ≠ 0 ∧
      0 < η₀ ∧
      β₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      δ₀_plus = 1 ∧
      IsPrecondRelBounded P₀ d₀ 0 δ₀_plus ∧
      tightDeltaPlus P₁ d₁ = 1 / 2 ∧
      ∀ δ₁_plus : ℝ, LoewnerLE P₁ ((1 + δ₁_plus) • d₁) →
        β₁ * max (δ₀_plus + δ₀_plus * √(1 + δ₀_plus) * 1 * η₀ * precondDualNorm P₀ g₀ - 1) 0 <
          δ₁_plus := by
  let φ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * t ^ 2
  let φ' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t
  let φ'' : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2
  have hf_eq : f = planarModel φ φ 0 := by
    ext x; simp only [f, planarModel, φ, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  have hφ_cd : ContDiff ℝ ⊤ φ := contDiff_const.mul (contDiff_id.pow 2)
  have hdφ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    convert (hasDerivAt_sq t).const_mul (1 / 4 : ℝ) using 1
    dsimp only [φ']; ring
  have hddφ : ∀ t, HasDerivAt φ' (φ'' t) t := hasDerivAt_const_mul_id (1 / 2 : ℝ)
  obtain ⟨hcd_pm, hgrad_pm, hhess_pm⟩ :=
    contDiff_and_derivatives_planarModel hφ_cd hφ_cd hdφ hddφ hdφ hddφ 0
  have hhess_eq : ∀ x, hessianMatrix f x = Matrix.diagonal fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    intro x; rw [hf_eq, hhess_pm x]; ext i j; fin_cases i <;> fin_cases j <;> simp [φ'']
  have hd_eq : ∀ x, hessianDiag f x = Matrix.diagonal fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    intro x; rw [hessianDiag_def, hhess_eq x]; ext i j; by_cases hij : i = j <;> simp [hij]
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 10 : ℝ)
  have hg₀_eq : gradient f x₀ = EuclideanSpace.single 0 (1 / 20 : ℝ) := by
    rw [hf_eq, hgrad_pm x₀]
    ext i; fin_cases i <;> simp [x₀, φ']; norm_num
  have hP0 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal fun _ ↦ (1 : ℝ) :=
    Matrix.diagonal_one.symm
  have hδ0 : tightDeltaPlus (1 : Matrix (Fin 2) (Fin 2) ℝ) (hessianDiag f x₀) = 1 := by
    rw [hP0, hd_eq x₀, tightDeltaPlus_diagonal (fun _ ↦ by norm_num), Finset.sup'_const]; norm_num
  let x₁ : EuclideanSpace ℝ (Fin 2) := scaledSgdStep x₀ 1 1 (gradient f x₀)
  have hP₁_eq : momentumPrecondStep (1 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) (hessianDiag f x₁) =
      Matrix.diagonal fun _ : Fin 2 ↦ (3 / 4 : ℝ) := by
    rw [hP0, hd_eq x₁, momentumPrecondStep_diagonal]; congr 1; ext _; norm_num
  have hδ1 : tightDeltaPlus (momentumPrecondStep (1 / 2) 1 (hessianDiag f x₁))
      (hessianDiag f x₁) = 1 / 2 := by
    rw [hP₁_eq, hd_eq x₁, tightDeltaPlus_diagonal (fun _ ↦ by norm_num), Finset.sup'_const]
    norm_num
  refine ⟨f, x₀, 1, 1 / 2, hf_eq ▸ hcd_pm, ?_, ?_, ?_, ?_, by norm_num,
    ⟨by norm_num, by norm_num⟩, hδ0, ?_, hδ1, ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hzero : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - (1 / 2 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun _ ↦ 0 := by ext x; simp only [f]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  · rw [isDiagStrongSelfConcordant_iff]
    intro x y z w
    rw [hd_eq y, hd_eq x, sub_self, hd_eq w, loewnerLE_iff, sub_zero]
    exact (Matrix.posDef_diagonal_iff.mpr fun _ : Fin 2 ↦ by norm_num).posSemidef.smul
      (mul_nonneg zero_le_one (precondNorm_nonneg _ _))
  · intro x
    rw [hhess_eq x, hd_eq x]
    exact ⟨rfl, Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num⟩
  · rw [hg₀_eq]
    intro h0
    have hval := congr_fun (congrArg WithLp.ofLp h0) 0
    simp at hval
  · rw [isPrecondRelBounded_iff, hδ0, hP0, hd_eq x₀, sub_zero, one_smul, ← Matrix.diagonal_smul,
      loewnerLE_diagonal_iff, loewnerLE_diagonal_iff]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · intro δ₁_plus hloew
    have hle : (1 / 2 : ℝ) ≤ δ₁_plus := by
      rw [← hδ1, tightDeltaPlus_le_iff (hP₁_eq ▸ Matrix.isSymm_diagonal _)
        (hd_eq x₁ ▸ Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num)]
      exact hloew
    have hgnorm : precondDualNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (gradient f x₀) = 1 / 20 := by
      rw [precondDualNorm_one, hg₀_eq, PiLp.norm_single]; norm_num
    have hsqrt2 : √(2 : ℝ) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hδ0, hgnorm, show (1 : ℝ) + 1 = 2 by norm_num]
    have harg_nonneg : 0 ≤ (1 : ℝ) + 1 * √(2 : ℝ) * 1 * 1 * (1 / 20) - 1 := by
      linarith [Real.sqrt_nonneg (2 : ℝ)]
    rw [max_eq_left harg_nonneg]
    linarith

/-- **Repaired self-concordant upper-inexactness recurrence (Loewner form)**: if `f` satisfies
`IsDiagStrongSelfConcordant f N` with `0 ≤ N`, `P_t` is positive definite, `d_next` is positive
semidefinite at `x_next := scaledSgdStep x_t η_t P_t g_t`, `IsPrecondRelBounded P_t d_t δ_minus
δ_plus` holds at `d_t := hessianDiag f x_t` with `δ_minus < 1` and `0 ≤ δ_plus`, `0 ≤ η_t`, and
`0 ≤ β_next`, then `P_next := momentumPrecondStep β_next P_t d_next` satisfies
`LoewnerLE P_next ((1 + β_next * (δ_plus + ((1 + δ_plus) / √(1 - δ_minus)) * N * η_t *
  precondDualNorm P_t g_t)) • d_next)`. -/
theorem loewnerLE_momentumPrecondStep_of_isDiagStrongSelfConcordant
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {N : ℝ}
    (hf : IsDiagStrongSelfConcordant f N) (hN : 0 ≤ N)
    {x_t g_t : EuclideanSpace ℝ (Fin n)} {η_t : ℝ} (hη : 0 ≤ η_t)
    {P_t : Matrix (Fin n) (Fin n) ℝ} (hP : P_t.PosDef)
    (hd_next : (hessianDiag f (scaledSgdStep x_t η_t P_t g_t)).PosSemidef)
    {δ_minus δ_plus : ℝ}
    (hrel : IsPrecondRelBounded P_t (hessianDiag f x_t) δ_minus δ_plus)
    (hδ_minus : δ_minus < 1) (hδ_plus : 0 ≤ δ_plus)
    {β_next : ℝ} (hβ0 : 0 ≤ β_next) :
    let x_next := scaledSgdStep x_t η_t P_t g_t
    let d_next := hessianDiag f x_next
    let P_next := momentumPrecondStep β_next P_t d_next
    LoewnerLE P_next
      ((1 + β_next * (δ_plus +
        ((1 + δ_plus) / √(1 - δ_minus)) * N * η_t * precondDualNorm P_t g_t)) • d_next) := by
  dsimp only
  let d_t := hessianDiag f x_t
  let x_next := scaledSgdStep x_t η_t P_t g_t
  let d_next := hessianDiag f x_next
  have hc_pos : 0 < 1 - δ_minus := sub_pos.mpr hδ_minus
  rw [isPrecondRelBounded_iff] at hrel
  have hdt_le_Pt : LoewnerLE d_t ((1 / (1 - δ_minus)) • P_t) := by
    have hscaled := hrel.1.smul (one_div_nonneg.mpr hc_pos.le)
    rwa [smul_smul, one_div_mul_cancel hc_pos.ne', one_smul] at hscaled
  have hstep_norm : precondNorm d_t (x_next - x_t) ≤
      (1 / √(1 - δ_minus)) * (η_t * precondDualNorm P_t g_t) := by
    have hmono := precondNorm_le_of_loewnerLE (isSymm_hessianDiag f x_t)
      (hP.isHermitian.isSymm.smul (1 / (1 - δ_minus))) hdt_le_Pt (x_next - x_t)
    have hsmul : precondNorm ((1 / (1 - δ_minus)) • P_t) (x_next - x_t) =
        (1 / √(1 - δ_minus)) * (η_t * precondDualNorm P_t g_t) := by
      rw [precondNorm_def, precondQuad_smul_left,
        Real.sqrt_mul (one_div_nonneg.mpr hc_pos.le), Real.sqrt_div zero_le_one, Real.sqrt_one,
        ← precondNorm_def, precondNorm_scaledSgdStep_sub hP, abs_of_nonneg hη]
    exact hmono.trans_eq hsmul
  let r₀ : ℝ := N * precondNorm d_t (x_next - x_t)
  let r₁ : ℝ := N * ((1 / √(1 - δ_minus)) * (η_t * precondDualNorm P_t g_t))
  have hr₀_pos : 0 < 1 + r₀ := by linarith [mul_nonneg hN (precondNorm_nonneg d_t (x_next - x_t))]
  have hrn := (hessianDiag_loewnerLE_of_isDiagStrongSelfConcordant hf hN x_t x_next).1
  have hdt_le_r₀ : LoewnerLE d_t ((1 + r₀) • d_next) := by
    have hscaled := hrn.smul hr₀_pos.le
    rwa [smul_smul, mul_one_div_cancel hr₀_pos.ne', one_smul] at hscaled
  have hdt_le_r₁ : LoewnerLE d_t ((1 + r₁) • d_next) := by
    refine hdt_le_r₀.trans ?_
    rw [loewnerLE_iff, ← sub_smul, show (1 + r₁) - (1 + r₀) = r₁ - r₀ by ring]
    exact hd_next.smul (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hstep_norm hN))
  have hPt_le_dnext : LoewnerLE P_t (((1 + δ_plus) * (1 + r₁)) • d_next) := by
    have hscaled := hdt_le_r₁.smul (by linarith : 0 ≤ 1 + δ_plus)
    rw [smul_smul] at hscaled
    exact hrel.2.trans hscaled
  have hconv := (hPt_le_dnext.smul hβ0).add (LoewnerLE.refl ((1 - β_next) • d_next))
  rw [← momentumPrecondStep_def, smul_smul, ← add_smul] at hconv
  convert hconv using 2
  dsimp only [r₁]; ring

/-- **Repaired self-concordant upper-inexactness recurrence (`tightDeltaPlus` form)**: when
`n ≠ 0` and `d_next = hessianDiag f (scaledSgdStep x_t η_t P_t g_t)` is positive definite,
`tightDeltaPlus P_next d_next ≤ β_next * (δ_plus + ((1 + δ_plus) / √(1 - δ_minus)) * N * η_t *
  precondDualNorm P_t g_t)`. -/
theorem tightDeltaPlus_momentumPrecondStep_le_of_isDiagStrongSelfConcordant [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {N : ℝ}
    (hf : IsDiagStrongSelfConcordant f N) (hN : 0 ≤ N)
    {x_t g_t : EuclideanSpace ℝ (Fin n)} {η_t : ℝ} (hη : 0 ≤ η_t)
    {P_t : Matrix (Fin n) (Fin n) ℝ} (hP : P_t.PosDef)
    (hd_next : (hessianDiag f (scaledSgdStep x_t η_t P_t g_t)).PosDef)
    {δ_minus δ_plus : ℝ}
    (hrel : IsPrecondRelBounded P_t (hessianDiag f x_t) δ_minus δ_plus)
    (hδ_minus : δ_minus < 1) (hδ_plus : 0 ≤ δ_plus)
    {β_next : ℝ} (hβ0 : 0 ≤ β_next) :
    let x_next := scaledSgdStep x_t η_t P_t g_t
    let d_next := hessianDiag f x_next
    let P_next := momentumPrecondStep β_next P_t d_next
    tightDeltaPlus P_next d_next ≤
      β_next * (δ_plus +
        ((1 + δ_plus) / √(1 - δ_minus)) * N * η_t * precondDualNorm P_t g_t) := by
  dsimp only
  have hP_next_symm :
      (momentumPrecondStep β_next P_t (hessianDiag f (scaledSgdStep x_t η_t P_t g_t))).IsSymm :=
    isSymm_momentumPrecondStep β_next hP.isHermitian.isSymm (isSymm_hessianDiag f _)
  rw [tightDeltaPlus_le_iff hP_next_symm hd_next]
  exact loewnerLE_momentumPrecondStep_of_isDiagStrongSelfConcordant hf hN hη hP
    hd_next.posSemidef hrel hδ_minus hδ_plus hβ0

end SelfConcordance

/-! ### Anisotropic `Fin 2` Benchmark Witness -/

section BenchmarkWitness

/-- **Non-degenerate anisotropic `Fin 2` benchmark**: on `EuclideanSpace ℝ (Fin 2)`, the smooth
non-quadratic objective $f(x) = \frac{3}{8} x_0^2 + \frac{1}{8} \cos(x_0) + x_1^2 +
\frac{1}{20} x_0 x_1$ has non-constant diagonal Hessian `hessianDiag f` with strictly distinct
diagonal curvatures everywhere, non-diagonal Hessian `hessianMatrix f x ≠ hessianDiag f x`
satisfying `IsScaledHessianBounded (hessianMatrix f x) (hessianDiag f x) (1 / 10)` (`σ = 1 / 10`),
and global diagonal strong self-concordance `IsDiagStrongSelfConcordant f 1`, simultaneously
instantiating the scaled-Hessian propagation bound, the repaired dual-norm variance bound with
`0 < precondKappa P₀ d₁`, the diagonal curvature-ratio bounds, and the repaired self-concordant
upper-inexactness recurrence. -/
theorem exists_anisotropic_inexactness_benchmark :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (η₀ β₁ : ℝ),
      let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let x₁ := scaledSgdStep x₀ η₀ P₀ (gradient f x₀)
      let d₁ := hessianDiag f x₁
      let P₁ := momentumPrecondStep β₁ P₀ d₁
      let δ₀_minus := tightDeltaMinus P₀ (hessianDiag f x₀)
      let δ₀_plus := tightDeltaPlus P₀ (hessianDiag f x₀)
      let δ₁_minus := β₁ * precondChi P₀ d₁
      ContDiff ℝ ⊤ f ∧
      IsDiagStrongSelfConcordant f 1 ∧
      (∀ x, hessianDiag f x 0 0 ≠ hessianDiag f x 1 1) ∧
      (∃ x y, hessianDiag f x ≠ hessianDiag f y) ∧
      (∀ x, hessianMatrix f x ≠ hessianDiag f x ∧
        IsScaledHessianBounded (hessianMatrix f x) (hessianDiag f x) (1 / 10)) ∧
      tightDelta (hessianMatrix f x₁) P₁ ≤ (1 + 1 / 10) / (1 - min δ₁_minus β₁) - 1 ∧
      IsPrecondRelBounded P₁ d₁ δ₁_minus (β₁ * precondKappa P₀ d₁) ∧
      0 < precondKappa P₀ d₁ ∧
      (∀ s, precondDualNorm P₁ s ^ 2 ≤
        (1 + (1 - β₁) / (1 / precondKappa P₀ d₁ + β₁)) * precondDualNorm P₀ s ^ 2) ∧
      tightDeltaPlus P₁ d₁ ≤
        β₁ * (δ₀_plus +
          ((1 + δ₀_plus) / √(1 - δ₀_minus)) * 1 * η₀ * precondDualNorm P₀ (gradient f x₀)) := by
  let φ₀ : ℝ → ℝ := fun t ↦ (3 / 8 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * Real.cos t
  let φ₀' : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * t - (1 / 8 : ℝ) * Real.sin t
  let φ₀'' : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.cos t
  let φ₁ : ℝ → ℝ := fun t ↦ t ^ 2
  let φ₁' : ℝ → ℝ := fun t ↦ 2 * t
  let φ₁'' : ℝ → ℝ := fun _ ↦ 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := planarModel φ₀ φ₁ (1 / 20)
  have hφ₀_cd : ContDiff ℝ ⊤ φ₀ :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul Real.contDiff_cos)
  have hφ₁_cd : ContDiff ℝ ⊤ φ₁ := contDiff_id.pow 2
  have hd₀ : ∀ t, HasDerivAt φ₀ (φ₀' t) t := fun t ↦ by
    convert ((hasDerivAt_sq t).const_mul (3 / 8 : ℝ)).add
      ((Real.hasDerivAt_cos t).const_mul (1 / 8 : ℝ)) using 1
    dsimp only [φ₀']; ring
  have hdd₀ : ∀ t, HasDerivAt φ₀' (φ₀'' t) t := fun t ↦
    (hasDerivAt_const_mul_id (3 / 4 : ℝ) t).sub
      ((Real.hasDerivAt_sin t).const_mul (1 / 8 : ℝ))
  have hd₁ : ∀ t, HasDerivAt φ₁ (φ₁' t) t := hasDerivAt_sq
  have hdd₁ : ∀ t, HasDerivAt φ₁' (φ₁'' t) t := hasDerivAt_const_mul_id (2 : ℝ)
  obtain ⟨hcd_f, _, hhess_f⟩ :=
    contDiff_and_derivatives_planarModel hφ₀_cd hφ₁_cd hd₀ hdd₀ hd₁ hdd₁ (1 / 20)
  let q_diag : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x i ↦
    if i = 0 then φ₀'' (x.ofLp 0) else 2
  have hq_lo : ∀ x i, (5 / 8 : ℝ) ≤ q_diag x i := fun x i ↦ by
    fin_cases i
    · change (5 / 8 : ℝ) ≤ (3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.cos (x.ofLp 0)
      linarith [Real.cos_le_one (x.ofLp 0)]
    · change (5 / 8 : ℝ) ≤ 2; norm_num
  have hq_0_hi : ∀ x, q_diag x 0 ≤ 7 / 8 := fun x ↦ by
    change (3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.cos (x.ofLp 0) ≤ 7 / 8
    linarith [Real.neg_one_le_cos (x.ofLp 0)]
  have hq_pos : ∀ x i, 0 < q_diag x i := fun x i ↦
    (by norm_num : (0 : ℝ) < 5 / 8).trans_le (hq_lo x i)
  have hd_eq : ∀ x, hessianDiag f x = Matrix.diagonal (q_diag x) := by
    intro x; rw [hessianDiag_def, hhess_f x]
    ext i j; fin_cases i <;> fin_cases j <;> simp [q_diag, φ₁'']
  have hd_pd : ∀ x, (hessianDiag f x).PosDef := fun x ↦
    (hd_eq x).symm ▸ Matrix.posDef_diagonal_iff.mpr (hq_pos x)
  have hsc : IsDiagStrongSelfConcordant f 1 := by
    rw [isDiagStrongSelfConcordant_iff]
    intro x y z w
    have hnorm_ge :
        (1 / 2 : ℝ) * |y.ofLp 0 - x.ofLp 0| ≤ precondNorm (hessianDiag f z) (y - x) := by
      have hsq : ((1 / 2 : ℝ) * |y.ofLp 0 - x.ofLp 0|) ^ 2 ≤
          precondQuad (hessianDiag f z) (y - x) := by
        rw [hd_eq z, precondQuad_def]
        simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
        have hsub0 : (y - x).ofLp 0 = y.ofLp 0 - x.ofLp 0 := rfl
        have hsub1 : (y - x).ofLp 1 = y.ofLp 1 - x.ofLp 1 := rfl
        rw [hsub0, hsub1, mul_pow, sq_abs]
        nlinarith [hq_lo z 0, hq_lo z 1, sq_nonneg (y.ofLp 0 - x.ofLp 0),
          sq_nonneg (y.ofLp 1 - x.ofLp 1)]
      calc (1 / 2 : ℝ) * |y.ofLp 0 - x.ofLp 0|
          = √(((1 / 2 : ℝ) * |y.ofLp 0 - x.ofLp 0|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ precondNorm (hessianDiag f z) (y - x) := by
            rw [precondNorm_def]; exact Real.sqrt_le_sqrt hsq
    have hsub_diag : Matrix.diagonal (q_diag y) - Matrix.diagonal (q_diag x) =
        Matrix.diagonal fun i ↦ q_diag y i - q_diag x i := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd_eq y, hd_eq x, hd_eq w, hsub_diag, ← Matrix.diagonal_smul,
      loewnerLE_diagonal_iff]
    intro i
    fin_cases i
    · change φ₀'' (y.ofLp 0) - φ₀'' (x.ofLp 0) ≤
        (1 * precondNorm (hessianDiag f z) (y - x)) * φ₀'' (w.ofLp 0)
      have hcos : φ₀'' (y.ofLp 0) - φ₀'' (x.ofLp 0) ≤ (1 / 8 : ℝ) * |y.ofLp 0 - x.ofLp 0| := by
        dsimp only [φ₀'']
        have hlip := Real.abs_cos_sub_cos_le (y.ofLp 0) (x.ofLp 0)
        linarith [neg_abs_le (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0))]
      have hw0 : (5 / 8 : ℝ) ≤ φ₀'' (w.ofLp 0) := hq_lo w 0
      nlinarith [precondNorm_nonneg (hessianDiag f z) (y - x)]
    · change (2 : ℝ) - 2 ≤ (1 * precondNorm (hessianDiag f z) (y - x)) * 2
      linarith [precondNorm_nonneg (hessianDiag f z) (y - x)]
  have hsigma : ∀ x, hessianMatrix f x ≠ hessianDiag f x ∧
      IsScaledHessianBounded (hessianMatrix f x) (hessianDiag f x) (1 / 10) := fun x ↦ by
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have h01 := congr_fun (congr_fun heq 0) 1
      rw [hhess_f x, hd_eq x] at h01; simp at h01
    · rw [isScaledHessianBounded_iff, loewnerLE_iff_dotProduct_mulVec_le
        (isSymm_hessianMatrix (hcd_f.contDiffAt.of_le (by simp)))
        ((isSymm_hessianDiag f x).smul (1 + 1 / 10))]
      intro v
      have hsmul_diag : ((1 + 1 / 10 : ℝ) • hessianDiag f x) =
          Matrix.diagonal fun i ↦ (11 / 10 : ℝ) * q_diag x i := by
        rw [hd_eq x, ← Matrix.diagonal_smul]
        congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hhess_f x, hsmul_diag]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.isValue]
      have h01_ne : (0 : Fin 2) ≠ 1 := by decide
      have h10_ne : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h01_ne, h10_ne, φ₁'', q_diag]
      have hq0 : (5 / 8 : ℝ) ≤ φ₀'' (x.ofLp 0) := hq_lo x 0
      nlinarith [sq_nonneg (5 * v 0 - 4 * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x₁ : EuclideanSpace ℝ (Fin 2) := scaledSgdStep x₀ (1 / 2) P₀ (gradient f x₀)
  let d₀ := hessianDiag f x₀
  let d₁ := hessianDiag f x₁
  let P₁ := momentumPrecondStep (1 / 2) P₀ d₁
  have hP₀_diag : P₀ = Matrix.diagonal fun _ : Fin 2 ↦ (1 : ℝ) := Matrix.diagonal_one.symm
  have hrel₁ : IsPrecondRelBounded P₁ d₁ ((1 / 2) * precondChi P₀ d₁)
      ((1 / 2) * precondKappa P₀ d₁) := by
    change IsPrecondRelBounded (momentumPrecondStep (1 / 2) P₀ d₁) d₁
      ((1 / 2) * precondChi P₀ d₁) ((1 / 2) * precondKappa P₀ d₁)
    rw [hP₀_diag, show d₁ = Matrix.diagonal (q_diag x₁) from hd_eq x₁]
    exact isPrecondRelBounded_momentumPrecondStep_diagonal (fun _ ↦ one_pos) (hq_pos x₁)
      (by norm_num)
  have hmin_lt : min ((1 / 2 : ℝ) * precondChi P₀ d₁) (1 / 2) < 1 :=
    (min_le_right _ _).trans_lt (by norm_num)
  have hκ_pos : 0 < precondKappa P₀ d₁ := by
    have hmaxP : diagMax P₀ = 1 := by rw [hP₀_diag, diagMax_def]; simp
    have hmind_le : diagMin d₁ ≤ 7 / 8 := (diagMin_le d₁ 0).trans
      (by simpa only [d₁, hd_eq x₁, Matrix.diagonal_apply_eq] using hq_0_hi x₁)
    have hmind_pos : 0 < diagMin d₁ := diagMin_pos fun i ↦ by
      simpa only [d₁, hd_eq x₁, Matrix.diagonal_apply_eq] using hq_pos x₁ i
    have hgt : 0 < diagMax P₀ / diagMin d₁ - 1 := by
      rw [hmaxP, sub_pos, lt_div_iff₀ hmind_pos]; linarith
    exact hgt.trans_le (div_sub_one_le_precondKappa P₀ d₁)
  have hδ₀_minus_lt : tightDeltaMinus P₀ d₀ < 1 := by
    change tightDeltaMinus P₀ (hessianDiag f x₀) < 1
    rw [hP₀_diag, hd_eq x₀, tightDeltaMinus_diagonal (hq_pos x₀), Finset.sup'_lt_iff]
    exact fun i _ ↦ sub_lt_self 1 (div_pos one_pos (hq_pos x₀ i))
  have hδ₀_plus_nonneg : 0 ≤ tightDeltaPlus P₀ d₀ := by
    change 0 ≤ tightDeltaPlus P₀ (hessianDiag f x₀)
    rw [hP₀_diag, hd_eq x₀, tightDeltaPlus_diagonal (hq_pos x₀)]
    have h0 : 0 ≤ 1 / q_diag x₀ 0 - 1 :=
      sub_nonneg.mpr ((one_le_div (hq_pos x₀ 0)).mpr ((hq_0_hi x₀).trans (by norm_num)))
    exact h0.trans (Finset.le_sup' (fun i ↦ 1 / q_diag x₀ i - 1) (Finset.mem_univ 0))
  refine ⟨f, x₀, 1 / 2, 1 / 2, hcd_f, hsc, ?_, ?_, hsigma, ?_, hrel₁, hκ_pos, ?_, ?_⟩
  · intro x
    rw [hd_eq x, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    have h0 := hq_0_hi x
    have h1 : q_diag x 1 = 2 := rfl
    linarith
  · refine ⟨0, EuclideanSpace.single 0 Real.pi, fun heq ↦ ?_⟩
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [hd_eq 0, hd_eq (EuclideanSpace.single 0 Real.pi), Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq] at h00
    change φ₀'' 0 = φ₀'' ((EuclideanSpace.single (0 : Fin 2) Real.pi).ofLp 0) at h00
    simp [φ₀''] at h00
    linarith
  · exact tightDelta_hessianMatrix_momentumPrecondStep_le
      (hcd_f.contDiffAt.of_le (by simp)) (by norm_num) hmin_lt
      Matrix.PosDef.one.posSemidef (hd_pd x₁) hrel₁.1 (by norm_num) (hsigma x₁).2
  · intro s
    exact (precondDualNorm_momentumPrecondStep_sq_le_of_precondKappa
      Matrix.isDiag_one Matrix.PosDef.one (isDiag_hessianDiag f x₁) (hd_pd x₁)
      (by norm_num) (by norm_num) s).2 hκ_pos
  · exact tightDeltaPlus_momentumPrecondStep_le_of_isDiagStrongSelfConcordant hsc zero_le_one
      (by norm_num) Matrix.PosDef.one (hd_pd x₁)
      (isPrecondRelBounded_tightDeltaMinus_tightDeltaPlus Matrix.isSymm_one (hd_pd x₀))
      hδ₀_minus_lt hδ₀_plus_nonneg (by norm_num)

end BenchmarkWitness

end Papers.arxiv_2210_11869
