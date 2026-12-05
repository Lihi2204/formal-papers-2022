module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, "On an eigenvalue property
   of Summation-By-Parts operators", arXiv:2201.01193v1, https://arxiv.org/abs/2201.01193v1.
   Original paper copyright (c) 2022 Viktor Linders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01193.ImaginaryEigenvalues

/-!
# Artificial-Dissipation Perturbations Reclaiming the SBP Eigenvalue Property

Constructive perturbation theory from Section 3 of V. Linders,
*On an eigenvalue property of Summation-By-Parts operators* (`arXiv:2201.01193`), showing that
every nullspace consistent Summation-By-Parts operator of order $q$ lacking the SBP eigenvalue
property admits an arbitrarily small symmetric positive semidefinite artificial-dissipation
perturbation $D_+' = D_+ + \frac{1}{2} H^{-1} S'$ of order $q$ on the same grid that satisfies both
nullspace consistency and the eigenvalue property:

1. **General dissipation perturbations** (`SBPOperator.perturb`): replacing $D_\pm$ by
   $D_\pm \pm \frac{1}{2} H^{-1} S'$ and $S$ by $S + S'$ for $S' \ge 0$ with
   $S' \mathbf{x}^j = \mathbf{0}$ ($0 \le j \le q$) preserves order-$q$ SBP structure and shifts
   $\tilde{D}_+$ to $\tilde{D}_+ + \frac{1}{2} H^{-1} S'$.
2. **Conjugate-pair outer-product dissipation** (`conjPairOuter`): real symmetric positive
   semidefinite matrix realizing $(H \mathbf{w})(H \mathbf{w})^* +
   (H \overline{\mathbf{w}})(H \overline{\mathbf{w}})^*$, with exact $H$-inner-product action and
   quadratic form $|\langle \mathbf{w}, \mathbf{z} \rangle_H|^2 +
   |\langle \overline{\mathbf{w}}, \mathbf{z} \rangle_H|^2$.
3. **Imaginary-eigenspace dissipation** (`SBPOperator.unitImaginaryPerturbationS`): summing
   `conjPairOuter op.H` over $H$-orthonormal bases of all upper-half-plane imaginary eigenspaces of
   $\tilde{D}_+$ annihilates $\mathbf{x}^0, \dots, \mathbf{x}^q$ under nullspace consistency,
   preserves non-imaginary eigenpairs ($\mathrm{Re}(\lambda) \neq 0$), shifts purely imaginary
   eigenpairs $(\lambda, \mathbf{w})$ to $(\lambda + c / 2, \mathbf{w})$, and enforces both
   `HasEigenvalueProperty` and `IsNullspaceConsistent` for all $c > 0$.
4. **Arbitrarily small stabilizing SBP perturbations** (`SBPOperator.exists_perturbed_sbpOperator`,
   `\label{thm:perturbed_SBP}`): bound $N(D_+' - D_+) \le \varepsilon$ for any real matrix seminorm
   $N$ and $\varepsilon > 0$, specialized to Frobenius, elementwise sup, and $L^\infty$ operator
   norms, and instantiated on `counterexampleSBP`.

## Main declarations

- `Papers.arxiv_2201_01193`: `conjPairOuter`, `conjPairOuter_def`,
  `posSemidef_conjPairOuter`, `transpose_conjPairOuter`, `map_algebraMap_conjPairOuter`,
  `exists_perturbed_counterexampleSBP`.
- `Papers.arxiv_2201_01193.SBPOperator`: `SBPOperator.perturb`,
  `SBPOperator.perturb_DPlus`, `SBPOperator.perturb_DMinus`, `SBPOperator.perturb_H`,
  `SBPOperator.perturb_S`, `SBPOperator.perturb_p₀`, `SBPOperator.perturb_pₙ`,
  `SBPOperator.perturb_x`, `SBPOperator.perturb_DPlus_sub`, `SBPOperator.tildeDPlus_perturb`,
  `SBPOperator.isSBPOperatorPair_perturb`, `SBPOperator.map_conjPairOuter_mulVec`,
  `SBPOperator.star_dotProduct_map_conjPairOuter_mulVec`,
  `SBPOperator.re_star_dotProduct_map_conjPairOuter_mulVec`,
  `SBPOperator.map_inv_H_mul_conjPairOuter_mulVec`,
  `SBPOperator.conjPairOuter_mulVec_of_innerH_eq_zero`, `SBPOperator.posImaginaryEigenvalues`,
  `SBPOperator.posImaginaryEigenvalues_def`, `SBPOperator.mem_posImaginaryEigenvalues`,
  `SBPOperator.nonempty_posImaginaryEigenvalues_of_not_hasEigenvalueProperty`,
  `SBPOperator.tildeEigenspace`, `SBPOperator.tildeEigenspace_def`,
  `SBPOperator.mem_tildeEigenspace_iff`, `SBPOperator.tildeEigenspaceBasis`,
  `SBPOperator.tildeEigenspaceBasis_mem`, `SBPOperator.innerH_tildeEigenspaceBasis`,
  `SBPOperator.span_tildeEigenspaceBasis`, `SBPOperator.tildeEigenspaceBasis_ne_zero`,
  `SBPOperator.normH_tildeEigenspaceBasis`, `SBPOperator.isComplexEigenpair_tildeEigenspaceBasis`,
  `SBPOperator.unitImaginaryPerturbationS`, `SBPOperator.unitImaginaryPerturbationS_def`,
  `SBPOperator.posSemidef_unitImaginaryPerturbationS`,
  `SBPOperator.posSemidef_smul_unitImaginaryPerturbationS`,
  `SBPOperator.mulVec_unitImaginaryPerturbationS_pow`,
  `SBPOperator.mulVec_smul_unitImaginaryPerturbationS_pow`,
  `SBPOperator.re_star_dotProduct_map_unitImaginaryPerturbationS_mulVec`,
  `SBPOperator.isComplexEigenpair_perturb_of_re_ne_zero`,
  `SBPOperator.isComplexEigenpair_perturb_of_re_eq_zero_of_pos_im`,
  `SBPOperator.isComplexEigenpair_perturb_tildeEigenspaceBasis`,
  `SBPOperator.isComplexEigenpair_perturb_of_re_eq_zero`,
  `SBPOperator.hasEigenvalueProperty_perturb_unitImaginaryPerturbationS`,
  `SBPOperator.isNullspaceConsistent_perturb_unitImaginaryPerturbationS`,
  `SBPOperator.perturb_DPlus_ne_of_not_hasEigenvalueProperty`,
  `SBPOperator.unitImaginaryPerturbationS_ne_zero`,
  `SBPOperator.exists_perturbed_hasEigenvalueProperty`,
  `SBPOperator.exists_perturbed_sbpOperator`,
  `SBPOperator.exists_perturbed_sbpOperator_frobenius`,
  `SBPOperator.exists_perturbed_sbpOperator_elementwise`,
  `SBPOperator.exists_perturbed_sbpOperator_linftyOp`.

## Source correspondence

- `SBPeig.tex` (`\label{sec:Perturbations}`, lines 205–342):
  - Dissipation perturbation $D_+' = D_+ + \frac{1}{2} H^{-1} S'$ and order-$q$ SBP preservation
    (lines 207–208, 314–322): `SBPOperator.perturb`, `SBPOperator.tildeDPlus_perturb`,
    `SBPOperator.isSBPOperatorPair_perturb`.
  - Conjugate-pair outer-product dissipation $S'$ and grid-monomial annihilation (lines 306–322):
    `conjPairOuter`, `posSemidef_conjPairOuter`, `map_algebraMap_conjPairOuter`,
    `SBPOperator.map_conjPairOuter_mulVec`, `SBPOperator.unitImaginaryPerturbationS`,
    `SBPOperator.posSemidef_unitImaginaryPerturbationS`,
    `SBPOperator.mulVec_unitImaginaryPerturbationS_pow`.
  - Non-imaginary eigenpair preservation and imaginary eigenpair shift (lines 324–335):
    `SBPOperator.isComplexEigenpair_perturb_of_re_ne_zero`,
    `SBPOperator.isComplexEigenpair_perturb_tildeEigenspaceBasis`,
    `SBPOperator.isComplexEigenpair_perturb_of_re_eq_zero`,
    `SBPOperator.hasEigenvalueProperty_perturb_unitImaginaryPerturbationS`,
    `SBPOperator.isNullspaceConsistent_perturb_unitImaginaryPerturbationS`.
  - `\label{thm:perturbed_SBP}` (Theorem 2, lines 299–340):
    `SBPOperator.exists_perturbed_sbpOperator`,
    `SBPOperator.exists_perturbed_hasEigenvalueProperty`,
    `SBPOperator.exists_perturbed_sbpOperator_frobenius`,
    `SBPOperator.exists_perturbed_sbpOperator_elementwise`,
    `SBPOperator.exists_perturbed_sbpOperator_linftyOp`, `exists_perturbed_counterexampleSBP`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_01193

/-! ### 1. General Artificial-Dissipation Perturbations of SBP Operators -/

namespace SBPOperator

section GeneralPerturb

variable {n q : ℕ} {a b : ℝ}

private theorem half_inv_H_sbp_parts (op : SBPOperator n q a b)
    {S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS' : S'.PosSemidef) :
    op.H * ((1 / 2 : ℝ) • (op.H⁻¹ * S')) = (1 / 2 : ℝ) • S' ∧
      ((1 / 2 : ℝ) • (op.H⁻¹ * S'))ᵀ * op.H = (1 / 2 : ℝ) • S' := by
  have hS'_tr : S'ᵀ = S' := Matrix.isHermitian_iff_isSymm.mp hS'.isHermitian
  exact ⟨by rw [Matrix.mul_smul, ← Matrix.mul_assoc, op.mul_inv_H, Matrix.one_mul],
    by rw [Matrix.transpose_smul, Matrix.transpose_mul, hS'_tr, op.transpose_inv_H,
      Matrix.smul_mul, Matrix.mul_assoc, op.inv_H_mul, Matrix.mul_one]⟩

/-- Perturbation of an `SBPOperator n q a b` by a symmetric positive semidefinite dissipation
matrix $S'$ annihilating $\mathbf{x}^j$ ($0 \le j \le q$): replaces $D_+$ by
$D_+ + \frac{1}{2} H^{-1} S'$, $D_-$ by $D_- - \frac{1}{2} H^{-1} S'$, and $S$ by $S + S'$ while
preserving $H$, $\mathbf{p}_0$, $\mathbf{p}_n$, $\mathbf{x}$, and accuracy order $q$. -/
noncomputable def perturb (op : SBPOperator n q a b)
    (S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hS' : S'.PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → S' *ᵥ (op.x ^ j) = 0) : SBPOperator n q a b where
  DPlus := op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S')
  DMinus := op.DMinus - (1 / 2 : ℝ) • (op.H⁻¹ * S')
  H := op.H
  S := op.S + S'
  p₀ := op.p₀
  pₙ := op.pₙ
  x := op.x
  lt_endpoints := op.lt_endpoints
  one_le_order := op.one_le_order
  mulVec_DPlus_one := by
    have hS'1 : S' *ᵥ 1 = 0 := by simpa using hpow 0 (Nat.zero_le q)
    rw [Matrix.add_mulVec, op.mulVec_DPlus_one, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      hS'1, Matrix.mulVec_zero, smul_zero, add_zero]
  mulVec_DPlus_pow := fun k hk ↦ by
    rw [Matrix.add_mulVec, op.mulVec_DPlus_pow k hk, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      hpow (k + 1) hk, Matrix.mulVec_zero, smul_zero, add_zero]
  mulVec_DMinus_one := by
    have hS'1 : S' *ᵥ 1 = 0 := by simpa using hpow 0 (Nat.zero_le q)
    rw [Matrix.sub_mulVec, op.mulVec_DMinus_one, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      hS'1, Matrix.mulVec_zero, smul_zero, sub_zero]
  mulVec_DMinus_pow := fun k hk ↦ by
    rw [Matrix.sub_mulVec, op.mulVec_DMinus_pow k hk, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      hpow (k + 1) hk, Matrix.mulVec_zero, smul_zero, sub_zero]
  dotProduct_p₀_pow := op.dotProduct_p₀_pow
  dotProduct_pₙ_pow := op.dotProduct_pₙ_pow
  posDef_H := op.posDef_H
  posSemidef_S := op.posSemidef_S.add hS'
  sbp_DPlus := by
    obtain ⟨hL, hR⟩ := op.half_inv_H_sbp_parts hS'
    have hsum : (1 / 2 : ℝ) • S' + (1 / 2 : ℝ) • S' = S' := by rw [← add_smul]; norm_num
    calc
      op.H * (op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S')) +
          (op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S'))ᵀ * op.H
        = (op.H * op.DPlus + op.DPlusᵀ * op.H) + ((1 / 2 : ℝ) • S' + (1 / 2 : ℝ) • S') := by
          rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul, hL, hR]; abel
      _ = -Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.pₙ op.pₙ + (op.S + S') := by
          rw [op.sbp_DPlus, hsum, add_assoc]
  sbp_DMinus := by
    obtain ⟨hL, hR⟩ := op.half_inv_H_sbp_parts hS'
    calc
      op.H * (op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S')) +
          (op.DMinus - (1 / 2 : ℝ) • (op.H⁻¹ * S'))ᵀ * op.H
        = (op.H * op.DPlus + op.DMinusᵀ * op.H) + ((1 / 2 : ℝ) • S' - (1 / 2 : ℝ) • S') := by
          rw [Matrix.mul_add, Matrix.transpose_sub, Matrix.sub_mul, hL, hR]; abel
      _ = -Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.pₙ op.pₙ := by
          rw [op.sbp_DMinus, sub_self, add_zero]
  injective_x := op.injective_x

section PerturbProjections

variable (op : SBPOperator n q a b) (S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  (hS' : S'.PosSemidef) (hpow : ∀ j : ℕ, j ≤ q → S' *ᵥ (op.x ^ j) = 0)

@[simp] theorem perturb_DPlus :
    (op.perturb S' hS' hpow).DPlus = op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S') := rfl
@[simp] theorem perturb_DMinus :
    (op.perturb S' hS' hpow).DMinus = op.DMinus - (1 / 2 : ℝ) • (op.H⁻¹ * S') := rfl
@[simp] theorem perturb_H : (op.perturb S' hS' hpow).H = op.H := rfl
@[simp] theorem perturb_S : (op.perturb S' hS' hpow).S = op.S + S' := rfl
@[simp] theorem perturb_p₀ : (op.perturb S' hS' hpow).p₀ = op.p₀ := rfl
@[simp] theorem perturb_pₙ : (op.perturb S' hS' hpow).pₙ = op.pₙ := rfl
@[simp] theorem perturb_x : (op.perturb S' hS' hpow).x = op.x := rfl

/-- Difference between the perturbed and original forward SBP differentiation matrices:
$D_+' - D_+ = \frac{1}{2} H^{-1} S'$. -/
theorem perturb_DPlus_sub :
    (op.perturb S' hS' hpow).DPlus - op.DPlus = (1 / 2 : ℝ) • (op.H⁻¹ * S') := by
  rw [perturb_DPlus, add_sub_cancel_left]

/-- Inflow-penalized operator of `op.perturb S' hS' hpow`:
$\tilde{D}_+' = \tilde{D}_+ + \frac{1}{2} H^{-1} S'$. -/
@[simp, grind =] theorem tildeDPlus_perturb :
    (op.perturb S' hS' hpow).tildeDPlus = op.tildeDPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S') := by
  rw [tildeDPlus_def, tildeDPlus_def, perturb_DPlus, perturb_H, perturb_p₀]; abel

end PerturbProjections

/-- Unbundled `IsSBPOperatorPair` witness for the perturbed operator pair. -/
theorem isSBPOperatorPair_perturb (op : SBPOperator n q a b)
    (S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hS' : S'.PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → S' *ᵥ (op.x ^ j) = 0) :
    IsSBPOperatorPair q a b (op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S'))
      (op.DMinus - (1 / 2 : ℝ) • (op.H⁻¹ * S')) :=
  (op.perturb S' hS' hpow).isSBPOperatorPair

end GeneralPerturb
end SBPOperator

/-! ### 2. Conjugate-Pair Outer-Product Dissipation Matrix -/

section ConjPairOuter

private theorem posSemidef_vecMulVec_real {m : ℕ} (u : Fin m → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.transpose_vecMulVec u u)) fun x ↦ ?_
  have hmv : Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
  have hstar : star x = x := rfl
  rw [hstar, hmv, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, ← sq]; exact sq_nonneg _

private theorem posSemidef_smul_of_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  have hsymm : (c • M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.isHermitian_iff_isSymm.mp hM.isHermitian]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hM.dotProduct_mulVec_nonneg x)

/-- Real symmetric positive semidefinite outer-product dissipation matrix associated with a complex
vector $\mathbf{w} \in \mathbb{C}^m$ and a real matrix $H \in \mathbb{R}^{m \times m}$:
$2 \bigl((H \mathrm{Re}\,\mathbf{w})(H \mathrm{Re}\,\mathbf{w})^\top +
(H \mathrm{Im}\,\mathbf{w})(H \mathrm{Im}\,\mathbf{w})^\top\bigr)$, whose complexification equals
$(H \mathbf{w})(H \mathbf{w})^* + (H \overline{\mathbf{w}})(H \overline{\mathbf{w}})^*$. -/
def conjPairOuter {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℂ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (2 : ℝ) • (Matrix.vecMulVec (H *ᵥ fun i ↦ (w i).re) (H *ᵥ fun i ↦ (w i).re) +
    Matrix.vecMulVec (H *ᵥ fun i ↦ (w i).im) (H *ᵥ fun i ↦ (w i).im))

theorem conjPairOuter_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℂ) :
    conjPairOuter H w = (2 : ℝ) •
      (Matrix.vecMulVec (H *ᵥ fun i ↦ (w i).re) (H *ᵥ fun i ↦ (w i).re) +
        Matrix.vecMulVec (H *ᵥ fun i ↦ (w i).im) (H *ᵥ fun i ↦ (w i).im)) := rfl

/-- `conjPairOuter H w` is symmetric positive semidefinite for all `H` and `w`. -/
theorem posSemidef_conjPairOuter {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℂ) :
    (conjPairOuter H w).PosSemidef := by
  rw [conjPairOuter_def]
  exact posSemidef_smul_of_nonneg
    ((posSemidef_vecMulVec_real _).add (posSemidef_vecMulVec_real _)) (by norm_num)

@[simp] theorem transpose_conjPairOuter {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℂ) :
    (conjPairOuter H w)ᵀ = conjPairOuter H w :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_conjPairOuter H w).isHermitian

private theorem map_algebraMap_mulVec_real {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    M.map (algebraMap ℝ ℂ) *ᵥ (fun k ↦ (u k : ℂ)) = fun i ↦ (((M *ᵥ u) i : ℝ) : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem map_mulVec_re_add_im {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℂ)
    (i : Fin m) : (H.map (algebraMap ℝ ℂ) *ᵥ w) i = (((H *ᵥ fun k ↦ (w k).re) i : ℝ) : ℂ) +
      Complex.I * (((H *ᵥ fun k ↦ (w k).im) i : ℝ) : ℂ) := by
  have hw : w = (fun k ↦ ((w k).re : ℂ)) + Complex.I • (fun k ↦ ((w k).im : ℂ)) := by
    ext k; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]
  conv_lhs => rw [hw]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, map_algebraMap_mulVec_real,
    map_algebraMap_mulVec_real, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Complexification of `conjPairOuter H w` equals the Hermitian conjugate-pair outer-product sum
$(H \mathbf{w})(H \mathbf{w})^* + (H \overline{\mathbf{w}})(H \overline{\mathbf{w}})^*$. -/
theorem map_algebraMap_conjPairOuter {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℂ) :
    (conjPairOuter H w).map (algebraMap ℝ ℂ) =
      Matrix.vecMulVec (H.map (algebraMap ℝ ℂ) *ᵥ w) (star (H.map (algebraMap ℝ ℂ) *ᵥ w)) +
        Matrix.vecMulVec (H.map (algebraMap ℝ ℂ) *ᵥ star w)
          (star (H.map (algebraMap ℝ ℂ) *ᵥ star w)) := by
  ext i j
  have hre_sw : (fun k ↦ (star (w k)).re) = fun k ↦ (w k).re :=
    funext fun k ↦ Complex.conj_re (w k)
  have him_sw : (fun k ↦ (star (w k)).im) = -(fun k ↦ (w k).im) :=
    funext fun k ↦ Complex.conj_im (w k)
  have hsw_mv : ∀ k : Fin m, (H.map (algebraMap ℝ ℂ) *ᵥ star w) k =
      (((H *ᵥ fun l ↦ (w l).re) k : ℝ) : ℂ) -
        Complex.I * (((H *ᵥ fun l ↦ (w l).im) k : ℝ) : ℂ) := fun k ↦ by
    rw [map_mulVec_re_add_im]
    simp only [Pi.star_apply, hre_sw, him_sw, Matrix.mulVec_neg, Pi.neg_apply, Complex.ofReal_neg,
      mul_neg, sub_eq_add_neg]
  rw [conjPairOuter_def]
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  rw [map_mulVec_re_add_im, map_mulVec_re_add_im, hsw_mv, hsw_mv]
  set ui : ℂ := (((H *ᵥ fun k ↦ (w k).re) i : ℝ) : ℂ)
  set uj : ℂ := (((H *ᵥ fun k ↦ (w k).re) j : ℝ) : ℂ)
  set vi : ℂ := (((H *ᵥ fun k ↦ (w k).im) i : ℝ) : ℂ)
  set vj : ℂ := (((H *ᵥ fun k ↦ (w k).im) j : ℝ) : ℂ)
  rw [star_add, star_sub, star_mul, show star uj = uj from Complex.conj_ofReal _,
    show star vj = vj from Complex.conj_ofReal _,
    show star (Complex.I : ℂ) = -Complex.I from Complex.conj_I]
  change ((2 * (((H *ᵥ fun k ↦ (w k).re) i) * ((H *ᵥ fun k ↦ (w k).re) j) +
      ((H *ᵥ fun k ↦ (w k).im) i) * ((H *ᵥ fun k ↦ (w k).im) j)) : ℝ) : ℂ) = _
  push_cast
  calc
    2 * (ui * uj + vi * vj)
      = 2 * (ui * uj - (Complex.I * Complex.I) * (vi * vj)) := by rw [Complex.I_mul_I]; ring
    _ = (ui + Complex.I * vi) * (uj + vj * -Complex.I) +
          (ui - Complex.I * vi) * (uj - vj * -Complex.I) := by ring

end ConjPairOuter

namespace SBPOperator

section ConjPairOuterAction
variable {n q : ℕ} {a b : ℝ}

private theorem vecMulVec_star_mulVec {m : ℕ} (x y z : Fin m → ℂ) :
    Matrix.vecMulVec x (star y) *ᵥ z = (star y ⬝ᵥ z) • x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

private theorem star_H_map_mulVec_dotProduct (op : SBPOperator n q a b) (w z : Fin (n + 1) → ℂ) :
    star (op.H.map (algebraMap ℝ ℂ) *ᵥ w) ⬝ᵥ z = op.innerH w z := by
  have hconj : (op.H.map (algebraMap ℝ ℂ))ᴴ = op.H.map (algebraMap ℝ ℂ) := by
    ext i j; have hsymm : op.H j i = op.H i j := congrFun (congrFun op.transpose_H i) j
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, hsymm]
  rw [Matrix.star_mulVec, hconj, ← Matrix.dotProduct_mulVec, ← op.innerH_def]

/-- Action of the complexified conjugate-pair outer-product matrix `conjPairOuter op.H w` on `z`:
$S'_w \mathbf{z} = \langle \mathbf{w}, \mathbf{z} \rangle_H (H \mathbf{w}) +
\langle \overline{\mathbf{w}}, \mathbf{z} \rangle_H (H \overline{\mathbf{w}})$. -/
theorem map_conjPairOuter_mulVec (op : SBPOperator n q a b) (w z : Fin (n + 1) → ℂ) :
    (conjPairOuter op.H w).map (algebraMap ℝ ℂ) *ᵥ z =
      op.innerH w z • (op.H.map (algebraMap ℝ ℂ) *ᵥ w) +
        op.innerH (star w) z • (op.H.map (algebraMap ℝ ℂ) *ᵥ star w) := by
  rw [map_algebraMap_conjPairOuter, Matrix.add_mulVec, vecMulVec_star_mulVec,
    vecMulVec_star_mulVec, op.star_H_map_mulVec_dotProduct, op.star_H_map_mulVec_dotProduct]

/-- Exact complex quadratic form of `conjPairOuter op.H w` on `z : Fin (n + 1) → ℂ`:
$\mathbf{z}^* S'_w \mathbf{z} = |\langle \mathbf{w}, \mathbf{z} \rangle_H|^2 +
|\langle \overline{\mathbf{w}}, \mathbf{z} \rangle_H|^2$. -/
theorem star_dotProduct_map_conjPairOuter_mulVec (op : SBPOperator n q a b)
    (w z : Fin (n + 1) → ℂ) :
    star z ⬝ᵥ ((conjPairOuter op.H w).map (algebraMap ℝ ℂ) *ᵥ z) =
      ((Complex.normSq (op.innerH w z) + Complex.normSq (op.innerH (star w) z) : ℝ) : ℂ) := by
  have hmul_star : ∀ c : ℂ, c * star c = (Complex.normSq c : ℂ) := fun c ↦ Complex.mul_conj c
  rw [op.map_conjPairOuter_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← op.innerH_def, ← op.innerH_def, op.innerH_comm_star w z,
    op.innerH_comm_star (star w) z, hmul_star, hmul_star, Complex.ofReal_add]

/-- Real-part quadratic form identity for `conjPairOuter op.H w`. -/
theorem re_star_dotProduct_map_conjPairOuter_mulVec (op : SBPOperator n q a b)
    (w z : Fin (n + 1) → ℂ) :
    (star z ⬝ᵥ ((conjPairOuter op.H w).map (algebraMap ℝ ℂ) *ᵥ z)).re =
      Complex.normSq (op.innerH w z) + Complex.normSq (op.innerH (star w) z) := by
  rw [op.star_dotProduct_map_conjPairOuter_mulVec, Complex.ofReal_re]

private theorem map_algebraMap_mul_eq {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem inv_H_map_mul_H_map (op : SBPOperator n q a b) :
    op.H⁻¹.map (algebraMap ℝ ℂ) * op.H.map (algebraMap ℝ ℂ) = 1 := by
  rw [← map_algebraMap_mul_eq, op.inv_H_mul]
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Action of $H^{-1} S'_w$ on $\mathbf{z} \in \mathbb{C}^{n+1}$:
$(H^{-1} S'_w) \mathbf{z} = \langle \mathbf{w}, \mathbf{z} \rangle_H \mathbf{w} +
\langle \overline{\mathbf{w}}, \mathbf{z} \rangle_H \overline{\mathbf{w}}$. -/
theorem map_inv_H_mul_conjPairOuter_mulVec (op : SBPOperator n q a b) (w z : Fin (n + 1) → ℂ) :
    (op.H⁻¹ * conjPairOuter op.H w).map (algebraMap ℝ ℂ) *ᵥ z =
      op.innerH w z • w + op.innerH (star w) z • star w := by
  rw [map_algebraMap_mul_eq, ← Matrix.mulVec_mulVec, op.map_conjPairOuter_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, op.inv_H_map_mul_H_map, Matrix.one_mulVec, Matrix.one_mulVec]

/-- Any real vector $\mathbf{u} \in \mathbb{R}^{n+1}$ that is $H$-orthogonal to $\mathbf{w}$ lies
in the kernel of `conjPairOuter op.H w`. -/
theorem conjPairOuter_mulVec_of_innerH_eq_zero (op : SBPOperator n q a b)
    {w : Fin (n + 1) → ℂ} {u : Fin (n + 1) → ℝ}
    (horth : op.innerH (fun i ↦ (u i : ℂ)) w = 0) : conjPairOuter op.H w *ᵥ u = 0 := by
  set uc : Fin (n + 1) → ℂ := fun i ↦ (u i : ℂ)
  have hstar_uc : star uc = uc := funext fun i ↦ Complex.conj_ofReal (u i)
  have hwu : op.innerH w uc = 0 := by rw [op.innerH_comm_star uc w, horth, star_zero]
  have hswu : op.innerH (star w) uc = 0 := by rw [← hstar_uc, op.innerH_star_star, hwu, star_zero]
  have hcplx : (conjPairOuter op.H w).map (algebraMap ℝ ℂ) *ᵥ uc = 0 := by
    rw [op.map_conjPairOuter_mulVec, hwu, hswu, zero_smul, zero_smul, add_zero]
  rw [map_algebraMap_mulVec_real] at hcplx
  ext i; exact Complex.ofReal_eq_zero.mp (congrFun hcplx i)

end ConjPairOuterAction

/-! ### 3. Imaginary-Eigenspace Orthonormal Bases and Unit Perturbation Matrix -/

section ImaginaryPerturbation

variable {n q : ℕ} {a b : ℝ}

/-- Finite set of purely imaginary eigenvalues $\lambda$ of $\tilde{D}_+$ in the open upper
half-plane ($\mathrm{Re}(\lambda) = 0$ and $\mathrm{Im}(\lambda) > 0$). -/
noncomputable def posImaginaryEigenvalues (op : SBPOperator n q a b) : Finset ℂ :=
  op.imaginaryEigenvalues.filter (fun lam : ℂ ↦ 0 < lam.im)

theorem posImaginaryEigenvalues_def (op : SBPOperator n q a b) :
    op.posImaginaryEigenvalues = op.imaginaryEigenvalues.filter (fun lam : ℂ ↦ 0 < lam.im) := rfl

@[simp, grind =] theorem mem_posImaginaryEigenvalues (op : SBPOperator n q a b) {lam : ℂ} :
    lam ∈ op.posImaginaryEigenvalues ↔
      (∃ w : Fin (n + 1) → ℂ, IsComplexEigenpair op.tildeDPlus lam w) ∧
        lam.re = 0 ∧ 0 < lam.im := by
  rw [posImaginaryEigenvalues_def, Finset.mem_filter, op.mem_imaginaryEigenvalues, and_assoc]

/-- If `op` is nullspace consistent yet lacks the eigenvalue property, then
`op.posImaginaryEigenvalues` is nonempty. -/
theorem nonempty_posImaginaryEigenvalues_of_not_hasEigenvalueProperty
    {op : SBPOperator n q a b} (hnc : op.IsNullspaceConsistent)
    (hnot : ¬ op.HasEigenvalueProperty) : op.posImaginaryEigenvalues.Nonempty := by
  obtain ⟨lam, w, heig, hre, hne, _, _⟩ :=
    op.exists_nonzero_imaginary_eigenpair_of_not_hasEigenvalueProperty hnc hnot
  have him_ne : lam.im ≠ 0 := fun him ↦
    hne (Complex.ext (by simpa using hre) (by simpa using him))
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · refine ⟨star lam, op.mem_posImaginaryEigenvalues.mpr ⟨⟨star w, heig.conj⟩, by simpa using hre,
      by change 0 < (starRingEnd ℂ lam).im; rw [Complex.conj_im]; linarith⟩⟩
  · exact ⟨lam, op.mem_posImaginaryEigenvalues.mpr ⟨⟨w, heig⟩, hre, him_pos⟩⟩

/-- Complex $\lambda$-eigenspace $\ker(\tilde{D}_+ - \lambda I) \subseteq \mathbb{C}^{n+1}$ of
$\tilde{D}_+$. -/
noncomputable def tildeEigenspace (op : SBPOperator n q a b) (lam : ℂ) :
    Submodule ℂ (Fin (n + 1) → ℂ) :=
  Module.End.eigenspace (op.tildeDPlus.map (algebraMap ℝ ℂ)).mulVecLin lam

theorem tildeEigenspace_def (op : SBPOperator n q a b) (lam : ℂ) :
    op.tildeEigenspace lam =
      Module.End.eigenspace (op.tildeDPlus.map (algebraMap ℝ ℂ)).mulVecLin lam := rfl

@[simp, grind =] theorem mem_tildeEigenspace_iff (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} :
    w ∈ op.tildeEigenspace lam ↔ op.tildeDPlus.map (algebraMap ℝ ℂ) *ᵥ w = lam • w := by
  rw [tildeEigenspace_def, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

/-- Chosen $H$-orthonormal basis of `op.tildeEigenspace lam`. -/
noncomputable def tildeEigenspaceBasis (op : SBPOperator n q a b) (lam : ℂ) :
    Fin (Module.finrank ℂ (op.tildeEigenspace lam)) → (Fin (n + 1) → ℂ) :=
  (op.exists_orthonormalH_basis (op.tildeEigenspace lam)).choose

theorem tildeEigenspaceBasis_mem (op : SBPOperator n q a b) (lam : ℂ)
    (k : Fin (Module.finrank ℂ (op.tildeEigenspace lam))) :
    op.tildeEigenspaceBasis lam k ∈ op.tildeEigenspace lam :=
  (op.exists_orthonormalH_basis (op.tildeEigenspace lam)).choose_spec.1 k

@[simp] theorem innerH_tildeEigenspaceBasis (op : SBPOperator n q a b) (lam : ℂ)
    (j k : Fin (Module.finrank ℂ (op.tildeEigenspace lam))) :
    op.innerH (op.tildeEigenspaceBasis lam j) (op.tildeEigenspaceBasis lam k) =
      if j = k then 1 else 0 :=
  (op.exists_orthonormalH_basis (op.tildeEigenspace lam)).choose_spec.2.1 j k

theorem span_tildeEigenspaceBasis (op : SBPOperator n q a b) (lam : ℂ) :
    Submodule.span ℂ (Set.range (op.tildeEigenspaceBasis lam)) = op.tildeEigenspace lam :=
  (op.exists_orthonormalH_basis (op.tildeEigenspace lam)).choose_spec.2.2

theorem tildeEigenspaceBasis_ne_zero (op : SBPOperator n q a b) (lam : ℂ)
    (k : Fin (Module.finrank ℂ (op.tildeEigenspace lam))) : op.tildeEigenspaceBasis lam k ≠ 0 := by
  intro h0
  have h1 : op.innerH (op.tildeEigenspaceBasis lam k) (op.tildeEigenspaceBasis lam k) = 1 := by simp
  rw [h0, op.innerH_zero_left] at h1; exact zero_ne_one h1

@[simp] theorem normH_tildeEigenspaceBasis (op : SBPOperator n q a b) (lam : ℂ)
    (k : Fin (Module.finrank ℂ (op.tildeEigenspace lam))) :
    op.normH (op.tildeEigenspaceBasis lam k) = 1 := by simp [op.normH_def]

/-- Every vector in `op.tildeEigenspaceBasis lam` forms a complex eigenpair of `op.tildeDPlus`. -/
theorem isComplexEigenpair_tildeEigenspaceBasis (op : SBPOperator n q a b) (lam : ℂ)
    (k : Fin (Module.finrank ℂ (op.tildeEigenspace lam))) :
    IsComplexEigenpair op.tildeDPlus lam (op.tildeEigenspaceBasis lam k) :=
  ⟨op.tildeEigenspaceBasis_ne_zero lam k,
    op.mem_tildeEigenspace_iff.mp (op.tildeEigenspaceBasis_mem lam k)⟩

/-- Unit-weight conjugate-paired artificial dissipation matrix
$S'_1 = \sum_{\lambda \in \Lambda_+,\, k}
\bigl((H \mathbf{w}_{\lambda,k})(H \mathbf{w}_{\lambda,k})^* +
(H \overline{\mathbf{w}}_{\lambda,k})(H \overline{\mathbf{w}}_{\lambda,k})^*\bigr)$,
summed over the upper-half-plane imaginary eigenvalues $\Lambda_+$ of $\tilde{D}_+$ and the chosen
$H$-orthonormal basis $\{\mathbf{w}_{\lambda,k}\}_k$ of each $\lambda$-eigenspace. -/
noncomputable def unitImaginaryPerturbationS (op : SBPOperator n q a b) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  ∑ lam ∈ op.posImaginaryEigenvalues,
    ∑ k : Fin (Module.finrank ℂ (op.tildeEigenspace lam)),
      conjPairOuter op.H (op.tildeEigenspaceBasis lam k)

theorem unitImaginaryPerturbationS_def (op : SBPOperator n q a b) :
    op.unitImaginaryPerturbationS = ∑ lam ∈ op.posImaginaryEigenvalues,
      ∑ k : Fin (Module.finrank ℂ (op.tildeEigenspace lam)),
        conjPairOuter op.H (op.tildeEigenspaceBasis lam k) := rfl

private theorem posSemidef_finset_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin m) ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `op.unitImaginaryPerturbationS` is symmetric positive semidefinite. -/
theorem posSemidef_unitImaginaryPerturbationS (op : SBPOperator n q a b) :
    op.unitImaginaryPerturbationS.PosSemidef := by
  rw [unitImaginaryPerturbationS_def]
  exact posSemidef_finset_sum _ _ fun lam _ ↦
    posSemidef_finset_sum _ _ fun k _ ↦ posSemidef_conjPairOuter op.H _

/-- For `0 ≤ c`, `c • op.unitImaginaryPerturbationS` is positive semidefinite. -/
theorem posSemidef_smul_unitImaginaryPerturbationS (op : SBPOperator n q a b) {c : ℝ}
    (hc : 0 ≤ c) : (c • op.unitImaginaryPerturbationS).PosSemidef :=
  posSemidef_smul_of_nonneg op.posSemidef_unitImaginaryPerturbationS hc

/-- Under nullspace consistency, `op.unitImaginaryPerturbationS` annihilates `op.x ^ j` ($j \le q$).
-/
theorem mulVec_unitImaginaryPerturbationS_pow {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) {j : ℕ} (hj : j ≤ q) :
    op.unitImaginaryPerturbationS *ᵥ (op.x ^ j) = 0 := by
  rw [unitImaginaryPerturbationS_def, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun lam hlam ↦ ?_
  rw [Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun k _ ↦ op.conjPairOuter_mulVec_of_innerH_eq_zero
    (op.innerH_pow_eq_zero_of_re_eq_zero hnc (op.isComplexEigenpair_tildeEigenspaceBasis lam k)
      (op.mem_posImaginaryEigenvalues.mp hlam).2.1 hj)

/-- Under nullspace consistency, `c • op.unitImaginaryPerturbationS` annihilates `op.x ^ j`
($j \le q$) for any $c \in \mathbb{R}$. -/
theorem mulVec_smul_unitImaginaryPerturbationS_pow {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) (c : ℝ) {j : ℕ} (hj : j ≤ q) :
    (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0 := by
  rw [Matrix.smul_mulVec, op.mulVec_unitImaginaryPerturbationS_pow hnc hj, smul_zero]

private theorem map_algebraMap_finset_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin m) ℝ) :
    (∑ i ∈ s, f i).map (algebraMap ℝ ℂ) = ∑ i ∈ s, (f i).map (algebraMap ℝ ℂ) := by
  ext a b; simp [Matrix.sum_apply, Complex.ofReal_sum]

private theorem map_algebraMap_smul_eq {m : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) := by ext i j; simp

private theorem map_algebraMap_add_eq {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A + B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := by
  ext i j; simp

/-- Real-part quadratic form expansion of `op.unitImaginaryPerturbationS` on `z : Fin (n + 1) → ℂ`.
-/
theorem re_star_dotProduct_map_unitImaginaryPerturbationS_mulVec (op : SBPOperator n q a b)
    (z : Fin (n + 1) → ℂ) :
    (star z ⬝ᵥ (op.unitImaginaryPerturbationS.map (algebraMap ℝ ℂ) *ᵥ z)).re =
      ∑ lam ∈ op.posImaginaryEigenvalues,
        ∑ k : Fin (Module.finrank ℂ (op.tildeEigenspace lam)),
          (Complex.normSq (op.innerH (op.tildeEigenspaceBasis lam k) z) +
            Complex.normSq (op.innerH (star (op.tildeEigenspaceBasis lam k)) z)) := by
  rw [unitImaginaryPerturbationS_def, map_algebraMap_finset_sum, Matrix.sum_mulVec,
    dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_algebraMap_finset_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ op.re_star_dotProduct_map_conjPairOuter_mulVec _ z

private theorem map_inv_H_mul_unitImaginaryPerturbationS_mulVec (op : SBPOperator n q a b)
    (z : Fin (n + 1) → ℂ) :
    (op.H⁻¹ * op.unitImaginaryPerturbationS).map (algebraMap ℝ ℂ) *ᵥ z =
      ∑ lam ∈ op.posImaginaryEigenvalues,
        ∑ k : Fin (Module.finrank ℂ (op.tildeEigenspace lam)),
          (op.innerH (op.tildeEigenspaceBasis lam k) z • op.tildeEigenspaceBasis lam k +
            op.innerH (star (op.tildeEigenspaceBasis lam k)) z •
              star (op.tildeEigenspaceBasis lam k)) := by
  rw [unitImaginaryPerturbationS_def, Finset.mul_sum, map_algebraMap_finset_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Finset.mul_sum, map_algebraMap_finset_sum, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun k _ ↦ op.map_inv_H_mul_conjPairOuter_mulVec _ z

private theorem inv_H_mul_unitImaginaryPerturbationS_mulVec_of_re_ne_zero
    (op : SBPOperator n q a b) {μ : ℂ} {v : Fin (n + 1) → ℂ}
    (hv : IsComplexEigenpair op.tildeDPlus μ v) (hμ : μ.re ≠ 0) :
    (op.H⁻¹ * op.unitImaginaryPerturbationS).map (algebraMap ℝ ℂ) *ᵥ v = 0 := by
  rw [op.map_inv_H_mul_unitImaginaryPerturbationS_mulVec]
  refine Finset.sum_eq_zero fun lam hlam ↦ ?_
  have hre : lam.re = 0 := (op.mem_posImaginaryEigenvalues.mp hlam).2.1
  have hstar_re : (star lam).re = 0 := by simpa using hre
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hb := op.isComplexEigenpair_tildeEigenspaceBasis lam k
  rw [op.innerH_eq_zero_of_re_eq_zero hb hre hv (fun h ↦ hμ (h ▸ hre)),
    op.innerH_eq_zero_of_re_eq_zero hb.conj hstar_re hv (fun h ↦ hμ (h ▸ hstar_re)),
    zero_smul, zero_smul, add_zero]

private theorem inv_H_mul_unitImaginaryPerturbationS_mulVec_of_pos_im
    (op : SBPOperator n q a b) {lam : ℂ} {w : Fin (n + 1) → ℂ}
    (hw : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0) (him : 0 < lam.im) :
    (op.H⁻¹ * op.unitImaginaryPerturbationS).map (algebraMap ℝ ℂ) *ᵥ w = w := by
  have hmem : lam ∈ op.posImaginaryEigenvalues :=
    op.mem_posImaginaryEigenvalues.mpr ⟨⟨w, hw⟩, hre, him⟩
  rw [op.map_inv_H_mul_unitImaginaryPerturbationS_mulVec, Finset.sum_eq_single lam]
  · have hstar_ne : lam ≠ star lam := fun heq ↦ by
      have him_eq : lam.im = -lam.im := by simpa [Complex.conj_im] using congrArg Complex.im heq
      linarith
    have hstar_re : (star lam).re = 0 := by simpa using hre
    have hdrop :
        (∑ k : Fin (Module.finrank ℂ (op.tildeEigenspace lam)),
          (op.innerH (op.tildeEigenspaceBasis lam k) w • op.tildeEigenspaceBasis lam k +
            op.innerH (star (op.tildeEigenspaceBasis lam k)) w •
              star (op.tildeEigenspaceBasis lam k))) =
        ∑ k : Fin (Module.finrank ℂ (op.tildeEigenspace lam)),
          op.innerH (op.tildeEigenspaceBasis lam k) w • op.tildeEigenspaceBasis lam k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [op.innerH_eq_zero_of_re_eq_zero (op.isComplexEigenpair_tildeEigenspaceBasis lam k).conj
        hstar_re hw hstar_ne, zero_smul, add_zero]
    rw [hdrop]
    exact op.sum_innerH_smul_of_orthonormalH (op.innerH_tildeEigenspaceBasis lam)
      (op.span_tildeEigenspaceBasis lam) (op.mem_tildeEigenspace_iff.mpr hw.mulVec_eq)
  · intro μ hμ hne
    have hμ_re : μ.re = 0 := (op.mem_posImaginaryEigenvalues.mp hμ).2.1
    have hμ_im : 0 < μ.im := (op.mem_posImaginaryEigenvalues.mp hμ).2.2
    have hstar_μ_re : (star μ).re = 0 := by simpa using hμ_re
    have hne_star : lam ≠ star μ := fun heq ↦ by
      have him_eq : lam.im = -μ.im := by simpa [Complex.conj_im] using congrArg Complex.im heq
      linarith
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hb := op.isComplexEigenpair_tildeEigenspaceBasis μ k
    rw [op.innerH_eq_zero_of_re_eq_zero hb hμ_re hw hne.symm,
      op.innerH_eq_zero_of_re_eq_zero hb.conj hstar_μ_re hw hne_star,
      zero_smul, zero_smul, add_zero]
  · exact fun hnot ↦ absurd hmem hnot

private theorem inv_H_mul_unitImaginaryPerturbationS_mulVec_of_re_eq_zero
    (op : SBPOperator n q a b) {lam : ℂ} {w : Fin (n + 1) → ℂ}
    (hw : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0) (hlam : lam ≠ 0) :
    (op.H⁻¹ * op.unitImaginaryPerturbationS).map (algebraMap ℝ ℂ) *ᵥ w = w := by
  have him_ne : lam.im ≠ 0 := fun him ↦
    hlam (Complex.ext (by simpa using hre) (by simpa using him))
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · have hstar_re : (star lam).re = 0 := by simpa using hre
    have hstar_im : 0 < (star lam).im := by
      change 0 < (starRingEnd ℂ lam).im; rw [Complex.conj_im]; linarith
    have hconj :=
      op.inv_H_mul_unitImaginaryPerturbationS_mulVec_of_pos_im hw.conj hstar_re hstar_im
    have hstar_mv :
        (op.H⁻¹ * op.unitImaginaryPerturbationS).map (algebraMap ℝ ℂ) *ᵥ star w =
          star ((op.H⁻¹ * op.unitImaginaryPerturbationS).map (algebraMap ℝ ℂ) *ᵥ w) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Matrix.map_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.conj_ofReal]
    rw [hstar_mv] at hconj; exact star_injective hconj
  · exact op.inv_H_mul_unitImaginaryPerturbationS_mulVec_of_pos_im hw hre him_pos

private theorem map_tildeDPlus_perturb_smul_mulVec (op : SBPOperator n q a b) (c : ℝ)
    (hS' : (c • op.unitImaginaryPerturbationS).PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0)
    (z : Fin (n + 1) → ℂ) :
    (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).tildeDPlus.map (algebraMap ℝ ℂ) *ᵥ z =
      op.tildeDPlus.map (algebraMap ℝ ℂ) *ᵥ z + ((c / 2 : ℝ) : ℂ) •
        ((op.H⁻¹ * op.unitImaginaryPerturbationS).map (algebraMap ℝ ℂ) *ᵥ z) := by
  have hreal : (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).tildeDPlus =
      op.tildeDPlus + (c / 2 : ℝ) • (op.H⁻¹ * op.unitImaginaryPerturbationS) := by
    rw [op.tildeDPlus_perturb, Matrix.mul_smul, smul_smul]; congr 2; ring
  rw [hreal, map_algebraMap_add_eq, map_algebraMap_smul_eq, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- **Preservation of non-imaginary eigenpairs**: any complex eigenpair $(\lambda, \mathbf{v})$ of
$\tilde{D}_+$ with $\mathrm{Re}(\lambda) \neq 0$ remains an eigenpair of $\tilde{D}_+'$. -/
theorem isComplexEigenpair_perturb_of_re_ne_zero (op : SBPOperator n q a b) {lam : ℂ}
    {v : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam v) (hre : lam.re ≠ 0)
    {c : ℝ} (hS' : (c • op.unitImaginaryPerturbationS).PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0) :
    IsComplexEigenpair (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).tildeDPlus
      lam v := ⟨heig.ne_zero, by
  rw [op.map_tildeDPlus_perturb_smul_mulVec c hS' hpow v,
    op.inv_H_mul_unitImaginaryPerturbationS_mulVec_of_re_ne_zero heig hre, smul_zero, add_zero,
    heig.mulVec_eq]⟩

/-- **Rightward shift of upper-half-plane purely imaginary eigenpairs**: for any complex eigenpair
$(\lambda, \mathbf{w})$ of $\tilde{D}_+$ with $\mathrm{Re}(\lambda) = 0$ and
$\mathrm{Im}(\lambda) > 0$, and $c > 0$, $(\lambda + c / 2, \mathbf{w})$ is a complex eigenpair of
$\tilde{D}_+'$ with $\mathrm{Re}(\lambda + c / 2) > 0$. -/
theorem isComplexEigenpair_perturb_of_re_eq_zero_of_pos_im (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0)
    (him : 0 < lam.im) {c : ℝ} (hc : 0 < c)
    (hS' : (c • op.unitImaginaryPerturbationS).PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0) :
    IsComplexEigenpair (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).tildeDPlus
      (lam + ((c / 2 : ℝ) : ℂ)) w ∧ 0 < (lam + ((c / 2 : ℝ) : ℂ)).re :=
  ⟨⟨heig.ne_zero, by
      rw [op.map_tildeDPlus_perturb_smul_mulVec c hS' hpow w,
        op.inv_H_mul_unitImaginaryPerturbationS_mulVec_of_pos_im heig hre him, heig.mulVec_eq,
        ← add_smul]⟩,
    by rw [Complex.add_re, hre, zero_add, Complex.ofReal_re]; linarith⟩

/-- **Imaginary eigenpair shift on chosen $H$-orthonormal basis vectors**: for every $\lambda$ with
$\mathrm{Re}(\lambda) = 0$ and $\mathrm{Im}(\lambda) > 0$, every $\mathbf{w}_k$ in
`op.tildeEigenspaceBasis lam`, and $c > 0$, $(\lambda + c / 2, \mathbf{w}_k)$ is a complex eigenpair
of $\tilde{D}_+'$ with $\mathrm{Re}(\lambda + c / 2) > 0$. -/
theorem isComplexEigenpair_perturb_tildeEigenspaceBasis (op : SBPOperator n q a b) {lam : ℂ}
    (hre : lam.re = 0) (him : 0 < lam.im)
    (k : Fin (Module.finrank ℂ (op.tildeEigenspace lam))) {c : ℝ} (hc : 0 < c)
    (hS' : (c • op.unitImaginaryPerturbationS).PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0) :
    IsComplexEigenpair (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).tildeDPlus
      (lam + ((c / 2 : ℝ) : ℂ)) (op.tildeEigenspaceBasis lam k) ∧
      0 < (lam + ((c / 2 : ℝ) : ℂ)).re :=
  op.isComplexEigenpair_perturb_of_re_eq_zero_of_pos_im
    (op.isComplexEigenpair_tildeEigenspaceBasis lam k) hre him hc hS' hpow

/-- **Rightward shift of all purely imaginary eigenpairs under nullspace consistency**: for any
complex eigenpair $(\lambda, \mathbf{w})$ of $\tilde{D}_+$ with $\mathrm{Re}(\lambda) = 0$ and any
$c > 0$, $(\lambda + c / 2, \mathbf{w})$ is a complex eigenpair of $\tilde{D}_+'$ with
$\mathrm{Re}(\lambda + c / 2) > 0$. -/
theorem isComplexEigenpair_perturb_of_re_eq_zero {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) {lam : ℂ} {w : Fin (n + 1) → ℂ}
    (heig : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0) {c : ℝ} (hc : 0 < c)
    (hS' : (c • op.unitImaginaryPerturbationS).PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0) :
    IsComplexEigenpair (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).tildeDPlus
      (lam + ((c / 2 : ℝ) : ℂ)) w ∧ 0 < (lam + ((c / 2 : ℝ) : ℂ)).re :=
  ⟨⟨heig.ne_zero, by
      rw [op.map_tildeDPlus_perturb_smul_mulVec c hS' hpow w,
        op.inv_H_mul_unitImaginaryPerturbationS_mulVec_of_re_eq_zero heig hre
          (hnc.eigenvalue_ne_zero heig), heig.mulVec_eq, ← add_smul]⟩,
    by rw [Complex.add_re, hre, zero_add, Complex.ofReal_re]; linarith⟩

/-- Under nullspace consistency, for every $c > 0$,
`op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow` satisfies the SBP eigenvalue property. -/
theorem hasEigenvalueProperty_perturb_unitImaginaryPerturbationS {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) {c : ℝ} (hc : 0 < c)
    (hS' : (c • op.unitImaginaryPerturbationS).PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0) :
    (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).HasEigenvalueProperty := by
  set op' := op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow
  rw [op'.hasEigenvalueProperty_iff]
  intro ν z heig'; by_contra hnot_pos
  have hν_re : ν.re = 0 :=
    le_antisymm (not_lt.mp hnot_pos) (op'.re_nonneg_of_isComplexEigenpair heig')
  have hS'_zero : op'.S.map (algebraMap ℝ ℂ) *ᵥ z = 0 :=
    ((op'.re_eq_zero_iff_of_isComplexEigenpair heig').mp hν_re).2.2
  have hquad_sum : (star z ⬝ᵥ (op.S.map (algebraMap ℝ ℂ) *ᵥ z)).re +
      c * (star z ⬝ᵥ (op.unitImaginaryPerturbationS.map (algebraMap ℝ ℂ) *ᵥ z)).re = 0 := by
    have hre := congrArg Complex.re
      (show star z ⬝ᵥ (op'.S.map (algebraMap ℝ ℂ) *ᵥ z) = 0 by rw [hS'_zero, dotProduct_zero])
    rwa [perturb_S, map_algebraMap_add_eq, map_algebraMap_smul_eq, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.zero_re] at hre
  have hS_nn := PosSemidef.re_star_dotProduct_map_mulVec_nonneg op.posSemidef_S z
  have hU_nn :=
    PosSemidef.re_star_dotProduct_map_mulVec_nonneg op.posSemidef_unitImaginaryPerturbationS z
  have hUz_zero : op.unitImaginaryPerturbationS.map (algebraMap ℝ ℂ) *ᵥ z = 0 :=
    (PosSemidef.re_star_dotProduct_map_mulVec_eq_zero_iff
      op.posSemidef_unitImaginaryPerturbationS).mp (by nlinarith)
  have hHUz_zero : (op.H⁻¹ * op.unitImaginaryPerturbationS).map (algebraMap ℝ ℂ) *ᵥ z = 0 := by
    rw [map_algebraMap_mul_eq, ← Matrix.mulVec_mulVec, hUz_zero, Matrix.mulVec_zero]
  have heig_op : IsComplexEigenpair op.tildeDPlus ν z := ⟨heig'.ne_zero, by
    have hmv := heig'.mulVec_eq
    rwa [op.map_tildeDPlus_perturb_smul_mulVec c hS' hpow z, hHUz_zero, smul_zero, add_zero] at hmv⟩
  exact heig'.ne_zero ((op.inv_H_mul_unitImaginaryPerturbationS_mulVec_of_re_eq_zero heig_op hν_re
    (hnc.eigenvalue_ne_zero heig_op)).symm.trans hHUz_zero)

/-- Under nullspace consistency, for every $c > 0$,
`op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow` remains nullspace consistent. -/
theorem isNullspaceConsistent_perturb_unitImaginaryPerturbationS {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) {c : ℝ} (hc : 0 < c)
    (hS' : (c • op.unitImaginaryPerturbationS).PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0) :
    (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).IsNullspaceConsistent :=
  (op.hasEigenvalueProperty_perturb_unitImaginaryPerturbationS hnc hc hS'
    hpow).isNullspaceConsistent

/-- If `op` is nullspace consistent yet lacks the eigenvalue property, then for every $c > 0$ the
perturbed forward differentiation matrix strictly differs from `op.DPlus`. -/
theorem perturb_DPlus_ne_of_not_hasEigenvalueProperty {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) (hnot : ¬ op.HasEigenvalueProperty) {c : ℝ} (hc : 0 < c)
    (hS' : (c • op.unitImaginaryPerturbationS).PosSemidef)
    (hpow : ∀ j : ℕ, j ≤ q → (c • op.unitImaginaryPerturbationS) *ᵥ (op.x ^ j) = 0) :
    (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).DPlus ≠ op.DPlus := fun heq ↦ by
  have htilde :
      (op.perturb (c • op.unitImaginaryPerturbationS) hS' hpow).tildeDPlus = op.tildeDPlus := by
    rw [tildeDPlus_def, tildeDPlus_def, heq, perturb_H, perturb_p₀]
  exact hnot (by
    rw [op.hasEigenvalueProperty_iff, ← htilde]
    exact op.hasEigenvalueProperty_perturb_unitImaginaryPerturbationS hnc hc hS' hpow)

/-- If `op` is nullspace consistent yet lacks the eigenvalue property, then
`op.unitImaginaryPerturbationS ≠ 0`. -/
theorem unitImaginaryPerturbationS_ne_zero {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) (hnot : ¬ op.HasEigenvalueProperty) :
    op.unitImaginaryPerturbationS ≠ 0 := fun h0 ↦
  op.perturb_DPlus_ne_of_not_hasEigenvalueProperty hnc hnot zero_lt_one
    (op.posSemidef_smul_unitImaginaryPerturbationS zero_le_one)
    (fun _ hj ↦ op.mulVec_smul_unitImaginaryPerturbationS_pow hnc 1 hj)
    (by rw [perturb_DPlus, h0, smul_zero, Matrix.mul_zero, smul_zero, add_zero])

end ImaginaryPerturbation

/-! ### 4. Arbitrarily Small Stabilizing Perturbations in Any Matrix Norm -/

section MainPerturbationTheorem
variable {n q : ℕ} {a b : ℝ}

/-- Concise form of `SBPOperator.exists_perturbed_sbpOperator` directly via `SBPOperator.perturb`.
-/
theorem exists_perturbed_hasEigenvalueProperty (op : SBPOperator n q a b)
    (hnc : op.IsNullspaceConsistent) (hnot : ¬ op.HasEigenvalueProperty)
    (N : Seminorm ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hS' : S'.PosSemidef)
      (hpow : ∀ j ≤ q, S' *ᵥ (op.x ^ j) = 0),
      (op.perturb S' hS' hpow).IsNullspaceConsistent ∧
        (op.perturb S' hS' hpow).HasEigenvalueProperty ∧
        N ((op.perturb S' hS' hpow).DPlus - op.DPlus) ≤ ε ∧
        (op.perturb S' hS' hpow).DPlus ≠ op.DPlus := by
  set M := (1 / 2 : ℝ) • (op.H⁻¹ * op.unitImaginaryPerturbationS)
  have hdenom_pos : 0 < N M + 1 := by linarith [apply_nonneg N M]
  set c : ℝ := ε / (N M + 1); have hc : 0 < c := div_pos hε hdenom_pos
  refine ⟨c • op.unitImaginaryPerturbationS, op.posSemidef_smul_unitImaginaryPerturbationS hc.le,
    fun _ hj ↦ op.mulVec_smul_unitImaginaryPerturbationS_pow hnc c hj,
    op.isNullspaceConsistent_perturb_unitImaginaryPerturbationS hnc hc _ _,
    op.hasEigenvalueProperty_perturb_unitImaginaryPerturbationS hnc hc _ _, ?_,
    op.perturb_DPlus_ne_of_not_hasEigenvalueProperty hnc hnot hc _ _⟩
  rw [op.perturb_DPlus_sub, Matrix.mul_smul, smul_smul, mul_comm, ← smul_smul, map_smul_eq_mul,
    Real.norm_of_nonneg hc.le]
  exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans_eq (div_mul_cancel₀ ε hdenom_pos.ne')

/-- **Existence of arbitrarily small stabilizing SBP perturbations**:
for any nullspace consistent SBP operator `op` of order `q` on `[a, b]` that lacks the SBP
eigenvalue property, any real seminorm `N` on `(n + 1) × (n + 1)` real matrices, and any `ε > 0`,
there exist a symmetric positive semidefinite dissipation perturbation `S'` annihilating
`op.x ^ j` (`0 ≤ j ≤ q`) and a perturbed SBP operator `op'` of order `q` on `[a, b]` with
$D_+' = D_+ + \frac{1}{2} H^{-1} S'$, $D_-' = D_- - \frac{1}{2} H^{-1} S'$, $H' = H$,
$S_{\mathrm{new}} = S + S'$, $\mathbf{p}_0' = \mathbf{p}_0$, $\mathbf{p}_n' = \mathbf{p}_n$, and
$\mathbf{x}' = \mathbf{x}$ that satisfies both nullspace consistency and the eigenvalue property
while obeying $N(D_+' - D_+) \le \varepsilon$ and $D_+' \neq D_+$. -/
theorem exists_perturbed_sbpOperator (op : SBPOperator n q a b)
    (hnc : op.IsNullspaceConsistent) (hnot : ¬ op.HasEigenvalueProperty)
    (N : Seminorm ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (op' : SBPOperator n q a b),
      S'.PosSemidef ∧ (∀ j ≤ q, S' *ᵥ (op.x ^ j) = 0) ∧
        op'.DPlus = op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S') ∧
        op'.DMinus = op.DMinus - (1 / 2 : ℝ) • (op.H⁻¹ * S') ∧
        op'.H = op.H ∧ op'.S = op.S + S' ∧ op'.p₀ = op.p₀ ∧ op'.pₙ = op.pₙ ∧ op'.x = op.x ∧
        op'.IsNullspaceConsistent ∧ op'.HasEigenvalueProperty ∧
        N (op'.DPlus - op.DPlus) ≤ ε ∧ op'.DPlus ≠ op.DPlus := by
  obtain ⟨S', hS', hpow, hnc', heig', hN, hne⟩ :=
    op.exists_perturbed_hasEigenvalueProperty hnc hnot N hε
  exact ⟨S', op.perturb S' hS' hpow, hS', hpow, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hnc', heig', hN, hne⟩

end MainPerturbationTheorem

section FrobeniusNorm
open scoped Matrix.Norms.Frobenius
variable {n q : ℕ} {a b : ℝ}

/-- Specialization of `SBPOperator.exists_perturbed_sbpOperator` to the Frobenius matrix norm
$\|D_+' - D_+\|_F \le \varepsilon$. -/
theorem exists_perturbed_sbpOperator_frobenius (op : SBPOperator n q a b)
    (hnc : op.IsNullspaceConsistent) (hnot : ¬ op.HasEigenvalueProperty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (op' : SBPOperator n q a b),
      S'.PosSemidef ∧ (∀ j ≤ q, S' *ᵥ (op.x ^ j) = 0) ∧
        op'.DPlus = op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S') ∧
        op'.DMinus = op.DMinus - (1 / 2 : ℝ) • (op.H⁻¹ * S') ∧
        op'.H = op.H ∧ op'.S = op.S + S' ∧ op'.p₀ = op.p₀ ∧ op'.pₙ = op.pₙ ∧ op'.x = op.x ∧
        op'.IsNullspaceConsistent ∧ op'.HasEigenvalueProperty ∧
        ‖op'.DPlus - op.DPlus‖ ≤ ε ∧ op'.DPlus ≠ op.DPlus := by
  simpa using op.exists_perturbed_sbpOperator hnc hnot
    (normSeminorm ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) hε
end FrobeniusNorm

section ElementwiseNorm
open scoped Matrix.Norms.Elementwise
variable {n q : ℕ} {a b : ℝ}

/-- Specialization of `SBPOperator.exists_perturbed_sbpOperator` to the elementwise supremum matrix
norm $\max_{i,j} |(D_+' - D_+)_{ij}| \le \varepsilon$. -/
theorem exists_perturbed_sbpOperator_elementwise (op : SBPOperator n q a b)
    (hnc : op.IsNullspaceConsistent) (hnot : ¬ op.HasEigenvalueProperty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (op' : SBPOperator n q a b),
      S'.PosSemidef ∧ (∀ j ≤ q, S' *ᵥ (op.x ^ j) = 0) ∧
        op'.DPlus = op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S') ∧
        op'.DMinus = op.DMinus - (1 / 2 : ℝ) • (op.H⁻¹ * S') ∧
        op'.H = op.H ∧ op'.S = op.S + S' ∧ op'.p₀ = op.p₀ ∧ op'.pₙ = op.pₙ ∧ op'.x = op.x ∧
        op'.IsNullspaceConsistent ∧ op'.HasEigenvalueProperty ∧
        ‖op'.DPlus - op.DPlus‖ ≤ ε ∧ op'.DPlus ≠ op.DPlus := by
  simpa using op.exists_perturbed_sbpOperator hnc hnot
    (normSeminorm ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) hε
end ElementwiseNorm

section LInftyOpNorm
open scoped Matrix.Norms.Operator
variable {n q : ℕ} {a b : ℝ}

/-- Specialization of `SBPOperator.exists_perturbed_sbpOperator` to the $L^\infty$ induced operator
matrix norm $\|D_+' - D_+\|_\infty = \max_i \sum_j |(D_+' - D_+)_{ij}| \le \varepsilon$. -/
theorem exists_perturbed_sbpOperator_linftyOp (op : SBPOperator n q a b)
    (hnc : op.IsNullspaceConsistent) (hnot : ¬ op.HasEigenvalueProperty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (op' : SBPOperator n q a b),
      S'.PosSemidef ∧ (∀ j ≤ q, S' *ᵥ (op.x ^ j) = 0) ∧
        op'.DPlus = op.DPlus + (1 / 2 : ℝ) • (op.H⁻¹ * S') ∧
        op'.DMinus = op.DMinus - (1 / 2 : ℝ) • (op.H⁻¹ * S') ∧
        op'.H = op.H ∧ op'.S = op.S + S' ∧ op'.p₀ = op.p₀ ∧ op'.pₙ = op.pₙ ∧ op'.x = op.x ∧
        op'.IsNullspaceConsistent ∧ op'.HasEigenvalueProperty ∧
        ‖op'.DPlus - op.DPlus‖ ≤ ε ∧ op'.DPlus ≠ op.DPlus := by
  simpa using op.exists_perturbed_sbpOperator hnc hnot
    (normSeminorm ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) hε
end LInftyOpNorm

end SBPOperator

/-! ### 5. Intended-Domain Joint Non-Vacuity on the Six-Node Counterexample -/

section CounterexampleNonVacuity

/-- Joint intended-domain non-vacuity witness on `counterexampleSBP`: for every real seminorm `N`
on $6 \times 6$ matrices and every $\varepsilon > 0$, there exist a positive semidefinite
dissipation matrix $S'$ annihilating `counterexampleGrid ^ j` ($j \le 1$) and a first-order SBP
operator `op' : SBPOperator 5 1 (-5 / 2) (5 / 2)` on `counterexampleGrid` that is both nullspace
consistent and satisfies the SBP eigenvalue property with
$N(D_+' - \text{`counterexampleDPlus`}) \le \varepsilon$ and
$D_+' \neq \text{`counterexampleDPlus`}$. -/
theorem exists_perturbed_counterexampleSBP
    (N : Seminorm ℝ (Matrix (Fin 6) (Fin 6) ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Matrix (Fin 6) (Fin 6) ℝ) (op' : SBPOperator 5 1 (-5 / 2) (5 / 2)),
      S'.PosSemidef ∧ (∀ j ≤ 1, S' *ᵥ (counterexampleGrid ^ j) = 0) ∧
        op'.DPlus = counterexampleDPlus + (1 / 2 : ℝ) • (counterexampleH⁻¹ * S') ∧
        op'.DMinus = counterexampleDPlus - (1 / 2 : ℝ) • (counterexampleH⁻¹ * S') ∧
        op'.H = counterexampleH ∧ op'.S = S' ∧ op'.x = counterexampleGrid ∧
        op'.IsNullspaceConsistent ∧ op'.HasEigenvalueProperty ∧
        N (op'.DPlus - counterexampleDPlus) ≤ ε ∧ op'.DPlus ≠ counterexampleDPlus := by
  obtain ⟨S', op', hS', hpow, hDp, hDm, hH, hS, _, _, hx, hnc', heig', hN, hne⟩ :=
    counterexampleSBP.exists_perturbed_sbpOperator isNullspaceConsistent_counterexampleSBP
      not_hasEigenvalueProperty_counterexampleSBP N hε
  rw [counterexampleSBP_DPlus] at hDp hN hne; rw [counterexampleSBP_DMinus] at hDm
  rw [counterexampleSBP_H] at hDp hDm hH; rw [counterexampleSBP_S, zero_add] at hS
  rw [counterexampleSBP_x] at hpow hx
  exact ⟨S', op', hS', hpow, hDp, hDm, hH, hS, hx, hnc', heig', hN, hne⟩

end CounterexampleNonVacuity

end Papers.arxiv_2201_01193
