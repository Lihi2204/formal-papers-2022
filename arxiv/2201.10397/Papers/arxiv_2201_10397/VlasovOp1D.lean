module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.DiscreteFluxOps
public import Papers.arxiv_2201_10397.FluxAndTimeSBP
public import Papers.arxiv_2201_10397.VelocitySBP

/-!
# Full-Grid 1D1V Vlasov Operator, 5r Add-Basis, and Flux-Split Moments

Formalizes the full-grid upwind-split 1D1V Vlasov operator `vlasovOp1D` (`vlasovOp1DLM`), the
`5r` low-rank add-basis step `lowRankAddBasis1D` (`\label{eq:lowrankmethod}`) and its exact
equivalence with forward Euler (`lowRankAddBasis1D_eq_forwardEulerStep`), flux-split discrete
moments (`discJPos`, `discJNeg`, `discSigmaPos`, `discSigmaNeg`), and the discrete moment identities
(`vlasovOp1D_moments_eq`, `\label{eq:rhofd}`, `\label{eq:Jfd}`, `sum_splitJ_eq_zero`,
`sum_splitSigma_eq_zero`) from Guo--Qiu (`arXiv:2201.10397`, Sections 3.1 and 3.3).

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators Matrix

/-! ### 1. Full-Grid 1D1V Operator and 5r Add-Basis Representation (`eq:lowrankmethod`) -/

section VlasovOp1DAndAddBasis

/-- Full-grid upwind-split 1D1V Vlasov spatial-velocity advection operator
`(v⁺ D_x^+ + v⁻ D_x^- + E⁺ D_v^+ + E⁻ D_v^-) f`. -/
def vlasovOp1D {ιx ιv : Type*} (Dx_pos Dx_neg : (ιx → ℝ) → (ιx → ℝ))
    (Dv_pos Dv_neg : (ιv → ℝ) → (ιv → ℝ)) (v : ιv → ℝ) (E : ιx → ℝ) (f : Matrix ιx ιv ℝ) :
    Matrix ιx ιv ℝ :=
  Matrix.of fun i j ↦ max (v j) 0 * Dx_pos (fun x ↦ f x j) i +
    min (v j) 0 * Dx_neg (fun x ↦ f x j) i + max (E i) 0 * Dv_pos (f i) j +
    min (E i) 0 * Dv_neg (f i) j
theorem vlasovOp1D_def {ιx ιv : Type*} (Dx_pos Dx_neg : (ιx → ℝ) → (ιx → ℝ))
    (Dv_pos Dv_neg : (ιv → ℝ) → (ιv → ℝ)) (v : ιv → ℝ) (E : ιx → ℝ) (f : Matrix ιx ιv ℝ) :
    vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E f = Matrix.of fun i j ↦
      max (v j) 0 * Dx_pos (fun x ↦ f x j) i + min (v j) 0 * Dx_neg (fun x ↦ f x j) i +
        max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j := rfl
@[simp, grind =] theorem vlasovOp1D_apply {ιx ιv : Type*}
    (Dx_pos Dx_neg : (ιx → ℝ) → (ιx → ℝ)) (Dv_pos Dv_neg : (ιv → ℝ) → (ιv → ℝ))
    (v : ιv → ℝ) (E : ιx → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) (j : ιv) :
    vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E f i j =
      max (v j) 0 * Dx_pos (fun x ↦ f x j) i + min (v j) 0 * Dx_neg (fun x ↦ f x j) i +
        max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j := rfl

/-- Additivity of `vlasovOp1D` when `Dx_pos, Dx_neg, Dv_pos, Dv_neg` are linear maps. -/
theorem vlasovOp1D_add {ιx ιv : Type*} (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ))
    (Dv_pos Dv_neg : (ιv → ℝ) →ₗ[ℝ] (ιv → ℝ)) (v : ιv → ℝ) (E : ιx → ℝ) (f g : Matrix ιx ιv ℝ) :
    vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E (f + g) =
      vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E f +
        vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g := by
  ext i j; simp only [vlasovOp1D_apply, Matrix.add_apply]
  rw [show (fun x ↦ f x j + g x j) = (fun x ↦ f x j) + (fun x ↦ g x j) from rfl,
    show (f + g) i = f i + g i from rfl]
  simp only [map_add, Pi.add_apply]; ring

/-- Scalar homogeneity of `vlasovOp1D` when `Dx_pos, Dx_neg, Dv_pos, Dv_neg` are linear maps. -/
theorem vlasovOp1D_smul {ιx ιv : Type*} (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ))
    (Dv_pos Dv_neg : (ιv → ℝ) →ₗ[ℝ] (ιv → ℝ)) (v : ιv → ℝ) (E : ιx → ℝ)
    (c : ℝ) (f : Matrix ιx ιv ℝ) :
    vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E (c • f) =
      c • vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E f := by
  ext i j; simp only [vlasovOp1D_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (fun x ↦ c * f x j) = c • (fun x ↦ f x j) from rfl,
    show (c • f) i = c • f i from rfl]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Bundled linear-map version of `vlasovOp1D` for linear spatial and velocity operators. -/
def vlasovOp1DLM {ιx ιv : Type*} (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ))
    (Dv_pos Dv_neg : (ιv → ℝ) →ₗ[ℝ] (ιv → ℝ)) (v : ιv → ℝ) (E : ιx → ℝ) :
    Matrix ιx ιv ℝ →ₗ[ℝ] Matrix ιx ιv ℝ where
  toFun := vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E
  map_add' := vlasovOp1D_add Dx_pos Dx_neg Dv_pos Dv_neg v E
  map_smul' := vlasovOp1D_smul Dx_pos Dx_neg Dv_pos Dv_neg v E
theorem vlasovOp1DLM_def {ιx ιv : Type*} (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ))
    (Dv_pos Dv_neg : (ιv → ℝ) →ₗ[ℝ] (ιv → ℝ)) (v : ιv → ℝ) (E : ιx → ℝ) :
    (vlasovOp1DLM Dx_pos Dx_neg Dv_pos Dv_neg v E : Matrix ιx ιv ℝ → Matrix ιx ιv ℝ) =
      vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E := rfl
@[simp, grind =] theorem vlasovOp1DLM_apply {ιx ιv : Type*}
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) (Dv_pos Dv_neg : (ιv → ℝ) →ₗ[ℝ] (ιv → ℝ))
    (v : ιv → ℝ) (E : ιx → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) (j : ιv) :
    vlasovOp1DLM Dx_pos Dx_neg Dv_pos Dv_neg v E f i j =
      max (v j) 0 * Dx_pos (fun x ↦ f x j) i + min (v j) 0 * Dx_neg (fun x ↦ f x j) i +
        max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j := rfl

/-- Coefficient vector for the `(Fin 5 × ιr)` add-basis step (`\label{eq:lowrankmethod}`). -/
def lowRankAddBasis1DCoeff {ιr : Type*} (dt : ℝ) (C : ιr → ℝ) (p : Fin 5 × ιr) : ℝ :=
  if p.1 = 0 then C p.2 else -(dt * C p.2)

/-- Spatial basis vectors for the `(Fin 5 × ιr)` add-basis step (`\label{eq:lowrankmethod}`). -/
def lowRankAddBasis1DU1 {ιx ιr : Type*} (Dx_pos Dx_neg : (ιx → ℝ) → (ιx → ℝ)) (E : ιx → ℝ)
    (U1 : ιr → ιx → ℝ) (p : Fin 5 × ιr) : ιx → ℝ :=
  match p.1 with
  | 0 => U1 p.2 | 1 => Dx_pos (U1 p.2) | 2 => Dx_neg (U1 p.2)
  | 3 => fun i ↦ max (E i) 0 * U1 p.2 i | 4 => fun i ↦ min (E i) 0 * U1 p.2 i

/-- Velocity basis vectors for the `(Fin 5 × ιr)` add-basis step (`\label{eq:lowrankmethod}`). -/
def lowRankAddBasis1DU2 {ιv ιr : Type*} (Dv_pos Dv_neg : (ιv → ℝ) → (ιv → ℝ)) (v : ιv → ℝ)
    (U2 : ιr → ιv → ℝ) (p : Fin 5 × ιr) : ιv → ℝ :=
  match p.1 with
  | 0 => U2 p.2 | 1 => fun j ↦ max (v j) 0 * U2 p.2 j | 2 => fun j ↦ min (v j) 0 * U2 p.2 j
  | 3 => Dv_pos (U2 p.2) | 4 => Dv_neg (U2 p.2)

/-- Forward Euler low-rank add-basis update `f^{n+1,*}` (`\label{eq:lowrankmethod}`) represented
explicitly as a `(Fin 5 × ιr)`-indexed `lowRankMat`. -/
def lowRankAddBasis1D {ιx ιv ιr : Type*} [Fintype ιr]
    (Dx_pos Dx_neg : (ιx → ℝ) → (ιx → ℝ)) (Dv_pos Dv_neg : (ιv → ℝ) → (ιv → ℝ))
    (v : ιv → ℝ) (E : ιx → ℝ) (dt : ℝ) (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) :
    Matrix ιx ιv ℝ :=
  lowRankMat (lowRankAddBasis1DCoeff dt C) (lowRankAddBasis1DU1 Dx_pos Dx_neg E U1)
    (lowRankAddBasis1DU2 Dv_pos Dv_neg v U2)
theorem lowRankAddBasis1D_def {ιx ιv ιr : Type*} [Fintype ιr]
    (Dx_pos Dx_neg : (ιx → ℝ) → (ιx → ℝ)) (Dv_pos Dv_neg : (ιv → ℝ) → (ιv → ℝ))
    (v : ιv → ℝ) (E : ιx → ℝ) (dt : ℝ) (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) :
    lowRankAddBasis1D Dx_pos Dx_neg Dv_pos Dv_neg v E dt C U1 U2 =
      lowRankMat (lowRankAddBasis1DCoeff dt C) (lowRankAddBasis1DU1 Dx_pos Dx_neg E U1)
        (lowRankAddBasis1DU2 Dv_pos Dv_neg v U2) := rfl
@[simp, grind =] theorem lowRankAddBasis1D_apply {ιx ιv ιr : Type*} [Fintype ιr]
    (Dx_pos Dx_neg : (ιx → ℝ) → (ιx → ℝ)) (Dv_pos Dv_neg : (ιv → ℝ) → (ιv → ℝ))
    (v : ιv → ℝ) (E : ιx → ℝ) (dt : ℝ) (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ)
    (i : ιx) (j : ιv) :
    lowRankAddBasis1D Dx_pos Dx_neg Dv_pos Dv_neg v E dt C U1 U2 i j =
      ∑ l : ιr, C l * (U1 l i * U2 l j) - dt * ∑ l : ιr, C l *
        (Dx_pos (U1 l) i * (max (v j) 0 * U2 l j) + Dx_neg (U1 l) i * (min (v j) 0 * U2 l j) +
          (max (E i) 0 * U1 l i) * Dv_pos (U2 l) j + (min (E i) 0 * U1 l i) * Dv_neg (U2 l) j) := by
  rw [lowRankAddBasis1D_def, lowRankMat_apply, Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [lowRankAddBasis1DCoeff, lowRankAddBasis1DU1, lowRankAddBasis1DU2, ↓reduceIte,
    Fin.reduceEq, neg_mul]
  rw [add_assoc, add_assoc, add_assoc, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma linear_col_lowRankMat {ιx ιv ιr : Type*} [Fintype ιr]
    (D : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ)
    (i : ιx) (j : ιv) :
    D (fun x ↦ lowRankMat C U1 U2 x j) i = ∑ l : ιr, C l * U2 l j * D (U1 l) i := by
  have hcol : (fun x ↦ lowRankMat C U1 U2 x j) = ∑ l : ιr, (C l * U2 l j) • U1 l := by
    ext x; simp only [lowRankMat_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hcol, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]

private lemma linear_row_lowRankMat {ιx ιv ιr : Type*} [Fintype ιr]
    (D : (ιv → ℝ) →ₗ[ℝ] (ιv → ℝ)) (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ)
    (i : ιx) (j : ιv) :
    D (lowRankMat C U1 U2 i) j = ∑ l : ιr, C l * U1 l i * D (U2 l) j := by
  have hrow : lowRankMat C U1 U2 i = ∑ l : ιr, (C l * U1 l i) • U2 l := by
    ext k; simp only [lowRankMat_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrow, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- **Exact equivalence of the 5r add-basis update and forward Euler on the full grid**
(`\label{eq:lowrankmethod}`): when `Dx_pos, Dx_neg, Dv_pos, Dv_neg` are linear maps,
`lowRankAddBasis1D` agrees identically with `forwardEulerStep (-vlasovOp1D)` on `lowRankMat`. -/
theorem lowRankAddBasis1D_eq_forwardEulerStep {ιx ιv ιr : Type*} [Fintype ιr]
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) (Dv_pos Dv_neg : (ιv → ℝ) →ₗ[ℝ] (ιv → ℝ))
    (v : ιv → ℝ) (E : ιx → ℝ) (dt : ℝ) (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) :
    lowRankAddBasis1D Dx_pos Dx_neg Dv_pos Dv_neg v E dt C U1 U2 =
      forwardEulerStep (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g)) dt
        (lowRankMat C U1 U2) := by
  ext i j
  rw [lowRankAddBasis1D_apply, forwardEulerStep_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.neg_apply, smul_eq_mul, lowRankMat_apply, vlasovOp1D_apply,
    linear_col_lowRankMat Dx_pos, linear_col_lowRankMat Dx_neg,
    linear_row_lowRankMat Dv_pos, linear_row_lowRankMat Dv_neg, sub_eq_add_neg]
  congr 1
  simp only [mul_neg, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end VlasovOp1DAndAddBasis

/-! ### 2. Flux-Split Moments and Discrete Operator Identities -/

section FluxSplitDefs

variable {ιx ιv : Type*} [Fintype ιv]

/-- Positive-velocity split current density `J⁺_i = ⟨f(i, :), max v 0⟩`. -/
def discJPos (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discInner hv (f i) (fun j ↦ max (v j) 0)
theorem discJPos_def (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discJPos hv v f = fun i ↦ discInner hv (f i) (fun j ↦ max (v j) 0) := rfl
@[simp, grind =] theorem discJPos_apply (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discJPos hv v f i = discInner hv (f i) (fun j ↦ max (v j) 0) := rfl

/-- Negative-velocity split current density `J⁻_i = ⟨f(i, :), min v 0⟩`. -/
def discJNeg (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discInner hv (f i) (fun j ↦ min (v j) 0)
theorem discJNeg_def (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discJNeg hv v f = fun i ↦ discInner hv (f i) (fun j ↦ min (v j) 0) := rfl
@[simp, grind =] theorem discJNeg_apply (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discJNeg hv v f i = discInner hv (f i) (fun j ↦ min (v j) 0) := rfl

/-- Positive-velocity split momentum flux `σ⁺_i = ⟨f(i, :), max v 0 * v⟩`. -/
def discSigmaPos (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discInner hv (f i) (fun j ↦ max (v j) 0 * v j)
theorem discSigmaPos_def (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discSigmaPos hv v f = fun i ↦ discInner hv (f i) (fun j ↦ max (v j) 0 * v j) := rfl
@[simp, grind =] theorem discSigmaPos_apply (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ)
    (i : ιx) : discSigmaPos hv v f i = discInner hv (f i) (fun j ↦ max (v j) 0 * v j) := rfl

/-- Negative-velocity split momentum flux `σ⁻_i = ⟨f(i, :), min v 0 * v⟩`. -/
def discSigmaNeg (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discInner hv (f i) (fun j ↦ min (v j) 0 * v j)
theorem discSigmaNeg_def (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discSigmaNeg hv v f = fun i ↦ discInner hv (f i) (fun j ↦ min (v j) 0 * v j) := rfl
@[simp, grind =] theorem discSigmaNeg_apply (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ)
    (i : ιx) : discSigmaNeg hv v f i = discInner hv (f i) (fun j ↦ min (v j) 0 * v j) := rfl

/-- Exact velocity-splitting identity `discJPos + discJNeg = discJ`. -/
theorem discJPos_add_discJNeg (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discJPos hv v f + discJNeg hv v f = discJ hv v f := by
  ext i; simp only [Pi.add_apply, discJPos_apply, discJNeg_apply, discJ_apply]
  rw [← discInner_add_right, show (fun j ↦ max (v j) 0) + (fun j ↦ min (v j) 0) = v from
    funext fun j ↦ (max_add_min (v j) 0).trans (add_zero (v j))]

/-- Exact velocity-splitting identity `discSigmaPos + discSigmaNeg = discSigma`. -/
theorem discSigmaPos_add_discSigmaNeg (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discSigmaPos hv v f + discSigmaNeg hv v f = discSigma hv v f := by
  ext i; simp only [Pi.add_apply, discSigmaPos_apply, discSigmaNeg_apply, discSigma_apply]
  rw [← discInner_add_right,
    show (fun j ↦ max (v j) 0 * v j) + (fun j ↦ min (v j) 0 * v j) = v ^ 2 from funext fun j ↦ by
      simp only [Pi.add_apply, Pi.pow_apply, ← add_mul, max_add_min, add_zero, sq]]

end FluxSplitDefs

section FluxSplitMoments

private lemma vlasovOp1D_col_expand {ιx : Type*} {Nv : ℕ} (hv : ℝ)
    (D : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) (f : Matrix ιx (Fin Nv) ℝ) (g : Fin Nv → ℝ) (i : ιx) :
    D (fun x ↦ hv * ∑ j : Fin Nv, f x j * g j) i =
      hv * ∑ j : Fin Nv, g j * D (fun x ↦ f x j) i := by
  have hfun : (fun x ↦ hv * ∑ j : Fin Nv, f x j * g j) =
      ∑ j : Fin Nv, (hv * g j) • (fun x ↦ f x j) := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, map_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Discrete mass moment of `vlasovOp1D` when `Dv_pos, Dv_neg` annihilate velocity mass on `P`. -/
theorem vlasovOp1D_discRho_eq {ιx : Type*} {Nv : ℕ} {hv : ℝ} (v : Fin Nv → ℝ)
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop}
    (hDp : ∀ u : Fin Nv → ℝ, P u → hv * dotProduct (Dv_pos u) 1 = 0)
    (hDm : ∀ u : Fin Nv → ℝ, P u → hv * dotProduct (Dv_neg u) 1 = 0)
    (E : ιx → ℝ) {f : Matrix ιx (Fin Nv) ℝ} (hf : ∀ i : ιx, P (f i)) :
    discRho hv (vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E f) =
      Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f) := by
  have hJp : ∀ i, Dx_pos (discJPos hv v f) i =
      hv * ∑ j : Fin Nv, max (v j) 0 * Dx_pos (fun x ↦ f x j) i := fun i ↦ by
    simpa only [discJPos_def, discInner_eq_sum] using
      vlasovOp1D_col_expand hv Dx_pos f (fun j ↦ max (v j) 0) i
  have hJn : ∀ i, Dx_neg (discJNeg hv v f) i =
      hv * ∑ j : Fin Nv, min (v j) 0 * Dx_neg (fun x ↦ f x j) i := fun i ↦ by
    simpa only [discJNeg_def, discInner_eq_sum] using
      vlasovOp1D_col_expand hv Dx_neg f (fun j ↦ min (v j) 0) i
  ext i
  have hp := hDp (f i) (hf i); have hm := hDm (f i) (hf i)
  simp only [dotProduct, Pi.one_apply, mul_one] at hp hm
  have hp0 : hv * ∑ j : Fin Nv, max (E i) 0 * Dv_pos (f i) j = 0 := by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm hv, mul_assoc, hp, mul_zero]
  have hm0 : hv * ∑ j : Fin Nv, min (E i) 0 * Dv_neg (f i) j = 0 := by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm hv, mul_assoc, hm, mul_zero]
  simp only [discRho_apply, discInner_eq_sum, vlasovOp1D_apply, Pi.add_apply, Pi.one_apply,
    mul_one, hJp i, hJn i, Finset.sum_add_distrib, mul_add, hp0, hm0, add_zero]

/-- **Discrete moments of the full-grid Vlasov operator** (`\label{eq:rhofd}`, `\label{eq:Jfd}`):
under `HasVelSBP` on `P`, the mass and momentum moments of `vlasovOp1D` match the conservative
spatial flux-difference form and momentum force `ρ * E`. -/
theorem vlasovOp1D_moments_eq {ιx : Type*} {Nv : ℕ} {hv : ℝ} {v : Fin Nv → ℝ}
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E : ιx → ℝ) {f : Matrix ιx (Fin Nv) ℝ} (hf : ∀ i : ιx, P (f i)) :
    discRho hv (vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E f) =
        Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f) ∧
      discJ hv v (vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E f) =
        Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f) -
          fun i ↦ discRho hv f i * E i := by
  have hrho := vlasovOp1D_discRho_eq v Dx_pos Dx_neg
    (fun u hu ↦ (hDp u hu).1) (fun u hu ↦ (hDm u hu).1) E hf
  have hSp : ∀ i, Dx_pos (discSigmaPos hv v f) i =
      hv * ∑ j : Fin Nv, (max (v j) 0 * v j) * Dx_pos (fun x ↦ f x j) i := fun i ↦ by
    simpa only [discSigmaPos_def, discInner_eq_sum] using
      vlasovOp1D_col_expand hv Dx_pos f (fun j ↦ max (v j) 0 * v j) i
  have hSn : ∀ i, Dx_neg (discSigmaNeg hv v f) i =
      hv * ∑ j : Fin Nv, (min (v j) 0 * v j) * Dx_neg (fun x ↦ f x j) i := fun i ↦ by
    simpa only [discSigmaNeg_def, discInner_eq_sum] using
      vlasovOp1D_col_expand hv Dx_neg f (fun j ↦ min (v j) 0 * v j) i
  refine ⟨hrho, funext fun i ↦ ?_⟩
  have hvel := (velSplitGridOp_moments_eq hDp hDm E hf i).2
  simp only [dotProduct, Pi.one_apply, mul_one, velSplitGridOp_def, velSplitAction_apply] at hvel
  simp only [discJ_apply, discInner_eq_sum, vlasovOp1D_apply, Pi.sub_apply, Pi.add_apply,
    hSp i, hSn i, discRho_apply, Pi.one_apply, mul_one]
  have hexp : ∑ j : Fin Nv, (max (v j) 0 * Dx_pos (fun x ↦ f x j) i +
        min (v j) 0 * Dx_neg (fun x ↦ f x j) i +
        max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j) * v j =
      ∑ j : Fin Nv, (max (v j) 0 * v j) * Dx_pos (fun x ↦ f x j) i +
        ∑ j : Fin Nv, (min (v j) 0 * v j) * Dx_neg (fun x ↦ f x j) i +
        ∑ j : Fin Nv, (max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j) * v j := by
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, mul_add, mul_add, hvel]; ring

/-- Equal-operator specialization of `vlasovOp1D_moments_eq` (`Dx_pos = Dx_neg = Dx`). -/
theorem vlasovOp1D_moments_eq_of_eq {ιx : Type*} {Nv : ℕ} {hv : ℝ} {v : Fin Nv → ℝ}
    (Dx : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E : ιx → ℝ) {f : Matrix ιx (Fin Nv) ℝ} (hf : ∀ i : ιx, P (f i)) :
    discRho hv (vlasovOp1D Dx Dx Dv_pos Dv_neg v E f) = Dx (discJ hv v f) ∧
      discJ hv v (vlasovOp1D Dx Dx Dv_pos Dv_neg v E f) =
        Dx (discSigma hv v f) - fun i ↦ discRho hv f i * E i := by
  obtain ⟨hrho, hJ⟩ := vlasovOp1D_moments_eq Dx Dx hDp hDm E hf
  rw [← map_add, discJPos_add_discJNeg] at hrho
  rw [← map_add, discSigmaPos_add_discSigmaNeg] at hJ; exact ⟨hrho, hJ⟩

/-- Periodic flux-difference form of `Dx_pos (discJPos) + Dx_neg (discJNeg)` on `ZMod Nx`. -/
theorem exists_periodicFluxDiff_splitJ {Nx Nv : ℕ} {hv hx : ℝ} {v : Fin Nv → ℝ}
    {Dx_pos Dx_neg : (ZMod Nx → ℝ) → ZMod Nx → ℝ}
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx) :
    ∃ F : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ,
      ∀ f : Matrix (ZMod Nx) (Fin Nv) ℝ, ∀ i : ZMod Nx,
        (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) i = (F f i - F f (i - 1)) / hx := by
  obtain ⟨Fp, rfl⟩ := hpos; obtain ⟨Fn, rfl⟩ := hneg
  exact ⟨fun f i ↦ Fp (discJPos hv v f) i + Fn (discJNeg hv v f) i, fun f i ↦ by
    simp only [Pi.add_apply, periodicFluxDiff_apply]; ring⟩

/-- On `ZMod Nx` (`[NeZero Nx]`), the split spatial current divergence sums to `0`. -/
theorem sum_splitJ_eq_zero {Nx Nv : ℕ} [NeZero Nx] {hv hx : ℝ} {v : Fin Nv → ℝ}
    {Dx_pos Dx_neg : (ZMod Nx → ℝ) → ZMod Nx → ℝ}
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    (f : Matrix (ZMod Nx) (Fin Nv) ℝ) :
    ∑ i : ZMod Nx, hx * (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) i = 0 := by
  by_cases hhx : hx = 0
  · simp [hhx]
  · simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib,
      sum_periodicFluxDiff_eq_zero hpos hhx, sum_periodicFluxDiff_eq_zero hneg hhx, add_zero]

/-- Periodic flux-difference form of `Dx_pos (discSigmaPos) + Dx_neg (discSigmaNeg)`. -/
theorem exists_periodicFluxDiff_splitSigma {Nx Nv : ℕ} {hv hx : ℝ} {v : Fin Nv → ℝ}
    {Dx_pos Dx_neg : (ZMod Nx → ℝ) → ZMod Nx → ℝ}
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx) :
    ∃ F : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ,
      ∀ f : Matrix (ZMod Nx) (Fin Nv) ℝ, ∀ i : ZMod Nx,
        (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f)) i =
          (F f i - F f (i - 1)) / hx := by
  obtain ⟨Fp, rfl⟩ := hpos; obtain ⟨Fn, rfl⟩ := hneg
  exact ⟨fun f i ↦ Fp (discSigmaPos hv v f) i + Fn (discSigmaNeg hv v f) i, fun f i ↦ by
    simp only [Pi.add_apply, periodicFluxDiff_apply]; ring⟩

/-- On `ZMod Nx` (`[NeZero Nx]`), the split spatial momentum-flux divergence sums to `0`. -/
theorem sum_splitSigma_eq_zero {Nx Nv : ℕ} [NeZero Nx] {hv hx : ℝ} {v : Fin Nv → ℝ}
    {Dx_pos Dx_neg : (ZMod Nx → ℝ) → ZMod Nx → ℝ}
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    (f : Matrix (ZMod Nx) (Fin Nv) ℝ) :
    ∑ i : ZMod Nx, hx * (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f)) i = 0 := by
  by_cases hhx : hx = 0
  · simp [hhx]
  · simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib,
      sum_periodicFluxDiff_eq_zero hpos hhx, sum_periodicFluxDiff_eq_zero hneg hhx, add_zero]

end FluxSplitMoments

end Papers.arxiv_2201_10397
