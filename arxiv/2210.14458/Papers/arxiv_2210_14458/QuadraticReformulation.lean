module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, and Mojtaba Soltanalian, "Joint Waveform and
Passive Beamformer Design in Multi-IRS-Aided Radar", arXiv:2210.14458 (v3),
https://arxiv.org/abs/2210.14458. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2210_14458.FisherInformation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multi-IRS Passive Beamforming Quartic Reformulation

This module formalizes Section III (Eq. 9 `eq:V_m`, Proposition 2 `Neg_prop2`, and Eqs. 10–11)
of `arXiv:2210.14458v3` (*Joint Waveform and Passive Beamformer Design in Multi-IRS-Aided Radar*,
`ICASSP_2023.tex`):

- Reciprocal channel factorization $\mathbf{C}_m = \mathrm{Diag}(\mathbf{b}_m(\theta_{ti,m}))
  \mathbf{H}_{ri,m}$ ($N_r = N_t$) and amended IRS Jacobian block $\mathbf{D}_m =
  b_m(\theta_{ti,m})((\mathbf{C}_m^{\top}\mathrm{Diag}(\mathbf{d}) \otimes \mathbf{C}_m^{\top}) +
  (\mathbf{C}_m^{\top} \otimes \mathbf{C}_m^{\top}\mathrm{Diag}(\mathbf{d})))$ with
  $\mathrm{vec}(\dot{\mathbf{H}}_m) = \mathbf{D}_m \mathrm{vec}(\mathbf{v}_m\mathbf{v}_m^{\top})$.
- Block-diagonal Jacobian $\mathbf{D}$, Kronecker beamformer operators
  $\mathbf{Q}_1(\boldsymbol{\nu}), \mathbf{Q}_2(\boldsymbol{\nu})$, commutation matrix
  $\mathbf{P}$, reflectivity kernel $\mathbf{Z}$, and Hermitian PSD quartic matrix
  $\mathbf{T} = \frac{2}{\sigma^2}\mathbf{D}^{\mathrm{H}}\mathbf{P}^{\mathrm{H}}
  \mathbf{Z}^{\ast}\mathbf{P}\mathbf{D}$.
- Proposition 2 (`Neg_prop2`, Eq. 10): $F_{\theta}(\boldsymbol{\nu}) =
  \mathrm{Re}(\boldsymbol{\nu}^{\mathrm{H}}\mathbf{Q}_1(\boldsymbol{\nu})^{\mathrm{H}}\mathbf{T}
  \mathbf{Q}_1(\boldsymbol{\nu})\boldsymbol{\nu}) =
  \mathrm{Re}(\boldsymbol{\nu}^{\mathrm{H}}\mathbf{Q}_2(\boldsymbol{\nu})^{\mathrm{H}}\mathbf{T}
  \mathbf{Q}_2(\boldsymbol{\nu})\boldsymbol{\nu})$.
- Compiling counterexamples (`eq11_literal_counterexample`, `prop2_literal_counterexample`) to
  omitted factors $b_m(\theta_{ti,m})$ in Eq. (9) (`eq:V_m`) and $\frac{2}{\sigma^2}$ in
  Proposition 2 (see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2210_14458.irsReciprocalStackMat`,
  `Papers.arxiv_2210_14458.irsJacobianBlock`, `Papers.arxiv_2210_14458.irsJacobianDiag`:
  reciprocal matrix $\mathbf{C}_m$ and Jacobian blocks $\mathbf{D}_m$, $\mathbf{D}$.
- `Papers.arxiv_2210_14458.vecCol_irsChannelDeriv_eq_mulVec`: identity
  $\mathrm{vec}(\dot{\mathbf{H}}_m) = \mathbf{D}_m \mathrm{vec}(\mathbf{v}_m\mathbf{v}_m^{\top})$.
- `Papers.arxiv_2210_14458.beamformerQuadLeft`, `Papers.arxiv_2210_14458.beamformerQuadRight`:
  operators $\mathbf{Q}_1(\boldsymbol{\nu})$ and $\mathbf{Q}_2(\boldsymbol{\nu})$.
- `Papers.arxiv_2210_14458.irsQuarticMatrix`, `Papers.arxiv_2210_14458.posSemidef_irsQuarticMatrix`:
  Hermitian PSD quartic kernel $\mathbf{T}$.
- `Papers.arxiv_2210_14458.fisherInfo_eq_quarticLeft`,
  `Papers.arxiv_2210_14458.fisherInfo_eq_quarticRight`: Proposition 2 identities.
- `Papers.arxiv_2210_14458.eq11_literal_counterexample`,
  `Papers.arxiv_2210_14458.prop2_literal_counterexample`: counterexamples to literal Eq. (9) and
  Proposition 2.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2210.14458v3`):
  - Section III, Eq. (9) (`eq:V_m`): `irsReciprocalStackMat`, `irsChannelDeriv_eq_reciprocal`,
    `irsJacobianBlock`, `vecCol_irsChannelDeriv_eq_mulVec`, `irsJacobianDiag`.
  - Section III, Proposition 2 (`Neg_prop2`, Eqs. 10–11 `eq_neg10`, `Neg_Ar10`):
    `beamformerBlock`, `stackBeamformers`, `beamformerQuadLeft`, `beamformerQuadRight`,
    `stackCommutationMatrix`, `fisherWeightKernel`, `irsQuarticMatrix`,
    `fisherInfo_eq_quarticLeft`, `fisherInfo_eq_quarticRight`.
-/

public section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2210_14458

private lemma re_dotProduct_star_self_quad {κ : Type*} [Fintype κ] (z : κ → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i : κ, ‖z i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma sum_prod_mulVec {α β γ : Type*} [Fintype α] [Fintype β]
    (A : Matrix γ (α × β) ℂ) (v : α × β → ℂ) (i : γ) :
    (A *ᵥ v) i = ∑ a : α, ∑ b : β, A i (a, b) * v (a, b) := by
  rw [Matrix.mulVec, dotProduct]
  exact Fintype.sum_prod_type _

private lemma sum_prod_mul_apply {α β γ δ : Type*} [Fintype α] [Fintype β]
    (A : Matrix γ (α × β) ℂ) (B : Matrix (α × β) δ ℂ) (i : γ) (j : δ) :
    (A * B) i j = ∑ a : α, ∑ b : β, A i (a, b) * B (a, b) j := by
  rw [Matrix.mul_apply]
  exact Fintype.sum_prod_type _

private lemma sum_prod_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u v : α × β → ℂ) :
    u ⬝ᵥ v = ∑ a : α, ∑ b : β, u (a, b) * v (a, b) := by
  rw [dotProduct]
  exact Fintype.sum_prod_type _

/-! ### Reciprocal Channel Factorization and IRS Jacobian Blocks -/

section Jacobian

/-- Reciprocal target-IRS-radar matrix
$\mathbf{C}_m = \mathrm{Diag}(\mathbf{b}_m(\theta_{ti,m})) \mathbf{H}_{ri,m} \in
\mathbb{C}^{N_m \times N_t}$. -/
noncomputable def irsReciprocalStackMat (d dm lam : ℝ) (Nm Nt : ℕ) (thetaRi thetaTi : ℝ) :
    Matrix (Fin Nm) (Fin Nt) ℂ :=
  phaseShiftDiag (irsSteering dm lam Nm thetaTi) * txIrsChannel d dm lam Nm Nt thetaRi

/-- Definitional formula for `irsReciprocalStackMat`. -/
theorem irsReciprocalStackMat_def (d dm lam : ℝ) (Nm Nt : ℕ) (thetaRi thetaTi : ℝ) :
    irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi =
      phaseShiftDiag (irsSteering dm lam Nm thetaTi) * txIrsChannel d dm lam Nm Nt thetaRi := by
  rfl

/-- Entrywise evaluation of `irsReciprocalStackMat`. -/
@[simp, grind =]
theorem irsReciprocalStackMat_apply (d dm lam : ℝ) (Nm Nt : ℕ) (thetaRi thetaTi : ℝ)
    (k : Fin Nm) (j : Fin Nt) :
    irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi k j =
      irsSteering dm lam Nm thetaTi k *
        (irsSteering dm lam Nm thetaRi k * txSteering d lam Nt thetaRi j) := by
  simp [irsReciprocalStackMat, Matrix.mul_apply, phaseShiftDiag_apply, txIrsChannel_apply]

/-- Reciprocal outer-product factorization of the collocated ($N_r = N_t$) IRS channel derivative:
$$\dot{\mathbf{H}}_m = b_m(\theta_{ti,m}) \left(
\mathbf{C}_m^{\top} \mathbf{v}_m \mathbf{v}_m^{\top} \mathrm{Diag}(\mathbf{d}) \mathbf{C}_m +
\mathbf{C}_m^{\top} \mathrm{Diag}(\mathbf{d}) \mathbf{v}_m \mathbf{v}_m^{\top} \mathbf{C}_m
\right).$$ -/
theorem irsChannelDeriv_eq_reciprocal (d dm lam : ℝ) (Nt Nm : ℕ) (thetaRi thetaTi : ℝ)
    (vm : Fin Nm → ℂ) :
    irsChannelDeriv d dm lam Nt Nt Nm thetaRi thetaTi vm =
      irsPhaseCoeff dm lam thetaTi •
        ((irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi)ᵀ * Matrix.vecMulVec vm vm *
            (phaseShiftDiag (irsIndexVec Nm) *
              irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi) +
          (irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi)ᵀ *
            phaseShiftDiag (irsIndexVec Nm) * Matrix.vecMulVec vm vm *
            irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi) := by
  ext i j
  rw [irsChannelDeriv_apply, irsScalarFactor_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    irsReciprocalStackMat_apply, Matrix.vecMulVec_apply, phaseShiftDiag_apply,
    smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hr : rxSteering d lam Nt thetaRi i = txSteering d lam Nt thetaRi i := by
    simp [rxSteering_apply, txSteering_apply]
  rw [hr, mul_assoc]
  congr 1
  simp only [add_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Repaired IRS Jacobian block $\mathbf{D}_m \in \mathbb{C}^{(N_t \times N_t) \times
(N_m \times N_m)}$ (Eq. 11 with the angular rate factor $b_m(\theta_{ti,m})$ restored):
$$\mathbf{D}_m = b_m(\theta_{ti,m}) \left(
(\mathbf{C}_m^{\top} \mathrm{Diag}(\mathbf{d}) \otimes \mathbf{C}_m^{\top}) +
(\mathbf{C}_m^{\top} \otimes \mathbf{C}_m^{\top} \mathrm{Diag}(\mathbf{d}))
\right).$$ -/
noncomputable def irsJacobianBlock (d dm lam : ℝ) (Nt Nm : ℕ) (thetaRi thetaTi : ℝ) :
    Matrix (Fin Nt × Fin Nt) (Fin Nm × Fin Nm) ℂ :=
  let Cm := irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi
  let Dd := phaseShiftDiag (irsIndexVec Nm)
  irsPhaseCoeff dm lam thetaTi •
    (Matrix.kroneckerMap (· * ·) (Cmᵀ * Dd) Cmᵀ +
      Matrix.kroneckerMap (· * ·) Cmᵀ (Cmᵀ * Dd))

/-- Definitional formula for `irsJacobianBlock`. -/
theorem irsJacobianBlock_def (d dm lam : ℝ) (Nt Nm : ℕ) (thetaRi thetaTi : ℝ) :
    irsJacobianBlock d dm lam Nt Nm thetaRi thetaTi =
      let Cm := irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi
      let Dd := phaseShiftDiag (irsIndexVec Nm)
      irsPhaseCoeff dm lam thetaTi •
        (Matrix.kroneckerMap (· * ·) (Cmᵀ * Dd) Cmᵀ +
          Matrix.kroneckerMap (· * ·) Cmᵀ (Cmᵀ * Dd)) := by
  rfl

/-- Vectorized IRS channel derivative identity $\mathrm{vec}(\dot{\mathbf{H}}_m) =
\mathbf{D}_m \mathrm{vec}(\mathbf{v}_m \mathbf{v}_m^{\top})$. -/
theorem vecCol_irsChannelDeriv_eq_mulVec (d dm lam : ℝ) (Nt Nm : ℕ) (thetaRi thetaTi : ℝ)
    (vm : Fin Nm → ℂ) :
    vecCol (irsChannelDeriv d dm lam Nt Nt Nm thetaRi thetaTi vm) =
      irsJacobianBlock d dm lam Nt Nm thetaRi thetaTi *ᵥ vecCol (Matrix.vecMulVec vm vm) := by
  set Cm := irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi
  set Dd := phaseShiftDiag (irsIndexVec Nm)
  set V := Matrix.vecMulVec vm vm
  have hDdT : (Dd * Cm)ᵀ = Cmᵀ * Dd := by
    ext a b
    simp [Dd, Matrix.mul_apply, phaseShiftDiag_apply, mul_comm]
  have h1 : Matrix.kroneckerMap (· * ·) (Cmᵀ * Dd) Cmᵀ *ᵥ vecCol V =
      vecCol (Cmᵀ * V * (Dd * Cm)) := by
    rw [← hDdT]
    exact transpose_kronecker_mulVec_vecCol Cmᵀ V (Dd * Cm)
  have h2 : Matrix.kroneckerMap (· * ·) Cmᵀ (Cmᵀ * Dd) *ᵥ vecCol V =
      vecCol (Cmᵀ * Dd * V * Cm) :=
    transpose_kronecker_mulVec_vecCol (Cmᵀ * Dd) V Cm
  rw [irsChannelDeriv_eq_reciprocal, vecCol_smul, vecCol_add, irsJacobianBlock, Matrix.smul_mulVec,
    Matrix.add_mulVec, h1, h2]

/-- Block-diagonal Jacobian matrix $\mathbf{D} = \mathrm{Diag}(\mathbf{D}_1, \dots, \mathbf{D}_M)
\in \mathbb{C}^{(M N_t^2) \times (M N_m^2)}$. -/
noncomputable def irsJacobianDiag (M Nt Nm : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ) :
    Matrix (Fin M × (Fin Nt × Fin Nt)) (Fin M × (Fin Nm × Fin Nm)) ℂ :=
  Matrix.of fun (m₁, p) (m₂, q) ↦
    if m₁ = m₂ then
      irsJacobianBlock d (dm m₁) lam Nt Nm (thetaRi m₁) (theta + offsets m₁) p q
    else 0

/-- Definitional formula for `irsJacobianDiag`. -/
theorem irsJacobianDiag_def (M Nt Nm : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ) :
    irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta =
      Matrix.of fun (m₁, p) (m₂, q) ↦
        if m₁ = m₂ then
          irsJacobianBlock d (dm m₁) lam Nt Nm (thetaRi m₁) (theta + offsets m₁) p q
        else 0 := by
  rfl

/-- Entrywise evaluation of `irsJacobianDiag`. -/
@[simp, grind =]
theorem irsJacobianDiag_apply (M Nt Nm : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (m₁ m₂ : Fin M) (p : Fin Nt × Fin Nt) (q : Fin Nm × Fin Nm) :
    irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta (m₁, p) (m₂, q) =
      if m₁ = m₂ then
        irsJacobianBlock d (dm m₁) lam Nt Nm (thetaRi m₁) (theta + offsets m₁) p q
      else 0 := by
  rfl

/-- Action of the block-diagonal Jacobian $\mathbf{D}$ on a stacked vector. -/
theorem irsJacobianDiag_mulVec (M Nt Nm : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (z : Fin M × (Fin Nm × Fin Nm) → ℂ) (m : Fin M) (p : Fin Nt × Fin Nt) :
    (irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta *ᵥ z) (m, p) =
      (irsJacobianBlock d (dm m) lam Nt Nm (thetaRi m) (theta + offsets m) *ᵥ
        fun q ↦ z (m, q)) p := by
  rw [sum_prod_mulVec]
  simp [irsJacobianDiag_apply, Matrix.mulVec, dotProduct]

end Jacobian

/-! ### Kronecker Beamformer Operators $\mathbf{Q}_1(\boldsymbol{\nu})$ and
$\mathbf{Q}_2(\boldsymbol{\nu})$ -/

section KroneckerBeamformer

/-- Extract the $m$-th IRS phase-shift vector $\mathbf{v}_m \in \mathbb{C}^{N_m}$ from the stacked
beamformer vector $\boldsymbol{\nu} \in \mathbb{C}^{M \times N_m}$. -/
def beamformerBlock {M Nm : ℕ} (nu : Fin M × Fin Nm → ℂ) (m : Fin M) : Fin Nm → ℂ :=
  fun k ↦ nu (m, k)

/-- Entrywise evaluation of `beamformerBlock`. -/
@[simp, grind =]
theorem beamformerBlock_apply {M Nm : ℕ} (nu : Fin M × Fin Nm → ℂ) (m : Fin M) (k : Fin Nm) :
    beamformerBlock nu m k = nu (m, k) := by
  rfl

/-- Stack $M$ IRS phase-shift vectors $\{\mathbf{v}_m\}_{m=1}^M$ into a single vector
$\boldsymbol{\nu} = [\mathbf{v}_1^{\top}, \dots, \mathbf{v}_M^{\top}]^{\top} \in
\mathbb{C}^{M \times N_m}$. -/
def stackBeamformers {M Nm : ℕ} (v : Fin M → Fin Nm → ℂ) : Fin M × Fin Nm → ℂ :=
  fun idx ↦ v idx.1 idx.2

/-- Entrywise evaluation of `stackBeamformers`. -/
@[simp, grind =]
theorem stackBeamformers_apply {M Nm : ℕ} (v : Fin M → Fin Nm → ℂ) (idx : Fin M × Fin Nm) :
    stackBeamformers v idx = v idx.1 idx.2 := by
  rfl

/-- Unimodularity of a stacked beamformer vector $\boldsymbol{\nu}$ is equivalent to blockwise
unimodularity $\mathbf{v}_m \in \Omega^{N_m}$ for every $m$. -/
theorem mem_unimodularBeamformer_iff {M Nm : ℕ} (nu : Fin M × Fin Nm → ℂ) :
    (∀ idx, ‖nu idx‖ = 1) ↔ ∀ m, beamformerBlock nu m ∈ unimodularVec Nm := by
  simp [Prod.forall]

/-- Left Kronecker block $\mathbf{v}_m \otimes \mathbf{I}_{N_m} \in
\mathbb{C}^{(N_m \times N_m) \times N_m}$. -/
def beamformerKronLeftBlock {Nm : ℕ} (vm : Fin Nm → ℂ) :
    Matrix (Fin Nm × Fin Nm) (Fin Nm) ℂ :=
  Matrix.of fun p k ↦
    Matrix.kroneckerMap (· * ·) (Matrix.replicateCol Unit vm)
      (1 : Matrix (Fin Nm) (Fin Nm) ℂ) p ((), k)

/-- Entrywise evaluation of `beamformerKronLeftBlock`. -/
@[simp, grind =]
theorem beamformerKronLeftBlock_apply {Nm : ℕ} (vm : Fin Nm → ℂ)
    (p : Fin Nm × Fin Nm) (k : Fin Nm) :
    beamformerKronLeftBlock vm p k = vm p.1 * if p.2 = k then 1 else 0 := by
  simp [beamformerKronLeftBlock, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Right Kronecker block $\mathbf{I}_{N_m} \otimes \mathbf{v}_m \in
\mathbb{C}^{(N_m \times N_m) \times N_m}$. -/
def beamformerKronRightBlock {Nm : ℕ} (vm : Fin Nm → ℂ) :
    Matrix (Fin Nm × Fin Nm) (Fin Nm) ℂ :=
  Matrix.of fun p k ↦
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin Nm) (Fin Nm) ℂ)
      (Matrix.replicateCol Unit vm) p (k, ())

/-- Entrywise evaluation of `beamformerKronRightBlock`. -/
@[simp, grind =]
theorem beamformerKronRightBlock_apply {Nm : ℕ} (vm : Fin Nm → ℂ)
    (p : Fin Nm × Fin Nm) (k : Fin Nm) :
    beamformerKronRightBlock vm p k = (if p.1 = k then 1 else 0) * vm p.2 := by
  simp [beamformerKronRightBlock, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Action of $(\mathbf{v}_m \otimes \mathbf{I}_{N_m})$ on a vector $\mathbf{w}_m$. -/
@[simp, grind =]
theorem beamformerKronLeftBlock_mulVec {Nm : ℕ} (vm wm : Fin Nm → ℂ) (p : Fin Nm × Fin Nm) :
    (beamformerKronLeftBlock vm *ᵥ wm) p = vm p.1 * wm p.2 := by
  simp [Matrix.mulVec, dotProduct]

/-- Action of $(\mathbf{I}_{N_m} \otimes \mathbf{v}_m)$ on a vector $\mathbf{w}_m$. -/
@[simp, grind =]
theorem beamformerKronRightBlock_mulVec {Nm : ℕ} (vm wm : Fin Nm → ℂ) (p : Fin Nm × Fin Nm) :
    (beamformerKronRightBlock vm *ᵥ wm) p = wm p.1 * vm p.2 := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Block-diagonal Kronecker operator $\mathbf{Q}_1(\boldsymbol{\nu}) =
\mathrm{Diag}([\mathbf{v}_1 \otimes \mathbf{I}_{N_m}, \dots,
\mathbf{v}_M \otimes \mathbf{I}_{N_m}])$. -/
def beamformerQuadLeft (M Nm : ℕ) (nu : Fin M × Fin Nm → ℂ) :
    Matrix (Fin M × (Fin Nm × Fin Nm)) (Fin M × Fin Nm) ℂ :=
  Matrix.of fun (m₁, p) (m₂, k) ↦
    if m₁ = m₂ then beamformerKronLeftBlock (beamformerBlock nu m₁) p k else 0

/-- Entrywise evaluation of `beamformerQuadLeft`. -/
@[simp, grind =]
theorem beamformerQuadLeft_apply (M Nm : ℕ) (nu : Fin M × Fin Nm → ℂ)
    (m₁ m₂ : Fin M) (p : Fin Nm × Fin Nm) (k : Fin Nm) :
    beamformerQuadLeft M Nm nu (m₁, p) (m₂, k) =
      if m₁ = m₂ then beamformerKronLeftBlock (beamformerBlock nu m₁) p k else 0 := by
  rfl

/-- Block-diagonal Kronecker operator $\mathbf{Q}_2(\boldsymbol{\nu}) =
\mathrm{Diag}([\mathbf{I}_{N_m} \otimes \mathbf{v}_1, \dots,
\mathbf{I}_{N_m} \otimes \mathbf{v}_M])$. -/
def beamformerQuadRight (M Nm : ℕ) (nu : Fin M × Fin Nm → ℂ) :
    Matrix (Fin M × (Fin Nm × Fin Nm)) (Fin M × Fin Nm) ℂ :=
  Matrix.of fun (m₁, p) (m₂, k) ↦
    if m₁ = m₂ then beamformerKronRightBlock (beamformerBlock nu m₁) p k else 0

/-- Entrywise evaluation of `beamformerQuadRight`. -/
@[simp, grind =]
theorem beamformerQuadRight_apply (M Nm : ℕ) (nu : Fin M × Fin Nm → ℂ)
    (m₁ m₂ : Fin M) (p : Fin Nm × Fin Nm) (k : Fin Nm) :
    beamformerQuadRight M Nm nu (m₁, p) (m₂, k) =
      if m₁ = m₂ then beamformerKronRightBlock (beamformerBlock nu m₁) p k else 0 := by
  rfl

/-- Action of $\mathbf{Q}_1(\boldsymbol{\nu}_1)$ on $\boldsymbol{\nu}_2$. -/
@[simp, grind =]
theorem beamformerQuadLeft_mulVec (M Nm : ℕ) (nu₁ nu₂ : Fin M × Fin Nm → ℂ)
    (m : Fin M) (p : Fin Nm × Fin Nm) :
    (beamformerQuadLeft M Nm nu₁ *ᵥ nu₂) (m, p) = nu₁ (m, p.1) * nu₂ (m, p.2) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [beamformerQuadLeft_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Action of $\mathbf{Q}_2(\boldsymbol{\nu}_1)$ on $\boldsymbol{\nu}_2$. -/
@[simp, grind =]
theorem beamformerQuadRight_mulVec (M Nm : ℕ) (nu₁ nu₂ : Fin M × Fin Nm → ℂ)
    (m : Fin M) (p : Fin Nm × Fin Nm) :
    (beamformerQuadRight M Nm nu₁ *ᵥ nu₂) (m, p) = nu₂ (m, p.1) * nu₁ (m, p.2) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [beamformerQuadRight_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [mul_comm]

/-- Symmetry identity $\mathbf{Q}_1(\boldsymbol{\nu}_1)\boldsymbol{\nu}_2 =
\mathbf{Q}_2(\boldsymbol{\nu}_2)\boldsymbol{\nu}_1$ (Section IV). -/
theorem beamformerQuadLeft_mulVec_eq_right (M Nm : ℕ) (nu₁ nu₂ : Fin M × Fin Nm → ℂ) :
    beamformerQuadLeft M Nm nu₁ *ᵥ nu₂ = beamformerQuadRight M Nm nu₂ *ᵥ nu₁ := by
  ext ⟨m, p⟩
  simp

/-- Self-action $\mathbf{Q}_1(\boldsymbol{\nu})\boldsymbol{\nu}$ produces the stacked outer
products $[\mathrm{vec}(\mathbf{v}_1\mathbf{v}_1^{\top}), \dots,
\mathrm{vec}(\mathbf{v}_M\mathbf{v}_M^{\top})]$ (Eq. 13). -/
theorem beamformerQuadLeft_mulVec_self (M Nm : ℕ) (nu : Fin M × Fin Nm → ℂ)
    (m : Fin M) (p : Fin Nm × Fin Nm) :
    (beamformerQuadLeft M Nm nu *ᵥ nu) (m, p) =
      vecCol (Matrix.vecMulVec (beamformerBlock nu m) (beamformerBlock nu m)) p := by
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Self-action $\mathbf{Q}_2(\boldsymbol{\nu})\boldsymbol{\nu}$ produces the stacked outer
products $[\mathrm{vec}(\mathbf{v}_1\mathbf{v}_1^{\top}), \dots,
\mathrm{vec}(\mathbf{v}_M\mathbf{v}_M^{\top})]$ (Eq. 13). -/
theorem beamformerQuadRight_mulVec_self (M Nm : ℕ) (nu : Fin M × Fin Nm → ℂ)
    (m : Fin M) (p : Fin Nm × Fin Nm) :
    (beamformerQuadRight M Nm nu *ᵥ nu) (m, p) =
      vecCol (Matrix.vecMulVec (beamformerBlock nu m) (beamformerBlock nu m)) p := by
  simp [Matrix.vecMulVec_apply, mul_comm]

end KroneckerBeamformer

/-! ### Proposition 2: Quartic Fisher Information Reformulation -/

section PropositionTwo

/-- Commutation matrix
$\mathbf{P} \in \mathbb{C}^{((N_t^2) \times M) \times (M \times (N_t^2))}$ sending
$\mathrm{vec}(\dot{\tilde{\mathbf{H}}})$ to $\mathrm{vec}(\dot{\tilde{\mathbf{H}}}^{\top})$. -/
def stackCommutationMatrix (M Nt : ℕ) :
    Matrix ((Fin Nt × Fin Nt) × Fin M) (Fin M × (Fin Nt × Fin Nt)) ℂ :=
  Matrix.of fun a b ↦ if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0

/-- Entrywise evaluation of `stackCommutationMatrix`. -/
@[simp, grind =]
theorem stackCommutationMatrix_apply (M Nt : ℕ)
    (a : (Fin Nt × Fin Nt) × Fin M) (b : Fin M × (Fin Nt × Fin Nt)) :
    stackCommutationMatrix M Nt a b = if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0 := by
  rfl

/-- Multiplication by `stackCommutationMatrix` swaps block and channel-entry indices. -/
@[simp, grind =]
theorem stackCommutationMatrix_mulVec (M Nt : ℕ)
    (u : Fin M × (Fin Nt × Fin Nt) → ℂ) (a : (Fin Nt × Fin Nt) × Fin M) :
    (stackCommutationMatrix M Nt *ᵥ u) a = u (a.2, a.1) := by
  simp only [Matrix.mulVec, dotProduct, stackCommutationMatrix_apply]
  rw [Fintype.sum_prod_type]
  have hrew : ∀ (m : Fin M) (p : Fin Nt × Fin Nt),
      (if a.1 = p ∧ a.2 = m then (1 : ℂ) else 0) * u (m, p) =
        if m = a.2 then if p = a.1 then u (m, p) else 0 else 0 := fun m p ↦ by
    by_cases hm : m = a.2 <;> by_cases hp : p = a.1 <;> simp [hm, hp, eq_comm]
  simp_rw [hrew]
  simp

/-- Waveform-reflectivity kernel matrix
$$\mathbf{Z} = (\mathbf{I}_{N_t^2} \otimes
\boldsymbol{\alpha}^{\ast}\boldsymbol{\alpha}^{\top})^{\top}
(\tilde{\mathbf{X}}^{\top}\tilde{\mathbf{X}}^{\ast} \otimes \mathbf{I}_M)$$
from Proposition 2 (`Neg_prop2`). -/
noncomputable def fisherWeightKernel (M Nt N : ℕ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    Matrix ((Fin Nt × Fin Nt) × Fin M) ((Fin Nt × Fin Nt) × Fin M) ℂ :=
  let Xtilde := effectiveWaveformMat X Nt
  (Matrix.kroneckerMap (· * ·)
      (1 : Matrix (Fin Nt × Fin Nt) (Fin Nt × Fin Nt) ℂ)
      (Matrix.vecMulVec (star alpha) alpha))ᵀ *
    Matrix.kroneckerMap (· * ·)
      (Xtildeᵀ * Xtilde.map star)
      (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Definitional formula for `fisherWeightKernel`. -/
theorem fisherWeightKernel_def (M Nt N : ℕ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    fisherWeightKernel M Nt N alpha X =
      let Xtilde := effectiveWaveformMat X Nt
      (Matrix.kroneckerMap (· * ·)
          (1 : Matrix (Fin Nt × Fin Nt) (Fin Nt × Fin Nt) ℂ)
          (Matrix.vecMulVec (star alpha) alpha))ᵀ *
        Matrix.kroneckerMap (· * ·)
          (Xtildeᵀ * Xtilde.map star)
          (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rfl

/-- Entrywise formula for the conjugate kernel $\mathbf{Z}^{\ast}$. -/
theorem fisherWeightKernel_conj_apply (M Nt N : ℕ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ)
    (p q : Fin Nt × Fin Nt) (m n : Fin M) :
    (fisherWeightKernel M Nt N alpha X).map star (p, m) (q, n) =
      star (alpha m) * alpha n *
        ((effectiveWaveformMat X Nt)ᴴ * effectiveWaveformMat X Nt) p q := by
  have hZ : fisherWeightKernel M Nt N alpha X (p, m) (q, n) =
      alpha m * star (alpha n) *
        ((effectiveWaveformMat X Nt)ᵀ * (effectiveWaveformMat X Nt).map star) p q := by
    rw [fisherWeightKernel, sum_prod_mul_apply]
    simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, Pi.star_apply]
    rw [mul_comm (star (alpha n)) (alpha m)]
  simp only [Matrix.map_apply, hZ, star_mul, star_star]
  set Xtilde := effectiveWaveformMat X Nt
  have hGram : star ((Xtildeᵀ * Xtilde.map star) p q) = (Xtildeᴴ * Xtilde) p q := by
    rw [Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_mul, star_star, mul_comm]
  rw [hGram]
  ring

/-- The conjugate kernel $\mathbf{Z}^{\ast}$ is Hermitian. -/
theorem isHermitian_fisherWeightKernel_conj (M Nt N : ℕ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    ((fisherWeightKernel M Nt N alpha X).map star).IsHermitian := by
  ext ⟨p, m⟩ ⟨q, n⟩
  simp only [Matrix.conjTranspose_apply, fisherWeightKernel_conj_apply, star_mul, star_star]
  have hGram : star (((effectiveWaveformMat X Nt)ᴴ * effectiveWaveformMat X Nt) q p) =
      ((effectiveWaveformMat X Nt)ᴴ * effectiveWaveformMat X Nt) p q := by
    have hH : ((effectiveWaveformMat X Nt)ᴴ * effectiveWaveformMat X Nt).IsHermitian :=
      Matrix.isHermitian_conjTranspose_mul_self _
    exact congrFun (congrFun hH p) q
  rw [hGram]
  ring

private lemma quadForm_fisherWeightKernel_conj (M Nt N : ℕ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (y : (Fin Nt × Fin Nt) × Fin M → ℂ) :
    let w : Fin Nt × Fin Nt → ℂ := fun p ↦ ∑ m : Fin M, alpha m * y (p, m)
    star y ⬝ᵥ ((fisherWeightKernel M Nt N alpha X).map star *ᵥ y) =
      star (effectiveWaveformMat X Nt *ᵥ w) ⬝ᵥ (effectiveWaveformMat X Nt *ᵥ w) := by
  intro w
  set Xtilde := effectiveWaveformMat X Nt
  have h1 : star y ⬝ᵥ ((fisherWeightKernel M Nt N alpha X).map star *ᵥ y) =
      star w ⬝ᵥ ((Xtildeᴴ * Xtilde) *ᵥ w) := by
    rw [sum_prod_dotProduct]
    simp_rw [sum_prod_mulVec, Pi.star_apply, fisherWeightKernel_conj_apply]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, star_sum, star_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have h2 : star w ⬝ᵥ ((Xtildeᴴ * Xtilde) *ᵥ w) = star (Xtilde *ᵥ w) ⬝ᵥ (Xtilde *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  exact h1.trans h2

/-- The conjugate kernel $\mathbf{Z}^{\ast}$ is Hermitian positive semidefinite. -/
theorem posSemidef_fisherWeightKernel_conj (M Nt N : ℕ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) :
    ((fisherWeightKernel M Nt N alpha X).map star).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_fisherWeightKernel_conj M Nt N alpha X, fun w ↦ ?_⟩
  rw [quadForm_fisherWeightKernel_conj]
  set u := effectiveWaveformMat X Nt *ᵥ fun p ↦ ∑ m : Fin M, alpha m * w (p, m)
  rw [show star u ⬝ᵥ u = ((∑ t : Fin N × Fin Nt, ‖u t‖ ^ 2 : ℝ) : ℂ) by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]]
  exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)

/-- Repaired quartic kernel matrix
$$\mathbf{T} = \frac{2}{\sigma^2} \mathbf{D}^{\mathrm{H}} \mathbf{P}^{\mathrm{H}}
\mathbf{Z}^{\ast} \mathbf{P} \mathbf{D}$$
from Proposition 2 (`Neg_prop2`, restoring the $\frac{2}{\sigma^2}$ scaling factor). -/
noncomputable def irsQuarticMatrix (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    Matrix (Fin M × (Fin Nm × Fin Nm)) (Fin M × (Fin Nm × Fin Nm)) ℂ :=
  let D := irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta
  let P := stackCommutationMatrix M Nt
  let Z := fisherWeightKernel M Nt N alpha X
  ((2 / σ ^ 2 : ℝ) : ℂ) • (Dᴴ * Pᴴ * Z.map star * P * D)

/-- Definitional formula for `irsQuarticMatrix`. -/
theorem irsQuarticMatrix_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ =
      ((2 / σ ^ 2 : ℝ) : ℂ) •
        ((irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta)ᴴ *
          (stackCommutationMatrix M Nt)ᴴ * (fisherWeightKernel M Nt N alpha X).map star *
          stackCommutationMatrix M Nt *
          irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta) := by
  rfl

/-- The quartic kernel matrix $\mathbf{T}$ is Hermitian positive semidefinite. -/
theorem posSemidef_irsQuarticMatrix (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    (irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ).PosSemidef := by
  set D := irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta
  set P := stackCommutationMatrix M Nt
  set Z := fisherWeightKernel M Nt N alpha X
  have hcore : (Dᴴ * Pᴴ * Z.map star * P * D).PosSemidef := by
    have h1 :=
      (posSemidef_fisherWeightKernel_conj M Nt N alpha X).conjTranspose_mul_mul_same (P * D)
    rwa [Matrix.conjTranspose_mul P D, ← Matrix.mul_assoc] at h1
  rw [irsQuarticMatrix]
  exact hcore.smul (Complex.zero_le_real.mpr (by positivity))

/-- The quartic kernel matrix $\mathbf{T}$ is Hermitian. -/
theorem isHermitian_irsQuarticMatrix (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    (irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ).IsHermitian :=
  (posSemidef_irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ).isHermitian

/-- Quadratic form of $\mathbf{T}$ evaluated at the stacked rank-one outer products
$\mathbf{z} = [\mathrm{vec}(\mathbf{v}_m\mathbf{v}_m^{\top})]_{m=1}^M$ equals the complex
Fisher information expression. -/
theorem quadForm_irsQuarticMatrix_eq_complex (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (v : Fin M → Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    let z : Fin M × (Fin Nm × Fin Nm) → ℂ :=
      fun (m, p) ↦ vecCol (Matrix.vecMulVec (v m) (v m)) p
    let T := irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
    let Hdot := channelStackDerivMat M Nt Nt Nm d lam dm thetaRi offsets theta v
    let Xtilde := effectiveWaveformMat X Nt
    star z ⬝ᵥ (T *ᵥ z) =
      ((2 / σ ^ 2 : ℝ) : ℂ) * (star alpha ⬝ᵥ ((Hdotᴴ * (Xtildeᴴ * Xtilde) * Hdot) *ᵥ alpha)) := by
  intro z T Hdot Xtilde
  set D := irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta
  set P := stackCommutationMatrix M Nt
  set Z := fisherWeightKernel M Nt N alpha X
  have hPDz : (P * D) *ᵥ z = fun (p, m) ↦ Hdot p m := by
    ext ⟨p, m⟩
    rw [← Matrix.mulVec_mulVec, stackCommutationMatrix_mulVec, irsJacobianDiag_mulVec]
    have hblock := congrFun
      (vecCol_irsChannelDeriv_eq_mulVec d (dm m) lam Nt Nm (thetaRi m) (theta + offsets m) (v m)) p
    change (irsJacobianBlock d (dm m) lam Nt Nm (thetaRi m) (theta + offsets m) *ᵥ
      vecCol (Matrix.vecMulVec (v m) (v m))) p = Hdot p m
    rw [← hblock]
    exact (channelStackDerivMat_apply M Nt Nt Nm d lam dm thetaRi offsets theta v p m).symm
  have hcore : star z ⬝ᵥ ((Dᴴ * Pᴴ * Z.map star * P * D) *ᵥ z) =
      star alpha ⬝ᵥ ((Hdotᴴ * (Xtildeᴴ * Xtilde) * Hdot) *ᵥ alpha) := by
    have hassoc : Dᴴ * Pᴴ * Z.map star * P * D = (P * D)ᴴ * (Z.map star * (P * D)) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hPD2 : (Z.map star * (P * D)) *ᵥ z = Z.map star *ᵥ ((P * D) *ᵥ z) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    have hw : (fun p ↦ ∑ m : Fin M, alpha m * Hdot p m) = Hdot *ᵥ alpha := by
      ext p
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hassoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      hPD2, hPDz]
    dsimp only [Z]
    rw [quadForm_fisherWeightKernel_conj]
    dsimp only
    rw [hw]
    symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec]
  dsimp only [T]
  rw [irsQuarticMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hcore]

/-- **Proposition 2 (`Neg_prop2`, Left Quartic Form)**: for a collocated multi-IRS radar
($N_r = N_t$), the DoA Fisher information is quartic in the stacked IRS phase-shift vector
$\boldsymbol{\nu} \in \mathbb{C}^{M \times N_m}$:
$$F_{\theta}(\boldsymbol{\nu}) =
\mathrm{Re}\!\left(\boldsymbol{\nu}^{\mathrm{H}} \mathbf{Q}_1(\boldsymbol{\nu})^{\mathrm{H}}
\mathbf{T} \mathbf{Q}_1(\boldsymbol{\nu}) \boldsymbol{\nu}\right).$$ -/
theorem fisherInfo_eq_quarticLeft (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    let Q₁ := beamformerQuadLeft M Nm nu
    let T := irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
    fisherInfo M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu) alpha X σ =
      Complex.re (star (Q₁ *ᵥ nu) ⬝ᵥ (T *ᵥ (Q₁ *ᵥ nu))) := by
  intro Q₁ T
  have hQ : Q₁ *ᵥ nu = fun (m, p) ↦ vecCol (Matrix.vecMulVec (beamformerBlock nu m)
      (beamformerBlock nu m)) p := by
    ext ⟨m, p⟩
    exact beamformerQuadLeft_mulVec_self M Nm nu m p
  rw [hQ, quadForm_irsQuarticMatrix_eq_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, fisherInfo_eq_bilinear]

/-- **Proposition 2 (`Neg_prop2`, Right Quartic Form)**: for a collocated multi-IRS radar
($N_r = N_t$), the DoA Fisher information also equals the right Kronecker quartic form:
$$F_{\theta}(\boldsymbol{\nu}) =
\mathrm{Re}\!\left(\boldsymbol{\nu}^{\mathrm{H}} \mathbf{Q}_2(\boldsymbol{\nu})^{\mathrm{H}}
\mathbf{T} \mathbf{Q}_2(\boldsymbol{\nu}) \boldsymbol{\nu}\right).$$ -/
theorem fisherInfo_eq_quarticRight (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    let Q₂ := beamformerQuadRight M Nm nu
    let T := irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
    fisherInfo M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu) alpha X σ =
      Complex.re (star (Q₂ *ᵥ nu) ⬝ᵥ (T *ᵥ (Q₂ *ᵥ nu))) := by
  intro Q₂ T
  rw [show Q₂ *ᵥ nu = beamformerQuadLeft M Nm nu *ᵥ nu from
    (beamformerQuadLeft_mulVec_eq_right M Nm nu nu).symm]
  exact fisherInfo_eq_quarticLeft M Nt N d lam dm Nm thetaRi offsets theta nu alpha X σ

/-- Complex-valued Proposition 2 identity without taking `.re` (valid since $\mathbf{T}$ is
Hermitian positive semidefinite):
$$(F_{\theta}(\boldsymbol{\nu}) : \mathbb{C}) =
\boldsymbol{\nu}^{\mathrm{H}} \mathbf{Q}_1(\boldsymbol{\nu})^{\mathrm{H}}
\mathbf{T} \mathbf{Q}_1(\boldsymbol{\nu}) \boldsymbol{\nu}.$$ -/
theorem fisherInfo_complex_eq_quarticLeft (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    let Q₁ := beamformerQuadLeft M Nm nu
    let T := irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
    (fisherInfo M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu) alpha X σ : ℂ) =
      star (Q₁ *ᵥ nu) ⬝ᵥ (T *ᵥ (Q₁ *ᵥ nu)) := by
  intro Q₁ T
  have hnonneg : 0 ≤ star (Q₁ *ᵥ nu) ⬝ᵥ (T *ᵥ (Q₁ *ᵥ nu)) :=
    (posSemidef_irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X
      σ).dotProduct_mulVec_nonneg (Q₁ *ᵥ nu)
  have him : (star (Q₁ *ᵥ nu) ⬝ᵥ (T *ᵥ (Q₁ *ᵥ nu))).im = 0 :=
    (Complex.nonneg_iff.mp hnonneg).2.symm
  rw [fisherInfo_eq_quarticLeft]
  exact Complex.ext rfl him.symm

/-- Complex-valued right Proposition 2 identity without taking `.re`. -/
theorem fisherInfo_complex_eq_quarticRight (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (nu : Fin M × Fin Nm → ℂ) (alpha : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ) :
    let Q₂ := beamformerQuadRight M Nm nu
    let T := irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
    (fisherInfo M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu) alpha X σ : ℂ) =
      star (Q₂ *ᵥ nu) ⬝ᵥ (T *ᵥ (Q₂ *ᵥ nu)) := by
  intro Q₂ T
  rw [show Q₂ *ᵥ nu = beamformerQuadLeft M Nm nu *ᵥ nu from
    (beamformerQuadLeft_mulVec_eq_right M Nm nu nu).symm]
  exact fisherInfo_complex_eq_quarticLeft M Nt N d lam dm Nm thetaRi offsets theta nu alpha X σ

end PropositionTwo

/-! ### Erratum #2 Counterexamples (Literal Eq. 11 and Proposition 2) -/

section ErratumTwo

/-- Literal Jacobian block $\mathbf{D}_m$ from `arXiv:2210.14458v3` (`ICASSP_2023.tex`, Eq. 9
`eq:V_m`), omitting the angular phase-rate scalar $b_m(\theta_{ti,m}) =
\mathrm{j}\frac{2\pi d_m}{\lambda}\cos(\theta + \theta_m)$. -/
noncomputable def literalIrsJacobianBlock (d dm lam : ℝ) (Nt Nm : ℕ) (thetaRi thetaTi : ℝ) :
    Matrix (Fin Nt × Fin Nt) (Fin Nm × Fin Nm) ℂ :=
  let Cm := irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi
  let Dd := phaseShiftDiag (irsIndexVec Nm)
  Matrix.kroneckerMap (· * ·) (Cmᵀ * Dd) Cmᵀ +
    Matrix.kroneckerMap (· * ·) Cmᵀ (Cmᵀ * Dd)

/-- Definitional formula for `literalIrsJacobianBlock`. -/
theorem literalIrsJacobianBlock_def (d dm lam : ℝ) (Nt Nm : ℕ) (thetaRi thetaTi : ℝ) :
    literalIrsJacobianBlock d dm lam Nt Nm thetaRi thetaTi =
      let Cm := irsReciprocalStackMat d dm lam Nm Nt thetaRi thetaTi
      let Dd := phaseShiftDiag (irsIndexVec Nm)
      Matrix.kroneckerMap (· * ·) (Cmᵀ * Dd) Cmᵀ +
        Matrix.kroneckerMap (· * ·) Cmᵀ (Cmᵀ * Dd) := by
  rfl

/-- Literal quartic kernel matrix $\mathbf{T} = \mathbf{D}^{\mathrm{H}} \mathbf{P}^{\mathrm{H}}
\mathbf{Z}^{\ast} \mathbf{P} \mathbf{D}$ from `arXiv:2210.14458v3` (`ICASSP_2023.tex`,
Proposition 2 `Neg_prop2`), omitting the factor $\frac{2}{\sigma^2}$ (even when evaluated with the
amended $\mathbf{D}_m$). -/
noncomputable def literalIrsQuarticMatrix (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) :
    Matrix (Fin M × (Fin Nm × Fin Nm)) (Fin M × (Fin Nm × Fin Nm)) ℂ :=
  let D := irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta
  let P := stackCommutationMatrix M Nt
  let Z := fisherWeightKernel M Nt N alpha X
  Dᴴ * Pᴴ * Z.map star * P * D

/-- Definitional formula for `literalIrsQuarticMatrix`. -/
theorem literalIrsQuarticMatrix_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) :
    literalIrsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X =
      let D := irsJacobianDiag M Nt Nm d lam dm thetaRi offsets theta
      let P := stackCommutationMatrix M Nt
      let Z := fisherWeightKernel M Nt N alpha X
      Dᴴ * Pᴴ * Z.map star * P * D := by
  rfl

/-- **Counterexample to literal Eq. (9) (`eq:V_m`)**: in `arXiv:2210.14458v3` (`ICASSP_2023.tex`),
omitting the scalar factor $b_m(\theta + \theta_m)$ from $\mathbf{D}_m$ violates
$\mathrm{vec}(\dot{\mathbf{H}}_m) = \mathbf{D}_m \mathrm{vec}(\mathbf{v}_m\mathbf{v}_m^{\top})$
on a standard single-IRS ($M = 1$), two-antenna ($N_t = 2$), two-element ($N_m = 2$) broadside
configuration with positive physical parameters and unit unimodular phase shifts. -/
theorem eq11_literal_counterexample :
    let d : ℝ := 1
    let dm : ℝ := 1
    let lam : ℝ := 2 * Real.pi
    let thetaRi : ℝ := 0
    let theta : ℝ := 0
    let vm : Fin 2 → ℂ := fun _ ↦ 1
    0 < d ∧ 0 < dm ∧ 0 < lam ∧ vm ∈ unimodularVec 2 ∧
      vecCol (irsChannelDeriv d dm lam 2 2 2 thetaRi theta vm) ≠
        literalIrsJacobianBlock d dm lam 2 2 thetaRi theta *ᵥ
          vecCol (Matrix.vecMulVec vm vm) := by
  intro d dm lam thetaRi theta vm
  refine ⟨by norm_num, by norm_num, by positivity, by rw [mem_unimodularVec_iff]; simp [vm],
    fun hEq ↦ ?_⟩
  have hrel : irsJacobianBlock d dm lam 2 2 thetaRi theta =
      irsPhaseCoeff dm lam theta • literalIrsJacobianBlock d dm lam 2 2 thetaRi theta := rfl
  have h0 := congrFun hEq (0, 0)
  rw [vecCol_irsChannelDeriv_eq_mulVec, hrel, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h0
  have hlit_val :
      (literalIrsJacobianBlock d dm lam 2 2 thetaRi theta *ᵥ
          vecCol (Matrix.vecMulVec vm vm)) (0, 0) = 4 := by
    set Cm := irsReciprocalStackMat d dm lam 2 2 thetaRi theta
    set Dd := phaseShiftDiag (irsIndexVec 2)
    set V := Matrix.vecMulVec vm vm
    have hDdT : (Dd * Cm)ᵀ = Cmᵀ * Dd := by
      ext a b; simp [Dd, Matrix.mul_apply, phaseShiftDiag_apply, mul_comm]
    have h1 : Matrix.kroneckerMap (· * ·) (Cmᵀ * Dd) Cmᵀ *ᵥ vecCol V =
        vecCol (Cmᵀ * V * (Dd * Cm)) := by
      rw [← hDdT]; exact transpose_kronecker_mulVec_vecCol Cmᵀ V (Dd * Cm)
    have hmat : literalIrsJacobianBlock d dm lam 2 2 thetaRi theta *ᵥ vecCol V =
        vecCol (Cmᵀ * V * (Dd * Cm) + Cmᵀ * Dd * V * Cm) := by
      rw [literalIrsJacobianBlock, Matrix.add_mulVec, h1,
        transpose_kronecker_mulVec_vecCol (Cmᵀ * Dd) V Cm, vecCol_add]
    rw [hmat]
    simp [Cm, Dd, V, Matrix.mul_apply, Fin.sum_univ_two, irsReciprocalStackMat_apply,
      irsSteering_apply, txSteering_apply, irsIndexVec_apply, phaseShiftDiag_apply,
      Matrix.vecMulVec_apply, thetaRi, theta, vm]
    norm_num
  have hcoeff : irsPhaseCoeff dm lam theta = Complex.I := by
    simp [irsPhaseCoeff_apply, dm, lam, theta, Real.cos_zero]
  rw [hlit_val, hcoeff] at h0
  have him := congrArg Complex.im h0
  simp at him

/-- **Counterexample to literal Proposition 2 (`Neg_prop2`)**: in `arXiv:2210.14458v3`
(`ICASSP_2023.tex`, Eq. 10 `eq_neg10`), omitting the factor $\frac{2}{\sigma^2}$ from $\mathbf{T}$
makes the quartic expression equal $\frac{\sigma^2}{2} F_{\theta}(\boldsymbol{\nu})$ rather than
$F_{\theta}(\boldsymbol{\nu})$, diverging by a factor of $2$ at unit noise variance
$\sigma^2 = 1$ ($\sigma = 1 > 0$) on a standard single-IRS ($M = 1$), two-antenna ($N_r = N_t = 2$),
two-pulse ($N = 2$), two-element ($N_m = 2$) broadside radar with unit unimodular waveform and
phase shifts. -/
theorem prop2_literal_counterexample :
    let d : ℝ := 1
    let dm : Fin 1 → ℝ := fun _ ↦ 1
    let lam : ℝ := 2 * Real.pi
    let thetaRi : Fin 1 → ℝ := fun _ ↦ 0
    let offsets : Fin 1 → ℝ := fun _ ↦ 0
    let theta : ℝ := 0
    let nu : Fin 1 × Fin 2 → ℂ := fun _ ↦ 1
    let alpha : Fin 1 → ℂ := fun _ ↦ 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    let σ : ℝ := 1
    let Q₁ := beamformerQuadLeft 1 2 nu
    let Tlit := literalIrsQuarticMatrix 1 2 2 d lam dm 2 thetaRi offsets theta alpha X
    let litQuad : ℝ := Complex.re (star (Q₁ *ᵥ nu) ⬝ᵥ (Tlit *ᵥ (Q₁ *ᵥ nu)))
    0 < d ∧ (∀ m, 0 < dm m) ∧ 0 < lam ∧ 0 < σ ∧
      (∀ idx, ‖nu idx‖ = 1) ∧ X ∈ unimodularMat 2 2 ∧
      fisherInfo 1 2 2 2 d lam dm 2 thetaRi offsets theta (beamformerBlock nu) alpha X σ =
        2 * litQuad ∧
      0 < litQuad ∧
      fisherInfo 1 2 2 2 d lam dm 2 thetaRi offsets theta (beamformerBlock nu) alpha X σ ≠
        litQuad := by
  intro d dm lam thetaRi offsets theta nu alpha X σ Q₁ Tlit litQuad
  refine ⟨by norm_num, fun _ ↦ by norm_num, by positivity, by norm_num,
    fun _ ↦ by simp [nu], by rw [mem_unimodularMat_iff]; simp [X], ?_⟩
  have hT_eq : irsQuarticMatrix 1 2 2 d lam dm 2 thetaRi offsets theta alpha X σ =
      ((2 : ℝ) : ℂ) • Tlit := by
    simp [irsQuarticMatrix, literalIrsQuarticMatrix, Tlit, σ]
  have hF_eq :
      fisherInfo 1 2 2 2 d lam dm 2 thetaRi offsets theta (beamformerBlock nu) alpha X σ =
        2 * litQuad := by
    rw [fisherInfo_eq_quarticLeft, hT_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hF_pos :
      0 < fisherInfo 1 2 2 2 d lam dm 2 thetaRi offsets theta (beamformerBlock nu) alpha X σ := by
    rw [fisherInfo_def, re_dotProduct_star_self_quad]
    have hH : ∀ i j : Fin 2,
        irsChannelDeriv d (dm 0) lam 2 2 2 (thetaRi 0) (theta + offsets 0)
          (beamformerBlock nu 0) i j = 4 * Complex.I := by
      intro i j
      rw [irsChannelDeriv_apply, irsScalarFactor_def]
      simp [irsPhaseCoeff_apply, rxSteering_apply, txSteering_apply, irsSteering_apply,
        irsIndexVec_apply, dm, lam, thetaRi, offsets, theta, beamformerBlock, nu]
      ring
    have h00 : signalMeanVecDeriv 1 2 2 2 d lam dm 2 thetaRi offsets theta
        (beamformerBlock nu) alpha X (0, 0) = 8 * Complex.I := by
      rw [signalMeanVecDeriv_def, sum_prod_mulVec]
      simp only [Matrix.mulVec, dotProduct, channelStackDerivMat_apply, vecCol_apply,
        effectiveWaveformMat_apply, alpha]
      dsimp [X]
      simp [hH 0 0, hH 0 1]
      ring
    have hterm_pos :
        0 < ‖signalMeanVecDeriv 1 2 2 2 d lam dm 2 thetaRi offsets theta
          (beamformerBlock nu) alpha X (0, 0)‖ ^ 2 := by
      rw [h00]; norm_num
    have hle_sum := Finset.single_le_sum
      (f := fun q : Fin 2 × Fin 2 ↦
        ‖signalMeanVecDeriv 1 2 2 2 d lam dm 2 thetaRi offsets theta
          (beamformerBlock nu) alpha X q‖ ^ 2)
      (fun q _ ↦ sq_nonneg _) (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2))
    rw [show (2 / σ ^ 2 : ℝ) = 2 by norm_num [σ]]
    linarith
  exact ⟨hF_eq, by linarith, by linarith⟩

end ErratumTwo

end Papers.arxiv_2210_14458
