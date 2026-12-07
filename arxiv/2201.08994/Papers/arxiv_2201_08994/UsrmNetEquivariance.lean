module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiwen He, Shaowen Xiong, Zhenyu An, Wei
   Zhang, Yongming Huang, Yaoxue Zhang, "An Unsupervised Deep Unrolling Framework for
   Constrained Optimization Problems in Wireless Networks", arXiv:2201.08994 (v1),
   https://arxiv.org/abs/2201.08994. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2201_08994.UrllcSystemAndMmse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# USRMNet Architecture and Permutation Equivariance

Formalizes the Wireless Communication Graph (WCG) adjacency matrix, the reshape transformation
`Γ` and permutation action `Ξᵀ ★ x`, the graph filter bank HWGCN layers, the stacked
Unrolled Sum-Rate Maximization Network (USRMNet), and Propositions 1 and 2 establishing
permutation equivariance of HWGCN, single-layer UPGDNet, and multi-layer USRMNet from
Sections III.B–III.D of He et al. (`arXiv:2201.08994v1`).

## Main declarations

- `Papers.arxiv_2201_08994.wcgAdjacency`: WCG adjacency matrix `A_{HW} = |H Wᵀ|`.
- `Papers.arxiv_2201_08994.wcgAdjacency_perm_equivariant`: permutation equivariance of `A_{HW}`.
- `Papers.arxiv_2201_08994.reshapeVars`: dimension transformation `Γ : ℝ^{5K} → ℝ^{K × 5}`.
- `Papers.arxiv_2201_08994.flattenVars`: inverse transformation `Γ⁻¹ : ℝ^{K × 5} → ℝ^{5K}`.
- `Papers.arxiv_2201_08994.permStarAction`: blockwise UE permutation `Ξᵀ ★ x`.
- `Papers.arxiv_2201_08994.HwgcnLayer`: polynomial graph filter bank layer (Eq. (11)).
- `Papers.arxiv_2201_08994.HwgcnNet`: multi-layer HWGCN network.
- `Papers.arxiv_2201_08994.proposition1_eta_perm_equivariant`: Proposition 1 for `𝒩_η`.
- `Papers.arxiv_2201_08994.proposition1_x_perm_equivariant`: Proposition 1 for `𝒩_x`.
- `Papers.arxiv_2201_08994.usrmNetLayerStep`: single UPGDNet + MMSE layer `Υ^{(l)}`.
- `Papers.arxiv_2201_08994.usrmNetMultiLayer`: `L`-layer stacked USRMNet `Υ`.
- `Papers.arxiv_2201_08994.proposition2_singleLayer_perm_equivariant`: Proposition 2 for
  `Υ^{(l)}`.
- `Papers.arxiv_2201_08994.proposition2_usrmNet_perm_equivariant`: Proposition 2 for `Υ`.
- `Papers.arxiv_2201_08994.usrmNetSampleRateObj`: per-realization exponential rate loss term.
- `Papers.arxiv_2201_08994.usrmNetSamplePenalty`: per-realization constraint violation penalty.
- `Papers.arxiv_2201_08994.usrmNetTrainingLoss`: expected layerwise training loss (Eq. (19)).
- `Papers.arxiv_2201_08994.usrmNetTrainingLoss_ge_amgm`: AM–GM lower bound on training loss.

## Source correspondence

- `uRLLCUnfolding-v16-_OneColumn_.tex`: Equations (11), (12a)–(12b), (13), (14), (15), (17),
  (18), (19), Proposition 1, and Proposition 2 (`arXiv:2201.08994v1`).

## Formalization Notes

See `README.md#formalization-notes` for two structural conditions required for Propositions 1
and 2 (`IsAdjColSymmetric` on the first-layer adjacency weights of `𝒩_x`, and per-UE readout
`Γ⁻¹(X̄^{(l)})` rather than uniform row averaging across UEs), accompanied by explicit
counterexamples `counterexample_nx_without_adj_col_symmetry` and
`counterexample_row_average_not_equivariant`.
-/

public section

namespace Papers.arxiv_2201_08994

open Finset Matrix

/-- Wireless Communication Graph (WCG) adjacency matrix `A_{HW} = |H Wᵀ| ∈ ℝ^{K × K}`
(Section III.B, Figure 3). -/
@[expose] noncomputable def wcgAdjacency {K Nt : ℕ} (H W : Matrix (Fin K) (Fin Nt) ℂ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ‖(H * Wᵀ) i j‖

lemma wcgAdjacency_nonneg {K Nt : ℕ} (H W : Matrix (Fin K) (Fin Nt) ℂ) (i j : Fin K) :
    0 ≤ wcgAdjacency H W i j := by
  dsimp only [wcgAdjacency, Matrix.of_apply]
  exact norm_nonneg _

lemma permMatrix_mul_right_apply {K n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin K)) (M : Matrix (Fin n) (Fin K) R) (i : Fin n) (j : Fin K) :
    (M * σ.permMatrix R) i j = M i (σ.symm j) := by
  rw [Matrix.mul_apply]
  have hcol : ∀ l : Fin K, (σ.permMatrix R) l j = if l = σ.symm j then 1 else 0 := by
    intro l
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.eq_symm_apply]
  simp_rw [hcol, mul_ite, mul_one, mul_zero]
  simp

/-- Permutation equivariance of the WCG adjacency matrix (Proof of Proposition 2):
`|((Ξᵀ H)(Ξᵀ W)ᵀ)| = Ξᵀ A_{HW} Ξ`. -/
theorem wcgAdjacency_perm_equivariant {K Nt : ℕ} (σ : Equiv.Perm (Fin K))
    (H W : Matrix (Fin K) (Fin Nt) ℂ) :
    wcgAdjacency ((σ.permMatrix ℂ)ᵀ * H) ((σ.permMatrix ℂ)ᵀ * W) =
      (σ.permMatrix ℝ)ᵀ * wcgAdjacency H W * σ.permMatrix ℝ := by
  ext i j
  rw [permMatrix_mul_right_apply, permMatrix_transpose_mul_apply]
  dsimp only [wcgAdjacency, Matrix.of_apply]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [Matrix.transpose_apply]
  rw [permMatrix_transpose_mul_apply, permMatrix_transpose_mul_apply]

/-- Dimension transformation `Γ : ℝ^{5K} → ℝ^{K × 5}` reshaping `[q; φ; ϕ; ψ; θ]` into
`[q, φ, ϕ, ψ, θ]` (Section III.B). -/
@[expose] def reshapeVars {K : ℕ} (x : Fin (5 * K) → ℝ) : Matrix (Fin K) (Fin 5) ℝ :=
  Matrix.of fun k c ↦ x (blockIdx c k)

/-- Inverse dimension transformation `Γ⁻¹ : ℝ^{K × 5} → ℝ^{5K}` flattening `[q, φ, ϕ, ψ, θ]`
back into `[q; φ; ϕ; ψ; θ]`. -/
@[expose] def flattenVars {K : ℕ} (M : Matrix (Fin K) (Fin 5) ℝ) : Fin (5 * K) → ℝ :=
  fun i ↦
    let hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at i; exact Fin.elim0 i)
    M ⟨i.1 % K, Nat.mod_lt _ hK⟩ ⟨i.1 / K, Nat.div_lt_of_lt_mul (by omega)⟩

@[simp]
theorem reshapeVars_flattenVars {K : ℕ} (M : Matrix (Fin K) (Fin 5) ℝ) :
    reshapeVars (flattenVars M) = M := by
  ext k c
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; rw [h0] at k; exact Fin.elim0 k)
  have hdiv : (c.1 * K + k.1) / K = c.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt k.2, zero_add]
  have hmod : (c.1 * K + k.1) % K = k.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
  simp only [reshapeVars, flattenVars, Matrix.of_apply, blockIdx_val]
  congr 1 <;> exact Fin.ext (by assumption)

@[simp]
theorem flattenVars_reshapeVars {K : ℕ} (x : Fin (5 * K) → ℝ) :
    flattenVars (reshapeVars x) = x := by
  ext i
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at i; exact Fin.elim0 i)
  have hdivmod : (i.1 / K) * K + i.1 % K = i.1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i.1 K
  simp only [flattenVars, reshapeVars, Matrix.of_apply]
  congr 1
  exact Fin.ext hdivmod

/-- Blockwise permutation action `Ξᵀ ★ x = [Ξᵀ q; Ξᵀ φ; Ξᵀ ϕ; Ξᵀ ψ; Ξᵀ θ]` on `ℝ^{5K}`
(Section III.C). -/
@[expose] def permStarAction {K : ℕ} (σ : Equiv.Perm (Fin K)) (x : Fin (5 * K) → ℝ) :
    Fin (5 * K) → ℝ :=
  flattenVars ((σ.permMatrix ℝ)ᵀ * reshapeVars x)

/-- Permutation equivariance of `Γ` (Proof of Proposition 1): `Γ(Ξᵀ ★ x) = Ξᵀ Γ(x)`. -/
@[simp]
theorem reshapeVars_permStarAction {K : ℕ} (σ : Equiv.Perm (Fin K)) (x : Fin (5 * K) → ℝ) :
    reshapeVars (permStarAction σ x) = (σ.permMatrix ℝ)ᵀ * reshapeVars x := by
  simp [permStarAction]

/-- Permutation equivariance of `Γ⁻¹`: `Γ⁻¹(Ξᵀ M) = Ξᵀ ★ Γ⁻¹(M)`. -/
theorem flattenVars_perm_mul {K : ℕ} (σ : Equiv.Perm (Fin K)) (M : Matrix (Fin K) (Fin 5) ℝ) :
    flattenVars ((σ.permMatrix ℝ)ᵀ * M) = permStarAction σ (flattenVars M) := by
  simp [permStarAction]

lemma permStarAction_blockIdx {K : ℕ} (σ : Equiv.Perm (Fin K)) (x : Fin (5 * K) → ℝ)
    (c : Fin 5) (k : Fin K) :
    permStarAction σ x (blockIdx c k) = x (blockIdx c (σ.symm k)) := by
  have h : reshapeVars (permStarAction σ x) k c = ((σ.permMatrix ℝ)ᵀ * reshapeVars x) k c := by
    rw [reshapeVars_permStarAction]
  rw [permMatrix_transpose_mul_apply] at h
  simpa [reshapeVars] using h

lemma extractBlock_permStarAction {K : ℕ} (σ : Equiv.Perm (Fin K)) (x : Fin (5 * K) → ℝ)
    (c : Fin 5) :
    extractBlock c (permStarAction σ x) = (σ.permMatrix ℝ)ᵀ *ᵥ extractBlock c x := by
  ext k
  rw [permMatrix_transpose_mulVec_apply]
  exact permStarAction_blockIdx σ x c k

private lemma permMatrix_transpose_mul_self {K : ℕ} {R : Type*} [CommRing R]
    [DecidableEq (Fin K)] (σ : Equiv.Perm (Fin K)) :
    (σ.permMatrix R)ᵀ * σ.permMatrix R = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma permMatrix_mul_transpose_self {K : ℕ} {R : Type*} [CommRing R]
    [DecidableEq (Fin K)] (σ : Equiv.Perm (Fin K)) :
    σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Conjugation of matrix powers by a permutation matrix (Proof of Proposition 1):
`(Ξᵀ A Ξ)^k = Ξᵀ A^k Ξ`. -/
theorem permMatrix_conj_pow {K : ℕ} {R : Type*} [CommRing R] [DecidableEq (Fin K)]
    (σ : Equiv.Perm (Fin K)) (A : Matrix (Fin K) (Fin K) R) (k : ℕ) :
    ((σ.permMatrix R)ᵀ * A * σ.permMatrix R) ^ k =
      (σ.permMatrix R)ᵀ * A ^ k * σ.permMatrix R := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, permMatrix_transpose_mul_self]
  | succ k ih =>
      calc
        ((σ.permMatrix R)ᵀ * A * σ.permMatrix R) ^ (k + 1)
          = ((σ.permMatrix R)ᵀ * A * σ.permMatrix R) ^ k *
              ((σ.permMatrix R)ᵀ * A * σ.permMatrix R) := pow_succ _ k
        _ = ((σ.permMatrix R)ᵀ * A ^ k * σ.permMatrix R) *
              ((σ.permMatrix R)ᵀ * A * σ.permMatrix R) := by rw [ih]
        _ = (σ.permMatrix R)ᵀ * A ^ k * (σ.permMatrix R * (σ.permMatrix R)ᵀ) *
              A * σ.permMatrix R := by simp only [Matrix.mul_assoc]
        _ = (σ.permMatrix R)ᵀ * A ^ (k + 1) * σ.permMatrix R := by
              rw [permMatrix_mul_transpose_self, Matrix.mul_one, pow_succ, ← Matrix.mul_assoc]

/-- Action of conjugated matrix powers on permuted node features (Proof of Proposition 1, Eq. (14)):
`(Ξᵀ A Ξ)^k (Ξᵀ Z) = Ξᵀ (A^k Z)`. -/
theorem permMatrix_conj_pow_mul {K p : ℕ} {R : Type*} [CommRing R] [DecidableEq (Fin K)]
    (σ : Equiv.Perm (Fin K)) (A : Matrix (Fin K) (Fin K) R)
    (Z : Matrix (Fin K) (Fin p) R) (k : ℕ) :
    ((σ.permMatrix R)ᵀ * A * σ.permMatrix R) ^ k * ((σ.permMatrix R)ᵀ * Z) =
      (σ.permMatrix R)ᵀ * (A ^ k * Z) := by
  rw [permMatrix_conj_pow]
  calc
    (σ.permMatrix R)ᵀ * A ^ k * σ.permMatrix R * ((σ.permMatrix R)ᵀ * Z)
      = (σ.permMatrix R)ᵀ * A ^ k * (σ.permMatrix R * (σ.permMatrix R)ᵀ) * Z := by
          simp only [Matrix.mul_assoc]
    _ = (σ.permMatrix R)ᵀ * (A ^ k * Z) := by
          rw [permMatrix_mul_transpose_self, Matrix.mul_one, Matrix.mul_assoc]

/-- Single graph filter bank layer of HWGCN with `F` filter banks, polynomial order `Kord`,
`pIn` input features, and `pOut` output features. -/
structure HwgcnLayer (F Kord pIn pOut : ℕ) where
  /-- Filter tap coefficients `β_{\hat{l}, k}^f`. -/
  beta : Fin F → Fin Kord → ℝ
  /-- Input-to-output feature channel projection weights for filter bank `f`. -/
  channelWeight : Fin F → Matrix (Fin pIn) (Fin pOut) ℝ
  /-- Pointwise nonlinear activation function `κ_{\hat{l}}`. -/
  act : ℝ → ℝ

/-- Forward evaluation of a single HWGCN layer:
`Z_{\hat{l}} = κ_{\hat{l}}(∑_{f} ∑_{k} β_{\hat{l}k}^f A_{HW}^k Z_{\hat{l}-1} W_f)`. -/
@[expose] def HwgcnLayer.eval {K F Kord pIn pOut : ℕ} (layer : HwgcnLayer F Kord pIn pOut)
    (A : Matrix (Fin K) (Fin K) ℝ) (Z : Matrix (Fin K) (Fin pIn) ℝ) :
    Matrix (Fin K) (Fin pOut) ℝ :=
  (∑ f : Fin F, ∑ k : Fin Kord,
    layer.beta f k • (A ^ k.1 * (Z * layer.channelWeight f))).map layer.act

/-- Permutation equivariance of a single HWGCN layer:
`layer.eval (Ξᵀ A Ξ) (Ξᵀ Z) = Ξᵀ layer.eval A Z`. -/
theorem HwgcnLayer.eval_perm_equivariant {K F Kord pIn pOut : ℕ}
    (layer : HwgcnLayer F Kord pIn pOut) (σ : Equiv.Perm (Fin K))
    (A : Matrix (Fin K) (Fin K) ℝ) (Z : Matrix (Fin K) (Fin pIn) ℝ) :
    layer.eval ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) ((σ.permMatrix ℝ)ᵀ * Z) =
      (σ.permMatrix ℝ)ᵀ * layer.eval A Z := by
  have hsum :
      (∑ f : Fin F, ∑ k : Fin Kord,
        layer.beta f k •
          (((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) ^ k.1 *
            (((σ.permMatrix ℝ)ᵀ * Z) * layer.channelWeight f))) =
      (σ.permMatrix ℝ)ᵀ *
        (∑ f : Fin F, ∑ k : Fin Kord,
          layer.beta f k • (A ^ k.1 * (Z * layer.channelWeight f))) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_assoc ((σ.permMatrix ℝ)ᵀ) Z (layer.channelWeight f),
      permMatrix_conj_pow_mul, Matrix.mul_smul]
  ext i j
  rw [permMatrix_transpose_mul_apply]
  simp only [HwgcnLayer.eval, Matrix.map_apply, hsum, permMatrix_transpose_mul_apply]

/-- Multi-layer HWGCN network mapping `K × pIn` node features to `K × pOut` node features. -/
inductive HwgcnNet : ℕ → ℕ → Type
  | single {F Kord pIn pOut : ℕ} (layer : HwgcnLayer F Kord pIn pOut) : HwgcnNet pIn pOut
  | cons {F Kord pIn pMid pOut : ℕ} (layer : HwgcnLayer F Kord pIn pMid)
      (rest : HwgcnNet pMid pOut) : HwgcnNet pIn pOut

/-- Forward evaluation of a multi-layer HWGCN network. -/
@[expose] def HwgcnNet.eval {K pIn pOut : ℕ} :
    HwgcnNet pIn pOut → Matrix (Fin K) (Fin K) ℝ → Matrix (Fin K) (Fin pIn) ℝ →
      Matrix (Fin K) (Fin pOut) ℝ
  | .single layer, A, Z => layer.eval A Z
  | .cons layer rest, A, Z => rest.eval A (layer.eval A Z)

/-- Every multi-layer HWGCN network is permutation equivariant:
`net.eval (Ξᵀ A Ξ) (Ξᵀ Z) = Ξᵀ net.eval A Z`. -/
theorem HwgcnNet.eval_perm_equivariant {K pIn pOut : ℕ} (net : HwgcnNet pIn pOut)
    (σ : Equiv.Perm (Fin K)) (A : Matrix (Fin K) (Fin K) ℝ) (Z : Matrix (Fin K) (Fin pIn) ℝ) :
    net.eval ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) ((σ.permMatrix ℝ)ᵀ * Z) =
      (σ.permMatrix ℝ)ᵀ * net.eval A Z := by
  induction net with
  | single layer =>
      exact layer.eval_perm_equivariant σ A Z
  | cons layer rest ih =>
      simp only [HwgcnNet.eval]
      rw [layer.eval_perm_equivariant, ih]

/-- Evaluation of the step-size subnetwork `𝒩_η(Θ_η; A_{HW}, x) = netEta.eval A_{HW} (Γ(x))`. -/
@[expose] def evalNetEta {K : ℕ} (netEta : HwgcnNet 5 2) (A : Matrix (Fin K) (Fin K) ℝ)
    (x : Fin (5 * K) → ℝ) : Matrix (Fin K) (Fin 2) ℝ :=
  netEta.eval A (reshapeVars x)

/-- Permutation equivariance of `𝒩_η` designed with HWGCN:
`𝒩_η(Θ_η; Ξᵀ A_{HW} Ξ, Ξᵀ ★ x) = Ξᵀ 𝒩_η(Θ_η; A_{HW}, x)`. -/
theorem proposition1_eta_perm_equivariant {K : ℕ} (netEta : HwgcnNet 5 2)
    (σ : Equiv.Perm (Fin K)) (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin (5 * K) → ℝ) :
    evalNetEta netEta ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) (permStarAction σ x) =
      (σ.permMatrix ℝ)ᵀ * evalNetEta netEta A x := by
  simp only [evalNetEta, reshapeVars_permStarAction]
  exact netEta.eval_perm_equivariant σ A (reshapeVars x)

/-- Horizontal block concatenation `[A_{HW}, Γ(x̂)] ∈ ℝ^{K × (K + 5)}` fed into `𝒩_x`. -/
@[expose] def concatAdjAndVars {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (Z : Matrix (Fin K) (Fin 5) ℝ) : Matrix (Fin K) (Fin (K + 5)) ℝ :=
  Matrix.of fun i j ↦
    if h : j.1 < K then A i ⟨j.1, h⟩
    else Z i ⟨j.1 - K, by omega⟩

/-- Column-symmetry condition on the first `K` (adjacency) input rows of an HWGCN layer with
`K + 5` input features: all `K` adjacency columns share identical weights across UEs. -/
@[expose] def IsAdjColSymmetric {F Kord K pOut : ℕ} (layer : HwgcnLayer F Kord (K + 5) pOut) :
    Prop :=
  ∀ (f : Fin F) (j₁ j₂ : Fin K) (c : Fin pOut),
    layer.channelWeight f ⟨j₁.1, by omega⟩ c = layer.channelWeight f ⟨j₂.1, by omega⟩ c

/-- Multi-layer HWGCN network for `𝒩_x` whose first layer satisfies `IsAdjColSymmetric`. -/
inductive HwgcnAdjNet (K pOut : ℕ) : Type
  | single {F Kord : ℕ} (layer : HwgcnLayer F Kord (K + 5) pOut)
      (hsym : IsAdjColSymmetric layer) : HwgcnAdjNet K pOut
  | cons {F Kord pMid : ℕ} (layer : HwgcnLayer F Kord (K + 5) pMid)
      (hsym : IsAdjColSymmetric layer) (rest : HwgcnNet pMid pOut) : HwgcnAdjNet K pOut

/-- Forward evaluation of `𝒩_x(Θ_x; A_{HW}, x̂)` on `[A_{HW}, Γ(x̂)]`. -/
@[expose] def evalNetX {K : ℕ} (netX : HwgcnAdjNet K 5) (A : Matrix (Fin K) (Fin K) ℝ)
    (xHat : Fin (5 * K) → ℝ) : Matrix (Fin K) (Fin 5) ℝ :=
  let inp := concatAdjAndVars A (reshapeVars xHat)
  match netX with
  | .single layer _ => layer.eval A inp
  | .cons layer _ rest => rest.eval A (layer.eval A inp)

private lemma firstLayer_concat_perm_equivariant {K F Kord pOut : ℕ}
    (layer : HwgcnLayer F Kord (K + 5) pOut) (hsym : IsAdjColSymmetric layer)
    (σ : Equiv.Perm (Fin K)) (A : Matrix (Fin K) (Fin K) ℝ) (Z : Matrix (Fin K) (Fin 5) ℝ) :
    layer.eval ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ)
      (concatAdjAndVars ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) ((σ.permMatrix ℝ)ᵀ * Z)) =
    (σ.permMatrix ℝ)ᵀ * layer.eval A (concatAdjAndVars A Z) := by
  have hmulW :
      ∀ f : Fin F,
        concatAdjAndVars ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) ((σ.permMatrix ℝ)ᵀ * Z) *
          layer.channelWeight f =
        (σ.permMatrix ℝ)ᵀ * (concatAdjAndVars A Z * layer.channelWeight f) := by
    intro f
    ext i c
    rw [permMatrix_transpose_mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    congr 1
    · have hadj :
          ∀ j : Fin K,
            concatAdjAndVars ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) ((σ.permMatrix ℝ)ᵀ * Z)
              i (Fin.castAdd 5 j) * layer.channelWeight f (Fin.castAdd 5 j) c =
            concatAdjAndVars A Z (σ.symm i) (Fin.castAdd 5 (σ.symm j)) *
              layer.channelWeight f (Fin.castAdd 5 (σ.symm j)) c := by
        intro j
        have hwsym :
            layer.channelWeight f (Fin.castAdd 5 j) c =
              layer.channelWeight f (Fin.castAdd 5 (σ.symm j)) c :=
          hsym f j (σ.symm j) c
        simp only [concatAdjAndVars, Matrix.of_apply, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte]
        rw [permMatrix_mul_right_apply, permMatrix_transpose_mul_apply, hwsym]
      simp_rw [hadj]
      exact Equiv.sum_comp σ.symm fun j ↦
        concatAdjAndVars A Z (σ.symm i) (Fin.castAdd 5 j) *
          layer.channelWeight f (Fin.castAdd 5 j) c
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hnotlt : ¬ (K + r.1 < K) := by omega
      have hsub : K + r.1 - K = r.1 := by omega
      simp only [concatAdjAndVars, Matrix.of_apply, Fin.val_natAdd, hnotlt, ↓reduceDIte, hsub]
      rw [permMatrix_transpose_mul_apply]
  have hsum :
      (∑ f : Fin F, ∑ k : Fin Kord,
        layer.beta f k •
          (((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) ^ k.1 *
            (concatAdjAndVars ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) ((σ.permMatrix ℝ)ᵀ * Z) *
              layer.channelWeight f))) =
      (σ.permMatrix ℝ)ᵀ *
        (∑ f : Fin F, ∑ k : Fin Kord,
          layer.beta f k • (A ^ k.1 * (concatAdjAndVars A Z * layer.channelWeight f))) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmulW f, permMatrix_conj_pow_mul, Matrix.mul_smul]
  ext i c
  rw [permMatrix_transpose_mul_apply]
  simp only [HwgcnLayer.eval, Matrix.map_apply, hsum, permMatrix_transpose_mul_apply]

/-- Permutation equivariance of `𝒩_x` designed with HWGCN whenever its first-layer adjacency
weights satisfy `IsAdjColSymmetric`: `𝒩_x(Θ_x; Ξᵀ A_{HW} Ξ, Ξᵀ ★ x̂) = Ξᵀ 𝒩_x(Θ_x; A_{HW}, x̂)`. -/
theorem proposition1_x_perm_equivariant {K : ℕ} (netX : HwgcnAdjNet K 5)
    (σ : Equiv.Perm (Fin K)) (A : Matrix (Fin K) (Fin K) ℝ) (xHat : Fin (5 * K) → ℝ) :
    evalNetX netX ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) (permStarAction σ xHat) =
      (σ.permMatrix ℝ)ᵀ * evalNetX netX A xHat := by
  cases netX with
  | single layer hsym =>
      simp only [evalNetX, reshapeVars_permStarAction]
      exact firstLayer_concat_perm_equivariant layer hsym σ A (reshapeVars xHat)
  | cons layer hsym rest =>
      simp only [evalNetX, reshapeVars_permStarAction]
      rw [firstLayer_concat_perm_equivariant layer hsym σ A (reshapeVars xHat)]
      exact rest.eval_perm_equivariant σ A _

/-- Row-averaging step-size aggregator `η^{(l)} = (1/K) ∑_{k=1}^K η^{(l, k)} ∈ ℝ^2`. -/
@[expose] noncomputable def avgStepSizes {K : ℕ} (Λ : Matrix (Fin K) (Fin 2) ℝ) : Fin 2 → ℝ :=
  fun j ↦ (∑ k : Fin K, Λ k j) / (K : ℝ)

lemma avgStepSizes_perm_invariant {K : ℕ} (σ : Equiv.Perm (Fin K))
    (Λ : Matrix (Fin K) (Fin 2) ℝ) :
    avgStepSizes ((σ.permMatrix ℝ)ᵀ * Λ) = avgStepSizes Λ := by
  ext j
  simp only [avgStepSizes, permMatrix_transpose_mul_apply]
  congr 1
  exact Equiv.sum_comp σ.symm (fun k ↦ Λ k j)

/-- Preliminary gradient step for the reformulated WSRMax objective, where
`∇_φ f = (-α_k / (1 + φ_k))` and `∇_θ f = (α_k ϑ)`. -/
@[expose] noncomputable def wsrMaxPreliminaryEstimate {K : ℕ} (α : Fin K → ℝ) (ϑ : ℝ)
    (η : Fin 2 → ℝ) (x : Fin (5 * K) → ℝ) : Fin (5 * K) → ℝ :=
  fun i ↦
    let hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at i; exact Fin.elim0 i)
    let c : Fin 5 := ⟨i.1 / K, Nat.div_lt_of_lt_mul (by omega)⟩
    let k : Fin K := ⟨i.1 % K, Nat.mod_lt _ hK⟩
    if c = 1 then x i - η 0 * (-(α k / (1 + x i)))
    else if c = 4 then x i - η 1 * (α k * ϑ)
    else x i

private lemma exists_blockIdx {K : ℕ} (i : Fin (5 * K)) :
    ∃ (c : Fin 5) (k : Fin K), i = blockIdx c k := by
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at i; exact Fin.elim0 i)
  refine ⟨⟨i.1 / K, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨i.1 % K, Nat.mod_lt _ hK⟩, Fin.ext ?_⟩
  rw [blockIdx_val]
  have hdivmod := Nat.div_add_mod i.1 K
  rw [Nat.mul_comm] at hdivmod
  exact hdivmod.symm

private lemma wsrMaxPreliminaryEstimate_blockIdx {K : ℕ} (α : Fin K → ℝ) (ϑ : ℝ)
    (η : Fin 2 → ℝ) (x : Fin (5 * K) → ℝ) (c : Fin 5) (k : Fin K) :
    wsrMaxPreliminaryEstimate α ϑ η x (blockIdx c k) =
      if c = 1 then x (blockIdx c k) - η 0 * (-(α k / (1 + x (blockIdx c k))))
      else if c = 4 then x (blockIdx c k) - η 1 * (α k * ϑ)
      else x (blockIdx c k) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h0; rw [h0] at k; exact Fin.elim0 k)
  have hc_eq : (⟨(c.1 * K + k.1) / K, Nat.div_lt_of_lt_mul (by
      have hc : c.1 ≤ 4 := Nat.lt_succ_iff.mp c.2
      have hmul : c.1 * K ≤ 4 * K := Nat.mul_le_mul_right K hc
      omega)⟩ : Fin 5) = c := by
    ext
    dsimp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt k.2, zero_add]
  have hk_eq : (⟨(c.1 * K + k.1) % K, Nat.mod_lt _ hK⟩ : Fin K) = k := by
    ext
    dsimp
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
  dsimp only [wsrMaxPreliminaryEstimate]
  simp only [blockIdx_val, hc_eq, hk_eq]

lemma wsrMaxPreliminaryEstimate_perm_equivariant {K : ℕ} (σ : Equiv.Perm (Fin K))
    (α : Fin K → ℝ) (ϑ : ℝ) (η : Fin 2 → ℝ) (x : Fin (5 * K) → ℝ) :
    wsrMaxPreliminaryEstimate (α ∘ σ.symm) ϑ η (permStarAction σ x) =
      permStarAction σ (wsrMaxPreliminaryEstimate α ϑ η x) := by
  ext i
  obtain ⟨c, k, rfl⟩ := exists_blockIdx i
  rw [permStarAction_blockIdx, wsrMaxPreliminaryEstimate_blockIdx,
    wsrMaxPreliminaryEstimate_blockIdx]
  split_ifs <;> simp [permStarAction_blockIdx]

lemma projectWsrMaxDecoupled_perm_equivariant {K : ℕ} (σ : Equiv.Perm (Fin K))
    (ν3 : ℝ) (γTilde : Fin K → ℝ) (P : ℝ) (x : Fin (5 * K) → ℝ) :
    projectWsrMaxDecoupled ν3 (γTilde ∘ σ.symm) P (permStarAction σ x) =
      permStarAction σ (projectWsrMaxDecoupled ν3 γTilde P x) := by
  ext i
  obtain ⟨c, k, rfl⟩ := exists_blockIdx i
  have hq :
      (fun j : Fin K ↦ max (extractBlock 0 (permStarAction σ x) j) 0) =
        (fun j : Fin K ↦ max (extractBlock 0 x j) 0) ∘ σ.symm := by
    ext j
    simp [extractBlock_apply, permStarAction_blockIdx]
  have h1 : (fun _ : Fin K ↦ (1 : ℝ)) ∘ σ.symm = (fun _ : Fin K ↦ (1 : ℝ)) := rfl
  have hpocs :
      pocsHalfspaceProj (fun _ ↦ 1) P (fun j ↦ max (extractBlock 0 (permStarAction σ x) j) 0) k =
        pocsHalfspaceProj (fun _ ↦ 1) P (fun j ↦ max (extractBlock 0 x j) 0) (σ.symm k) := by
    rw [hq, ← h1]
    exact congr_fun (pocsHalfspaceProj_perm_equivariant σ.symm (fun _ ↦ 1) P _) k
  rw [projectWsrMaxDecoupled_blockIdx, permStarAction_blockIdx, projectWsrMaxDecoupled_blockIdx]
  split_ifs with hc0 hc1 hc2 hc3
  · exact hpocs
  · simp [extractBlock_apply, permStarAction_blockIdx]
  · simp [extractBlock_apply, permStarAction_blockIdx]
  · simp [extractBlock_apply, permStarAction_blockIdx]
  · simp [extractBlock_apply, permStarAction_blockIdx]

/-- Single UPGDNet + MMSE layer `Υ^{(l)}` of the USRMNet architecture. -/
@[expose] noncomputable def usrmNetLayerStep {K Nt : ℕ} (netEta : HwgcnNet 5 2)
    (netX : HwgcnAdjNet K 5) (α : Fin K → ℝ) (ϑ ν3 : ℝ) (γTilde : Fin K → ℝ) (P : ℝ)
    (H Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    (state : (Fin (5 * K) → ℝ) × Matrix (Fin K) (Fin Nt) ℂ) :
    (Fin (5 * K) → ℝ) × Matrix (Fin K) (Fin Nt) ℂ :=
  let xPrev := state.1
  let WPrev := state.2
  let A := wcgAdjacency H WPrev
  let Λ := evalNetEta netEta A xPrev
  let η := avgStepSizes Λ
  let xHat := wsrMaxPreliminaryEstimate α ϑ η xPrev
  let XBar := evalNetX netX A xHat
  let xBar := flattenVars XBar
  let xTilde : Fin (5 * K) → ℝ := fun i ↦ xHat i + xBar i
  let xNext := projectWsrMaxDecoupled ν3 γTilde P xTilde
  let WNext := mmseBeamformerMatrix Hbar (extractBlock 0 xNext)
  (xNext, WNext)

/-- Single UPGDNet + MMSE layer `Υ^{(l)}` permutation equivariance under simultaneous UE
permutation `σ`. -/
theorem proposition2_singleLayer_perm_equivariant {K Nt : ℕ}
    (netEta : HwgcnNet 5 2) (netX : HwgcnAdjNet K 5)
    (σ : Equiv.Perm (Fin K)) (α : Fin K → ℝ) (ϑ ν3 : ℝ) (γTilde : Fin K → ℝ) (P : ℝ)
    (H Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    (x : Fin (5 * K) → ℝ) (W : Matrix (Fin K) (Fin Nt) ℂ) :
    usrmNetLayerStep netEta netX (α ∘ σ.symm) ϑ ν3 (γTilde ∘ σ.symm) P
      ((σ.permMatrix ℂ)ᵀ * H) ((σ.permMatrix ℂ)ᵀ * Hbar)
      (permStarAction σ x, (σ.permMatrix ℂ)ᵀ * W) =
    let out := usrmNetLayerStep netEta netX α ϑ ν3 γTilde P H Hbar (x, W)
    (permStarAction σ out.1, (σ.permMatrix ℂ)ᵀ * out.2) := by
  dsimp only [usrmNetLayerStep]
  have hA :
      wcgAdjacency ((σ.permMatrix ℂ)ᵀ * H) ((σ.permMatrix ℂ)ᵀ * W) =
        (σ.permMatrix ℝ)ᵀ * wcgAdjacency H W * σ.permMatrix ℝ :=
    wcgAdjacency_perm_equivariant σ H W
  have hΛ :
      evalNetEta netEta ((σ.permMatrix ℝ)ᵀ * wcgAdjacency H W * σ.permMatrix ℝ)
        (permStarAction σ x) =
      (σ.permMatrix ℝ)ᵀ * evalNetEta netEta (wcgAdjacency H W) x :=
    proposition1_eta_perm_equivariant netEta σ (wcgAdjacency H W) x
  have hη :
      avgStepSizes ((σ.permMatrix ℝ)ᵀ * evalNetEta netEta (wcgAdjacency H W) x) =
        avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x) :=
    avgStepSizes_perm_invariant σ _
  have hxHat :
      wsrMaxPreliminaryEstimate (α ∘ σ.symm) ϑ
        (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) (permStarAction σ x) =
      permStarAction σ
        (wsrMaxPreliminaryEstimate α ϑ (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x) :=
    wsrMaxPreliminaryEstimate_perm_equivariant σ α ϑ _ x
  have hXBar :
      evalNetX netX ((σ.permMatrix ℝ)ᵀ * wcgAdjacency H W * σ.permMatrix ℝ)
        (permStarAction σ
          (wsrMaxPreliminaryEstimate α ϑ
            (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x)) =
      (σ.permMatrix ℝ)ᵀ *
        evalNetX netX (wcgAdjacency H W)
          (wsrMaxPreliminaryEstimate α ϑ
            (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x) :=
    proposition1_x_perm_equivariant netX σ (wcgAdjacency H W) _
  have hxBar :
      flattenVars ((σ.permMatrix ℝ)ᵀ *
        evalNetX netX (wcgAdjacency H W)
          (wsrMaxPreliminaryEstimate α ϑ
            (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x)) =
      permStarAction σ
        (flattenVars (evalNetX netX (wcgAdjacency H W)
          (wsrMaxPreliminaryEstimate α ϑ
            (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x))) :=
    flattenVars_perm_mul σ _
  have hxTilde :
      (fun i ↦
        permStarAction σ
          (wsrMaxPreliminaryEstimate α ϑ
            (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x) i +
        permStarAction σ
          (flattenVars (evalNetX netX (wcgAdjacency H W)
            (wsrMaxPreliminaryEstimate α ϑ
              (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x))) i) =
      permStarAction σ
        (fun i ↦
          wsrMaxPreliminaryEstimate α ϑ
            (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x i +
          flattenVars (evalNetX netX (wcgAdjacency H W)
            (wsrMaxPreliminaryEstimate α ϑ
              (avgStepSizes (evalNetEta netEta (wcgAdjacency H W) x)) x)) i) := by
    ext i
    obtain ⟨c, k, rfl⟩ := exists_blockIdx i
    simp only [permStarAction_blockIdx]
  rw [hA, hΛ, hη, hxHat, hXBar, hxBar, hxTilde, projectWsrMaxDecoupled_perm_equivariant]
  congr 1
  rw [extractBlock_permStarAction]
  exact mmseBeamformerMatrix_perm_equivariant σ Hbar _

/-- `L`-layer stacked USRMNet `Υ`, recursively applying `L` UPGDNet + MMSE layers parameterized
by `layerParams : Fin L → HwgcnNet 5 2 × HwgcnAdjNet K 5`. -/
@[expose] noncomputable def usrmNetMultiLayer {K Nt : ℕ} :
    (L : ℕ) → (Fin L → HwgcnNet 5 2 × HwgcnAdjNet K 5) →
      (Fin K → ℝ) → ℝ → ℝ → (Fin K → ℝ) → ℝ →
      Matrix (Fin K) (Fin Nt) ℂ → Matrix (Fin K) (Fin Nt) ℂ →
      (Fin (5 * K) → ℝ) × Matrix (Fin K) (Fin Nt) ℂ →
      (Fin (5 * K) → ℝ) × Matrix (Fin K) (Fin Nt) ℂ
  | 0, _, _, _, _, _, _, _, _, state => state
  | L + 1, params, α, ϑ, ν3, γTilde, P, H, Hbar, state =>
      let prev := usrmNetMultiLayer L (fun l ↦ params l.castSucc) α ϑ ν3 γTilde P H Hbar state
      usrmNetLayerStep (params (Fin.last L)).1 (params (Fin.last L)).2
        α ϑ ν3 γTilde P H Hbar prev

/-- For every depth `L : ℕ`, the stacked USRMNet `Υ` is permutation equivariant:
`Υ(Θ_x, Θ_η; Ξᵀ H, Ξᵀ ★ x, Ξᵀ W) = (Ξᵀ ★ x^{(L)}, Ξᵀ W^{(L)})`. -/
theorem proposition2_usrmNet_perm_equivariant {K Nt : ℕ} (L : ℕ)
    (params : Fin L → HwgcnNet 5 2 × HwgcnAdjNet K 5)
    (σ : Equiv.Perm (Fin K)) (α : Fin K → ℝ) (ϑ ν3 : ℝ) (γTilde : Fin K → ℝ) (P : ℝ)
    (H Hbar : Matrix (Fin K) (Fin Nt) ℂ)
    (x : Fin (5 * K) → ℝ) (W : Matrix (Fin K) (Fin Nt) ℂ) :
    usrmNetMultiLayer L params (α ∘ σ.symm) ϑ ν3 (γTilde ∘ σ.symm) P
      ((σ.permMatrix ℂ)ᵀ * H) ((σ.permMatrix ℂ)ᵀ * Hbar)
      (permStarAction σ x, (σ.permMatrix ℂ)ᵀ * W) =
    let out := usrmNetMultiLayer L params α ϑ ν3 γTilde P H Hbar (x, W)
    (permStarAction σ out.1, (σ.permMatrix ℂ)ᵀ * out.2) := by
  induction L with
  | zero =>
      rfl
  | succ L ih =>
      simp only [usrmNetMultiLayer]
      rw [ih (fun l ↦ params l.castSucc)]
      exact proposition2_singleLayer_perm_equivariant
        (params (Fin.last L)).1 (params (Fin.last L)).2
        σ α ϑ ν3 γTilde P H Hbar _ _

/-- Per-realization exponential negative weighted sum-rate integrand in Eq. (19). -/
@[expose] noncomputable def usrmNetSampleRateObj {K : ℕ} (α : Fin K → ℝ) (ϑ : ℝ)
    (x : Fin (5 * K) → ℝ) : ℝ :=
  let varphi := extractBlock 1 x
  let theta := extractBlock 4 x
  Real.exp (-∑ k : Fin K, α k * (Real.log (1 + varphi k) - ϑ * theta k))

lemma usrmNetSampleRateObj_nonneg {K : ℕ} (α : Fin K → ℝ) (ϑ : ℝ)
    (x : Fin (5 * K) → ℝ) :
    0 ≤ usrmNetSampleRateObj α ϑ x :=
  Real.exp_nonneg _

/-- Per-realization Lagrangian penalty integrand on coupled constraint violations `(10h)`–`(10k)`
in Eq. (19). -/
@[expose] noncomputable def usrmNetSamplePenalty {K Nt : ℕ}
    (lamPhiLo lamPhiHi lamPsi lamTheta : Fin K → ℝ)
    (Hbar W : Matrix (Fin K) (Fin Nt) ℂ) (x : Fin (5 * K) → ℝ) : ℝ :=
  let q := extractBlock 0 x
  let varphi := extractBlock 1 x
  let phi := extractBlock 2 x
  let psi := extractBlock 3 x
  let theta := extractBlock 4 x
  ∑ k : Fin K, lamPhiLo k * max (varphi k - uplinkSinr Hbar W q k) 0 +
  ∑ k : Fin K, lamPhiHi k * max (uplinkSinr Hbar W q k - phi k) 0 +
  ∑ k : Fin K, lamPsi k * max (channelDispersion (phi k) - psi k) 0 +
  ∑ k : Fin K, lamTheta k * max (Real.sqrt (psi k) - theta k) 0

lemma usrmNetSamplePenalty_nonneg {K Nt : ℕ}
    {lamPhiLo lamPhiHi lamPsi lamTheta : Fin K → ℝ}
    (h1 : ∀ k, 0 ≤ lamPhiLo k) (h2 : ∀ k, 0 ≤ lamPhiHi k)
    (h3 : ∀ k, 0 ≤ lamPsi k) (h4 : ∀ k, 0 ≤ lamTheta k)
    (Hbar W : Matrix (Fin K) (Fin Nt) ℂ) (x : Fin (5 * K) → ℝ) :
    0 ≤ usrmNetSamplePenalty lamPhiLo lamPhiHi lamPsi lamTheta Hbar W x := by
  dsimp [usrmNetSamplePenalty]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (le_max_right _ _)
  · exact h1 k
  · exact h2 k
  · exact h3 k
  · exact h4 k

/-- Layerwise unsupervised training objective `\mathcal{L}` of USRMNet (Eq. (19)), balancing
the expectation `\mathbb{E}_θ` of the negative exponential weighted sum rate with the
expectation `\mathbb{E}_θ` of the positive-part penalty on coupled constraint violations. -/
@[expose] noncomputable def usrmNetTrainingLoss {Θ : Type*} [MeasurableSpace Θ]
    (μ : MeasureTheory.Measure Θ) {K Nt : ℕ} (α : Fin K → ℝ) (ϑ s1 s2 : ℝ)
    (lamPhiLo lamPhiHi lamPsi lamTheta : Fin K → ℝ)
    (Hbar W : Θ → Matrix (Fin K) (Fin Nt) ℂ) (x : Θ → Fin (5 * K) → ℝ) : ℝ :=
  let loss1 := ∫ θ, usrmNetSampleRateObj α ϑ (x θ) ∂μ
  let loss2 := ∫ θ, usrmNetSamplePenalty lamPhiLo lamPhiHi lamPsi lamTheta
    (Hbar θ) (W θ) (x θ) ∂μ
  multiTaskLoss loss1 loss2 s1 s2

/-- AM–GM lower bound on `usrmNetTrainingLoss` when all dual multipliers are nonnegative. -/
theorem usrmNetTrainingLoss_ge_amgm {Θ : Type*} [MeasurableSpace Θ]
    (μ : MeasureTheory.Measure Θ) {K Nt : ℕ} (α : Fin K → ℝ) (ϑ s1 s2 : ℝ)
    {lamPhiLo lamPhiHi lamPsi lamTheta : Fin K → ℝ}
    (h1 : ∀ k, 0 ≤ lamPhiLo k) (h2 : ∀ k, 0 ≤ lamPhiHi k)
    (h3 : ∀ k, 0 ≤ lamPsi k) (h4 : ∀ k, 0 ≤ lamTheta k)
    (Hbar W : Θ → Matrix (Fin K) (Fin Nt) ℂ) (x : Θ → Fin (5 * K) → ℝ) :
    2 * Real.sqrt (∫ θ, usrmNetSampleRateObj α ϑ (x θ) ∂μ) +
      2 * Real.sqrt (∫ θ, usrmNetSamplePenalty lamPhiLo lamPhiHi lamPsi lamTheta
        (Hbar θ) (W θ) (x θ) ∂μ) ≤
      usrmNetTrainingLoss μ α ϑ s1 s2 lamPhiLo lamPhiHi lamPsi lamTheta Hbar W x := by
  have hl1 : 0 ≤ ∫ θ, usrmNetSampleRateObj α ϑ (x θ) ∂μ :=
    MeasureTheory.integral_nonneg fun θ ↦ usrmNetSampleRateObj_nonneg α ϑ (x θ)
  have hl2 : 0 ≤ ∫ θ, usrmNetSamplePenalty lamPhiLo lamPhiHi lamPsi lamTheta
      (Hbar θ) (W θ) (x θ) ∂μ :=
    MeasureTheory.integral_nonneg fun θ ↦
      usrmNetSamplePenalty_nonneg h1 h2 h3 h4 (Hbar θ) (W θ) (x θ)
  exact multiTaskLoss_ge_amgm hl1 hl2 s1 s2

/-- Nonnegativity of `usrmNetTrainingLoss` when all dual multipliers are nonnegative. -/
theorem usrmNetTrainingLoss_nonneg {Θ : Type*} [MeasurableSpace Θ]
    (μ : MeasureTheory.Measure Θ) {K Nt : ℕ} (α : Fin K → ℝ) (ϑ s1 s2 : ℝ)
    {lamPhiLo lamPhiHi lamPsi lamTheta : Fin K → ℝ}
    (h1 : ∀ k, 0 ≤ lamPhiLo k) (h2 : ∀ k, 0 ≤ lamPhiHi k)
    (h3 : ∀ k, 0 ≤ lamPsi k) (h4 : ∀ k, 0 ≤ lamTheta k)
    (Hbar W : Θ → Matrix (Fin K) (Fin Nt) ℂ) (x : Θ → Fin (5 * K) → ℝ) :
    0 ≤ usrmNetTrainingLoss μ α ϑ s1 s2 lamPhiLo lamPhiHi lamPsi lamTheta Hbar W x := by
  have hl1 : 0 ≤ ∫ θ, usrmNetSampleRateObj α ϑ (x θ) ∂μ :=
    MeasureTheory.integral_nonneg fun θ ↦ usrmNetSampleRateObj_nonneg α ϑ (x θ)
  have hl2 : 0 ≤ ∫ θ, usrmNetSamplePenalty lamPhiLo lamPhiHi lamPsi lamTheta
      (Hbar θ) (W θ) (x θ) ∂μ :=
    MeasureTheory.integral_nonneg fun θ ↦
      usrmNetSamplePenalty_nonneg h1 h2 h3 h4 (Hbar θ) (W θ) (x θ)
  exact multiTaskLoss_nonneg hl1 hl2 s1 s2

/-- Under a probability measure and constant realization `(Hbar0, W0, x0)`, `usrmNetTrainingLoss`
reduces to the single-realization multi-task loss. -/
theorem usrmNetTrainingLoss_const {Θ : Type*} [MeasurableSpace Θ]
    (μ : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure μ]
    {K Nt : ℕ} (α : Fin K → ℝ) (ϑ s1 s2 : ℝ)
    (lamPhiLo lamPhiHi lamPsi lamTheta : Fin K → ℝ)
    (Hbar0 W0 : Matrix (Fin K) (Fin Nt) ℂ) (x0 : Fin (5 * K) → ℝ) :
    usrmNetTrainingLoss μ α ϑ s1 s2 lamPhiLo lamPhiHi lamPsi lamTheta
      (fun _ ↦ Hbar0) (fun _ ↦ W0) (fun _ ↦ x0) =
      multiTaskLoss (usrmNetSampleRateObj α ϑ x0)
        (usrmNetSamplePenalty lamPhiLo lamPhiHi lamPsi lamTheta Hbar0 W0 x0) s1 s2 := by
  simp [usrmNetTrainingLoss]

/-- Counterexample showing why `IsAdjColSymmetric` is necessary in Proposition 1 for `𝒩_x`:
for `K = 2`, if the first-layer adjacency weights on columns `0` and `1` are `1` and `0`
respectively, then swapping the two UEs fails permutation equivariance on `A = diag(1, 0)`. -/
theorem counterexample_nx_without_adj_col_symmetry :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let layer : HwgcnLayer 1 1 (2 + 5) 5 :=
      { beta := fun _ _ ↦ 1
        channelWeight := fun _ ↦ Matrix.of fun idx _ ↦ if idx.1 = 0 then 1 else 0
        act := id }
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    layer.eval ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ)
      (concatAdjAndVars ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) 0) ≠
    (σ.permMatrix ℝ)ᵀ * layer.eval A (concatAdjAndVars A 0) := by
  intro σ layer A heq
  have h10 :
      (layer.eval ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ)
        (concatAdjAndVars ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) 0)) 1 0 =
      ((σ.permMatrix ℝ)ᵀ * layer.eval A (concatAdjAndVars A 0)) 1 0 :=
    congrFun (congrFun heq 1) 0
  have h1 :
      (layer.eval ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ)
        (concatAdjAndVars ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) 0)) 1 0 = 0 := by
    dsimp only [layer, HwgcnLayer.eval, concatAdjAndVars]
    rw [Matrix.map_apply, id_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Matrix.one_mul, one_smul,
      Matrix.mul_apply, Matrix.of_apply]
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    simp [A, σ]
  have h2 :
      ((σ.permMatrix ℝ)ᵀ * layer.eval A (concatAdjAndVars A 0)) 1 0 = 1 := by
    rw [permMatrix_transpose_mul_apply]
    dsimp only [layer, HwgcnLayer.eval, concatAdjAndVars]
    rw [Matrix.map_apply, id_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Matrix.one_mul, one_smul,
      Matrix.mul_apply, Matrix.of_apply]
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    simp [A, σ]
  rw [h1, h2] at h10
  norm_num at h10

/-- Counterexample showing why uniform row averaging `(1/K) ∑_k x̄^{(l, k)}` across `K` distinct
per-UE output vectors is permutation-invariant rather than `Ξᵀ ★`-equivariant when `K = 2`. -/
theorem counterexample_row_average_not_equivariant :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let XBar : Fin 2 → Fin (5 * 2) → ℝ :=
      fun r i ↦ if r = 0 ∧ i.1 = 0 then 2 else 0
    let avg : Fin (5 * 2) → ℝ := fun i ↦ (∑ r : Fin 2, XBar r i) / 2
    let avgPerm : Fin (5 * 2) → ℝ := fun i ↦ (∑ r : Fin 2, XBar (σ r) i) / 2
    avgPerm ≠ permStarAction σ avg := by
  intro σ XBar avg avgPerm heq
  have h0 : avgPerm ⟨0, by omega⟩ = permStarAction σ avg ⟨0, by omega⟩ :=
    congrFun heq ⟨0, by omega⟩
  have hL : avgPerm ⟨0, by omega⟩ = 1 := by
    simp [avgPerm, XBar, σ, Fin.sum_univ_two]
  have hR : permStarAction σ avg ⟨0, by omega⟩ = 0 := by
    have hb : (⟨0, by omega⟩ : Fin (5 * 2)) = blockIdx 0 0 := rfl
    rw [hb, permStarAction_blockIdx]
    have hne : blockIdx 0 (1 : Fin 2) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    simp [avg, XBar, σ, hne, Fin.sum_univ_two]
  rw [hL, hR] at h0
  norm_num at h0

/-- Non-vacuity witness: a nontrivial two-UE HWGCN layer with nonzero shared adjacency weights
satisfies `IsAdjColSymmetric` and constructs a `HwgcnAdjNet 2 5`. -/
private example :
    ∃ (netX : HwgcnAdjNet 2 5),
      evalNetX netX 1 0 0 0 = 1 ∧
        ∀ (σ : Equiv.Perm (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ) (xHat : Fin (5 * 2) → ℝ),
          evalNetX netX ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ) (permStarAction σ xHat) =
            (σ.permMatrix ℝ)ᵀ * evalNetX netX A xHat := by
  let layer : HwgcnLayer 1 1 (2 + 5) 5 :=
    { beta := fun _ _ ↦ 1
      channelWeight := fun _ ↦ Matrix.of fun idx c ↦
        if idx.1 < 2 then 1 else if c = 0 then 1 else 0
      act := id }
  have hsym : IsAdjColSymmetric layer := by
    intro f j₁ j₂ c
    fin_cases j₁ <;> fin_cases j₂ <;> rfl
  refine ⟨HwgcnAdjNet.single layer hsym, ?_, fun σ A xHat ↦
    proposition1_x_perm_equivariant (HwgcnAdjNet.single layer hsym) σ A xHat⟩
  simp only [evalNetX, layer, HwgcnLayer.eval, concatAdjAndVars, Matrix.map_apply, id_eq,
    Fin.sum_univ_one, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Matrix.one_mul, one_smul,
    Matrix.mul_apply, Matrix.of_apply]
  rw [Fin.sum_univ_add]
  simp [reshapeVars]
  rfl

end Papers.arxiv_2201_08994
