module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v1),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08078.ReluDuality

/-!
# Gated-ReLU Convex Duality and Two-Layer MLP Equivalences

General and block-separable Gated-ReLU convex-duality engines and two-layer Linear/ReLU/Gated-ReLU
MLP equivalences for *Unraveling Attention via Convex Duality: Analysis and Interpretations of
Vision Transformers* (`arXiv:2205.08078v1`, §2.1, Appendix C.2).

## Main declarations

- `gatedArchPrimalObj`, `gatedArchConvexObj`, `gatedArchConvexVal_le_primalVal`,
  `gatedArchConvexVal_eq_dualVal`, `gatedArchPrimalVal_eq_convexVal_of_card_le_one`,
  `gatedMultiPrimalVal_eq_convexVal`: general Gated-ReLU lower bound, Fenchel dual equivalence,
  rank-1 strong duality, and multiplicity strong duality (`min(card p, card q) ≤ r`).
- `blockGatedConvexVal_le_primalVal`, `blockGatedMultiPrimalVal_eq_convexVal`: block-separable
  Gated-ReLU lower bound and multiplicity strong duality.
- `linearMLP_primal_eq_convex`, `reluMLP_primal_eq_convex`, `gatedMLP_convex_le_primal`,
  `gatedMLP_primal_eq_convex_of_card_le_one`, `gatedMLP_multiplicity_eq_convex`: two-layer MLP
  equivalences.

## Source correspondence

- §2.1 (`sec:cvx_background`, `eq:relu_mlp_convex`, `eq:linear_mlp_convex`, eq. (8),
  `icml2022.tex:224–260`), Appendix C.2 (`sec:grelu`, `icml2022.tex:1223–1449`).

## Formalization Notes

Clarifies that unit-multiplicity Gated-ReLU programs satisfy `convex ≤ primal` unconditionally,
achieve equality at unit multiplicity when `min(card p, card q) ≤ 1`, and require per-gate head
multiplicity `min(card p, card q) ≤ r` in general; see `README.md#formalization-notes`.
-/

@[expose] public section
namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Pointwise NNReal ENNReal InnerProductSpace

/-! ### 1. General and Block-Separable Gated-ReLU Convex-Duality Engines -/
section GatedReluEngine

/-- Primal weight-decay objective for a `J`-gated architecture with one head per gate `j : J`. -/
noncomputable def gatedArchPrimalObj {ι J s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype J]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : J → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ)
    (W₁ : J → Matrix w₁₁ w₁₂ ℝ) (W₂ : J → Matrix w₂₁ w₂₂ ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : J, headMap j i (W₁ j) (W₂ j)) (Y i) +
    (β / 2) * ∑ j : J, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2)

/-- Extended-real optimal value of `gatedArchPrimalObj`. -/
noncomputable def gatedArchPrimalVal {ι J s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype J]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : J → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) : EReal :=
  ⨅ P : (J → Matrix w₁₁ w₁₂ ℝ) × (J → Matrix w₂₁ w₂₂ ℝ),
    (gatedArchPrimalObj headMap Y L β P.1 P.2 : EReal)

/-- Primal weight-decay objective when each gate `g : G` is replicated across `r` heads. -/
noncomputable def gatedMultiPrimalObj {ι G s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype G]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {r : ℕ}
    (W₁ : G → Fin r → Matrix w₁₁ w₁₂ ℝ) (W₂ : G → Fin r → Matrix w₂₁ w₂₂ ℝ) : ℝ :=
  ∑ i : ι, L (∑ g : G, ∑ k : Fin r, headMap g i (W₁ g k) (W₂ g k)) (Y i) +
    (β / 2) * ∑ g : G, ∑ k : Fin r, (frobNorm (W₁ g k) ^ 2 + frobNorm (W₂ g k) ^ 2)

/-- Extended-real optimal value of `gatedMultiPrimalObj`. -/
noncomputable def gatedMultiPrimalVal {ι G s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype G]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (r : ℕ) : EReal :=
  ⨅ P : (G → Fin r → Matrix w₁₁ w₁₂ ℝ) × (G → Fin r → Matrix w₂₁ w₂₂ ℝ),
    (gatedMultiPrimalObj headMap Y L β P.1 P.2 : EReal)

/-- Nuclear-norm convex objective for a gated-ReLU architecture (`∑ j, ‖Z_j‖_*`). -/
noncomputable def gatedArchConvexObj {ι J s c p q : Type*} [Fintype ι] [Fintype J] [Fintype p]
    [Fintype q] [DecidableEq q] (Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ)
    (Z : J → Matrix p q ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : J, Φ j i (Z j)) (Y i) + β * ∑ j : J, (Z j).nuclearNorm

/-- Extended-real optimal value of `gatedArchConvexObj`. -/
noncomputable def gatedArchConvexVal {ι J s c p q : Type*} [Fintype ι] [Fintype J] [Fintype p]
    [Fintype q] [DecidableEq q] (Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) : EReal :=
  ⨅ Z : J → Matrix p q ℝ, (gatedArchConvexObj Φ Y L β Z : EReal)

/-- Dual feasible set `{V | ∀ j, ∀ ‖B‖_* ≤ 1, ∑ i, tr(V_iᵀ Φ_{j,i}(B)) ≤ β}` of Gated-ReLU. -/
def gatedArchDualFeasible {ι J s c p q : Type*} [Fintype ι] [Fintype s] [Fintype c] [Fintype p]
    [Fintype q] [DecidableEq q] (Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (β : ℝ) :
    Set (ι → Matrix s c ℝ) :=
  {V | ∀ (j : J) (B : Matrix p q ℝ), B.nuclearNorm ≤ 1 → ∑ i : ι, ((V i)ᵀ * Φ j i B).trace ≤ β}

/-- Extended-real optimal value of the Gated-ReLU Fenchel dual program. -/
noncomputable def gatedArchDualVal {ι J s c p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype p] [Fintype q] [DecidableEq q] (Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) : EReal :=
  ⨆ V ∈ gatedArchDualFeasible Φ β, -∑ i : ι, lossConjugate L (V i) (Y i)

theorem gatedArchPrimalObj_def {ι J s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype J]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : J → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ)
    (W₁ : J → Matrix w₁₁ w₁₂ ℝ) (W₂ : J → Matrix w₂₁ w₂₂ ℝ) :
    gatedArchPrimalObj headMap Y L β W₁ W₂ =
      ∑ i : ι, L (∑ j : J, headMap j i (W₁ j) (W₂ j)) (Y i) +
        (β / 2) * ∑ j : J, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) := rfl

theorem gatedArchPrimalVal_def {ι J s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype J]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : J → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) :
    gatedArchPrimalVal headMap Y L β =
      ⨅ P : (J → Matrix w₁₁ w₁₂ ℝ) × (J → Matrix w₂₁ w₂₂ ℝ),
        (gatedArchPrimalObj headMap Y L β P.1 P.2 : EReal) := rfl

theorem gatedMultiPrimalObj_def {ι G s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype G]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {r : ℕ}
    (W₁ : G → Fin r → Matrix w₁₁ w₁₂ ℝ) (W₂ : G → Fin r → Matrix w₂₁ w₂₂ ℝ) :
    gatedMultiPrimalObj headMap Y L β W₁ W₂ =
      ∑ i : ι, L (∑ g : G, ∑ k : Fin r, headMap g i (W₁ g k) (W₂ g k)) (Y i) +
        (β / 2) * ∑ g : G, ∑ k : Fin r, (frobNorm (W₁ g k) ^ 2 + frobNorm (W₂ g k) ^ 2) := rfl

theorem gatedMultiPrimalVal_def {ι G s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype G]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (r : ℕ) :
    gatedMultiPrimalVal headMap Y L β r =
      ⨅ P : (G → Fin r → Matrix w₁₁ w₁₂ ℝ) × (G → Fin r → Matrix w₂₁ w₂₂ ℝ),
        (gatedMultiPrimalObj headMap Y L β P.1 P.2 : EReal) := rfl

theorem gatedArchConvexObj_def {ι J s c p q : Type*} [Fintype ι] [Fintype J] [Fintype p]
    [Fintype q] [DecidableEq q] (Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ)
    (Z : J → Matrix p q ℝ) :
    gatedArchConvexObj Φ Y L β Z =
      ∑ i : ι, L (∑ j : J, Φ j i (Z j)) (Y i) + β * ∑ j : J, (Z j).nuclearNorm := rfl

theorem gatedArchConvexVal_def {ι J s c p q : Type*} [Fintype ι] [Fintype J] [Fintype p]
    [Fintype q] [DecidableEq q] (Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) :
    gatedArchConvexVal Φ Y L β = ⨅ Z : J → Matrix p q ℝ, (gatedArchConvexObj Φ Y L β Z : EReal) :=
  rfl

theorem mem_gatedArchDualFeasible_iff {ι J s c p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype p] [Fintype q] [DecidableEq q] {Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ} {β : ℝ}
    {V : ι → Matrix s c ℝ} :
    V ∈ gatedArchDualFeasible Φ β ↔
      ∀ (j : J) (B : Matrix p q ℝ), B.nuclearNorm ≤ 1 →
        ∑ i : ι, ((V i)ᵀ * Φ j i B).trace ≤ β := Iff.rfl

theorem gatedArchDualVal_def {ι J s c p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype p] [Fintype q] [DecidableEq q] (Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) :
    gatedArchDualVal Φ Y L β =
      ⨆ V ∈ gatedArchDualFeasible Φ β, -∑ i : ι, lossConjugate L (V i) (Y i) := rfl

/-- **Unconditional Gated-ReLU Convex Lower Bound**: holds for all fixed gate families `J` and
`0 ≤ β`. -/
theorem gatedArchConvexVal_le_primalVal {ι J s c p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype J] [Fintype p] [Fintype q] [DecidableEq q] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁]
    [Fintype w₂₂] (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂)
    {headMap : J → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΦ : ∀ j i W₁ W₂,
      Φ j i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) = headMap j i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    gatedArchConvexVal Φ Y L β ≤ gatedArchPrimalVal headMap Y L β := by
  refine le_iInf fun P ↦ ?_
  let Z : J → Matrix p q ℝ := fun j ↦
    Matrix.vecMulVec (matFlattenEquiv π₁ (P.1 j)) (matFlattenEquiv π₂ (P.2 j))
  refine iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_)
  rw [gatedArchConvexObj_def, gatedArchPrimalObj_def]
  have hpred (i : ι) : ∑ j : J, Φ j i (Z j) = ∑ j : J, headMap j i (P.1 j) (P.2 j) :=
    Finset.sum_congr rfl fun j _ ↦ hΦ j i (P.1 j) (P.2 j)
  have hreg : ∑ j : J, (Z j).nuclearNorm ≤
      (1 / 2 : ℝ) * ∑ j : J, (frobNorm (P.1 j) ^ 2 + frobNorm (P.2 j) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [Z]
    rw [Matrix.nuclearNorm_vecMulVec, norm_toLp_matFlattenEquiv, norm_toLp_matFlattenEquiv]
    nlinarith [sq_nonneg (frobNorm (P.1 j) - frobNorm (P.2 j))]
  simp_rw [hpred]; nlinarith

/-- **Gated-ReLU Convex = Fenchel Dual Equivalence** via `masterConvexVal_eq_masterDualVal`. -/
theorem gatedArchConvexVal_eq_dualVal {ι J s c p q : Type*} [Fintype ι] [Fintype J] [Fintype s]
    [Fintype c] [Fintype p] [Fintype q] [DecidableEq q]
    (Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i)))
    {β : ℝ} (hβ : 0 ≤ β) :
    gatedArchConvexVal Φ Y L β = gatedArchDualVal Φ Y L β := by
  let K₀ : J → Matrix Empty p ℝ := fun _ ↦ 0
  let Ψ₀ : ι → J → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ := fun i j ↦ Φ j i
  have hcvx : gatedArchConvexVal Φ Y L β = masterConvexVal Ψ₀ K₀ L Y β := by
    rw [gatedArchConvexVal_def, masterConvexVal_def]
    refine le_antisymm (le_iInf₂ fun Z _ ↦ iInf_le_of_le Z ?_)
      (le_iInf fun Z ↦ iInf₂_le_of_le Z (fun _ ↦ by simp [K₀]) ?_)
    · rw [gatedArchConvexObj_def, masterConvexObj_def]; simp [K₀, Ψ₀]
    · rw [gatedArchConvexObj_def, masterConvexObj_def]; simp [K₀, Ψ₀]
  have hfeas : gatedArchDualFeasible Φ β = masterDualFeasible Ψ₀ K₀ β := by
    ext V; rw [mem_gatedArchDualFeasible_iff, mem_masterDualFeasible_iff]
    refine ⟨fun h j B hB ↦ h j B (constrainedNuclearBall_subset_nuclearUnitBall 0 B hB),
      fun h j B hB ↦ h j B ?_⟩
    have hmem : B ∈ (1 : ℝ) • constrainedNuclearBall (0 : Matrix Empty p ℝ) :=
      (mem_constrainedNuclearCone_and_norm_le_iff zero_le_one).mp ⟨by simp, by simpa using hB⟩
    rwa [one_smul] at hmem
  rw [hcvx, masterConvexVal_eq_masterDualVal Ψ₀ K₀ L Y hL hβ, masterDualVal_def,
    gatedArchDualVal_def, hfeas]

/-- **Gated-ReLU Unit-Multiplicity Strong Duality when `min(card p, card q) ≤ 1`**:
when either `card p ≤ 1` or `card q ≤ 1` (e.g. scalar output `c = 1` in MLPs/FNO), every `Z j` has
rank at most `1`, so unit-multiplicity fixed gates already achieve exact strong duality. -/
theorem gatedArchPrimalVal_eq_convexVal_of_card_le_one {ι J s c p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*}
    [Fintype ι] [Fintype J] [Fintype p] [Fintype q] [DecidableEq q] [Fintype w₁₁] [Fintype w₁₂]
    [Fintype w₂₁] [Fintype w₂₂] (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂)
    {headMap : J → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Φ : J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΦ : ∀ j i W₁ W₂,
      Φ j i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) = headMap j i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hcard : min (Fintype.card p) (Fintype.card q) ≤ 1) :
    gatedArchPrimalVal headMap Y L β = gatedArchConvexVal Φ Y L β := by
  refine le_antisymm (le_iInf fun Z ↦ ?_) (gatedArchConvexVal_le_primalVal π₁ π₂ hΦ Y L hβ)
  have hex (j : J) := exists_primal_of_convexLinear_of_rank_le π₁ π₂ (hΦ j) (Z j)
    ((matrix_rank_le_min_card (Z j)).trans hcard)
  choose W₁ W₂ _ hpred hreg using hex
  refine iInf_le_of_le (fun j ↦ W₁ j 0, fun j ↦ W₂ j 0) (EReal.coe_le_coe_iff.mpr ?_)
  rw [gatedArchPrimalObj_def, gatedArchConvexObj_def]
  have hp (i : ι) : ∑ j : J, headMap j i (W₁ j 0) (W₂ j 0) = ∑ j : J, Φ j i (Z j) :=
    Finset.sum_congr rfl fun j _ ↦ by simpa using hpred j i
  have hr : (1 / 2 : ℝ) * ∑ j : J, (frobNorm (W₁ j 0) ^ 2 + frobNorm (W₂ j 0) ^ 2) =
      ∑ j : J, (Z j).nuclearNorm := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simpa using hreg j
  simp_rw [hp]
  rw [show (β / 2) * ∑ j : J, (frobNorm (W₁ j 0) ^ 2 + frobNorm (W₂ j 0) ^ 2) =
    β * ((1 / 2 : ℝ) * ∑ j : J, (frobNorm (W₁ j 0) ^ 2 + frobNorm (W₂ j 0) ^ 2)) by ring, hr]

/-- **Gated-ReLU Multiplicity Strong Duality**: when each gate pattern `g : G` is replicated across
`r ≥ min(card p, card q)` heads, the non-convex Gated-ReLU primal and nuclear-norm convex program
have identical optimal values. -/
theorem gatedMultiPrimalVal_eq_convexVal {ι G s c p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype G] [Fintype p] [Fintype q] [DecidableEq q] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁]
    [Fintype w₂₂] (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂)
    {headMap : G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Φ : G → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΦ : ∀ g i W₁ W₂,
      Φ g i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) = headMap g i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {r : ℕ}
    (hr : min (Fintype.card p) (Fintype.card q) ≤ r) :
    gatedMultiPrimalVal headMap Y L β r = gatedArchConvexVal Φ Y L β := by
  refine le_antisymm (le_iInf fun Z ↦ ?_) (le_iInf fun P ↦ ?_)
  · have hex (g : G) := exists_primal_of_convexLinear_of_rank_le π₁ π₂ (hΦ g) (Z g)
      ((matrix_rank_le_min_card (Z g)).trans hr)
    choose W₁ W₂ _ hpred hreg using hex
    refine iInf_le_of_le (W₁, W₂) (EReal.coe_le_coe_iff.mpr ?_)
    rw [gatedMultiPrimalObj_def, gatedArchConvexObj_def]
    have hp (i : ι) : ∑ g : G, ∑ k : Fin r, headMap g i (W₁ g k) (W₂ g k) =
        ∑ g : G, Φ g i (Z g) := Finset.sum_congr rfl fun g _ ↦ hpred g i
    have hreg_sum : (1 / 2 : ℝ) * ∑ g : G, ∑ k : Fin r,
        (frobNorm (W₁ g k) ^ 2 + frobNorm (W₂ g k) ^ 2) = ∑ g : G, (Z g).nuclearNorm := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ hreg g
    simp_rw [hp]
    rw [show (β / 2) * ∑ g : G, ∑ k : Fin r, (frobNorm (W₁ g k) ^ 2 + frobNorm (W₂ g k) ^ 2) =
      β * ((1 / 2 : ℝ) * ∑ g : G, ∑ k : Fin r, (frobNorm (W₁ g k) ^ 2 + frobNorm (W₂ g k) ^ 2))
      by ring, hreg_sum]
  · let Z : G → Matrix p q ℝ := fun g ↦ primalToConvexLinear π₁ π₂ (P.1 g) (P.2 g)
    refine iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_)
    rw [gatedArchConvexObj_def, gatedMultiPrimalObj_def]
    have hspec (g : G) := primalToConvexLinear_spec π₁ π₂ (hΦ g) (P.1 g) (P.2 g)
    have hp (i : ι) : ∑ g : G, Φ g i (Z g) =
        ∑ g : G, ∑ k : Fin r, headMap g i (P.1 g k) (P.2 g k) :=
      Finset.sum_congr rfl fun g _ ↦ (hspec g).1 i
    have hreg_le : ∑ g : G, (Z g).nuclearNorm ≤
        (1 / 2 : ℝ) * ∑ g : G, ∑ k : Fin r, (frobNorm (P.1 g k) ^ 2 + frobNorm (P.2 g k) ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun g _ ↦ (hspec g).2
    simp_rw [hp]; nlinarith

/-- Block-separable Gated-ReLU nuclear-norm convex objective across block groups `b : B`. -/
noncomputable def blockGatedConvexObj {ι B J s c_blk p q : Type*} [Fintype ι] [Fintype B]
    [Fintype J] [Fintype p] [Fintype q] [DecidableEq q]
    (Φ : B → J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) (Z : B → J → Matrix p q ℝ) : ℝ :=
  ∑ i : ι, L (blockColConcat fun b ↦ ∑ j : J, Φ b j i (Z b j)) (Y i) +
    β * ∑ b : B, ∑ j : J, (Z b j).nuclearNorm

/-- Extended-real optimal value of `blockGatedConvexObj`. -/
noncomputable def blockGatedConvexVal {ι B J s c_blk p q : Type*} [Fintype ι] [Fintype B]
    [Fintype J] [Fintype p] [Fintype q] [DecidableEq q]
    (Φ : B → J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) : EReal :=
  ⨅ Z : B → J → Matrix p q ℝ, (blockGatedConvexObj Φ Y L β Z : EReal)

/-- Block-separable Gated-ReLU multiplicity primal objective (`r` heads per gate `(b, g)`). -/
noncomputable def blockGatedMultiPrimalObj {ι B G s c_blk w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype B] [Fintype G] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : B → G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) {r : ℕ} (W₁ : B → G → Fin r → Matrix w₁₁ w₁₂ ℝ)
    (W₂ : B → G → Fin r → Matrix w₂₁ w₂₂ ℝ) : ℝ :=
  ∑ i : ι, L (blockColConcat fun b ↦ ∑ g : G, ∑ k : Fin r, headMap b g i (W₁ b g k) (W₂ b g k))
    (Y i) +
    (β / 2) * ∑ b : B, ∑ g : G, ∑ k : Fin r,
      (frobNorm (W₁ b g k) ^ 2 + frobNorm (W₂ b g k) ^ 2)

/-- Extended-real optimal value of `blockGatedMultiPrimalObj`. -/
noncomputable def blockGatedMultiPrimalVal {ι B G s c_blk w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype B] [Fintype G] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : B → G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) (r : ℕ) : EReal :=
  ⨅ P : (B → G → Fin r → Matrix w₁₁ w₁₂ ℝ) × (B → G → Fin r → Matrix w₂₁ w₂₂ ℝ),
    (blockGatedMultiPrimalObj headMap Y L β P.1 P.2 : EReal)

theorem blockGatedConvexObj_def {ι B J s c_blk p q : Type*} [Fintype ι] [Fintype B] [Fintype J]
    [Fintype p] [Fintype q] [DecidableEq q]
    (Φ : B → J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) (Z : B → J → Matrix p q ℝ) :
    blockGatedConvexObj Φ Y L β Z =
      ∑ i : ι, L (blockColConcat fun b ↦ ∑ j : J, Φ b j i (Z b j)) (Y i) +
        β * ∑ b : B, ∑ j : J, (Z b j).nuclearNorm := rfl

theorem blockGatedConvexVal_def {ι B J s c_blk p q : Type*} [Fintype ι] [Fintype B] [Fintype J]
    [Fintype p] [Fintype q] [DecidableEq q]
    (Φ : B → J → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) :
    blockGatedConvexVal Φ Y L β =
      ⨅ Z : B → J → Matrix p q ℝ, (blockGatedConvexObj Φ Y L β Z : EReal) := rfl

theorem blockGatedMultiPrimalObj_def {ι B G s c_blk w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype B] [Fintype G] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : B → G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) {r : ℕ} (W₁ : B → G → Fin r → Matrix w₁₁ w₁₂ ℝ)
    (W₂ : B → G → Fin r → Matrix w₂₁ w₂₂ ℝ) :
    blockGatedMultiPrimalObj headMap Y L β W₁ W₂ =
      ∑ i : ι, L (blockColConcat fun b ↦ ∑ g : G, ∑ k : Fin r,
        headMap b g i (W₁ b g k) (W₂ b g k)) (Y i) +
        (β / 2) * ∑ b : B, ∑ g : G, ∑ k : Fin r,
          (frobNorm (W₁ b g k) ^ 2 + frobNorm (W₂ b g k) ^ 2) := rfl

theorem blockGatedMultiPrimalVal_def {ι B G s c_blk w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype B] [Fintype G] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : B → G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    (β : ℝ) (r : ℕ) :
    blockGatedMultiPrimalVal headMap Y L β r =
      ⨅ P : (B → G → Fin r → Matrix w₁₁ w₁₂ ℝ) × (B → G → Fin r → Matrix w₂₁ w₂₂ ℝ),
        (blockGatedMultiPrimalObj headMap Y L β P.1 P.2 : EReal) := rfl

/-- **Unconditional Block-Gated Convex Lower Bound**: the block-separable nuclear-norm convex value
lower-bounds the unit-multiplicity block-gated primal value whenever `0 ≤ β`. -/
theorem blockGatedConvexVal_le_primalVal {ι B s c_blk p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι]
    [Fintype B] [Fintype p] [Fintype q] [DecidableEq q] [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁]
    [Fintype w₂₂] (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) {m : ℕ}
    {headMap : B → Fin m → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ}
    {Φ : B → Fin m → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ}
    (hΦ : ∀ b j i W₁ W₂,
      Φ b j i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap b j i W₁ W₂)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    blockGatedConvexVal Φ Y L β ≤
      ⨅ P : (B → Fin m → Matrix w₁₁ w₁₂ ℝ) × (B → Fin m → Matrix w₂₁ w₂₂ ℝ),
        ((∑ i : ι, L (blockColConcat fun b ↦ ∑ j : Fin m, headMap b j i (P.1 b j) (P.2 b j))
          (Y i) +
          (β / 2) * ∑ b : B, ∑ j : Fin m,
            (frobNorm (P.1 b j) ^ 2 + frobNorm (P.2 b j) ^ 2) : ℝ) : EReal) := by
  refine le_iInf fun P ↦ ?_
  let Z : B → Fin m → Matrix p q ℝ := fun b j ↦
    Matrix.vecMulVec (matFlattenEquiv π₁ (P.1 b j)) (matFlattenEquiv π₂ (P.2 b j))
  refine iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_)
  rw [blockGatedConvexObj_def]
  have hconcat (i : ι) : blockColConcat (fun b ↦ ∑ j : Fin m, Φ b j i (Z b j)) =
      blockColConcat (fun b ↦ ∑ j : Fin m, headMap b j i (P.1 b j) (P.2 b j)) :=
    congr_arg blockColConcat (funext fun b ↦
      Finset.sum_congr rfl fun j _ ↦ hΦ b j i (P.1 b j) (P.2 b j))
  have hreg : ∑ b : B, ∑ j : Fin m, (Z b j).nuclearNorm ≤
      (1 / 2 : ℝ) * ∑ b : B, ∑ j : Fin m, (frobNorm (P.1 b j) ^ 2 + frobNorm (P.2 b j) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [Z]
    rw [Matrix.nuclearNorm_vecMulVec, norm_toLp_matFlattenEquiv, norm_toLp_matFlattenEquiv]
    nlinarith [sq_nonneg (frobNorm (P.1 b j) - frobNorm (P.2 b j))]
  simp_rw [hconcat]; nlinarith

/-- **Block-Separable Gated-ReLU Multiplicity Strong Duality** (`r ≥ min(card p, card q)`). -/
theorem blockGatedMultiPrimalVal_eq_convexVal {ι B G s c_blk p q w₁₁ w₁₂ w₂₁ w₂₂ : Type*}
    [Fintype ι] [Fintype B] [Fintype G] [Fintype p] [Fintype q] [DecidableEq q] [Fintype w₁₁]
    [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂] (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂)
    {headMap : B → G → ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c_blk ℝ}
    {Φ : B → G → ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c_blk ℝ}
    (hΦ : ∀ b g i W₁ W₂,
      Φ b g i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) =
        headMap b g i W₁ W₂)
    (Y : ι → Matrix s (B × c_blk) ℝ) (L : Matrix s (B × c_blk) ℝ → Matrix s (B × c_blk) ℝ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℕ} (hr : min (Fintype.card p) (Fintype.card q) ≤ r) :
    blockGatedMultiPrimalVal headMap Y L β r = blockGatedConvexVal Φ Y L β := by
  refine le_antisymm (le_iInf fun Z ↦ ?_) (le_iInf fun P ↦ ?_)
  · have hex (b : B) (g : G) := exists_primal_of_convexLinear_of_rank_le π₁ π₂ (hΦ b g) (Z b g)
      ((matrix_rank_le_min_card (Z b g)).trans hr)
    choose W₁ W₂ _ hpred hreg using hex
    refine iInf_le_of_le (W₁, W₂) (EReal.coe_le_coe_iff.mpr ?_)
    rw [blockGatedMultiPrimalObj_def, blockGatedConvexObj_def]
    have hconcat (i : ι) :
        blockColConcat (fun b ↦ ∑ g : G, ∑ k : Fin r, headMap b g i (W₁ b g k) (W₂ b g k)) =
          blockColConcat (fun b ↦ ∑ g : G, Φ b g i (Z b g)) :=
      congr_arg blockColConcat (funext fun b ↦ Finset.sum_congr rfl fun g _ ↦ hpred b g i)
    have hreg_eq : (1 / 2 : ℝ) * ∑ b : B, ∑ g : G, ∑ k : Fin r,
        (frobNorm (W₁ b g k) ^ 2 + frobNorm (W₂ b g k) ^ 2) =
        ∑ b : B, ∑ g : G, (Z b g).nuclearNorm := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ hreg b g
    simp_rw [hconcat]
    rw [show (β / 2) * ∑ b : B, ∑ g : G, ∑ k : Fin r,
        (frobNorm (W₁ b g k) ^ 2 + frobNorm (W₂ b g k) ^ 2) =
      β * ((1 / 2 : ℝ) * ∑ b : B, ∑ g : G, ∑ k : Fin r,
        (frobNorm (W₁ b g k) ^ 2 + frobNorm (W₂ b g k) ^ 2)) by ring, hreg_eq]
  · let Z : B → G → Matrix p q ℝ := fun b g ↦ primalToConvexLinear π₁ π₂ (P.1 b g) (P.2 b g)
    refine iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_)
    rw [blockGatedConvexObj_def, blockGatedMultiPrimalObj_def]
    have hspec (b : B) (g : G) := primalToConvexLinear_spec π₁ π₂ (hΦ b g) (P.1 b g) (P.2 b g)
    have hconcat (i : ι) : blockColConcat (fun b ↦ ∑ g : G, Φ b g i (Z b g)) =
        blockColConcat (fun b ↦ ∑ g : G, ∑ k : Fin r, headMap b g i (P.1 b g k) (P.2 b g k)) :=
      congr_arg blockColConcat (funext fun b ↦ Finset.sum_congr rfl fun g _ ↦ (hspec b g).1 i)
    have hreg_le : ∑ b : B, ∑ g : G, (Z b g).nuclearNorm ≤ (1 / 2 : ℝ) *
        ∑ b : B, ∑ g : G, ∑ k : Fin r, (frobNorm (P.1 b g k) ^ 2 + frobNorm (P.2 b g k) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun g _ ↦ (hspec b g).2
    simp_rw [hconcat]; nlinarith

end GatedReluEngine

/-! ### 2. Section 2.1 Two-Layer Linear, ReLU, and Gated-ReLU MLP Equivalences -/
section MLPTheorems

private def vecColEquiv (α : Type*) : α ≃ α × Unit := (Equiv.prodPUnit α).symm
private def vecRowEquiv (α : Type*) : α ≃ Unit × α := (Equiv.punitProd α).symm

private lemma sum_vecPair_norm_sq_eq_frobNorm_sq {J d c : Type*} [Fintype J] [Fintype d] [Fintype c]
    (W₁ : J → Matrix d Unit ℝ) (W₂ : J → Matrix Unit c ℝ) :
    (∑ j : J, (‖WithLp.toLp 2 (fun k ↦ W₁ j k ())‖ ^ 2 +
      ‖WithLp.toLp 2 (fun l ↦ W₂ j () l)‖ ^ 2)) =
      ∑ j : J, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (fun k ↦ W₁ j k ()) = matFlattenEquiv (vecColEquiv d) (W₁ j) := by
    ext k; simp [matFlattenEquiv_apply, vecColEquiv]
  have h2 : (fun l ↦ W₂ j () l) = matFlattenEquiv (vecRowEquiv c) (W₂ j) := by
    ext l; simp [matFlattenEquiv_apply, vecRowEquiv]
  rw [h1, h2, norm_toLp_matFlattenEquiv, norm_toLp_matFlattenEquiv]

private lemma gatedMask_mul_vecMulVec {ι d c : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]
    (X : Matrix ι d ℝ) (h : d → ℝ) (u : d → ℝ) (v : c → ℝ) :
    gatedMask X h * X * Matrix.vecMulVec u v =
      Matrix.vecMulVec (gatedMask X h *ᵥ (X *ᵥ u)) v := by
  rw [Matrix.mul_assoc, gatedMask_def]
  ext r' c'
  simp only [Matrix.vecMulVec_apply, diagMask_mul_apply, diagMask_mulVec_apply]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  split_ifs
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  · ring

/-- **Two-Layer Linear MLP Primal = Convex Equivalence**: exact optimal-value equality between the
`m`-neuron weight-decay primal MLP and the nuclear-norm convex MLP when `min(card d, card c) ≤ m`
and `0 ≤ β`. -/
theorem linearMLP_primal_eq_convex {ι d c : Type*} [Fintype d] [Fintype c] [DecidableEq c]
    (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ) (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : min (Fintype.card d) (Fintype.card c) ≤ m) :
    (⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (linearMLPPrimalObj X Y L β P.1 P.2 : EReal)) =
      ⨅ Z : Matrix d c ℝ, (linearMLPConvexObj X Y L β Z : EReal) := by
  let headMap : Unit → Matrix d Unit ℝ → Matrix Unit c ℝ → Matrix ι c ℝ :=
    fun _ W₁ W₂ ↦ Matrix.vecMulVec (X *ᵥ fun k ↦ W₁ k ()) (fun l ↦ W₂ () l)
  let Φ : Unit → Matrix d c ℝ →ₗ[ℝ] Matrix ι c ℝ := fun _ ↦
    { toFun := fun Z ↦ X * Z
      map_add' := fun A B ↦ Matrix.mul_add X A B
      map_smul' := fun r A ↦ by simp [Matrix.mul_smul] }
  have hΦ : ∀ (u : Unit) (W₁ : Matrix d Unit ℝ) (W₂ : Matrix Unit c ℝ),
      Φ u (Matrix.vecMulVec (matFlattenEquiv (vecColEquiv d) W₁)
        (matFlattenEquiv (vecRowEquiv c) W₂)) = headMap u W₁ W₂ := fun _ W₁ W₂ ↦ by
    ext r' c'; simp only [Φ, headMap, vecColEquiv, vecRowEquiv, LinearMap.coe_mk, AddHom.coe_mk,
      matFlattenEquiv_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have heq := linearArchPrimalVal_eq_convexVal (vecColEquiv d) (vecRowEquiv c) hΦ
    (fun _ ↦ Y) L hβ hm
  rw [linearArchPrimalVal_def, linearArchConvexVal_def] at heq
  have hL_eq : (⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (linearMLPPrimalObj X Y L β P.1 P.2 : EReal)) =
      ⨅ P : (Fin m → Matrix d Unit ℝ) × (Fin m → Matrix Unit c ℝ),
        (linearArchPrimalObj headMap (fun _ ↦ Y) L β P.1 P.2 : EReal) := by
    refine le_antisymm (le_iInf fun P ↦ ?_) (le_iInf fun P ↦ ?_)
    · refine iInf_le_of_le (fun j k ↦ P.1 j k (), fun j l ↦ P.2 j () l)
        (EReal.coe_le_coe_iff.mpr ?_)
      rw [linearMLPPrimalObj_def, linearArchPrimalObj_def, sum_vecPair_norm_sq_eq_frobNorm_sq]
      simp [headMap]
    · let W₁ : Fin m → Matrix d Unit ℝ := fun j ↦ Matrix.of fun k _ ↦ P.1 j k
      let W₂ : Fin m → Matrix Unit c ℝ := fun j ↦ Matrix.of fun _ l ↦ P.2 j l
      refine iInf_le_of_le (W₁, W₂) (EReal.coe_le_coe_iff.mpr ?_)
      rw [linearArchPrimalObj_def, linearMLPPrimalObj_def, ← sum_vecPair_norm_sq_eq_frobNorm_sq]
      simp [headMap, W₁, W₂]
  rw [hL_eq, heq]
  refine iInf_congr fun Z ↦ ?_
  rw [linearArchConvexObj_def, linearMLPConvexObj_def]; simp [Φ]

/-- **Two-Layer ReLU MLP Primal = Convex Equivalence**: exact optimal-value equality between the
`m`-neuron weight-decay ReLU MLP and the constrained-nuclear-norm convex program when
`card ι * card c ≤ m` and `0 ≤ β`. -/
theorem reluMLP_primal_eq_convex {ι d c : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]
    [Fintype c] [DecidableEq c] (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card c ≤ m) :
    (⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (reluMLPPrimalObj X Y L β P.1 P.2 : EReal)) =
      ⨅ Z ∈ reluArchCone (q := c) X, (reluMLPConvexObj X Y L β Z : EReal) := by
  let headMap : Unit → Matrix d Unit ℝ → Matrix Unit c ℝ → Matrix ι c ℝ :=
    fun _ W₁ W₂ ↦ Matrix.vecMulVec (reluVec (X *ᵥ fun k ↦ W₁ k ())) (fun l ↦ W₂ () l)
  let Ψ : Unit → (ι → Bool) → Matrix d c ℝ →ₗ[ℝ] Matrix ι c ℝ := fun _ b ↦
    { toFun := fun Z ↦ diagMask b * X * Z
      map_add' := fun A B ↦ Matrix.mul_add _ A B
      map_smul' := fun r A ↦ by simp [Matrix.mul_smul] }
  have hΨ : ∀ (b : ι → Bool) (W₁ : Matrix d Unit ℝ) (W₂ : Matrix Unit c ℝ),
      (∀ idx : ι, 0 ≤ (constraintMatrix b X *ᵥ matFlattenEquiv (vecColEquiv d) W₁) idx) →
      ∀ u : Unit, Ψ u b (Matrix.vecMulVec (matFlattenEquiv (vecColEquiv d) W₁)
        (matFlattenEquiv (vecRowEquiv c) W₂)) = headMap u W₁ W₂ := fun b W₁ W₂ hcone _ ↦
    (vecMulVec_reluVec_mulVec_eq_of_cone_nonneg _ hcone).symm
  have hm' : Fintype.card Unit * Fintype.card ι * Fintype.card c ≤ m := by simpa using hm
  have heq := reluArchPrimalVal_eq_convexVal (vecColEquiv d) (vecRowEquiv c) X hΨ
    (fun _ ↦ Y) L hβ hm'
  rw [linearArchPrimalVal_def, reluArchConvexVal_def] at heq
  have hL_eq : (⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (reluMLPPrimalObj X Y L β P.1 P.2 : EReal)) =
      ⨅ P : (Fin m → Matrix d Unit ℝ) × (Fin m → Matrix Unit c ℝ),
        (linearArchPrimalObj headMap (fun _ ↦ Y) L β P.1 P.2 : EReal) := by
    refine le_antisymm (le_iInf fun P ↦ ?_) (le_iInf fun P ↦ ?_)
    · refine iInf_le_of_le (fun j k ↦ P.1 j k (), fun j l ↦ P.2 j () l)
        (EReal.coe_le_coe_iff.mpr ?_)
      rw [reluMLPPrimalObj_def, linearArchPrimalObj_def, sum_vecPair_norm_sq_eq_frobNorm_sq]
      simp [headMap]
    · let W₁ : Fin m → Matrix d Unit ℝ := fun j ↦ Matrix.of fun k _ ↦ P.1 j k
      let W₂ : Fin m → Matrix Unit c ℝ := fun j ↦ Matrix.of fun _ l ↦ P.2 j l
      refine iInf_le_of_le (W₁, W₂) (EReal.coe_le_coe_iff.mpr ?_)
      rw [linearArchPrimalObj_def, reluMLPPrimalObj_def, ← sum_vecPair_norm_sq_eq_frobNorm_sq]
      simp [headMap, W₁, W₂]
  rw [hL_eq, heq]
  refine iInf_congr fun Z ↦ iInf_congr fun _ ↦ ?_
  rw [reluArchConvexObj_def, reluMLPConvexObj_def]; simp [Ψ]

/-- **Two-Layer Gated-ReLU MLP Unconditional Convex Lower Bound**: the nuclear-norm gated convex
program lower-bounds the unit-multiplicity gated-ReLU MLP primal program whenever `0 ≤ β`. -/
theorem gatedMLP_convex_le_primal {ι d c : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]
    [Fintype c] [DecidableEq c] (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (gates : Fin m → d → ℝ) :
    (⨅ Z : Fin m → Matrix d c ℝ, (gatedMLPConvexObj X Y L β gates Z : EReal)) ≤
      ⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
        (gatedMLPPrimalObj X Y L β gates P.1 P.2 : EReal) := by
  refine le_iInf fun P ↦ iInf_le_of_le (fun j ↦ Matrix.vecMulVec (P.1 j) (P.2 j))
    (EReal.coe_le_coe_iff.mpr ?_)
  rw [gatedMLPConvexObj_def, gatedMLPPrimalObj_def]
  have hpred : (∑ j : Fin m, gatedMask X (gates j) * X * Matrix.vecMulVec (P.1 j) (P.2 j)) =
      ∑ j : Fin m, Matrix.vecMulVec (gatedMask X (gates j) *ᵥ (X *ᵥ P.1 j)) (P.2 j) :=
    Finset.sum_congr rfl fun j _ ↦ gatedMask_mul_vecMulVec X (gates j) (P.1 j) (P.2 j)
  have hreg : ∑ j : Fin m, (Matrix.vecMulVec (P.1 j) (P.2 j)).nuclearNorm ≤
      (1 / 2 : ℝ) * ∑ j : Fin m, (‖WithLp.toLp 2 (P.1 j)‖ ^ 2 + ‖WithLp.toLp 2 (P.2 j)‖ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.nuclearNorm_vecMulVec]
    nlinarith [sq_nonneg (‖WithLp.toLp 2 (P.1 j)‖ - ‖WithLp.toLp 2 (P.2 j)‖)]
  rw [hpred]; nlinarith

/-- **Two-Layer Gated-ReLU MLP Strong Duality when `min(card d, card c) ≤ 1`** (e.g. scalar output
`c = Unit`). -/
theorem gatedMLP_primal_eq_convex_of_card_le_one {ι d c : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype c] [DecidableEq c] (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hcard : min (Fintype.card d) (Fintype.card c) ≤ 1) {m : ℕ} (gates : Fin m → d → ℝ) :
    (⨅ P : (Fin m → d → ℝ) × (Fin m → c → ℝ),
      (gatedMLPPrimalObj X Y L β gates P.1 P.2 : EReal)) =
      ⨅ Z : Fin m → Matrix d c ℝ, (gatedMLPConvexObj X Y L β gates Z : EReal) := by
  let headMap : Fin m → Unit → Matrix d Unit ℝ → Matrix Unit c ℝ → Matrix ι c ℝ :=
    fun j _ W₁ W₂ ↦
      Matrix.vecMulVec (gatedMask X (gates j) *ᵥ (X *ᵥ fun k ↦ W₁ k ())) (fun l ↦ W₂ () l)
  let Φ : Fin m → Unit → Matrix d c ℝ →ₗ[ℝ] Matrix ι c ℝ := fun j _ ↦
    { toFun := fun Z ↦ gatedMask X (gates j) * X * Z
      map_add' := fun A B ↦ Matrix.mul_add _ A B
      map_smul' := fun r A ↦ by simp [Matrix.mul_smul] }
  have hΦ : ∀ j (u : Unit) W₁ W₂,
      Φ j u (Matrix.vecMulVec (matFlattenEquiv (vecColEquiv d) W₁)
        (matFlattenEquiv (vecRowEquiv c) W₂)) = headMap j u W₁ W₂ := fun j _ W₁ W₂ ↦
    gatedMask_mul_vecMulVec X (gates j) _ _
  have heq := gatedArchPrimalVal_eq_convexVal_of_card_le_one (vecColEquiv d) (vecRowEquiv c) hΦ
    (fun _ ↦ Y) L hβ hcard
  refine le_antisymm ?_ (gatedMLP_convex_le_primal X Y L hβ gates)
  rw [gatedArchPrimalVal_def, gatedArchConvexVal_def] at heq
  refine le_iInf fun Z ↦ ?_
  have hZ : (⨅ P : (Fin m → Matrix d Unit ℝ) × (Fin m → Matrix Unit c ℝ),
      (gatedArchPrimalObj headMap (fun _ ↦ Y) L β P.1 P.2 : EReal)) ≤
      (gatedMLPConvexObj X Y L β gates Z : EReal) := by
    rw [heq]; refine iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_)
    rw [gatedArchConvexObj_def, gatedMLPConvexObj_def]; simp [Φ]
  refine (le_iInf fun P ↦ ?_).trans hZ
  refine iInf_le_of_le (fun j k ↦ P.1 j k (), fun j l ↦ P.2 j () l) (EReal.coe_le_coe_iff.mpr ?_)
  rw [gatedMLPPrimalObj_def, gatedArchPrimalObj_def, sum_vecPair_norm_sq_eq_frobNorm_sq]
  simp [headMap]

/-- **Two-Layer Gated-ReLU MLP Multiplicity Strong Duality**: when each gate `gates g`
(`g : Fin gCount`) is replicated across `r ≥ min(card d, card c)` hidden units, the primal
`gCount * r`-neuron gated MLP equals the `gCount`-matrix nuclear-norm convex program. -/
theorem gatedMLP_multiplicity_eq_convex {ι d c : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]
    [Fintype c] [DecidableEq c] (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {gCount r : ℕ}
    (hr : min (Fintype.card d) (Fintype.card c) ≤ r) (gates : Fin gCount → d → ℝ) :
    (⨅ P : (Fin gCount → Fin r → d → ℝ) × (Fin gCount → Fin r → c → ℝ),
      ((L (∑ g : Fin gCount, ∑ k : Fin r,
          Matrix.vecMulVec (gatedMask X (gates g) *ᵥ (X *ᵥ P.1 g k)) (P.2 g k)) Y +
        (β / 2) * ∑ g : Fin gCount, ∑ k : Fin r,
          (‖WithLp.toLp 2 (P.1 g k)‖ ^ 2 + ‖WithLp.toLp 2 (P.2 g k)‖ ^ 2) : ℝ) : EReal)) =
      ⨅ Z : Fin gCount → Matrix d c ℝ, (gatedMLPConvexObj X Y L β gates Z : EReal) := by
  let headMap : Fin gCount → Unit → Matrix d Unit ℝ → Matrix Unit c ℝ → Matrix ι c ℝ :=
    fun g _ W₁ W₂ ↦
      Matrix.vecMulVec (gatedMask X (gates g) *ᵥ (X *ᵥ fun k ↦ W₁ k ())) (fun l ↦ W₂ () l)
  let Φ : Fin gCount → Unit → Matrix d c ℝ →ₗ[ℝ] Matrix ι c ℝ := fun g _ ↦
    { toFun := fun Z ↦ gatedMask X (gates g) * X * Z
      map_add' := fun A B ↦ Matrix.mul_add _ A B
      map_smul' := fun s A ↦ by simp [Matrix.mul_smul] }
  have hΦ : ∀ g (u : Unit) W₁ W₂,
      Φ g u (Matrix.vecMulVec (matFlattenEquiv (vecColEquiv d) W₁)
        (matFlattenEquiv (vecRowEquiv c) W₂)) = headMap g u W₁ W₂ := fun g _ W₁ W₂ ↦
    gatedMask_mul_vecMulVec X (gates g) _ _
  have heq := gatedMultiPrimalVal_eq_convexVal (vecColEquiv d) (vecRowEquiv c) hΦ
    (fun _ ↦ Y) L hβ hr
  rw [gatedMultiPrimalVal_def, gatedArchConvexVal_def] at heq
  refine le_antisymm (le_iInf fun Z ↦ ?_) (le_iInf fun P ↦ ?_)
  · have hZ : (⨅ P : (Fin gCount → Fin r → Matrix d Unit ℝ) ×
        (Fin gCount → Fin r → Matrix Unit c ℝ),
        (gatedMultiPrimalObj headMap (fun _ ↦ Y) L β P.1 P.2 : EReal)) ≤
        (gatedMLPConvexObj X Y L β gates Z : EReal) := by
      rw [heq]; refine iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_)
      rw [gatedArchConvexObj_def, gatedMLPConvexObj_def]; simp [Φ]
    refine (le_iInf fun P ↦ ?_).trans hZ
    let w₁ : Fin gCount → Fin r → d → ℝ := fun g k i ↦ P.1 g k i ()
    let w₂ : Fin gCount → Fin r → c → ℝ := fun g k j ↦ P.2 g k () j
    refine iInf_le_of_le (w₁, w₂) (EReal.coe_le_coe_iff.mpr ?_)
    rw [gatedMultiPrimalObj_def]; simp only [Fintype.univ_punit, Finset.sum_singleton]
    have hn1 (g : Fin gCount) (k : Fin r) : ‖WithLp.toLp 2 (w₁ g k)‖ = frobNorm (P.1 g k) :=
      norm_toLp_matFlattenEquiv (vecColEquiv d) (P.1 g k)
    have hn2 (g : Fin gCount) (k : Fin r) : ‖WithLp.toLp 2 (w₂ g k)‖ = frobNorm (P.2 g k) :=
      norm_toLp_matFlattenEquiv (vecRowEquiv c) (P.2 g k)
    simp_rw [hn1, hn2]; exact le_rfl
  · let W₁ : Fin gCount → Fin r → Matrix d Unit ℝ := fun g k ↦ Matrix.of fun i _ ↦ P.1 g k i
    let W₂ : Fin gCount → Fin r → Matrix Unit c ℝ := fun g k ↦ Matrix.of fun _ j ↦ P.2 g k j
    have hW : (⨅ Z : Fin gCount → Matrix d c ℝ, (gatedMLPConvexObj X Y L β gates Z : EReal)) ≤
        (gatedMultiPrimalObj headMap (fun _ ↦ Y) L β W₁ W₂ : EReal) := by
      refine (le_iInf fun Z ↦ iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_)).trans
        (heq.ge.trans (iInf_le _ (W₁, W₂)))
      rw [gatedMLPConvexObj_def, gatedArchConvexObj_def]; simp [Φ]
    refine hW.trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [gatedMultiPrimalObj_def]; simp only [Fintype.univ_punit, Finset.sum_singleton]
    have hn1 (g : Fin gCount) (k : Fin r) : frobNorm (W₁ g k) = ‖WithLp.toLp 2 (P.1 g k)‖ :=
      (norm_toLp_matFlattenEquiv (vecColEquiv d) (W₁ g k)).symm
    have hn2 (g : Fin gCount) (k : Fin r) : frobNorm (W₂ g k) = ‖WithLp.toLp 2 (P.2 g k)‖ :=
      (norm_toLp_matFlattenEquiv (vecRowEquiv c) (W₂ g k)).symm
    simp_rw [hn1, hn2]; exact le_rfl

end MLPTheorems


end Papers.arxiv_2205_08078
