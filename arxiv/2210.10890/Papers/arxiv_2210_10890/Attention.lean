module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinliang Liu, Bo Xu, Shuhao Cao, Lei Zhang,
   "Mitigating spectral bias for the multiscale operator learning", arXiv:2210.10890 (v1),
   https://arxiv.org/abs/2210.10890v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2210_10890.Defs
public import Papers.arxiv_2210_10890.Hierarchy

/-!
# Hierarchical Attention Neural Operator (HANO) and $\mathscr{H}^2$-Matrix Factorization

This module formalizes the attention mechanisms, V-cycle algorithm, $\mathscr{H}^2$-matrix
factorization, off-diagonal low-rank structure, and $\mathcal{O}(N)$ complexity analysis from
Sections 2.2--2.4 of Xinliang Liu, Bo Xu, Shuhao Cao, and Lei Zhang, *"Mitigating spectral bias
for the multiscale operator learning"* (`arXiv:2210.10890v1`):

1. **Vanilla self-attention (`Section 2.2`, Equations `(1)`--`(3)`)**:
   - Scaled dot-product interaction potential `scaledDotPotential` (`𝒢(q, k) = exp(q · k / scale)`),
     unnormalized attention `unnormAttention`, row-stochastic softmax weights `softmaxWeight`,
     and `vanillaAttention`, with positivity, row-sum-1, constant-field preservation, and exact
     equivalence `vanillaAttention_eq_scaledDotProductAttention` to
     `NeuralNetwork.scaledDotProductAttention` under `NeuralNetwork.fullMask`.
2. **Hierarchically Nested Attention — Algorithm 1 (`Section 2.3.1--2.3.3`)**:
   - Finest-level linear projections (`step0Queries`, `step0Keys`, `step0Values`), downward
     recursive `reduceLevel` / `reduceAllLevels`, multilevel windowed local attention
     `localAttentionLevel` (Equation `(4)` / `eqn:atten_loc_m`), upward `decomposeLevel` /
     `decomposeMixAllLevels`, single V-cycle `vCycleFromQKV` / `vCycleOutput`, and `k`-cycle
     iteration `iteratedVCycle` (`Section 2.4`), instantiated on `paperDefaultHanoConfig`,
     `uniformAveragingWeights`, and `NeuralNetwork.layerNorm`.
3. **$\mathscr{H}^2$-matrix decomposition & low-rank cluster blocks (`Section 2.3.4`, Equations
   `(5)`--`(6)`, Figure 5)**:
   - Block-bidiagonal transfer matrices `reduceMatrix` (`R̃^{(m)}`) and `decomposeMatrix`
     (`D̃^{(m)}`), local attention matrix `localAttnMatrix` (`G_loc^{(m)}`), multi-level transfer
     products `downTransfer` and `upTransfer`, and full hierarchical attention matrix
     `hierarchicalAttnMatrix` (`G_h`).
   - Exact equivalence theorems `vCycleFromQKV_eq_hierarchicalAttnMatrix_mulVec` and
     `vCycleOutput_eq_hierarchicalAttnMatrix_mulVec` proving Algorithm 1 computes `G_h v^{(r)}`.
   - Off-neighborhood block vanishing (`levelClusterSubmatrix_eq_zero_of_not_neighbor`), global
     coarsest-level coupling (`localAttnScalarMatrix_coarsest_pos`), and exact rank bounds
     `levelClusterSubmatrix_rank_le` (`rank ≤ 𝒞^{(m)}`) and `levelChannelSliceSubmatrix_rank_le`
     (`rank ≤ 𝒞^{(m)}`) for every level-`m` cluster block.
4. **Linear $\mathcal{O}(N)$ V-cycle complexity (`Section 2.3.5`, Proposition 2.1)**:
   - Exact flop count `vCycleFlops`
     (`∑_{m=1}^r c |ℐ^{(m)}| 𝒞^{(m)} + ∑_{m=2}^r 2 |ℐ^{(m)}| 𝒞^{(m)} 𝒞^{(m-1)}`),
     geometric series identity `three_mul_sum_four_pow`, and linear upper bound
     `vCycleFlops_quadtree_linear_bound` (`vCycleFlops ≤ (c C_max + 2 C_max²) N`).
5. **Channel-dimension erratum verification (`Section 2.3.1, 2.3.4, 2.4`)**:
   - `paperVaryingChannelConfig_dim_mismatch` verifying that on the varying channel schedule
     `𝒞^{(1)} = 4 C, 𝒞^{(2)} = 2 C, 𝒞^{(3)} = C` (`C > 0`), `R_s^{(m)}` must map `ℝ^{𝒞^{(m+1)}}`
     to `ℝ^{𝒞^{(m)}}` rather than `ℝ^{𝒞^{(m-1)} × 𝒞^{(m)}}`.

## Source correspondence

- Section 2.2 (`v2_jcp.tex`, lines 300--316, Equations `(1)`--`(3)`): `scaledDotPotential`,
  `unnormAttention`, `softmaxWeight`, `vanillaAttention`,
  `vanillaAttention_eq_scaledDotProductAttention`.
- Sections 2.3.1--2.3.3 (`v2_jcp.tex`, lines 386--430, Algorithm 1): `step0Queries`, `step0Keys`,
  `step0Values`, `reduceLevel`, `reduceAllLevels`, `localAttentionLevel`, `decomposeLevel`,
  `decomposeMixAllLevels`, `vCycleFromQKV`, `vCycleOutput`, `iteratedVCycle`.
- Section 2.3.4 (`v2_jcp.tex`, lines 442--615, Figure 5): `reduceMatrix`, `decomposeMatrix`,
  `localAttnMatrix`, `downTransfer`, `upTransfer`, `levelContributionMatrix`,
  `hierarchicalAttnMatrix`, `vCycleFromQKV_eq_hierarchicalAttnMatrix_mulVec`,
  `levelClusterSubmatrix_rank_le`, `levelChannelSliceSubmatrix_rank_le`.
- Section 2.3.5 (`v2_jcp.tex`, lines 619--630, Proposition 2.1): `vCycleFlops`,
  `vCycleFlops_quadtree_linear_bound`, `vCycleFlops_paperDefaultHanoConfig_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10890

open scoped Matrix

section VanillaAttention

/-- Scaled dot-product interaction potential `𝒢(q, k) := exp(q · k / scale)` (`v2_jcp.tex`
Equation `(2)`, line 311; `scale = √𝒞^{(r)}` in standard scaled attention or `1` when unscaled). -/
noncomputable def scaledDotPotential {C : ℕ} (scale : ℝ) (q k : Fin C → ℝ) : ℝ :=
  Real.exp (dotProduct q k / scale)

/-- `scaledDotPotential` is strictly positive for all query and key vectors. -/
theorem scaledDotPotential_pos {C : ℕ} (scale : ℝ) (q k : Fin C → ℝ) :
    0 < scaledDotPotential scale q k :=
  Real.exp_pos _

/-- Unnormalized self-attention `h_i = ∑_{j ∈ ℐ} 𝒢(q_i, k_j) v_j` (`v2_jcp.tex` Equation `(1)`,
line 305). -/
noncomputable def unnormAttention {I : Type*} [Fintype I] {C : ℕ} (scale : ℝ)
    (q k v : I → Fin C → ℝ) (i : I) : Fin C → ℝ :=
  ∑ j : I, scaledDotPotential scale (q i) (k j) • v j

/-- Row-wise softmax attention weight
`α_{i,j} = 𝒢(q_i, k_j) / ∑_{j' ∈ ℐ} 𝒢(q_i, k_{j'})` (`v2_jcp.tex` Equation `(3)`, line 315). -/
noncomputable def softmaxWeight {I : Type*} [Fintype I] {C : ℕ} (scale : ℝ)
    (q k : I → Fin C → ℝ) (i j : I) : ℝ :=
  scaledDotPotential scale (q i) (k j) / ∑ j' : I, scaledDotPotential scale (q i) (k j')

/-- Softmax-normalized vanilla self-attention
`h_i = ∑_{j ∈ ℐ} softmaxWeight(q, k)_{i,j} v_j` (`v2_jcp.tex` Equation `(3)`, line 315). -/
noncomputable def vanillaAttention {I : Type*} [Fintype I] {C : ℕ} (scale : ℝ)
    (q k v : I → Fin C → ℝ) (i : I) : Fin C → ℝ :=
  ∑ j : I, softmaxWeight scale q k i j • v j

/-- Every softmax attention weight is strictly positive on any nonempty token index set. -/
theorem softmaxWeight_pos {I : Type*} [Fintype I] [Nonempty I] {C : ℕ} (scale : ℝ)
    (q k : I → Fin C → ℝ) (i j : I) :
    0 < softmaxWeight scale q k i j := by
  unfold softmaxWeight
  exact div_pos (scaledDotPotential_pos scale (q i) (k j))
    (Finset.sum_pos (fun j' _ ↦ scaledDotPotential_pos scale (q i) (k j')) Finset.univ_nonempty)

/-- The softmax attention weights out of any token `i` sum to `1`. -/
theorem sum_softmaxWeight_eq_one {I : Type*} [Fintype I] [Nonempty I] {C : ℕ} (scale : ℝ)
    (q k : I → Fin C → ℝ) (i : I) :
    ∑ j : I, softmaxWeight scale q k i j = 1 := by
  unfold softmaxWeight
  rw [← Finset.sum_div]
  have hpos : 0 < ∑ j' : I, scaledDotPotential scale (q i) (k j') :=
    Finset.sum_pos (fun j' _ ↦ scaledDotPotential_pos scale (q i) (k j')) Finset.univ_nonempty
  exact div_self hpos.ne'

/-- Vanilla self-attention preserves spatially constant value fields (`v_j = c` for all `j`). -/
theorem vanillaAttention_eq_of_const {I : Type*} [Fintype I] [Nonempty I] {C : ℕ} (scale : ℝ)
    (q k v : I → Fin C → ℝ) (c : Fin C → ℝ) (hv : ∀ j : I, v j = c) (i : I) :
    vanillaAttention scale q k v i = c := by
  unfold vanillaAttention
  simp_rw [hv, ← Finset.sum_smul, sum_softmaxWeight_eq_one scale q k i, one_smul]

/-- For `scale = √d`, `vanillaAttention (Real.sqrt d)` on `Fin n` tokens coincides with
`NeuralNetwork.scaledDotProductAttention` under the full all-to-all mask
`NeuralNetwork.fullMask n n`. -/
theorem vanillaAttention_eq_scaledDotProductAttention (n d : ℕ)
    (q k v : Fin n → Fin d → ℝ) (i : Fin n) :
    vanillaAttention (Real.sqrt (d : ℝ)) q k v i =
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask n n) q k v i := by
  ext a
  rw [NeuralNetwork.scaledDotProductAttention_apply]
  have hmask : NeuralNetwork.fullMask n n i = Finset.univ := rfl
  rw [hmask]
  simp only [vanillaAttention, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (Finset.mem_univ j), Finset.softmax_apply]
  rfl

end VanillaAttention

section HierarchicalAttentionAlgorithm

/-- Level-`(l + 1)` token feature field `ℐ^{(l + 1)} → ℝ^{𝒞^{(l + 1)}}`. -/
abbrev LevelField (cfg : HierarchyConfig) (l : Fin (cfg.depthPred + 1)) : Type :=
  cfg.LevelIndex l → Fin (cfg.channels l) → ℝ

/-- Flattened `(token, channel)` index type `ℐ^{(l + 1)} × Fin 𝒞^{(l + 1)}` at level `l`. -/
abbrev FlatIndex (cfg : HierarchyConfig) (l : Fin (cfg.depthPred + 1)) : Type :=
  cfg.LevelIndex l × Fin (cfg.channels l)

/-- Flatten a levelwise token field `ℐ^{(l + 1)} → ℝ^{𝒞^{(l + 1)}}` into a single vector indexed
by `FlatIndex cfg l`. -/
def flattenField {cfg : HierarchyConfig} {l : Fin (cfg.depthPred + 1)}
    (v : LevelField cfg l) : FlatIndex cfg l → ℝ :=
  Function.uncurry v

/-- Unflatten a vector on `FlatIndex cfg l` back into a levelwise token field. -/
def unflattenField {cfg : HierarchyConfig} {l : Fin (cfg.depthPred + 1)}
    (w : FlatIndex cfg l → ℝ) : LevelField cfg l :=
  Function.curry w

/-- Level index `⟨m, _⟩ : Fin (cfg.depthPred + 1)` for `m ≤ cfg.depthPred`. -/
def levelFin (cfg : HierarchyConfig) (m : ℕ) (hm : m ≤ cfg.depthPred) :
    Fin (cfg.depthPred + 1) :=
  ⟨m, Nat.lt_succ_of_le hm⟩

/-- Transition index `⟨k, hk⟩ : Fin cfg.depthPred` for `k < cfg.depthPred`. -/
def stepFin (cfg : HierarchyConfig) (k : ℕ) (hk : k < cfg.depthPred) : Fin cfg.depthPred :=
  ⟨k, hk⟩

/-- Transport a levelwise token field along an equality of level indices. -/
def castLevelField {cfg : HierarchyConfig} {l₁ l₂ : Fin (cfg.depthPred + 1)}
    (h : l₁ = l₂) (u : LevelField cfg l₁) : LevelField cfg l₂ :=
  h ▸ u

@[simp]
theorem castLevelField_rfl {cfg : HierarchyConfig} {l : Fin (cfg.depthPred + 1)}
    (h : l = l) (u : LevelField cfg l) :
    castLevelField h u = u :=
  rfl

@[simp]
theorem castLevelField_trans {cfg : HierarchyConfig} {l₁ l₂ l₃ : Fin (cfg.depthPred + 1)}
    (h₁ : l₁ = l₂) (h₂ : l₂ = l₃) (u : LevelField cfg l₁) :
    castLevelField h₂ (castLevelField h₁ u) = castLevelField (h₁.trans h₂) u := by
  subst h₁ h₂
  rfl

/-- **Algorithm 1, Step 0 (`v2_jcp.tex` line 424)**: compute finest-level queries
`q_i^{(r)} = W^Q f_i^{(r)}`. -/
def step0Queries (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (f : LevelField cfg cfg.finestLevel) : LevelField cfg cfg.finestLevel :=
  fun i ↦ weights.wQ *ᵥ f i

/-- **Algorithm 1, Step 0 (`v2_jcp.tex` line 424)**: compute finest-level keys
`k_i^{(r)} = W^K f_i^{(r)}`. -/
def step0Keys (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (f : LevelField cfg cfg.finestLevel) : LevelField cfg cfg.finestLevel :=
  fun i ↦ weights.wK *ᵥ f i

/-- **Algorithm 1, Step 0 (`v2_jcp.tex` line 424)**: compute finest-level values
`v_i^{(r)} = W^V f_i^{(r)}`. -/
def step0Values (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (f : LevelField cfg cfg.finestLevel) : LevelField cfg cfg.finestLevel :=
  fun i ↦ weights.wV *ᵥ f i

/-- Single-level linear **reduce** operator (`v2_jcp.tex` Section 2.3.1, line 394):
`u_i^{(m)} = ∑_{s = 0}^{b - 1} R_s^{(m)} u_{(i, s)}^{(m + 1)}`. -/
def reduceLevel (cfg : HierarchyConfig) (t : Fin cfg.depthPred)
    (R : Fin cfg.branching → Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (u : LevelField cfg t.succ) : LevelField cfg t.castSucc :=
  fun i ↦ ∑ s : Fin cfg.branching, R s *ᵥ u (childIndex i s)

/-- Congruence of `reduceLevel` along an equality of transition indices. -/
theorem reduceLevel_congr (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (t₁ t₂ : Fin cfg.depthPred) (ht : t₁ = t₂)
    (u₁ : LevelField cfg t₁.succ) (u₂ : LevelField cfg t₂.succ)
    (hu : castLevelField (congrArg Fin.succ ht) u₁ = u₂) :
    castLevelField (congrArg Fin.castSucc ht) (reduceLevel cfg t₁ (R t₁) u₁) =
      reduceLevel cfg t₂ (R t₂) u₂ := by
  subst ht
  exact congrArg (reduceLevel cfg t₁ (R t₁)) hu

/-- Recursive downward token reduction starting from the finest level `r` and descending `d`
levels (`d ≤ cfg.depthPred`). -/
def reduceFromFinest (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) :
    ∀ d : ℕ, (hd : d ≤ cfg.depthPred) →
      LevelField cfg (levelFin cfg (cfg.depthPred - d) (by omega))
  | 0, _ => uR
  | d + 1, hd =>
      let hk : cfg.depthPred - (d + 1) < cfg.depthPred := by omega
      let hlvl : levelFin cfg (cfg.depthPred - d) (by omega) =
          (stepFin cfg (cfg.depthPred - (d + 1)) hk).succ := by
        ext
        dsimp [levelFin, stepFin]
        omega
      reduceLevel cfg (stepFin cfg (cfg.depthPred - (d + 1)) hk)
        (R (stepFin cfg (cfg.depthPred - (d + 1)) hk))
        (castLevelField hlvl (reduceFromFinest cfg R uR d (by omega)))

/-- Base-case reduction lemma for `reduceFromFinest` when `d = 0`. -/
theorem reduceFromFinest_zero (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) (d : ℕ) (hd0 : d = 0) (hd : d ≤ cfg.depthPred) :
    castLevelField (by ext; dsimp [levelFin, HierarchyConfig.finestLevel_def]; omega)
      (reduceFromFinest cfg R uR d hd) = uR := by
  subst hd0
  rfl

/-- Step reduction lemma for `reduceFromFinest` at `d + 1` where `d = cfg.depthPred - (k + 1)`. -/
theorem reduceFromFinest_succ_eq (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) (d k : ℕ)
    (hk : k < cfg.depthPred) (hdk : d = cfg.depthPred - (k + 1))
    (hd1 : d + 1 ≤ cfg.depthPred) :
    castLevelField (by ext; dsimp [levelFin, stepFin]; omega)
      (reduceFromFinest cfg R uR (d + 1) hd1) =
    reduceLevel cfg (stepFin cfg k hk) (R (stepFin cfg k hk))
      (castLevelField (by ext; dsimp [levelFin, stepFin]; omega)
        (reduceFromFinest cfg R uR d (Nat.le_of_succ_le hd1))) := by
  have ht : stepFin cfg (cfg.depthPred - (d + 1)) (by omega) = stepFin cfg k hk := by
    ext
    dsimp [stepFin]
    omega
  have hcast :
      castLevelField (by ext; dsimp [levelFin, stepFin]; omega)
        (reduceFromFinest cfg R uR (d + 1) hd1) =
      castLevelField (congrArg Fin.castSucc ht)
        (reduceLevel cfg (stepFin cfg (cfg.depthPred - (d + 1)) (by omega))
          (R (stepFin cfg (cfg.depthPred - (d + 1)) (by omega)))
          (castLevelField (by ext; dsimp [levelFin, stepFin]; omega)
            (reduceFromFinest cfg R uR d (by omega)))) :=
    rfl
  rw [hcast]
  refine reduceLevel_congr cfg R _ _ ht _ _ ?_
  exact castLevelField_trans _ _ _

/-- **Algorithm 1, Step 1 (`v2_jcp.tex` line 425)**: recursively compute coarse-level tokens
`u^{(m)}` for `m = r - 1, ..., 1` from finest-level tokens `u^{(r)}`. -/
def reduceAllLevels (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) (l : Fin (cfg.depthPred + 1)) :
    LevelField cfg l :=
  castLevelField (by ext; dsimp [levelFin]; omega)
    (reduceFromFinest cfg R uR (cfg.depthPred - l.val) (by omega))

/-- At the finest level `cfg.finestLevel`, `reduceAllLevels` returns `uR` unchanged. -/
theorem reduceAllLevels_finest (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) :
    reduceAllLevels cfg R uR cfg.finestLevel = uR := by
  unfold reduceAllLevels
  exact reduceFromFinest_zero cfg R uR (cfg.depthPred - cfg.finestLevel.val)
    (by rw [HierarchyConfig.finestLevel_def]; simp) (by omega)

private lemma castLevelField_reduceFromFinest_eq (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (hd₁ : d₁ ≤ cfg.depthPred) (hd₂ : d₂ ≤ cfg.depthPred)
    (l : Fin (cfg.depthPred + 1))
    (hl₁ : levelFin cfg (cfg.depthPred - d₁) (by omega) = l)
    (hl₂ : levelFin cfg (cfg.depthPred - d₂) (by omega) = l) :
    castLevelField hl₁ (reduceFromFinest cfg R uR d₁ hd₁) =
      castLevelField hl₂ (reduceFromFinest cfg R uR d₂ hd₂) := by
  subst hd
  rfl

/-- One downward reduce step of `reduceAllLevels` from level `k + 1` to level `k`. -/
theorem reduceAllLevels_step (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) (k : ℕ) (hk : k < cfg.depthPred) :
    reduceAllLevels cfg R uR (levelFin cfg k (Nat.le_of_lt hk)) =
      reduceLevel cfg (stepFin cfg k hk) (R (stepFin cfg k hk))
        (reduceAllLevels cfg R uR (levelFin cfg (k + 1) hk)) := by
  set d := cfg.depthPred - (k + 1)
  have hd_eq : cfg.depthPred - (levelFin cfg k (Nat.le_of_lt hk)).val = d + 1 := by
    dsimp [d, levelFin]
    omega
  have hd1_eq : cfg.depthPred - (levelFin cfg (k + 1) hk).val = d := by
    dsimp [d, levelFin]
  have h1 :
      reduceAllLevels cfg R uR (levelFin cfg k (Nat.le_of_lt hk)) =
        castLevelField (by ext; dsimp [levelFin, stepFin]; omega)
          (reduceFromFinest cfg R uR (d + 1) (by omega)) :=
    castLevelField_reduceFromFinest_eq cfg R uR hd_eq _ _ _ _ _
  have h2 :
      reduceAllLevels cfg R uR (levelFin cfg (k + 1) hk) =
        castLevelField (by ext; dsimp [levelFin, stepFin]; omega)
          (reduceFromFinest cfg R uR d (by omega)) :=
    castLevelField_reduceFromFinest_eq cfg R uR hd1_eq _ _ _ _ _
  rw [h1, h2]
  exact reduceFromFinest_succ_eq cfg R uR d k hk rfl (by omega)

/-- **Algorithm 1, Step 2 (`v2_jcp.tex` Equation `(4)` / `eqn:atten_loc_m`, line 402)**:
level-`l` windowed local attention
`h_i^{(m)} = ∑_{j ∈ 𝒩^{(m)}(i) ∪ {i}} 𝒢(q_i^{(m)}, k_j^{(m)}) v_j^{(m)}`. -/
noncomputable def localAttentionLevel (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (l : Fin (cfg.depthPred + 1)) (q k v : LevelField cfg l) : LevelField cfg l :=
  fun i ↦ ∑ j ∈ cfg.neighbors l i ∪ {i},
    scaledDotPotential (weights.scale l) (q i) (k j) • v j

/-- Single-level linear **decompose** operator (`v2_jcp.tex` Section 2.3.3, line 413):
`h̃_{(i, s)}^{(m + 1)} = D_s^{(m), ⊤} h_i^{(m)}`. -/
def decomposeLevel (cfg : HierarchyConfig) (t : Fin cfg.depthPred)
    (D : Fin cfg.branching → Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (h : LevelField cfg t.castSucc) : LevelField cfg t.succ :=
  fun j ↦ (D (childSlot j))ᵀ *ᵥ h (parentIndex j)

/-- Recursive upward decompose-and-mix accumulation from coarsest level `0` up to level `k`
(`k ≤ cfg.depthPred`). -/
def decomposeMixUpTo (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (hLoc : ∀ l : Fin (cfg.depthPred + 1), LevelField cfg l) :
    ∀ k : ℕ, (hk : k ≤ cfg.depthPred) → LevelField cfg (levelFin cfg k hk)
  | 0, hk => hLoc (levelFin cfg 0 hk)
  | k + 1, hk =>
      (show LevelField cfg (stepFin cfg k hk).succ from hLoc (levelFin cfg (k + 1) hk)) +
        decomposeLevel cfg (stepFin cfg k hk) (weights.decompose (stepFin cfg k hk))
          (decomposeMixUpTo cfg weights hLoc k (Nat.le_of_succ_le hk))

/-- **Algorithm 1, Step 3 (`v2_jcp.tex` line 427)**: upward coarse-to-fine decompose & mix
accumulation `h^{(m + 1)} += D^{(m)}(h^{(m)})` from `m = 1` to `r - 1`. -/
def decomposeMixAllLevels (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (hLoc : ∀ l : Fin (cfg.depthPred + 1), LevelField cfg l)
    (l : Fin (cfg.depthPred + 1)) : LevelField cfg l :=
  decomposeMixUpTo cfg weights hLoc l.val (Nat.lt_succ_iff.mp l.isLt)

/-- At the coarsest level `0`, `decomposeMixAllLevels` equals the coarsest local attention
output `hLoc 0`. -/
theorem decomposeMixAllLevels_coarsest (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (hLoc : ∀ l : Fin (cfg.depthPred + 1), LevelField cfg l) :
    decomposeMixAllLevels cfg weights hLoc cfg.coarsestLevel = hLoc cfg.coarsestLevel :=
  rfl

/-- One upward decompose & mix step of `decomposeMixAllLevels` from level `k` to `k + 1`. -/
theorem decomposeMixAllLevels_step (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (hLoc : ∀ l : Fin (cfg.depthPred + 1), LevelField cfg l)
    (k : ℕ) (hk : k < cfg.depthPred) :
    decomposeMixAllLevels cfg weights hLoc (levelFin cfg (k + 1) hk) =
      hLoc (levelFin cfg (k + 1) hk) +
        (show LevelField cfg (levelFin cfg (k + 1) hk) from
          decomposeLevel cfg (stepFin cfg k hk) (weights.decompose (stepFin cfg k hk))
            (decomposeMixAllLevels cfg weights hLoc (levelFin cfg k (Nat.le_of_lt hk)))) :=
  rfl

/-- **Algorithm 1 (`v2_jcp.tex` lines 419--430)**: complete single HANO V-cycle given finest-level
queries `qR`, keys `kR`, and values `vR`. -/
noncomputable def vCycleFromQKV (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (qR kR vR : LevelField cfg cfg.finestLevel) : LevelField cfg cfg.finestLevel :=
  let q := reduceAllLevels cfg weights.reduceQ qR
  let k := reduceAllLevels cfg weights.reduceK kR
  let v := reduceAllLevels cfg weights.reduceV vR
  let hLoc := fun l ↦ localAttentionLevel cfg weights l (q l) (k l) (v l)
  decomposeMixAllLevels cfg weights hLoc cfg.finestLevel

/-- **Algorithm 1 (`v2_jcp.tex` lines 419--430)**: complete single HANO V-cycle mapping input
finest-level features `f^{(r)}` (via Step 0 `W^Q, W^K, W^V` projections) to output features
`h^{(r)}`. -/
noncomputable def vCycleOutput (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (f : LevelField cfg cfg.finestLevel) : LevelField cfg cfg.finestLevel :=
  vCycleFromQKV cfg weights (step0Queries cfg weights f) (step0Keys cfg weights f)
    (step0Values cfg weights f)

/-- `k`-cycle HANO iteration (`v2_jcp.tex` Section 2.4, line 649 & Table 1: repeating `k`
V-cycles sequentially, with optional inter-cycle normalization `normLayer`). -/
noncomputable def iteratedVCycle (cfg : HierarchyConfig)
    (cycleWeights : ℕ → HanoWeights cfg)
    (normLayer : LevelField cfg cfg.finestLevel → LevelField cfg cfg.finestLevel) :
    ℕ → LevelField cfg cfg.finestLevel → LevelField cfg cfg.finestLevel
  | 0, f => f
  | k + 1, f =>
      let prev := iteratedVCycle cfg cycleWeights normLayer k f
      normLayer (vCycleOutput cfg (cycleWeights k) prev)

/-- Multi-cycle HANO iteration equipped with token-wise `NeuralNetwork.layerNorm` (`v2_jcp.tex`
Section 2.4, line 649 & Table 1: `LayerNorm position: after attention`). -/
noncomputable def iteratedVCycleLayerNorm (cfg : HierarchyConfig)
    (cycleWeights : ℕ → HanoWeights cfg) (eps : ℝ)
    (γ β : Fin (cfg.channels cfg.finestLevel) → ℝ) :
    ℕ → LevelField cfg cfg.finestLevel → LevelField cfg cfg.finestLevel :=
  iteratedVCycle cfg cycleWeights (fun g i ↦ NeuralNetwork.layerNorm eps γ β (g i))

/-- After `k + 1` HANO V-cycles with unit-gain zero-bias `NeuralNetwork.layerNorm`, each
finest-level token feature vector has Euclidean `ℓ²` norm bounded by `√𝒞^{(r)}`. -/
theorem norm_toLp_iteratedVCycleLayerNorm_unit_le (cfg : HierarchyConfig)
    (cycleWeights : ℕ → HanoWeights cfg) {eps : ℝ} (heps : 0 < eps)
    (k : ℕ) (f : LevelField cfg cfg.finestLevel) (i : cfg.LevelIndex cfg.finestLevel) :
    ‖WithLp.toLp 2 (iteratedVCycleLayerNorm cfg cycleWeights eps 1 0 (k + 1) f i)‖ ≤
      Real.sqrt (cfg.channels cfg.finestLevel) :=
  NeuralNetwork.norm_toLp_layerNorm_unit_le heps _

/-- Concrete non-degenerate HANO evaluation on the paper's default 5-level `32`-channel `3 × 3`
window quadtree architecture (`paperDefaultHanoConfig`) with `uniformAveragingWeights`. -/
noncomputable def paperDefaultHanoEval
    (f : LevelField paperDefaultHanoConfig paperDefaultHanoConfig.finestLevel) :
    LevelField paperDefaultHanoConfig paperDefaultHanoConfig.finestLevel :=
  vCycleOutput paperDefaultHanoConfig
    (uniformAveragingWeights 4 4 (by decide) 32
      (fun l i ↦ quadtreeWindowNeighbors (l.val + 1) 1 i)) f

end HierarchicalAttentionAlgorithm

section H2MatrixDecomposition

/-- Block-diagonal finest-level projection matrix `diag(W, ..., W)` (`v2_jcp.tex` lines
464--471). -/
def step0BlockMatrix (cfg : HierarchyConfig)
    (W : Matrix (Fin (cfg.channels cfg.finestLevel)) (Fin (cfg.channels cfg.finestLevel)) ℝ) :
    Matrix (FlatIndex cfg cfg.finestLevel) (FlatIndex cfg cfg.finestLevel) ℝ :=
  fun p₁ p₂ ↦ if p₁.1 = p₂.1 then W p₁.2 p₂.2 else 0

/-- `step0Queries` is represented in flattened coordinates by `step0BlockMatrix cfg weights.wQ`. -/
theorem flattenField_step0Queries (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (f : LevelField cfg cfg.finestLevel) :
    flattenField (step0Queries cfg weights f) =
      step0BlockMatrix cfg weights.wQ *ᵥ flattenField f := by
  ext ⟨i, c⟩
  simp only [flattenField, Function.uncurry_apply_pair, step0Queries, Matrix.mulVec, dotProduct,
    step0BlockMatrix, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    simp [Ne.symm hne]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- Block-bidiagonal **reduce** transfer matrix `R̃^{(m)}` (`v2_jcp.tex` Section 2.3.4,
lines 494--509). -/
def reduceMatrix (cfg : HierarchyConfig) (t : Fin cfg.depthPred)
    (R : Fin cfg.branching → Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ) :
    Matrix (FlatIndex cfg t.castSucc) (FlatIndex cfg t.succ) ℝ :=
  fun p₁ p₂ ↦ if parentIndex p₂.1 = p₁.1 then R (childSlot p₂.1) p₁.2 p₂.2 else 0

/-- Multiplying by `reduceMatrix cfg t R` computes the single-level reduce operation
`reduceLevel cfg t R`. -/
theorem flattenField_reduceLevel (cfg : HierarchyConfig) (t : Fin cfg.depthPred)
    (R : Fin cfg.branching → Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (u : LevelField cfg t.succ) :
    flattenField (reduceLevel cfg t R u) = reduceMatrix cfg t R *ᵥ flattenField u := by
  ext ⟨i, c⟩
  simp only [flattenField, Function.uncurry_apply_pair, reduceLevel, Finset.sum_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrhs :
      (∑ i' : cfg.LevelIndex t.castSucc,
        ∑ j ∈ childSet i', ∑ y : Fin (cfg.channels t.succ),
          reduceMatrix cfg t R (i, c) (j, y) * u j y) =
      ∑ x : cfg.LevelIndex t.succ, ∑ y : Fin (cfg.channels t.succ),
        reduceMatrix cfg t R (i, c) (x, y) * u x y :=
    sum_childSet (fun x ↦ ∑ y : Fin (cfg.channels t.succ),
      reduceMatrix cfg t R (i, c) (x, y) * u x y)
  refine .trans ?_ hrhs
  symm
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [mem_childSet_iff] at hj
    simp [reduceMatrix, hj, hne]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem
  · rw [sum_childSet_eq_sum_fin]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    simp [reduceMatrix]

/-- Block-bidiagonal **decompose** transfer matrix `D̃^{(m)}` (`v2_jcp.tex` Section 2.3.4,
lines 562--577). -/
def decomposeMatrix (cfg : HierarchyConfig) (t : Fin cfg.depthPred)
    (D : Fin cfg.branching → Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ) :
    Matrix (FlatIndex cfg t.castSucc) (FlatIndex cfg t.succ) ℝ :=
  reduceMatrix cfg t D

/-- Multiplying by `(decomposeMatrix cfg t D)ᵀ` computes the single-level decompose operation
`decomposeLevel cfg t D`. -/
theorem flattenField_decomposeLevel (cfg : HierarchyConfig) (t : Fin cfg.depthPred)
    (D : Fin cfg.branching → Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (h : LevelField cfg t.castSucc) :
    flattenField (decomposeLevel cfg t D h) =
      (decomposeMatrix cfg t D)ᵀ *ᵥ flattenField h := by
  ext ⟨j, c⟩
  simp only [flattenField, Function.uncurry_apply_pair, decomposeLevel, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, decomposeMatrix, reduceMatrix, Fintype.sum_prod_type]
  symm
  refine (Finset.sum_eq_single (parentIndex j) ?_ ?_).trans ?_
  · intro i' _ hne
    simp [Ne.symm hne]
  · intro hmem
    exact absurd (Finset.mem_univ (parentIndex j)) hmem
  · simp

/-- Scalar token-by-token local attention matrix at level `l` (`v2_jcp.tex` line 550):
entry `(i, j)` is `𝒢(q_i^{(l)}, k_j^{(l)})` when `j ∈ 𝒩^{(l)}(i) ∪ {i}` and `0` otherwise. -/
noncomputable def localAttnScalarMatrix (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (l : Fin (cfg.depthPred + 1)) (q k : LevelField cfg l) :
    Matrix (cfg.LevelIndex l) (cfg.LevelIndex l) ℝ :=
  fun i j ↦ if j ∈ cfg.neighbors l i ∪ {i} then
    scaledDotPotential (weights.scale l) (q i) (k j)
  else 0

/-- At the coarsest `2 × 2` quadtree level (`coarsestLevel = 0`) with `3 × 3` windows (`rad = 1`),
`localAttnScalarMatrix` is strictly positive for every pair `(i₁, i₂)` of coarsest tokens
(`v2_jcp.tex` Section 2.4, line 687 & Figure 2: global coarse-level interaction). -/
theorem localAttnScalarMatrix_coarsest_pos (depthPred : ℕ)
    (channels : Fin (depthPred + 1) → ℕ)
    (weights : HanoWeights (paperQuadtreeConfig depthPred 1 channels))
    (q k : LevelField (paperQuadtreeConfig depthPred 1 channels)
      (paperQuadtreeConfig depthPred 1 channels).coarsestLevel)
    (i₁ i₂ : (paperQuadtreeConfig depthPred 1 channels).LevelIndex
      (paperQuadtreeConfig depthPred 1 channels).coarsestLevel) :
    0 < localAttnScalarMatrix (paperQuadtreeConfig depthPred 1 channels) weights
      (paperQuadtreeConfig depthPred 1 channels).coarsestLevel q k i₁ i₂ := by
  have huniv :
      (paperQuadtreeConfig depthPred 1 channels).neighbors
          (paperQuadtreeConfig depthPred 1 channels).coarsestLevel i₁ ∪ {i₁} =
        Finset.univ :=
    quadtreeWindowNeighbors_union_self_one i₁
  simp only [localAttnScalarMatrix, huniv, Finset.mem_univ, ↓reduceIte]
  exact scaledDotPotential_pos _ _ _

/-- Channel-expanded level-`l` local attention matrix `G_loc^{(l)}` (`v2_jcp.tex` line 581). -/
noncomputable def localAttnMatrix (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (l : Fin (cfg.depthPred + 1)) (q k : LevelField cfg l) :
    Matrix (FlatIndex cfg l) (FlatIndex cfg l) ℝ :=
  fun p₁ p₂ ↦ if p₁.2 = p₂.2 then localAttnScalarMatrix cfg weights l q k p₁.1 p₂.1 else 0

/-- Multiplying by `localAttnMatrix cfg weights l q k` computes `localAttentionLevel`. -/
theorem flattenField_localAttentionLevel (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (l : Fin (cfg.depthPred + 1)) (q k v : LevelField cfg l) :
    flattenField (localAttentionLevel cfg weights l q k v) =
      localAttnMatrix cfg weights l q k *ᵥ flattenField v := by
  ext ⟨i, c⟩
  simp only [flattenField, Function.uncurry_apply_pair, localAttentionLevel, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner (j : cfg.LevelIndex l) :
      (∑ c' : Fin (cfg.channels l),
        localAttnMatrix cfg weights l q k (i, c) (j, c') * v j c') =
      if j ∈ cfg.neighbors l i ∪ {i} then
        scaledDotPotential (weights.scale l) (q i) (k j) * v j c
      else 0 := by
    rw [Finset.sum_eq_single c]
    · simp [localAttnMatrix, localAttnScalarMatrix]
    · intro c' _ hne
      simp [localAttnMatrix, Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_univ c) hmem
  simp_rw [hinner, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

/-- Equality between `levelFin cfg (k + 1) hk` and `(stepFin cfg k hk).succ`. -/
theorem levelFin_succ_eq_stepFin_succ (cfg : HierarchyConfig) (k : ℕ)
    (hk : k < cfg.depthPred) :
    levelFin cfg (k + 1) hk = (stepFin cfg k hk).succ := by
  ext; dsimp [levelFin, stepFin]

/-- Equality between `levelFin cfg k (Nat.le_of_lt hk)` and `(stepFin cfg k hk).castSucc`. -/
theorem levelFin_eq_stepFin_castSucc (cfg : HierarchyConfig) (k : ℕ)
    (hk : k < cfg.depthPred) :
    levelFin cfg k (Nat.le_of_lt hk) = (stepFin cfg k hk).castSucc := by
  ext; dsimp [levelFin, stepFin]

/-- Transport a flattened level-to-level matrix along equalities of level indices. -/
def castLevelMatrix {cfg : HierarchyConfig} {l₁ l₂ l₁' l₂' : Fin (cfg.depthPred + 1)}
    (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (M : Matrix (FlatIndex cfg l₁) (FlatIndex cfg l₂) ℝ) :
    Matrix (FlatIndex cfg l₁') (FlatIndex cfg l₂') ℝ :=
  h₁ ▸ h₂ ▸ M

private lemma castLevelMatrix_mulVec_flattenField (cfg : HierarchyConfig)
    {l₁ l₂ l₁' l₂' : Fin (cfg.depthPred + 1)} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (M : Matrix (FlatIndex cfg l₁) (FlatIndex cfg l₂) ℝ)
    (u : LevelField cfg l₂') :
    castLevelMatrix h₁ h₂ M *ᵥ flattenField u =
      flattenField (castLevelField h₁
        (unflattenField (M *ᵥ flattenField (castLevelField h₂.symm u)))) := by
  subst h₁ h₂
  rfl

/-- Composed multi-level downward reduce matrix `R̃^{(m)} ⋯ R̃^{(k - 1)}` mapping level
`k` tokens to level `m` tokens (`m ≤ k ≤ r`, `v2_jcp.tex` Equation `(5)`). -/
def downTransferAux (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m : ℕ) : ∀ k : ℕ, (hmk : m ≤ k) → (hk : k ≤ cfg.depthPred) →
      Matrix (FlatIndex cfg (levelFin cfg m (Nat.le_trans hmk hk)))
        (FlatIndex cfg (levelFin cfg k hk)) ℝ
  | 0, hmk, hk =>
      have hm0 : levelFin cfg m (Nat.le_trans hmk hk) = levelFin cfg 0 hk := by
        ext; dsimp [levelFin]; omega
      hm0 ▸ (1 : Matrix (FlatIndex cfg (levelFin cfg 0 hk))
        (FlatIndex cfg (levelFin cfg 0 hk)) ℝ)
  | k + 1, hmk, hk =>
      if h : m = k + 1 then
        have hmeq : levelFin cfg m (Nat.le_trans hmk hk) = levelFin cfg (k + 1) hk := by
          ext; dsimp [levelFin]; exact h
        hmeq ▸ (1 : Matrix (FlatIndex cfg (levelFin cfg (k + 1) hk))
          (FlatIndex cfg (levelFin cfg (k + 1) hk)) ℝ)
      else
        have hmk' : m ≤ k := by omega
        have hk' : k ≤ cfg.depthPred := Nat.le_of_succ_le hk
        have hk_lt : k < cfg.depthPred := by omega
        downTransferAux cfg R m k hmk' hk' *
          castLevelMatrix (levelFin_eq_stepFin_castSucc cfg k hk_lt).symm
            (levelFin_succ_eq_stepFin_succ cfg k hk_lt).symm
            (reduceMatrix cfg (stepFin cfg k hk_lt) (R (stepFin cfg k hk_lt)))

/-- Diagonal identity property of `downTransferAux` when `m = k`. -/
theorem downTransferAux_refl (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m : ℕ) (hm : m ≤ cfg.depthPred) :
    downTransferAux cfg R m m le_rfl hm = 1 := by
  cases m with
  | zero => rfl
  | succ k =>
      unfold downTransferAux
      exact dite_eq_left rfl

/-- One-step factorization of `downTransferAux` from `k + 1` to `m` (`m ≤ k`). -/
theorem downTransferAux_step (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m k : ℕ) (hmk : m ≤ k) (hk : k + 1 ≤ cfg.depthPred) :
    downTransferAux cfg R m (k + 1) (Nat.le_succ_of_le hmk) hk =
      downTransferAux cfg R m k hmk (Nat.le_of_succ_le hk) *
        castLevelMatrix (levelFin_eq_stepFin_castSucc cfg k (by omega)).symm
          (levelFin_succ_eq_stepFin_succ cfg k (by omega)).symm
          (reduceMatrix cfg (stepFin cfg k (by omega)) (R (stepFin cfg k (by omega)))) := by
  conv_lhs => unfold downTransferAux
  exact dite_eq_right (by omega : m ≠ k + 1)

/-- Composed multi-level upward decompose matrix `D̃^{(k - 1), ⊤} ⋯ D̃^{(m), ⊤}` mapping level
`m` tokens to level `k` tokens (`m ≤ k ≤ r`, `v2_jcp.tex` Section 2.3.4, lines 561--586). -/
def upTransferAux (cfg : HierarchyConfig)
    (D : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m : ℕ) : ∀ k : ℕ, (hmk : m ≤ k) → (hk : k ≤ cfg.depthPred) →
      Matrix (FlatIndex cfg (levelFin cfg k hk))
        (FlatIndex cfg (levelFin cfg m (Nat.le_trans hmk hk))) ℝ
  | 0, hmk, hk =>
      have hm0 : levelFin cfg m (Nat.le_trans hmk hk) = levelFin cfg 0 hk := by
        ext; dsimp [levelFin]; omega
      hm0 ▸ (1 : Matrix (FlatIndex cfg (levelFin cfg 0 hk))
        (FlatIndex cfg (levelFin cfg 0 hk)) ℝ)
  | k + 1, hmk, hk =>
      if h : m = k + 1 then
        have hmeq : levelFin cfg m (Nat.le_trans hmk hk) = levelFin cfg (k + 1) hk := by
          ext; dsimp [levelFin]; exact h
        hmeq ▸ (1 : Matrix (FlatIndex cfg (levelFin cfg (k + 1) hk))
          (FlatIndex cfg (levelFin cfg (k + 1) hk)) ℝ)
      else
        have hmk' : m ≤ k := by omega
        have hk' : k ≤ cfg.depthPred := Nat.le_of_succ_le hk
        have hk_lt : k < cfg.depthPred := by omega
        castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k hk_lt).symm
            (levelFin_eq_stepFin_castSucc cfg k hk_lt).symm
            (decomposeMatrix cfg (stepFin cfg k hk_lt) (D (stepFin cfg k hk_lt)))ᵀ *
          upTransferAux cfg D m k hmk' hk'

/-- Diagonal identity property of `upTransferAux` when `m = k`. -/
theorem upTransferAux_refl (cfg : HierarchyConfig)
    (D : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m : ℕ) (hm : m ≤ cfg.depthPred) :
    upTransferAux cfg D m m le_rfl hm = 1 := by
  cases m with
  | zero => rfl
  | succ k =>
      conv_lhs => unfold upTransferAux
      exact dite_eq_left rfl

/-- One-step factorization of `upTransferAux` from `m` to `k + 1` (`m ≤ k`). -/
theorem upTransferAux_step (cfg : HierarchyConfig)
    (D : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m k : ℕ) (hmk : m ≤ k) (hk : k + 1 ≤ cfg.depthPred) :
    upTransferAux cfg D m (k + 1) (Nat.le_succ_of_le hmk) hk =
      castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k (by omega)).symm
          (levelFin_eq_stepFin_castSucc cfg k (by omega)).symm
          (decomposeMatrix cfg (stepFin cfg k (by omega)) (D (stepFin cfg k (by omega))))ᵀ *
        upTransferAux cfg D m k hmk (Nat.le_of_succ_le hk) := by
  conv_lhs => unfold upTransferAux
  exact dite_eq_right (by omega : m ≠ k + 1)

/-- Full downward transfer matrix `R̃^{(l)} ⋯ R̃^{(r - 1)}` from the finest level `r` to
level `l`. -/
def downTransfer (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (l : Fin (cfg.depthPred + 1)) :
    Matrix (FlatIndex cfg l) (FlatIndex cfg cfg.finestLevel) ℝ :=
  downTransferAux cfg R l.val cfg.depthPred (Nat.lt_succ_iff.mp l.isLt) le_rfl

/-- Full upward transfer matrix `D̃^{(r - 1), ⊤} ⋯ D̃^{(l), ⊤}` from level `l` to the finest
level `r`. -/
def upTransfer (cfg : HierarchyConfig)
    (D : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (l : Fin (cfg.depthPred + 1)) :
    Matrix (FlatIndex cfg cfg.finestLevel) (FlatIndex cfg l) ℝ :=
  upTransferAux cfg D l.val cfg.depthPred (Nat.lt_succ_iff.mp l.isLt) le_rfl

private lemma reduceMatrix_mulVec_flatten_reduceAllLevels (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) (k : ℕ) (hk : k < cfg.depthPred) :
    castLevelMatrix (levelFin_eq_stepFin_castSucc cfg k hk).symm
        (levelFin_succ_eq_stepFin_succ cfg k hk).symm
        (reduceMatrix cfg (stepFin cfg k hk) (R (stepFin cfg k hk))) *ᵥ
      flattenField (reduceAllLevels cfg R uR (levelFin cfg (k + 1) hk)) =
    flattenField (reduceAllLevels cfg R uR (levelFin cfg k (Nat.le_of_lt hk))) := by
  rw [castLevelMatrix_mulVec_flattenField, ← flattenField_reduceLevel]
  exact congrArg flattenField (reduceAllLevels_step cfg R uR k hk).symm

/-- **Nested coarse-token factorization (`v2_jcp.tex` Equation `(5)`, lines 513--539)**:
at every level `l`, `reduceAllLevels cfg R uR l` equals
`downTransfer cfg R l *ᵥ flattenField uR`. -/
theorem flattenField_reduceAllLevels (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (uR : LevelField cfg cfg.finestLevel) (l : Fin (cfg.depthPred + 1)) :
    flattenField (reduceAllLevels cfg R uR l) =
      downTransfer cfg R l *ᵥ flattenField uR := by
  have haux :
      ∀ (k : ℕ) (hmk : l.val ≤ k) (hk : k ≤ cfg.depthPred),
        flattenField (reduceAllLevels cfg R uR (levelFin cfg l.val (Nat.le_trans hmk hk))) =
          downTransferAux cfg R l.val k hmk hk *ᵥ
            flattenField (reduceAllLevels cfg R uR (levelFin cfg k hk)) := by
    intro k hmk hk
    induction k, hmk using Nat.le_induction with
    | base =>
        rw [downTransferAux_refl, Matrix.one_mulVec]
    | succ k hmk ih =>
        rw [downTransferAux_step cfg R l.val k hmk hk, ← Matrix.mulVec_mulVec,
          reduceMatrix_mulVec_flatten_reduceAllLevels]
        exact ih (Nat.le_of_succ_le hk)
  have h := haux cfg.depthPred (Nat.lt_succ_iff.mp l.isLt) le_rfl
  have h' : flattenField (reduceAllLevels cfg R uR l) =
      downTransfer cfg R l *ᵥ flattenField (reduceAllLevels cfg R uR cfg.finestLevel) := h
  rw [reduceAllLevels_finest] at h'
  exact h'

private lemma flattenField_decomposeMixUpTo_succ_apply (cfg : HierarchyConfig)
    (weights : HanoWeights cfg)
    (hLoc : ∀ l : Fin (cfg.depthPred + 1), LevelField cfg l)
    (k : ℕ) (hk : k + 1 ≤ cfg.depthPred)
    (p : FlatIndex cfg (levelFin cfg (k + 1) hk)) :
    flattenField (decomposeMixUpTo cfg weights hLoc (k + 1) hk) p =
      flattenField (hLoc (levelFin cfg (k + 1) hk)) p +
        (castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k hk).symm
          (levelFin_eq_stepFin_castSucc cfg k hk).symm
          (decomposeMatrix cfg (stepFin cfg k hk) (weights.decompose (stepFin cfg k hk)))ᵀ *ᵥ
          flattenField (decomposeMixUpTo cfg weights hLoc k (Nat.le_of_succ_le hk))) p := by
  rw [castLevelMatrix_mulVec_flattenField, ← flattenField_decomposeLevel]
  rfl

private lemma upTransferAux_step_mulVec (cfg : HierarchyConfig)
    (D : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m k : ℕ) (hmk : m ≤ k) (hk : k + 1 ≤ cfg.depthPred)
    (v : FlatIndex cfg (levelFin cfg m (Nat.le_trans (Nat.le_succ_of_le hmk) hk)) → ℝ)
    (p : FlatIndex cfg (levelFin cfg (k + 1) hk)) :
    (upTransferAux cfg D m (k + 1) (Nat.le_succ_of_le hmk) hk *ᵥ v) p =
      ∑ q : FlatIndex cfg (levelFin cfg k (Nat.le_of_succ_le hk)),
        castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k (by omega)).symm
          (levelFin_eq_stepFin_castSucc cfg k (by omega)).symm
          (decomposeMatrix cfg (stepFin cfg k (by omega)) (D (stepFin cfg k (by omega))))ᵀ p q *
          (upTransferAux cfg D m k hmk (Nat.le_of_succ_le hk) *ᵥ v) q := by
  rw [upTransferAux_step cfg D m k hmk hk, ← Matrix.mulVec_mulVec]
  rfl

/-- Flattened expansion of `decomposeMixUpTo` as a sum of upward-transferred local attention
outputs from levels `0` through `k`. -/
theorem flattenField_decomposeMixUpTo (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (hLoc : ∀ l : Fin (cfg.depthPred + 1), LevelField cfg l)
    (k : ℕ) (hk : k ≤ cfg.depthPred) :
    flattenField (decomposeMixUpTo cfg weights hLoc k hk) =
      ∑ m ∈ Finset.range (k + 1),
        if hmk : m ≤ k then
          upTransferAux cfg weights.decompose m k hmk hk *ᵥ
            flattenField (hLoc (levelFin cfg m (Nat.le_trans hmk hk)))
        else 0 := by
  induction k with
  | zero =>
      rw [Finset.sum_range_one, dite_eq_left le_rfl, upTransferAux_refl, Matrix.one_mulVec]
      rfl
  | succ k ih =>
      ext p
      rw [flattenField_decomposeMixUpTo_succ_apply cfg weights hLoc k hk p,
        Finset.sum_apply, Finset.sum_range_succ,
        dite_eq_left le_rfl, upTransferAux_refl, Matrix.one_mulVec, add_comm]
      refine congrArg (· + flattenField (hLoc (levelFin cfg (k + 1) hk)) p) ?_
      have hprefix :
          (∑ m ∈ Finset.range (k + 1),
            (if hmk : m ≤ k + 1 then
              upTransferAux cfg weights.decompose m (k + 1) hmk hk *ᵥ
                flattenField (hLoc (levelFin cfg m (Nat.le_trans hmk hk)))
            else 0) p) =
          ∑ q : FlatIndex cfg (levelFin cfg k (Nat.le_of_succ_le hk)),
            castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k hk).symm
              (levelFin_eq_stepFin_castSucc cfg k hk).symm
              (decomposeMatrix cfg (stepFin cfg k hk) (weights.decompose (stepFin cfg k hk)))ᵀ p q *
              (∑ m ∈ Finset.range (k + 1),
                (if hmk : m ≤ k then
                  upTransferAux cfg weights.decompose m k hmk (Nat.le_of_succ_le hk) *ᵥ
                    flattenField
                      (hLoc (levelFin cfg m (Nat.le_trans hmk (Nat.le_of_succ_le hk))))
                else 0) q) := by
        calc
          (∑ m ∈ Finset.range (k + 1),
              (if hmk : m ≤ k + 1 then
                upTransferAux cfg weights.decompose m (k + 1) hmk hk *ᵥ
                  flattenField (hLoc (levelFin cfg m (Nat.le_trans hmk hk)))
              else 0) p)
            = ∑ m ∈ Finset.range (k + 1),
                ∑ q : FlatIndex cfg (levelFin cfg k (Nat.le_of_succ_le hk)),
                  castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k hk).symm
                    (levelFin_eq_stepFin_castSucc cfg k hk).symm
                    (decomposeMatrix cfg (stepFin cfg k hk)
                      (weights.decompose (stepFin cfg k hk)))ᵀ p q *
                    ((if hmk : m ≤ k then
                      upTransferAux cfg weights.decompose m k hmk (Nat.le_of_succ_le hk) *ᵥ
                        flattenField
                          (hLoc (levelFin cfg m (Nat.le_trans hmk (Nat.le_of_succ_le hk))))
                    else 0) q) := by
                refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
                have hm : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
                have hm1 : m ≤ k + 1 := Nat.le_succ_of_le hm
                rw [dite_eq_left hm1, dite_eq_left hm,
                  upTransferAux_step_mulVec cfg weights.decompose m k hm hk]
          _ = ∑ q : FlatIndex cfg (levelFin cfg k (Nat.le_of_succ_le hk)),
                ∑ m ∈ Finset.range (k + 1),
                  castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k hk).symm
                    (levelFin_eq_stepFin_castSucc cfg k hk).symm
                    (decomposeMatrix cfg (stepFin cfg k hk)
                      (weights.decompose (stepFin cfg k hk)))ᵀ p q *
                    ((if hmk : m ≤ k then
                      upTransferAux cfg weights.decompose m k hmk (Nat.le_of_succ_le hk) *ᵥ
                        flattenField
                          (hLoc (levelFin cfg m (Nat.le_trans hmk (Nat.le_of_succ_le hk))))
                    else 0) q) := Finset.sum_comm
          _ = ∑ q : FlatIndex cfg (levelFin cfg k (Nat.le_of_succ_le hk)),
                castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k hk).symm
                  (levelFin_eq_stepFin_castSucc cfg k hk).symm
                  (decomposeMatrix cfg (stepFin cfg k hk)
                    (weights.decompose (stepFin cfg k hk)))ᵀ p q *
                  (∑ m ∈ Finset.range (k + 1),
                    (if hmk : m ≤ k then
                      upTransferAux cfg weights.decompose m k hmk (Nat.le_of_succ_le hk) *ᵥ
                        flattenField
                          (hLoc (levelFin cfg m (Nat.le_trans hmk (Nat.le_of_succ_le hk))))
                    else 0) q) := by
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                rw [← Finset.mul_sum]
      rw [hprefix]
      have hmul :
          (castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k hk).symm
            (levelFin_eq_stepFin_castSucc cfg k hk).symm
            (decomposeMatrix cfg (stepFin cfg k hk) (weights.decompose (stepFin cfg k hk)))ᵀ *ᵥ
            flattenField (decomposeMixUpTo cfg weights hLoc k (Nat.le_of_succ_le hk))) p =
          ∑ q : FlatIndex cfg (levelFin cfg k (Nat.le_of_succ_le hk)),
            castLevelMatrix (levelFin_succ_eq_stepFin_succ cfg k hk).symm
              (levelFin_eq_stepFin_castSucc cfg k hk).symm
              (decomposeMatrix cfg (stepFin cfg k hk) (weights.decompose (stepFin cfg k hk)))ᵀ p q *
              flattenField (decomposeMixUpTo cfg weights hLoc k (Nat.le_of_succ_le hk)) q :=
        rfl
      rw [hmul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk), Finset.sum_apply]

/-- Level-`l` additive contribution
`D̃^{(r - 1), ⊤} ⋯ D̃^{(l), ⊤} G_loc^{(l)} R̃^{(l)} ⋯ R̃^{(r - 1)}` to the finest-level
hierarchical attention matrix (`v2_jcp.tex` line 581). -/
noncomputable def levelContributionMatrix (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (qR kR : LevelField cfg cfg.finestLevel) (l : Fin (cfg.depthPred + 1)) :
    Matrix (FlatIndex cfg cfg.finestLevel) (FlatIndex cfg cfg.finestLevel) ℝ :=
  let q_l := reduceAllLevels cfg weights.reduceQ qR l
  let k_l := reduceAllLevels cfg weights.reduceK kR l
  upTransfer cfg weights.decompose l * localAttnMatrix cfg weights l q_l k_l *
    downTransfer cfg weights.reduceV l

/-- Full **hierarchical attention matrix** `G_h` (`v2_jcp.tex` Section 2.3.4, Equation `(6)`,
line 602): `G_h = ∑_{l=1}^r D̃^{(r-1),⊤} ⋯ D̃^{(l),⊤} G_loc^{(l)} R̃^{(l)} ⋯ R̃^{(r-1)}`. -/
noncomputable def hierarchicalAttnMatrix (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (qR kR : LevelField cfg cfg.finestLevel) :
    Matrix (FlatIndex cfg cfg.finestLevel) (FlatIndex cfg cfg.finestLevel) ℝ :=
  ∑ l : Fin (cfg.depthPred + 1), levelContributionMatrix cfg weights qR kR l

private lemma sum_fin_eq_range {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ l : Fin n, f l) = ∑ m ∈ Finset.range n, if hm : m < n then f ⟨m, hm⟩ else 0 := by
  refine Finset.sum_nbij (fun l : Fin n ↦ l.val) (fun l _ ↦ Finset.mem_range.mpr l.isLt)
    (fun l₁ _ l₂ _ h ↦ Fin.ext h) ?_ (fun l _ ↦ by simp)
  intro m hm
  have hm' : m < n := Finset.mem_range.mp hm
  exact ⟨⟨m, hm'⟩, Finset.mem_univ _, rfl⟩

/-- **$\mathscr{H}^2$-matrix equivalence theorem (`v2_jcp.tex` Equation `(6)` / `eqn: 3matrix`,
lines 588--599)**: the output of Algorithm 1 (`vCycleFromQKV`) equals the matrix-vector product
`hierarchicalAttnMatrix cfg weights qR kR *ᵥ flattenField vR`. -/
theorem vCycleFromQKV_eq_hierarchicalAttnMatrix_mulVec (cfg : HierarchyConfig)
    (weights : HanoWeights cfg) (qR kR vR : LevelField cfg cfg.finestLevel) :
    flattenField (vCycleFromQKV cfg weights qR kR vR) =
      hierarchicalAttnMatrix cfg weights qR kR *ᵥ flattenField vR := by
  let q := reduceAllLevels cfg weights.reduceQ qR
  let k := reduceAllLevels cfg weights.reduceK kR
  let v := reduceAllLevels cfg weights.reduceV vR
  let hLoc := fun l ↦ localAttentionLevel cfg weights l (q l) (k l) (v l)
  have hmix := flattenField_decomposeMixUpTo cfg weights hLoc cfg.depthPred le_rfl
  change flattenField (decomposeMixUpTo cfg weights hLoc cfg.depthPred le_rfl) = _
  rw [hmix]
  unfold hierarchicalAttnMatrix
  rw [Matrix.sum_mulVec, sum_fin_eq_range]
  refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
  have hm : m < cfg.depthPred + 1 := Finset.mem_range.mp hm_mem
  have hm_le : m ≤ cfg.depthPred := Nat.lt_succ_iff.mp hm
  rw [dite_eq_left hm_le, dite_eq_left hm]
  let l : Fin (cfg.depthPred + 1) := ⟨m, hm⟩
  have hloc_eq :
      flattenField (hLoc (levelFin cfg m hm_le)) =
        localAttnMatrix cfg weights l (q l) (k l) *ᵥ
          (downTransfer cfg weights.reduceV l *ᵥ flattenField vR) := by
    change flattenField (localAttentionLevel cfg weights l (q l) (k l) (v l)) = _
    rw [flattenField_localAttentionLevel, flattenField_reduceAllLevels]
  rw [hloc_eq]
  change upTransfer cfg weights.decompose l *ᵥ
      (localAttnMatrix cfg weights l (q l) (k l) *ᵥ
        (downTransfer cfg weights.reduceV l *ᵥ flattenField vR)) =
    (upTransfer cfg weights.decompose l * localAttnMatrix cfg weights l (q l) (k l) *
      downTransfer cfg weights.reduceV l) *ᵥ flattenField vR
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Full HANO V-cycle matrix-vector representation**: `vCycleOutput cfg weights f` equals
`hierarchicalAttnMatrix *ᵥ (step0BlockMatrix cfg weights.wV *ᵥ flattenField f)`. -/
theorem vCycleOutput_eq_hierarchicalAttnMatrix_mulVec (cfg : HierarchyConfig)
    (weights : HanoWeights cfg) (f : LevelField cfg cfg.finestLevel) :
    flattenField (vCycleOutput cfg weights f) =
      (hierarchicalAttnMatrix cfg weights (step0Queries cfg weights f)
        (step0Keys cfg weights f) * step0BlockMatrix cfg weights.wV) *ᵥ
        flattenField f := by
  rw [vCycleOutput, vCycleFromQKV_eq_hierarchicalAttnMatrix_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  ext ⟨i, c⟩
  simp only [flattenField, Function.uncurry_apply_pair, step0Values, Matrix.mulVec, dotProduct,
    step0BlockMatrix, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    simp [Ne.symm hne]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

private lemma castLevelMatrix_reduceMatrix_eq_zero (cfg : HierarchyConfig)
    (t : Fin cfg.depthPred)
    (R : Fin cfg.branching → Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    {l₁ l₂ : Fin (cfg.depthPred + 1)} (h₁ : t.castSucc = l₁) (h₂ : t.succ = l₂)
    (p : cfg.LevelIndex l₁) (c : Fin (cfg.channels l₁))
    (j : cfg.LevelIndex l₂) (c₂ : Fin (cfg.channels l₂)) :
    (∀ h : l₂.val = l₁.val + 1,
      cast (congrArg (TreeIndex cfg.branching) h) (parentIndex j) ≠ p) →
    castLevelMatrix h₁ h₂ (reduceMatrix cfg t R) (p, c) (j, c₂) = 0 := by
  subst h₁ h₂
  intro hp
  dsimp only [castLevelMatrix, reduceMatrix]
  split_ifs with heq
  · exact absurd heq (hp rfl)
  · rfl

private lemma castLevelMatrix_transpose_decomposeMatrix_eq_zero (cfg : HierarchyConfig)
    (t : Fin cfg.depthPred)
    (D : Fin cfg.branching → Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    {l₁ l₂ : Fin (cfg.depthPred + 1)} (h₁ : t.succ = l₁) (h₂ : t.castSucc = l₂)
    (j : cfg.LevelIndex l₁) (c₁ : Fin (cfg.channels l₁))
    (p : cfg.LevelIndex l₂) (c : Fin (cfg.channels l₂)) :
    (∀ h : l₁.val = l₂.val + 1,
      cast (congrArg (TreeIndex cfg.branching) h) (parentIndex j) ≠ p) →
    castLevelMatrix h₁ h₂ (decomposeMatrix cfg t D)ᵀ (j, c₁) (p, c) = 0 := by
  subst h₁ h₂
  intro hp
  dsimp only [castLevelMatrix, Matrix.transpose_apply, decomposeMatrix, reduceMatrix]
  split_ifs with heq
  · exact absurd heq (hp rfl)
  · rfl

private lemma downTransferAux_eq_zero_of_ancestorAt_ne (cfg : HierarchyConfig)
    (R : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m k : ℕ) (hmk : m ≤ k) (hk : k ≤ cfg.depthPred)
    (i : cfg.LevelIndex (levelFin cfg m (Nat.le_trans hmk hk)))
    (j : cfg.LevelIndex (levelFin cfg k hk))
    (c₁ : Fin (cfg.channels (levelFin cfg m (Nat.le_trans hmk hk))))
    (c₂ : Fin (cfg.channels (levelFin cfg k hk)))
    (hne : ancestorAt (Nat.add_le_add_right hmk 1) j ≠ i) :
    downTransferAux cfg R m k hmk hk (i, c₁) (j, c₂) = 0 := by
  induction k, hmk using Nat.le_induction with
  | base =>
      rw [downTransferAux_refl]
      simp only [Matrix.one_apply, Prod.mk.injEq, ite_eq_right_iff, and_imp]
      intro hji _
      exact False.elim (hne ((ancestorAt_refl (Nat.add_le_add_right le_rfl 1) j).trans hji.symm))
  | succ k hmk ih =>
      rw [downTransferAux_step cfg R m k hmk hk, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hp : parentIndex j = p
      · have hanc : ancestorAt (Nat.add_le_add_right hmk 1) p ≠ i := by
          intro heq
          apply hne
          have hj := congrArg (ancestorAt (Nat.add_le_add_right (Nat.le_succ_of_le hmk) 1))
            (childIndex_parentIndex_childSlot j).symm
          exact hj.trans ((ancestorAt_childIndex (Nat.add_le_add_right hmk 1)
            (parentIndex j) (childSlot j)).trans ((congrArg _ hp).trans heq))
        exact mul_eq_zero.mpr (Or.inl (ih (Nat.le_of_succ_le hk) i p c₁ c hanc))
      · refine mul_eq_zero.mpr (Or.inr (castLevelMatrix_reduceMatrix_eq_zero cfg
          (stepFin cfg k (by omega)) (R (stepFin cfg k (by omega)))
          (levelFin_eq_stepFin_castSucc cfg k (by omega)).symm
          (levelFin_succ_eq_stepFin_succ cfg k (by omega)).symm p c j c₂
          (fun _ heq ↦ hp (eq_of_heq (cast_eq_iff_heq.mp heq)))))

private lemma upTransferAux_eq_zero_of_ancestorAt_ne (cfg : HierarchyConfig)
    (D : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
      Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ)
    (m k : ℕ) (hmk : m ≤ k) (hk : k ≤ cfg.depthPred)
    (j : cfg.LevelIndex (levelFin cfg k hk))
    (i : cfg.LevelIndex (levelFin cfg m (Nat.le_trans hmk hk)))
    (c₁ : Fin (cfg.channels (levelFin cfg k hk)))
    (c₂ : Fin (cfg.channels (levelFin cfg m (Nat.le_trans hmk hk))))
    (hne : ancestorAt (Nat.add_le_add_right hmk 1) j ≠ i) :
    upTransferAux cfg D m k hmk hk (j, c₁) (i, c₂) = 0 := by
  induction k, hmk using Nat.le_induction with
  | base =>
      rw [upTransferAux_refl]
      simp only [Matrix.one_apply, Prod.mk.injEq, ite_eq_right_iff, and_imp]
      intro hji _
      exact False.elim (hne ((ancestorAt_refl (Nat.add_le_add_right le_rfl 1) j).trans hji))
  | succ k hmk ih =>
      rw [upTransferAux_step cfg D m k hmk hk, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hp : parentIndex j = p
      · have hanc : ancestorAt (Nat.add_le_add_right hmk 1) p ≠ i := by
          intro heq
          apply hne
          have hj := congrArg (ancestorAt (Nat.add_le_add_right (Nat.le_succ_of_le hmk) 1))
            (childIndex_parentIndex_childSlot j).symm
          exact hj.trans ((ancestorAt_childIndex (Nat.add_le_add_right hmk 1)
            (parentIndex j) (childSlot j)).trans ((congrArg _ hp).trans heq))
        exact mul_eq_zero.mpr (Or.inr (ih (Nat.le_of_succ_le hk) p i c c₂ hanc))
      · refine mul_eq_zero.mpr (Or.inl (castLevelMatrix_transpose_decomposeMatrix_eq_zero cfg
          (stepFin cfg k (by omega)) (D (stepFin cfg k (by omega)))
          (levelFin_succ_eq_stepFin_succ cfg k (by omega)).symm
          (levelFin_eq_stepFin_castSucc cfg k (by omega)).symm j c₁ p c
          (fun _ heq ↦ hp (eq_of_heq (cast_eq_iff_heq.mp heq)))))

/-- Finest-level descendant cluster subtype `Desc(i)` for a level-`l` token `i`. -/
abbrev ClusterIndex (cfg : HierarchyConfig) (l : Fin (cfg.depthPred + 1))
    (i : cfg.LevelIndex l) : Type :=
  ↥(descendantSet (Nat.add_le_add_right (Nat.lt_succ_iff.mp l.isLt) 1) i)

/-- Cluster-restricted `(Desc(i₁) × Fin 𝒞^{(r)}) × (Desc(i₂) × Fin 𝒞^{(r)})` submatrix of the
level-`l` contribution matrix (`v2_jcp.tex` Section 2.3.4, line 613, Figure 5). -/
noncomputable def levelClusterSubmatrix (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (qR kR : LevelField cfg cfg.finestLevel) (l : Fin (cfg.depthPred + 1))
    (i₁ i₂ : cfg.LevelIndex l) :
    Matrix (ClusterIndex cfg l i₁ × Fin (cfg.channels cfg.finestLevel))
      (ClusterIndex cfg l i₂ × Fin (cfg.channels cfg.finestLevel)) ℝ :=
  fun r c ↦ levelContributionMatrix cfg weights qR kR l (r.1.val, r.2) (c.1.val, c.2)

/-- **Outer-product factorization of cluster blocks**: on `Desc(i₁) × Desc(i₂)`, the level-`l`
contribution matrix factors through `Fin (cfg.channels l)`. -/
theorem levelClusterSubmatrix_eq_mul (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (qR kR : LevelField cfg cfg.finestLevel) (l : Fin (cfg.depthPred + 1))
    (i₁ i₂ : cfg.LevelIndex l) :
    let q_l := reduceAllLevels cfg weights.reduceQ qR l
    let k_l := reduceAllLevels cfg weights.reduceK kR l
    let U : Matrix (ClusterIndex cfg l i₁ × Fin (cfg.channels cfg.finestLevel))
        (Fin (cfg.channels l)) ℝ :=
      fun r d ↦ upTransfer cfg weights.decompose l (r.1.val, r.2) (i₁, d)
    let V : Matrix (Fin (cfg.channels l))
        (ClusterIndex cfg l i₂ × Fin (cfg.channels cfg.finestLevel)) ℝ :=
      fun d c ↦
        localAttnScalarMatrix cfg weights l q_l k_l i₁ i₂ *
          downTransfer cfg weights.reduceV l (i₂, d) (c.1.val, c.2)
    levelClusterSubmatrix cfg weights qR kR l i₁ i₂ = U * V := by
  ext ⟨⟨j₁, hj₁⟩, c₁⟩ ⟨⟨j₂, hj₂⟩, c₂⟩
  have hmr : l.val + 1 ≤ cfg.depthPred + 1 :=
    Nat.add_le_add_right (Nat.lt_succ_iff.mp l.isLt) 1
  have hanc₁ : ancestorAt hmr j₁ = i₁ := (mem_descendantSet_iff hmr i₁ j₁).mp hj₁
  have hanc₂ : ancestorAt hmr j₂ = i₂ := (mem_descendantSet_iff hmr i₂ j₂).mp hj₂
  have hup_zero : ∀ (p : cfg.LevelIndex l) (d : Fin (cfg.channels l)),
      p ≠ i₁ → upTransfer cfg weights.decompose l (j₁, c₁) (p, d) = 0 := by
    intro p d hp
    unfold upTransfer
    exact upTransferAux_eq_zero_of_ancestorAt_ne cfg weights.decompose l.val
      cfg.depthPred (Nat.lt_succ_iff.mp l.isLt) le_rfl j₁ p c₁ d
      (fun heq ↦ hp (by rw [← hanc₁]; exact heq.symm))
  have hdown_zero : ∀ (p : cfg.LevelIndex l) (d : Fin (cfg.channels l)),
      p ≠ i₂ → downTransfer cfg weights.reduceV l (p, d) (j₂, c₂) = 0 := by
    intro p d hp
    unfold downTransfer
    exact downTransferAux_eq_zero_of_ancestorAt_ne cfg weights.reduceV l.val
      cfg.depthPred (Nat.lt_succ_iff.mp l.isLt) le_rfl p j₂ d c₂
      (fun heq ↦ hp (by rw [← hanc₂]; exact heq.symm))
  simp only [levelClusterSubmatrix, levelContributionMatrix, Matrix.mul_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₂]
  · refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single d₂]
      · simp [localAttnMatrix, mul_assoc]
      · intro d₁ _ hd₁
        simp [localAttnMatrix, hd₁]
      · intro hmem
        exact absurd (Finset.mem_univ d₂) hmem
    · intro p₁ _ hp₁
      refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
      simp [hup_zero p₁ d₁ hp₁]
    · intro hmem
      exact absurd (Finset.mem_univ i₁) hmem
  · intro p₂ _ hp₂
    refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
    rw [hdown_zero p₂ d₂ hp₂, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ i₂) hmem

/-- **Off-neighborhood block sparsity (`v2_jcp.tex` Section 2.3.4, line 604 & Figure 5)**:
whenever `i₂ ∉ 𝒩^{(l)}(i₁) ∪ {i₁}`, the entire level-`l` cluster submatrix on
`Desc(i₁) × Desc(i₂)` vanishes identically. -/
theorem levelClusterSubmatrix_eq_zero_of_not_neighbor (cfg : HierarchyConfig)
    (weights : HanoWeights cfg) (qR kR : LevelField cfg cfg.finestLevel)
    (l : Fin (cfg.depthPred + 1)) (i₁ i₂ : cfg.LevelIndex l)
    (hnot : i₂ ∉ cfg.neighbors l i₁ ∪ {i₁}) :
    levelClusterSubmatrix cfg weights qR kR l i₁ i₂ = 0 := by
  rw [levelClusterSubmatrix_eq_mul]
  ext r c
  change (∑ d : Fin (cfg.channels l), _) = (0 : ℝ)
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hnot' : ¬(i₂ = i₁ ∨ i₂ ∈ cfg.neighbors l i₁) := by
    simpa [Finset.mem_union, Finset.mem_singleton] using hnot
  simp [localAttnScalarMatrix, hnot']

/-- **Low-rank cluster block theorem (`v2_jcp.tex` Section 2.3.4, line 613, Figure 5)**:
for every level `l` and every pair of level-`l` clusters `i₁, i₂`, the `Desc(i₁) × Desc(i₂)`
submatrix of the level-`l` contribution to `G_h` has rank at most `𝒞^{(l)}`. -/
theorem levelClusterSubmatrix_rank_le (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (qR kR : LevelField cfg cfg.finestLevel) (l : Fin (cfg.depthPred + 1))
    (i₁ i₂ : cfg.LevelIndex l) :
    (levelClusterSubmatrix cfg weights qR kR l i₁ i₂).rank ≤ cfg.channels l := by
  rw [levelClusterSubmatrix_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin (cfg.channels l)))

/-- Single finest-level `(c_out, c_in)` channel slice of the level-`l` cluster block on
`Desc(i₁) × Desc(i₂)`. -/
noncomputable def levelChannelSliceSubmatrix (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (qR kR : LevelField cfg cfg.finestLevel) (l : Fin (cfg.depthPred + 1))
    (i₁ i₂ : cfg.LevelIndex l) (c_out c_in : Fin (cfg.channels cfg.finestLevel)) :
    Matrix (ClusterIndex cfg l i₁) (ClusterIndex cfg l i₂) ℝ :=
  fun r c ↦ levelContributionMatrix cfg weights qR kR l (r.val, c_out) (c.val, c_in)

/-- **Channel-slice low-rank theorem (`v2_jcp.tex` line 613)**: for any fixed finest-level
channel pair `(c_out, c_in)`, the `Desc(i₁) × Desc(i₂)` submatrix also has rank at most
`𝒞^{(l)}`. -/
theorem levelChannelSliceSubmatrix_rank_le (cfg : HierarchyConfig) (weights : HanoWeights cfg)
    (qR kR : LevelField cfg cfg.finestLevel) (l : Fin (cfg.depthPred + 1))
    (i₁ i₂ : cfg.LevelIndex l) (c_out c_in : Fin (cfg.channels cfg.finestLevel)) :
    (levelChannelSliceSubmatrix cfg weights qR kR l i₁ i₂ c_out c_in).rank ≤ cfg.channels l := by
  let q_l := reduceAllLevels cfg weights.reduceQ qR l
  let k_l := reduceAllLevels cfg weights.reduceK kR l
  let U : Matrix (ClusterIndex cfg l i₁) (Fin (cfg.channels l)) ℝ :=
    fun r d ↦ upTransfer cfg weights.decompose l (r.val, c_out) (i₁, d)
  let V : Matrix (Fin (cfg.channels l)) (ClusterIndex cfg l i₂) ℝ :=
    fun d c ↦
      localAttnScalarMatrix cfg weights l q_l k_l i₁ i₂ *
        downTransfer cfg weights.reduceV l (i₂, d) (c.val, c_in)
  have hfac : levelChannelSliceSubmatrix cfg weights qR kR l i₁ i₂ c_out c_in = U * V := by
    ext r c
    have hcl := congrFun (congrFun (levelClusterSubmatrix_eq_mul cfg weights qR kR l i₁ i₂)
      (r, c_out)) (c, c_in)
    dsimp only [levelClusterSubmatrix, Matrix.mul_apply] at hcl
    dsimp only [levelChannelSliceSubmatrix, Matrix.mul_apply, U, V, q_l, k_l]
    exact hcl
  rw [hfac]
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_fin (cfg.channels l)))

end H2MatrixDecomposition

section ComplexityAndErratum

/-- **V-cycle operation count (`v2_jcp.tex` Section 2.3.5, Proposition 2.1, line 628)**:
`∑_{m=1}^r c |ℐ^{(m)}| 𝒞^{(m)} + ∑_{m=2}^r 2 |ℐ^{(m)}| 𝒞^{(m)} 𝒞^{(m-1)}` floating-point
operations for a single V-cycle with neighbor cardinality bound `windowBound = c`. -/
def vCycleFlops (cfg : HierarchyConfig) (windowBound : ℕ) : ℕ :=
  (∑ l : Fin (cfg.depthPred + 1),
    windowBound * Fintype.card (cfg.LevelIndex l) * cfg.channels l) +
  (∑ t : Fin cfg.depthPred,
    2 * Fintype.card (cfg.LevelIndex t.succ) * cfg.channels t.succ * cfg.channels t.castSucc)

/-- Total single-V-cycle flop count including Step 0 `W^Q, W^K, W^V` linear projections at the
finest level (`3 |ℐ^{(r)}| (𝒞^{(r)})² + vCycleFlops`). -/
def vCycleWithStep0Flops (cfg : HierarchyConfig) (windowBound : ℕ) : ℕ :=
  3 * Fintype.card (cfg.LevelIndex cfg.finestLevel) * (cfg.channels cfg.finestLevel) ^ 2 +
    vCycleFlops cfg windowBound

/-- Exact quadtree geometric sum identity `3 ∑_{m=1}^r 4^m = 4^{r + 1} - 4`. -/
theorem three_mul_sum_four_pow (r : ℕ) :
    3 * (∑ m ∈ Finset.range r, 4 ^ (m + 1)) = 4 ^ (r + 1) - 4 := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hge : 4 ≤ 4 ^ (r + 1) := by
        calc
          4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 4 ^ (r + 1 + 1) = 4 * 4 ^ (r + 1) := by ring
      omega

/-- Geometric upper bound `∑_{m=1}^r 4^m ≤ 4^{r + 1}`. -/
theorem sum_four_pow_le (r : ℕ) :
    (∑ m ∈ Finset.range r, 4 ^ (m + 1)) ≤ 4 ^ (r + 1) := by
  have h := three_mul_sum_four_pow r
  have h4pos : 1 ≤ 4 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
  omega

/-- Sharp `3 / 4` geometric bound for quadtree V-cycle flops (`v2_jcp.tex` Proposition 2.1,
lines 624--629): `3 * vCycleFlops cfg windowBound ≤ 4 * (windowBound * Cmax + 2 * Cmax ^ 2) * N`. -/
theorem three_mul_vCycleFlops_quadtree_bound (cfg : HierarchyConfig)
    (hquad : cfg.branching = 4) (windowBound Cmax : ℕ)
    (hchan : ∀ l : Fin (cfg.depthPred + 1), cfg.channels l ≤ Cmax) :
    3 * vCycleFlops cfg windowBound ≤
      4 * (windowBound * Cmax + 2 * Cmax ^ 2) * Fintype.card (cfg.LevelIndex cfg.finestLevel) := by
  have hcard :
      Fintype.card (cfg.LevelIndex cfg.finestLevel) = 4 ^ (cfg.depthPred + 1) := by
    rw [HierarchyConfig.card_levelIndex, HierarchyConfig.finestLevel_def]
    simp [hquad]
  rw [hcard]
  unfold vCycleFlops
  have hgeom_full : 3 * (∑ m ∈ Finset.range (cfg.depthPred + 1), 4 ^ (m + 1)) ≤
      4 * 4 ^ (cfg.depthPred + 1) := by
    have h3 := three_mul_sum_four_pow (cfg.depthPred + 1)
    have hpow : 4 ^ (cfg.depthPred + 1 + 1) = 4 * 4 ^ (cfg.depthPred + 1) := by ring
    omega
  have hsum1 :
      3 * (∑ l : Fin (cfg.depthPred + 1),
        windowBound * Fintype.card (cfg.LevelIndex l) * cfg.channels l) ≤
      4 * (windowBound * Cmax) * 4 ^ (cfg.depthPred + 1) := by
    have hterm :
        ∀ l : Fin (cfg.depthPred + 1),
          windowBound * Fintype.card (cfg.LevelIndex l) * cfg.channels l ≤
            windowBound * Cmax * 4 ^ (l.val + 1) := by
      intro l
      rw [HierarchyConfig.card_levelIndex, hquad]
      calc
        windowBound * 4 ^ (l.val + 1) * cfg.channels l
          ≤ windowBound * 4 ^ (l.val + 1) * Cmax :=
            Nat.mul_le_mul_left _ (hchan l)
        _ = windowBound * Cmax * 4 ^ (l.val + 1) := by ring
    calc
      3 * (∑ l : Fin (cfg.depthPred + 1),
          windowBound * Fintype.card (cfg.LevelIndex l) * cfg.channels l)
        ≤ 3 * ∑ l : Fin (cfg.depthPred + 1), windowBound * Cmax * 4 ^ (l.val + 1) :=
          Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun l _ ↦ hterm l)
      _ = 3 * (windowBound * Cmax *
            ∑ m ∈ Finset.range (cfg.depthPred + 1), 4 ^ (m + 1)) := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ windowBound * Cmax * 4 ^ (m + 1)),
            ← Finset.mul_sum]
      _ = windowBound * Cmax *
            (3 * ∑ m ∈ Finset.range (cfg.depthPred + 1), 4 ^ (m + 1)) := by ring
      _ ≤ windowBound * Cmax * (4 * 4 ^ (cfg.depthPred + 1)) :=
          Nat.mul_le_mul_left _ hgeom_full
      _ = 4 * (windowBound * Cmax) * 4 ^ (cfg.depthPred + 1) := by ring
  have hsum2 :
      3 * (∑ t : Fin cfg.depthPred,
        2 * Fintype.card (cfg.LevelIndex t.succ) * cfg.channels t.succ *
          cfg.channels t.castSucc) ≤
      4 * (2 * Cmax ^ 2) * 4 ^ (cfg.depthPred + 1) := by
    have hterm :
        ∀ t : Fin cfg.depthPred,
          2 * Fintype.card (cfg.LevelIndex t.succ) * cfg.channels t.succ *
            cfg.channels t.castSucc ≤
          2 * Cmax ^ 2 * 4 ^ (t.val + 2) := by
      intro t
      rw [HierarchyConfig.card_levelIndex, hquad]
      have h1 : cfg.channels t.succ ≤ Cmax := hchan t.succ
      have h2 : cfg.channels t.castSucc ≤ Cmax := hchan t.castSucc
      calc
        2 * 4 ^ (t.val + 1 + 1) * cfg.channels t.succ * cfg.channels t.castSucc
          ≤ 2 * 4 ^ (t.val + 2) * Cmax * Cmax :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = 2 * Cmax ^ 2 * 4 ^ (t.val + 2) := by ring
    calc
      3 * (∑ t : Fin cfg.depthPred,
          2 * Fintype.card (cfg.LevelIndex t.succ) * cfg.channels t.succ *
            cfg.channels t.castSucc)
        ≤ 3 * ∑ t : Fin cfg.depthPred, 2 * Cmax ^ 2 * 4 ^ (t.val + 2) :=
          Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun t _ ↦ hterm t)
      _ = 3 * (2 * Cmax ^ 2 * ∑ m ∈ Finset.range cfg.depthPred, 4 ^ (m + 2)) := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ 2 * Cmax ^ 2 * 4 ^ (m + 2)),
            ← Finset.mul_sum]
      _ = 2 * Cmax ^ 2 * (3 * ∑ m ∈ Finset.range cfg.depthPred, 4 ^ (m + 2)) := by ring
      _ ≤ 2 * Cmax ^ 2 * (4 * 4 ^ (cfg.depthPred + 1)) := by
          have hshift :
              3 * (∑ m ∈ Finset.range cfg.depthPred, 4 ^ (m + 2)) ≤
                3 * ∑ m ∈ Finset.range (cfg.depthPred + 1), 4 ^ (m + 1) := by
            rw [Finset.sum_range_succ']
            exact Nat.mul_le_mul_left 3
              (Nat.le_add_right_of_le (Finset.sum_le_sum fun m _ ↦ le_rfl))
          exact Nat.mul_le_mul_left _ (hshift.trans hgeom_full)
      _ = 4 * (2 * Cmax ^ 2) * 4 ^ (cfg.depthPred + 1) := by ring
  calc
    3 * ((∑ l : Fin (cfg.depthPred + 1),
        windowBound * Fintype.card (cfg.LevelIndex l) * cfg.channels l) +
      (∑ t : Fin cfg.depthPred,
        2 * Fintype.card (cfg.LevelIndex t.succ) * cfg.channels t.succ *
          cfg.channels t.castSucc))
      = 3 * (∑ l : Fin (cfg.depthPred + 1),
          windowBound * Fintype.card (cfg.LevelIndex l) * cfg.channels l) +
        3 * (∑ t : Fin cfg.depthPred,
          2 * Fintype.card (cfg.LevelIndex t.succ) * cfg.channels t.succ *
            cfg.channels t.castSucc) := by ring
    _ ≤ 4 * (windowBound * Cmax) * 4 ^ (cfg.depthPred + 1) +
          4 * (2 * Cmax ^ 2) * 4 ^ (cfg.depthPred + 1) := Nat.add_le_add hsum1 hsum2
    _ = 4 * (windowBound * Cmax + 2 * Cmax ^ 2) * 4 ^ (cfg.depthPred + 1) := by ring

/-- **Proposition 2.1 (`v2_jcp.tex` Section 2.3.5, lines 624--629)**: on any quadtree hierarchy
(`cfg.branching = 4`) with `N = |ℐ^{(r)}| = 4^r` finest-level tokens, channel dimensions
bounded by `Cmax`, and neighbor sets bounded by `windowBound`, the computational cost of one
V-cycle is strictly linear in `N`:
`vCycleFlops cfg windowBound ≤ 2 * (windowBound * Cmax + 2 * Cmax ^ 2) * N`. -/
theorem vCycleFlops_quadtree_linear_bound (cfg : HierarchyConfig)
    (hquad : cfg.branching = 4) (windowBound Cmax : ℕ)
    (hchan : ∀ l : Fin (cfg.depthPred + 1), cfg.channels l ≤ Cmax) :
    vCycleFlops cfg windowBound ≤
      2 * (windowBound * Cmax + 2 * Cmax ^ 2) * Fintype.card (cfg.LevelIndex cfg.finestLevel) := by
  have h3 := three_mul_vCycleFlops_quadtree_bound cfg hquad windowBound Cmax hchan
  have h4 : 4 * (windowBound * Cmax + 2 * Cmax ^ 2) *
      Fintype.card (cfg.LevelIndex cfg.finestLevel) =
      4 * ((windowBound * Cmax + 2 * Cmax ^ 2) *
        Fintype.card (cfg.LevelIndex cfg.finestLevel)) := by ring
  have h2 : 2 * (windowBound * Cmax + 2 * Cmax ^ 2) *
      Fintype.card (cfg.LevelIndex cfg.finestLevel) =
      2 * ((windowBound * Cmax + 2 * Cmax ^ 2) *
        Fintype.card (cfg.LevelIndex cfg.finestLevel)) := by ring
  omega

/-- Linear complexity corollary for the paper's default 5-level `3 × 3` window quadtree
configuration (`paperDefaultHanoConfig`, `windowBound = 9`, `Cmax = 32`, `N = 1024`). -/
theorem vCycleFlops_paperDefaultHanoConfig_bound :
    vCycleFlops paperDefaultHanoConfig 9 ≤
      2 * (9 * 32 + 2 * 32 ^ 2) *
        Fintype.card (paperDefaultHanoConfig.LevelIndex paperDefaultHanoConfig.finestLevel) :=
  vCycleFlops_quadtree_linear_bound paperDefaultHanoConfig rfl 9 32 (fun _ ↦ le_rfl)

/-- **Erratum verification (`v2_jcp.tex` lines 395, 510, 643)**: on the 3-level varying-channel
schedule `𝒞^{(1)} = 4 C, 𝒞^{(2)} = 2 C, 𝒞^{(3)} = C` with `C > 0`, the level-`2` reduce
operator maps level-`3` tokens (`ℝ^{𝒞^{(3)}}`) to level-`2` tokens (`ℝ^{𝒞^{(2)}}`), so its
row and column dimensions `(𝒞^{(2)}, 𝒞^{(3)}) = (2 C, C)` differ strictly from the shifted
pair `(𝒞^{(1)}, 𝒞^{(2)}) = (4 C, 2 C)` stated in `v2_jcp.tex` lines 395 and 510. -/
theorem paperVaryingChannelConfig_dim_mismatch {C : ℕ} (hC : 0 < C) :
    let cfg := paperVaryingChannelConfig C
    let t : Fin cfg.depthPred := ⟨1, by dsimp [cfg]; simp⟩
    cfg.channels t.castSucc = 2 * C ∧
      cfg.channels t.succ = C ∧
      cfg.channels 0 = 4 * C ∧
      (cfg.channels t.castSucc, cfg.channels t.succ) ≠
        (cfg.channels 0, cfg.channels t.castSucc) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, fun h ↦ ?_⟩
  have h1 : 2 * C = 4 * C := congrArg Prod.fst h
  omega

end ComplexityAndErratum

end Papers.arxiv_2210_10890
