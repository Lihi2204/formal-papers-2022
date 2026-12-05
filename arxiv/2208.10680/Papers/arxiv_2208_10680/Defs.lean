module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v1,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2208_10680.WeightedProduct

/-!
# Projective Splitting with Backward, Half-Forward, and Proximal-Newton Steps: Core Definitions

Problem structures, Kuhn–Tucker extended solution sets, and algorithmic execution traces for
projective splitting methods solving multi-term composite monotone inclusion problems with maximal
monotone, Lipschitz monotone, extended-cocoercive, and smooth monotone operator blocks on real
Hilbert spaces under standard Lean axioms.

## Main declarations

* **Composite monotone inclusion problem**:
  `CompositeInclusion`, `CompositeInclusion.blockG`, `CompositeInclusion.blockT`,
  `CompositeInclusion.lastDual`, `CompositeInclusion.blockDual`,
  `CompositeInclusion.sum_adjoint_blockDual_eq_zero`, `CompositeInclusion.compositeOp`,
  `CompositeInclusion.compositeZeroSet`, `CompositeInclusion.extendedSolutionSet`,
  `CompositeInclusion.mem_compositeZeroSet_iff_exists_extendedSolutionSet`,
  `CompositeInclusion.extendedSolutionSet_nonempty_of_compositeZeroSet_nonempty`.
* **Main projective splitting algorithm and step-size bounds**:
  `SplittingThresholds`, `IsAlgMainBlockStep`, `AlgMainTrace`, `AlgMainTrace.vecU`,
  `AlgMainTrace.vecV`, `AlgMainTrace.phiVal`, `AlgMainTrace.piVal`, `AlgMainTrace.iterP`,
  `AlgMainTrace.blockW`, `AlgMainTrace.blockW_def`, `AlgMainTrace.delta`, `StepBounds`,
  `ennreal_ofReal_lt_inv_ofReal_iff`, `ennreal_ofReal_lt_inv_ofReal_iff_mul_lt_one`,
  `realCompositeInclusionExample`, `defaultSplittingThresholdsExample`,
  `zero_mem_realCompositeInclusionExample`.

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`):
* , , , ,
  : `CompositeInclusion`, `CompositeInclusion.blockG`,
  `CompositeInclusion.blockT`, `CompositeInclusion.lastDual`, `CompositeInclusion.blockDual`,
  `CompositeInclusion.compositeOp`, `CompositeInclusion.compositeZeroSet`,
  `CompositeInclusion.extendedSolutionSet`,
  `CompositeInclusion.mem_compositeZeroSet_iff_exists_extendedSolutionSet`,
  `CompositeInclusion.extendedSolutionSet_nonempty_of_compositeZeroSet_nonempty`.
* , , : `SplittingThresholds`,
  `IsAlgMainBlockStep`, `AlgMainTrace`, `AlgMainTrace.iterP`, `AlgMainTrace.blockW`,
  `AlgMainTrace.delta`.
* : `StepBounds`, `ennreal_ofReal_lt_inv_ofReal_iff`,
  `ennreal_ofReal_lt_inv_ofReal_iff_mul_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Bornology Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Composite Monotone Inclusion Problem -/

section CompositeInclusion

universe u

/-- Multi-term composite monotone inclusion problem on a primal real inner product space $H_0$
with dual block spaces $(H_i)_{i \in \iota}$ and distinguished last block $H_n = H_0$ (`none` in
`Option ι`). -/
structure CompositeInclusion {ι : Type*} [Fintype ι]
    (H₀ : Type u) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    (H : ι → Type u) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] where
  /-- Bounded linear coupling operators $G_i : H_0 \to H_i$ for $i \in \iota$. -/
  G : ∀ i : ι, H₀ →L[ℝ] H i
  /-- Set-valued maximal monotone operators $A_b : \mathcal{H}_b \to \mathcal{P}(\mathcal{H}_b)$. -/
  A : ∀ b : Option ι, BlockSpace H₀ H b → Set (BlockSpace H₀ H b)
  /-- Point-to-point monotone Lipschitz operators $B_b : \mathcal{H}_b \to \mathcal{H}_b$. -/
  B : ∀ b : Option ι, BlockSpace H₀ H b → BlockSpace H₀ H b
  /-- Point-to-point extended-cocoercive operators $C_b : \mathcal{H}_b \to \mathcal{H}_b$. -/
  C : ∀ b : Option ι, BlockSpace H₀ H b → BlockSpace H₀ H b
  /-- Point-to-point smooth monotone operators $D_b : \mathcal{H}_b \to \mathcal{H}_b$. -/
  D : ∀ b : Option ι, BlockSpace H₀ H b → BlockSpace H₀ H b
  /-- Lipschitz constants $\ell_b \ge 0$ of $B_b$. -/
  ℓ : Option ι → ℝ≥0
  /-- Extended cocoercivity constants $\beta_b \in (0, \infty]$ of $C_b$. -/
  β : Option ι → ℝ≥0∞
  /-- Derivative Lipschitz constants $m_b \ge 0$ of $D_b'$. -/
  m : Option ι → ℝ≥0
  /-- Subset $\mathcal{I}_{\mathcal{D}}$ of active smooth blocks in `Option ι`. -/
  smoothSet : Finset (Option ι)
  /-- Each $A_b$ is maximally monotone. -/
  isMaximalMonotone_A : ∀ b, MonotoneOperator.IsMaximalMonotone (A b)
  /-- Each $B_b$ is monotone. -/
  isMonotone_B : ∀ b, IsMonotoneOperator (B b)
  /-- Each $B_b$ is $\ell_b$-Lipschitz. -/
  lipschitz_B : ∀ b, LipschitzWith (ℓ b) (B b)
  /-- Each cocoercivity parameter $\beta_b$ is strictly positive. -/
  β_pos : ∀ b, 0 < β b
  /-- Each $C_b$ is extended $\beta_b$-cocoercive. -/
  isCocoercive_C : ∀ b, IsExtCocoercive (β b) (C b)
  /-- Each $D_b$ is continuously differentiable of class $C^1$. -/
  contDiff_D : ∀ b, ContDiff ℝ 1 (D b)
  /-- Each $D_b$ is monotone. -/
  isMonotone_D : ∀ b, IsMonotoneOperator (D b)
  /-- Each Fréchet derivative $D_b'$ is $m_b$-Lipschitz. -/
  lipschitz_fderiv_D : ∀ b, LipschitzWith (m b) (fderiv ℝ (D b))
  /-- Active smooth blocks $b \in \mathcal{I}_{\mathcal{D}}$ have $m_b > 0$. -/
  m_pos_of_mem : ∀ b ∈ smoothSet, 0 < m b
  /-- Inactive blocks $b \notin \mathcal{I}_{\mathcal{D}}$ have $m_b = 0$. -/
  m_eq_zero_of_notMem : ∀ b ∉ smoothSet, m b = 0
  /-- Inactive blocks $b \notin \mathcal{I}_{\mathcal{D}}$ have $D_b = 0$. -/
  D_eq_zero_of_notMem : ∀ b ∉ smoothSet, D b = 0

namespace CompositeInclusion

section PreHilbert

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Block linear operator $G_b : H_0 \to \mathcal{H}_b$, equal to $G_i$ on `some i` and to the
identity $I_{H_0}$ on `none`. -/
def blockG (P : CompositeInclusion H₀ H) : ∀ b : Option ι, H₀ →L[ℝ] BlockSpace H₀ H b
  | none => ContinuousLinearMap.id ℝ H₀
  | some i => P.G i

@[simp]
theorem blockG_some (P : CompositeInclusion H₀ H) (i : ι) :
    P.blockG (some i) = P.G i :=
  rfl

@[simp]
theorem blockG_none (P : CompositeInclusion H₀ H) :
    P.blockG none = ContinuousLinearMap.id ℝ H₀ :=
  rfl

/-- Four-operator block sum $T_b = A_b + B_b + C_b + D_b : \mathcal{H}_b \rightrightarrows
\mathcal{H}_b$. -/
def blockT (P : CompositeInclusion H₀ H) (b : Option ι) :
    BlockSpace H₀ H b → Set (BlockSpace H₀ H b) :=
  MonotoneOperator.opAdd (P.A b)
    (MonotoneOperator.ofFun fun x ↦ P.B b x + P.C b x + P.D b x)

/-- Definitional unfolding of `CompositeInclusion.blockT`. -/
theorem blockT_def (P : CompositeInclusion H₀ H) (b : Option ι) :
    P.blockT b = MonotoneOperator.opAdd (P.A b)
      (MonotoneOperator.ofFun fun x ↦ P.B b x + P.C b x + P.D b x) :=
  rfl

/-- Membership in $T_b(x)$ holds if and only if $y - (B_b(x) + C_b(x) + D_b(x)) \in A_b(x)$. -/
@[simp, grind =]
theorem mem_blockT_iff (P : CompositeInclusion H₀ H) {b : Option ι}
    {x y : BlockSpace H₀ H b} :
    y ∈ P.blockT b x ↔ y - (P.B b x + P.C b x + P.D b x) ∈ P.A b x := by
  rw [blockT_def, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    subst hv
    simpa using hu
  · intro h
    exact ⟨y - (P.B b x + P.C b x + P.D b x), h,
      P.B b x + P.C b x + P.D b x, rfl, sub_add_cancel _ _⟩

end PreHilbert

section Hilbert

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]

/-- Dependent dual vector $w_n = -\sum_{i \in \iota} G_i^* w_i \in H_0$ associated to
$w \in \prod_{i \in \iota} H_i$. -/
noncomputable def lastDual (P : CompositeInclusion H₀ H) (w : PrimalSpace H) : H₀ :=
  -∑ i : ι, (P.G i).adjoint (w i)

/-- Definitional unfolding of `CompositeInclusion.lastDual`. -/
theorem lastDual_def (P : CompositeInclusion H₀ H) (w : PrimalSpace H) :
    P.lastDual w = -∑ i : ι, (P.G i).adjoint (w i) :=
  rfl

/-- Full indexed family of dual block vectors $(w_b)_{b \in \mathrm{Option}\,\iota}$, sending
`some i` to $w_i$ and `none` to $w_n = -\sum_{i \in \iota} G_i^* w_i$. -/
noncomputable def blockDual (P : CompositeInclusion H₀ H) (w : PrimalSpace H) :
    ∀ b : Option ι, BlockSpace H₀ H b
  | none => P.lastDual w
  | some i => w i

@[simp]
theorem blockDual_some (P : CompositeInclusion H₀ H) (w : PrimalSpace H) (i : ι) :
    P.blockDual w (some i) = w i :=
  rfl

@[simp]
theorem blockDual_none (P : CompositeInclusion H₀ H) (w : PrimalSpace H) :
    P.blockDual w none = P.lastDual w :=
  rfl

/-- Zero-sum dual identity $\sum_{b \in \mathrm{Option}\,\iota} G_b^* w_b = 0$. -/
theorem sum_adjoint_blockDual_eq_zero (P : CompositeInclusion H₀ H) (w : PrimalSpace H) :
    ∑ b : Option ι, (P.blockG b).adjoint (P.blockDual w b) = 0 := by
  rw [Fintype.sum_option, blockG_none, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, blockDual_none, lastDual_def]
  simp only [blockG_some, blockDual_some, neg_add_cancel]

/-- Composite monotone operator $z \mapsto \sum_{b \in \mathrm{Option}\,\iota} G_b^* T_b(G_b z)$ on
$H_0$. -/
noncomputable def compositeOp (P : CompositeInclusion H₀ H) (z : H₀) : Set H₀ :=
  MonotoneOperator.opSum Finset.univ
    (fun b z' ↦ (P.blockG b).adjoint '' P.blockT b (P.blockG b z')) z

/-- Definitional unfolding of `CompositeInclusion.compositeOp`. -/
theorem compositeOp_def (P : CompositeInclusion H₀ H) (z : H₀) :
    P.compositeOp z = MonotoneOperator.opSum Finset.univ
      (fun b z' ↦ (P.blockG b).adjoint '' P.blockT b (P.blockG b z')) z :=
  rfl

/-- Solution set $\mathrm{zer}\bigl(\sum_{b \in \mathrm{Option}\,\iota} G_b^* T_b G_b\bigr)$ of the
composite monotone inclusion problem. -/
noncomputable def compositeZeroSet (P : CompositeInclusion H₀ H) : Set H₀ :=
  MonotoneOperator.zeroSet P.compositeOp

/-- Definitional unfolding of `CompositeInclusion.compositeZeroSet`. -/
theorem compositeZeroSet_def (P : CompositeInclusion H₀ H) :
    P.compositeZeroSet = MonotoneOperator.zeroSet P.compositeOp :=
  rfl

/-- Extended solution set
$\mathcal{S} = \{(z, w) \in \boldsymbol{\mathcal{H}} \mid \forall b,\, w_b \in T_b(G_b z)\}$. -/
noncomputable def extendedSolutionSet (P : CompositeInclusion H₀ H) (γ : ℝ) :
    Set (ExtendedSpace γ H₀ H) :=
  {p | ∀ b : Option ι, P.blockDual p.snd b ∈ P.blockT b (P.blockG b p.fst)}

/-- Definitional unfolding of `CompositeInclusion.extendedSolutionSet`. -/
theorem extendedSolutionSet_def (P : CompositeInclusion H₀ H) (γ : ℝ) :
    P.extendedSolutionSet γ =
      {p | ∀ b : Option ι, P.blockDual p.snd b ∈ P.blockT b (P.blockG b p.fst)} :=
  rfl

@[simp, grind =]
theorem mem_extendedSolutionSet_iff (P : CompositeInclusion H₀ H) {γ : ℝ}
    {p : ExtendedSpace γ H₀ H} :
    p ∈ P.extendedSolutionSet γ ↔
      ∀ b : Option ι, P.blockDual p.snd b ∈ P.blockT b (P.blockG b p.fst) :=
  Iff.rfl

/-- Equivalence between solving the composite monotone inclusion $0 \in \sum_b G_b^* T_b(G_b z)$
and the existence of dual witnesses $w \in \prod_{i \in \iota} H_i$ with $(z, w) \in \mathcal{S}$.
-/
theorem mem_compositeZeroSet_iff_exists_extendedSolutionSet (P : CompositeInclusion H₀ H)
    (γ : ℝ) (z : H₀) :
    z ∈ P.compositeZeroSet ↔ ∃ w : PrimalSpace H, ⟨z, w⟩ ∈ P.extendedSolutionSet γ := by
  rw [compositeZeroSet_def, MonotoneOperator.mem_zeroSet_iff, compositeOp_def,
    MonotoneOperator.mem_opSum_iff]
  constructor
  · rintro ⟨u, hu_mem, hu_sum⟩
    choose y hy_mem hy_eq using fun b : Option ι ↦ hu_mem b (Finset.mem_univ b)
    let w : PrimalSpace H := WithLp.toLp 2 fun i : ι ↦ y (some i)
    refine ⟨w, ?_⟩
    rw [mem_extendedSolutionSet_iff]
    intro b
    cases b with
    | some i =>
      simpa [w] using hy_mem (some i)
    | none =>
      have hnone : y none = P.lastDual w := by
        rw [Fintype.sum_option] at hu_sum
        have h_u_none : u none = y none := by
          have h : (P.blockG none).adjoint (y none) = u none := hy_eq none
          change (ContinuousLinearMap.id ℝ H₀).adjoint (y none) = u none at h
          rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at h
          exact h.symm
        have h_u_sum : ∑ i : ι, u (some i) = ∑ i : ι, (P.G i).adjoint (w i) :=
          Finset.sum_congr rfl fun i _ ↦ (hy_eq (some i)).symm
        rw [h_u_none, h_u_sum] at hu_sum
        rw [lastDual_def]
        exact eq_neg_of_add_eq_zero_left hu_sum
      simpa [← hnone] using hy_mem none
  · rintro ⟨w, hw⟩
    rw [mem_extendedSolutionSet_iff] at hw
    refine ⟨fun b ↦ (P.blockG b).adjoint (P.blockDual w b), ?_, P.sum_adjoint_blockDual_eq_zero w⟩
    intro b _
    exact ⟨P.blockDual w b, hw b, rfl⟩

/-- Nonemptiness of the primal zero set implies nonemptiness of the extended solution set
$\mathcal{S}$. -/
theorem extendedSolutionSet_nonempty_of_compositeZeroSet_nonempty (P : CompositeInclusion H₀ H)
    (γ : ℝ) (hne : P.compositeZeroSet.Nonempty) :
    (P.extendedSolutionSet γ).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, hw⟩ := (P.mem_compositeZeroSet_iff_exists_extendedSolutionSet γ z).mp hz
  exact ⟨⟨z, w⟩, hw⟩

end Hilbert

end CompositeInclusion

end CompositeInclusion

/-! ### 2. Main Projective Splitting Algorithm and Step-Size Bounds -/

section AlgorithmMain

universe u

/-- Scalar threshold and weight inputs $(\underline{\tau}, \overline{\tau}, \underline{\theta},
\overline{\theta}, \hat{\rho}, \hat{\delta}, \gamma)$ of the projective splitting algorithm with
backward, half-forward, and proximal-Newton steps. -/
structure SplittingThresholds where
  /-- Lower relaxation bound $\underline{\tau}$. -/
  τLow : ℝ
  /-- Upper relaxation bound $\overline{\tau}$. -/
  τHigh : ℝ
  /-- Lower proximal-Newton line-search threshold $\underline{\theta}$. -/
  θLow : ℝ
  /-- Upper proximal-Newton line-search threshold $\overline{\theta}$. -/
  θHigh : ℝ
  /-- Nominal proximal parameter $\hat{\rho} > 0$ used on lucky steps. -/
  ρHat : ℝ
  /-- Line-search safeguard parameter $\hat{\delta} > 0$. -/
  δHat : ℝ
  /-- Primal inner-product weight $\gamma > 0$. -/
  γ : ℝ
  /-- Strict positivity $0 < \underline{\tau}$. -/
  τLow_pos : 0 < τLow
  /-- Strict ordering $\underline{\tau} < \overline{\tau}$. -/
  τLow_lt_high : τLow < τHigh
  /-- Upper relaxation bound $\overline{\tau} < 2$. -/
  τHigh_lt_two : τHigh < 2
  /-- Strict positivity $0 < \underline{\theta}$. -/
  θLow_pos : 0 < θLow
  /-- Strict ordering $\underline{\theta} < \overline{\theta}$. -/
  θLow_lt_high : θLow < θHigh
  /-- Upper line-search threshold $\overline{\theta} < 2$. -/
  θHigh_lt_two : θHigh < 2
  /-- Strict positivity $\hat{\rho} > 0$. -/
  ρHat_pos : 0 < ρHat
  /-- Strict positivity $\hat{\delta} > 0$. -/
  δHat_pos : 0 < δHat
  /-- Strict positivity $\gamma > 0$. -/
  γ_pos : 0 < γ

/-- Typeclass witness `Fact (0 < cfg.γ)` extracted from `SplittingThresholds`. -/
instance (cfg : SplittingThresholds) : Fact (0 < cfg.γ) :=
  ⟨cfg.γ_pos⟩

section BlockStepAndTrace

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]

/-- Single-block inner-loop relation for block $b \in \mathrm{Option}\,\iota$ at primal iterate
$z \in H_0$ and dual block vector $w_b \in \mathcal{H}_b$, producing $(\rho_b, x_b, y_b)$ via one
of the three branches:
1. **Lucky branch**: $w_b \in T_b(G_b z)$, $\rho_b = \hat{\rho}$, $x_b = G_b z$, $y_b = w_b$;
2. **Proximal-Newton branch**: $w_b \notin T_b(G_b z)$, $b \in \mathcal{I}_{\mathcal{D}}$,
   $\rho_b > 0$, $x_b = J_{\rho_b(A_b + D_{b,(G_b z)})}(G_b z + \rho_b w_b -
   \rho_b(B_b + C_b)(G_b z))$,
   $y_b = \rho_b^{-1}(G_b z - x_b) + w_b + (B_b(x_b) - B_b(G_b z)) +
   (D_b(x_b) - D_{b,(G_b z)}(x_b))$, and $\underline{\theta} \le 4 \ell_b^2 \rho_b^2 +
   (\beta_b^{-1} + \hat{\delta}) \rho_b + (m_b \rho_b \|x_b - G_b z\|)^2 \le \overline{\theta}$;
3. **Backward/half-forward branch**: $w_b \notin T_b(G_b z)$, $b \notin \mathcal{I}_{\mathcal{D}}$,
   $\rho_b > 0$, $x_b = J_{\rho_b A_b}(G_b z + \rho_b w_b - \rho_b(B_b + C_b)(G_b z))$, and
   $y_b = \rho_b^{-1}(G_b z - x_b) + w_b + (B_b(x_b) - B_b(G_b z))$. -/
def IsAlgMainBlockStep (P : CompositeInclusion H₀ H) (cfg : SplittingThresholds)
    (b : Option ι) (z : H₀) (wb : BlockSpace H₀ H b) (ρb : ℝ)
    (xb yb : BlockSpace H₀ H b) : Prop :=
  (wb ∈ P.blockT b (P.blockG b z) ∧
      ρb = cfg.ρHat ∧ xb = P.blockG b z ∧ yb = wb) ∨
    (wb ∉ P.blockT b (P.blockG b z) ∧ b ∈ P.smoothSet ∧ 0 < ρb ∧
      xb = MonotoneOperator.resolvent
        (MonotoneOperator.opAdd (P.A b)
          (MonotoneOperator.ofFun
            (MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b)) (P.blockG b z))))
        ρb (P.blockG b z + ρb • wb -
          ρb • (P.B b (P.blockG b z) + P.C b (P.blockG b z))) ∧
      yb = ρb⁻¹ • (P.blockG b z - xb) + wb +
        (P.B b xb - P.B b (P.blockG b z)) +
        (P.D b xb -
          MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b)) (P.blockG b z) xb) ∧
      cfg.θLow ≤ 4 * (P.ℓ b : ℝ) ^ 2 * ρb ^ 2 +
        (invBeta (P.β b) + cfg.δHat) * ρb +
        ((P.m b : ℝ) * ρb * ‖xb - P.blockG b z‖) ^ 2 ∧
      4 * (P.ℓ b : ℝ) ^ 2 * ρb ^ 2 +
        (invBeta (P.β b) + cfg.δHat) * ρb +
        ((P.m b : ℝ) * ρb * ‖xb - P.blockG b z‖) ^ 2 ≤ cfg.θHigh) ∨
    (wb ∉ P.blockT b (P.blockG b z) ∧ b ∉ P.smoothSet ∧ 0 < ρb ∧
      xb = MonotoneOperator.resolvent (P.A b) ρb
        (P.blockG b z + ρb • wb -
          ρb • (P.B b (P.blockG b z) + P.C b (P.blockG b z))) ∧
      yb = ρb⁻¹ • (P.blockG b z - xb) + wb +
        (P.B b xb - P.B b (P.blockG b z)))

/-- Execution trace of the projective splitting algorithm with backward, half-forward, and
proximal-Newton steps on problem `P` with threshold inputs `cfg`. -/
structure AlgMainTrace (P : CompositeInclusion H₀ H) (cfg : SplittingThresholds) where
  /-- Primal sequence $(z^k)_{k \ge 0}$ in $H_0$. -/
  z : ℕ → H₀
  /-- Dual sequence $(w^k)_{k \ge 0}$ in $\prod_{i \in \iota} H_i$. -/
  w : ℕ → PrimalSpace H
  /-- Proximal step-size sequence $(\rho_b^k)_{k \ge 0,\, b \in \mathrm{Option}\,\iota}$. -/
  ρ : ℕ → Option ι → ℝ
  /-- Block primal resolvent points $(x_b^k)_{k \ge 0,\, b \in \mathrm{Option}\,\iota}$. -/
  x : ℕ → ∀ b : Option ι, BlockSpace H₀ H b
  /-- Block dual shadow points $(y_b^k)_{k \ge 0,\, b \in \mathrm{Option}\,\iota}$. -/
  y : ℕ → ∀ b : Option ι, BlockSpace H₀ H b
  /-- Relaxation factors $(\tau_k)_{k \ge 0}$. -/
  τ : ℕ → ℝ
  /-- Every block $b$ at iteration $k$ satisfies the inner-loop specification. -/
  block_step : ∀ k b,
    IsAlgMainBlockStep P cfg b (z k) (P.blockDual (w k) b) (ρ k b) (x k b) (y k b)
  /-- Relaxation factors satisfy $\tau_k \in [\underline{\tau}, \overline{\tau}]$. -/
  τ_mem : ∀ k, cfg.τLow ≤ τ k ∧ τ k ≤ cfg.τHigh
  /-- Projection update of $z^{k+1}$. -/
  z_succ : ∀ k,
    let uVec : PrimalSpace H :=
      WithLp.toLp 2 fun i : ι ↦ x k (some i) - P.G i (x k none)
    let vVec : H₀ := ∑ i : ι, (P.G i).adjoint (y k (some i)) + y k none
    let φVal : ℝ := ⟪z k, vVec⟫_ℝ + ∑ i : ι, ⟪w k i, uVec i⟫_ℝ -
      ∑ b : Option ι, (⟪x k b, y k b⟫_ℝ +
        (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖x k b - P.blockG b (z k)‖ ^ 2)
    let πVal : ℝ := cfg.γ⁻¹ * ‖vVec‖ ^ 2 + ∑ i : ι, ‖uVec i‖ ^ 2
    z (k + 1) = if 0 < φVal then z k - (cfg.γ⁻¹ * (τ k * (φVal / πVal))) • vVec else z k
  /-- Projection update of $w^{k+1}$. -/
  w_succ : ∀ k,
    let uVec : PrimalSpace H :=
      WithLp.toLp 2 fun i : ι ↦ x k (some i) - P.G i (x k none)
    let vVec : H₀ := ∑ i : ι, (P.G i).adjoint (y k (some i)) + y k none
    let φVal : ℝ := ⟪z k, vVec⟫_ℝ + ∑ i : ι, ⟪w k i, uVec i⟫_ℝ -
      ∑ b : Option ι, (⟪x k b, y k b⟫_ℝ +
        (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖x k b - P.blockG b (z k)‖ ^ 2)
    let πVal : ℝ := cfg.γ⁻¹ * ‖vVec‖ ^ 2 + ∑ i : ι, ‖uVec i‖ ^ 2
    w (k + 1) = if 0 < φVal then w k - (τ k * (φVal / πVal)) • uVec else w k

namespace AlgMainTrace

variable {P : CompositeInclusion H₀ H} {cfg : SplittingThresholds}

/-- Dual search-direction vector $u^k = (x_i^k - G_i x_n^k)_{i \in \iota} \in
\prod_{i \in \iota} H_i$. -/
def vecU (tr : AlgMainTrace P cfg) (k : ℕ) : PrimalSpace H :=
  WithLp.toLp 2 fun i : ι ↦ tr.x k (some i) - P.G i (tr.x k none)

@[simp]
theorem vecU_apply (tr : AlgMainTrace P cfg) (k : ℕ) (i : ι) :
    tr.vecU k i = tr.x k (some i) - P.G i (tr.x k none) :=
  rfl

/-- Primal search-direction vector $v^k = \sum_{i \in \iota} G_i^* y_i^k + y_n^k \in H_0$. -/
noncomputable def vecV (tr : AlgMainTrace P cfg) (k : ℕ) : H₀ :=
  ∑ i : ι, (P.G i).adjoint (tr.y k (some i)) + tr.y k none

/-- Definitional unfolding of `AlgMainTrace.vecV`. -/
theorem vecV_def (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.vecV k = ∑ i : ι, (P.G i).adjoint (tr.y k (some i)) + tr.y k none :=
  rfl

/-- Scalar separator evaluation $\varphi_k = \varphi_k(p^k)$ at iteration $k$. -/
noncomputable def phiVal (tr : AlgMainTrace P cfg) (k : ℕ) : ℝ :=
  ⟪tr.z k, tr.vecV k⟫_ℝ + ∑ i : ι, ⟪tr.w k i, tr.vecU k i⟫_ℝ -
    ∑ b : Option ι, (⟪tr.x k b, tr.y k b⟫_ℝ +
      (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2)

/-- Definitional unfolding of `AlgMainTrace.phiVal`. -/
theorem phiVal_def (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.phiVal k = ⟪tr.z k, tr.vecV k⟫_ℝ + ∑ i : ι, ⟪tr.w k i, tr.vecU k i⟫_ℝ -
      ∑ b : Option ι, (⟪tr.x k b, tr.y k b⟫_ℝ +
        (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2) :=
  rfl

/-- Squared gradient norm $\pi_k = \gamma^{-1} \|v^k\|^2 + \sum_{i \in \iota} \|u_i^k\|^2$. -/
noncomputable def piVal (tr : AlgMainTrace P cfg) (k : ℕ) : ℝ :=
  cfg.γ⁻¹ * ‖tr.vecV k‖ ^ 2 + ∑ i : ι, ‖tr.vecU k i‖ ^ 2

/-- Definitional unfolding of `AlgMainTrace.piVal`. -/
theorem piVal_def (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.piVal k = cfg.γ⁻¹ * ‖tr.vecV k‖ ^ 2 + ∑ i : ι, ‖tr.vecU k i‖ ^ 2 :=
  rfl

/-- Primal update formula $z^{k+1}$ expressed in terms of `vecV`, `phiVal`, and `piVal`. -/
theorem z_succ_eq (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.z (k + 1) =
      if 0 < tr.phiVal k then
        tr.z k - (cfg.γ⁻¹ * (tr.τ k * (tr.phiVal k / tr.piVal k))) • tr.vecV k
      else
        tr.z k :=
  tr.z_succ k

/-- Dual update formula $w^{k+1}$ expressed in terms of `vecU`, `phiVal`, and `piVal`. -/
theorem w_succ_eq (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.w (k + 1) =
      if 0 < tr.phiVal k then
        tr.w k - (tr.τ k * (tr.phiVal k / tr.piVal k)) • tr.vecU k
      else
        tr.w k :=
  tr.w_succ k

/-- Combined primal-dual iterate $p^k = (z^k, w^k) \in \boldsymbol{\mathcal{H}}$. -/
def iterP (tr : AlgMainTrace P cfg) (k : ℕ) : ExtendedSpace cfg.γ H₀ H :=
  ⟨tr.z k, tr.w k⟩

@[simp]
theorem iterP_fst (tr : AlgMainTrace P cfg) (k : ℕ) :
    (tr.iterP k).fst = tr.z k :=
  rfl

@[simp]
theorem iterP_snd (tr : AlgMainTrace P cfg) (k : ℕ) :
    (tr.iterP k).snd = tr.w k :=
  rfl

/-- Full dual block vector $w_b^k$ at iteration $k$ for $b \in \mathrm{Option}\,\iota$. -/
noncomputable def blockW (tr : AlgMainTrace P cfg) (k : ℕ) (b : Option ι) :
    BlockSpace H₀ H b :=
  P.blockDual (tr.w k) b

/-- Definitional unfolding of `AlgMainTrace.blockW`. -/
theorem blockW_def (tr : AlgMainTrace P cfg) (k : ℕ) (b : Option ι) :
    tr.blockW k b = P.blockDual (tr.w k) b :=
  rfl

@[simp]
theorem blockW_some (tr : AlgMainTrace P cfg) (k : ℕ) (i : ι) :
    tr.blockW k (some i) = tr.w k i :=
  rfl

@[simp]
theorem blockW_none (tr : AlgMainTrace P cfg) (k : ℕ) :
    tr.blockW k none = P.lastDual (tr.w k) :=
  rfl

/-- Per-block separator contribution
$\Delta_b^k = \langle G_b z^k - x_b^k, y_b^k - w_b^k \rangle -
\frac{1}{4\beta_b} \|x_b^k - G_b z^k\|^2$. -/
noncomputable def delta (tr : AlgMainTrace P cfg) (k : ℕ) (b : Option ι) : ℝ :=
  ⟪P.blockG b (tr.z k) - tr.x k b, tr.y k b - tr.blockW k b⟫_ℝ -
    (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2

/-- Definitional unfolding of `AlgMainTrace.delta`. -/
theorem delta_def (tr : AlgMainTrace P cfg) (k : ℕ) (b : Option ι) :
    tr.delta k b = ⟪P.blockG b (tr.z k) - tr.x k b, tr.y k b - tr.blockW k b⟫_ℝ -
      (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 :=
  rfl

end AlgMainTrace

end BlockStepAndTrace

section StepSizeBounds

universe v

/-- Uniform step-size bounds for the backward/half-forward branch on non-smooth blocks
$b \notin \mathcal{I}_{\mathcal{D}}$:
$0 < \underline{\rho}_b \le \rho_b^k \le \overline{\rho}_b < ((4\beta_b)^{-1} + \ell_b)^{-1}$
whenever $w_b^k \notin T_b(G_b z^k)$, encoded in $\mathbb{R}_{\ge 0\infty}$ so that
$((4\beta_b)^{-1} + \ell_b)^{-1} = \infty$ when $\beta_b = \infty$ and $\ell_b = 0$. -/
structure StepBounds {ι : Type*} [Fintype ι]
    {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {H : ι → Type v} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    {P : CompositeInclusion H₀ H} {cfg : SplittingThresholds}
    (tr : AlgMainTrace P cfg) where
  /-- Uniform lower step-size bounds $\underline{\rho}_b$. -/
  ρLow : Option ι → ℝ
  /-- Uniform upper step-size bounds $\overline{\rho}_b$. -/
  ρHigh : Option ι → ℝ
  /-- Strict positivity $\underline{\rho}_b > 0$ on $b \notin \mathcal{I}_{\mathcal{D}}$. -/
  ρLow_pos : ∀ b ∉ P.smoothSet, 0 < ρLow b
  /-- Ordering $\underline{\rho}_b \le \overline{\rho}_b$ on
  $b \notin \mathcal{I}_{\mathcal{D}}$. -/
  ρLow_le_high : ∀ b ∉ P.smoothSet, ρLow b ≤ ρHigh b
  /-- Lower bound $\underline{\rho}_b \le \rho_b^k$ on non-lucky steps for
  $b \notin \mathcal{I}_{\mathcal{D}}$. -/
  ρLow_le_step : ∀ k, ∀ b ∉ P.smoothSet,
    tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)) → ρLow b ≤ tr.ρ k b
  /-- Upper bound $\rho_b^k \le \overline{\rho}_b$ on non-lucky steps for
  $b \notin \mathcal{I}_{\mathcal{D}}$. -/
  step_le_ρHigh : ∀ k, ∀ b ∉ P.smoothSet,
    tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)) → tr.ρ k b ≤ ρHigh b
  /-- Extended-real step-size ceiling $\overline{\rho}_b < ((4\beta_b)^{-1} + \ell_b)^{-1}$. -/
  ρHigh_lt : ∀ b ∉ P.smoothSet,
    (ENNReal.ofReal (ρHigh b) : ℝ≥0∞) <
      (ENNReal.ofReal ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)))⁻¹

/-- For $r > 0$ and $q \ge 0$, the extended-real inequality
$\mathrm{ofReal}(r) < \mathrm{ofReal}(q)^{-1}$ holds if and only if $q < r^{-1}$. -/
theorem ennreal_ofReal_lt_inv_ofReal_iff {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) :
    (ENNReal.ofReal r : ℝ≥0∞) < (ENNReal.ofReal q)⁻¹ ↔ q < r⁻¹ := by
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_inv : (ENNReal.ofReal r)⁻¹ = ENNReal.ofReal r⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hr]
  rw [ENNReal.lt_inv_iff_lt_inv, hr_inv, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq]

/-- Multiplicative form of `ennreal_ofReal_lt_inv_ofReal_iff`: for $r > 0$ and $q \ge 0$,
$\mathrm{ofReal}(r) < \mathrm{ofReal}(q)^{-1}$ holds if and only if $r \cdot q < 1$. -/
theorem ennreal_ofReal_lt_inv_ofReal_iff_mul_lt_one {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) :
    (ENNReal.ofReal r : ℝ≥0∞) < (ENNReal.ofReal q)⁻¹ ↔ r * q < 1 := by
  rw [ennreal_ofReal_lt_inv_ofReal_iff hr hq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left h hr, mul_inv_cancel₀ hr.ne']
  · have hmul : q * r < 1 * 1 := by linarith
    have hdiv := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hr)
    rwa [mul_inv_cancel_right₀ hr.ne', one_mul, one_mul] at hdiv

end StepSizeBounds

/-! ### 3. Concrete Inhabitation Witnesses -/

section Examples

/-- Concrete nontrivial two-block composite monotone inclusion on $H_0 = \mathbb{R}$ and
$H_1 = \mathbb{R}$ (`ι = Unit`) with identity coupling $G_1 = I$, maximal monotone linear operators
$A_b(x) = \{x\}$, $1$-Lipschitz monotone $B_b(x) = x$, $1$-cocoercive $C_b(x) = x$, and active
smooth block $\mathcal{I}_{\mathcal{D}} = \{\mathrm{some}\,()\}$ with $D_{\mathrm{some}\,()}(x) = x$
and $m_{\mathrm{some}\,()} = 1$. -/
noncomputable def realCompositeInclusionExample :
    CompositeInclusion ℝ (fun _ : Unit ↦ ℝ) where
  G _ := ContinuousLinearMap.id ℝ ℝ
  A b := match b with
    | none => MonotoneOperator.ofFun id
    | some _ => MonotoneOperator.ofFun id
  B b := match b with
    | none => id
    | some _ => id
  C b := match b with
    | none => id
    | some _ => id
  D b := match b with
    | none => 0
    | some _ => id
  ℓ _ := 1
  β _ := 1
  m b := match b with
    | none => 0
    | some _ => 1
  smoothSet := {some ()}
  isMaximalMonotone_A b := by
    cases b <;>
      exact MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap
        (S := ContinuousLinearMap.id ℝ ℝ) fun x ↦ real_inner_self_nonneg
  isMonotone_B b := by
    cases b <;>
      exact isMonotoneOperator_iff.mpr fun x y ↦ real_inner_self_nonneg
  lipschitz_B b := by
    cases b <;> exact LipschitzWith.id
  β_pos _ := zero_lt_one
  isCocoercive_C b := by
    cases b <;>
      · change IsExtCocoercive ((1 : ℝ≥0) : ℝ≥0∞) (id : ℝ → ℝ)
        rw [isExtCocoercive_coe_iff, isCocoercive_iff]
        intro x y
        simp
  contDiff_D b := by
    cases b
    · exact contDiff_const
    · exact contDiff_id
  isMonotone_D b := by
    cases b
    · exact isMonotoneOperator_iff.mpr fun x y ↦ by
        change 0 ≤ ⟪(0 : ℝ) - 0, x - y⟫_ℝ
        simp
    · exact isMonotoneOperator_iff.mpr fun x y ↦ real_inner_self_nonneg
  lipschitz_fderiv_D b := by
    cases b
    · change LipschitzWith 0 (fderiv ℝ (0 : ℝ → ℝ))
      have hf : fderiv ℝ (0 : ℝ → ℝ) = 0 := by
        ext x
        simp
      rw [hf]
      exact LipschitzWith.const 0
    · change LipschitzWith 1 (fderiv ℝ (id : ℝ → ℝ))
      have hf : fderiv ℝ (id : ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
        ext x
        simp
      rw [hf]
      exact (LipschitzWith.const (ContinuousLinearMap.id ℝ ℝ)).weaken zero_le_one
  m_pos_of_mem b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    exact zero_lt_one
  m_eq_zero_of_notMem b hb := by
    cases b with
    | none => rfl
    | some u =>
      cases u
      exact (hb (Finset.mem_singleton_self _)).elim
  D_eq_zero_of_notMem b hb := by
    cases b with
    | none => rfl
    | some u =>
      cases u
      exact (hb (Finset.mem_singleton_self _)).elim

/-- Concrete threshold inputs inhabiting `SplittingThresholds` with $\underline{\tau} = 1/2$,
$\overline{\tau} = 3/2$, $\underline{\theta} = 1/2$, $\overline{\theta} = 3/2$,
$\hat{\rho} = 1$, $\hat{\delta} = 1/4$, and $\gamma = 1$. -/
noncomputable def defaultSplittingThresholdsExample : SplittingThresholds where
  τLow := 1 / 2
  τHigh := 3 / 2
  θLow := 1 / 2
  θHigh := 3 / 2
  ρHat := 1
  δHat := 1 / 4
  γ := 1
  τLow_pos := by norm_num
  τLow_lt_high := by norm_num
  τHigh_lt_two := by norm_num
  θLow_pos := by norm_num
  θLow_lt_high := by norm_num
  θHigh_lt_two := by norm_num
  ρHat_pos := by norm_num
  δHat_pos := by norm_num
  γ_pos := by norm_num

/-- Zero is a solution of `realCompositeInclusionExample`, so its extended solution set and a joint
`AlgMainTrace` + `StepBounds` pair are non-vacuously inhabited. -/
theorem zero_mem_realCompositeInclusionExample :
    (0 : ℝ) ∈ realCompositeInclusionExample.compositeZeroSet ∧
      ∃ tr : AlgMainTrace realCompositeInclusionExample defaultSplittingThresholdsExample,
        Nonempty (StepBounds tr) := by
  have hlast : realCompositeInclusionExample.lastDual 0 = 0 := by
    simp [CompositeInclusion.lastDual]
  have hmem_block : ∀ b : Option Unit,
      realCompositeInclusionExample.blockDual 0 b ∈
        realCompositeInclusionExample.blockT b
          (realCompositeInclusionExample.blockG b 0) := fun b ↦ by
    rw [CompositeInclusion.mem_blockT_iff]
    cases b with
    | none =>
      rw [CompositeInclusion.blockDual_none, hlast]
      simp [realCompositeInclusionExample]
    | some u =>
      simp [realCompositeInclusionExample]
  have hzero : (0 : ℝ) ∈ realCompositeInclusionExample.compositeZeroSet := by
    rw [realCompositeInclusionExample.mem_compositeZeroSet_iff_exists_extendedSolutionSet
      defaultSplittingThresholdsExample.γ]
    exact ⟨0, CompositeInclusion.mem_extendedSolutionSet_iff _ |>.mpr hmem_block⟩
  let tr : AlgMainTrace realCompositeInclusionExample defaultSplittingThresholdsExample :=
    { z := fun _ ↦ 0
      w := fun _ ↦ 0
      ρ := fun _ _ ↦ defaultSplittingThresholdsExample.ρHat
      x := fun _ _ ↦ 0
      y := fun _ _ ↦ 0
      τ := fun _ ↦ 1
      block_step := fun _ b ↦ Or.inl <| by
        refine ⟨hmem_block b, rfl, ?_, ?_⟩
        · cases b <;> rfl
        · cases b with
          | none => exact hlast.symm
          | some u => rfl
      τ_mem := fun _ ↦ by
        simp [defaultSplittingThresholdsExample]
        constructor <;> norm_num
      z_succ := fun _ ↦ by simp
      w_succ := fun _ ↦ by simp }
  refine ⟨hzero, tr, ⟨{
    ρLow := fun _ ↦ 1 / 4
    ρHigh := fun _ ↦ 1 / 4
    ρLow_pos := fun _ _ ↦ by norm_num
    ρLow_le_high := fun _ _ ↦ le_rfl
    ρLow_le_step := fun _ b _ hnot ↦ (hnot (hmem_block b)).elim
    step_le_ρHigh := fun _ b _ hnot ↦ (hnot (hmem_block b)).elim
    ρHigh_lt := fun b hb ↦ by
      cases b with
      | some u =>
        cases u
        exact (hb (Finset.mem_singleton_self (some ()))).elim
      | none =>
        have hinv : invBeta (realCompositeInclusionExample.β none) = 1 := by
          change invBeta ((1 : ℝ≥0) : ℝ≥0∞) = 1
          rw [invBeta_coe one_ne_zero]
          norm_num
        have hℓ : (realCompositeInclusionExample.ℓ none : ℝ) = 1 := rfl
        rw [hinv, hℓ, ennreal_ofReal_lt_inv_ofReal_iff (by norm_num) (by norm_num)]
        norm_num }⟩⟩

end Examples

end AlgorithmMain

end Papers.arxiv_2208_10680
