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

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Papers.arxiv_2208_10680.Defs
public import Papers.arxiv_2208_10680.SmoothPerturbation

/-!
# Maximal Monotonicity of Extended Solutions and Fundamental Block Graph Inequality

Maximal monotonicity of the four-operator block sums and product operators, closedness and
convexity of the Kuhn–Tucker extended solution set $\mathcal{S}$, and the fundamental per-block
three-point inner-product inequality against arbitrary elements of $\mathrm{Gr}(A_b)$ under
standard Lean axioms:

1. **Maximal monotonicity and extended solution set geometry**: maximal monotonicity of each block
   sum $T_b = A_b + B_b + C_b + D_b$ and of the product operator $R \times S$, stacked coupling
   operator $G z = (G_i z)_{i \in \iota}$ and its adjoint $G^* w = \sum_{i \in \iota} G_i^* w_i$,
   Minty variational characterization of $\mathcal{S}$, and closedness and convexity of
   $\mathcal{S}$.
2. **Graph-inclusion and three-point inner-product inequality**: positivity of all block step sizes
   $\rho_b^k > 0$, resolvent graph inclusion
   $y_b^k - (B_b + D_b)(x_b^k) - C_b(G_b z^k) \in A_b(x_b^k)$ on non-lucky steps, and the
   fundamental inner-product inequality against arbitrary $(r_b, a_b) \in \mathrm{Gr}(A_b)$.

## Main declarations

* `CompositeInclusion.couplingCLM`, `CompositeInclusion.couplingCLM_apply`,
  `CompositeInclusion.prodBlockOp`, `CompositeInclusion.prodBlockOp_def`,
  `CompositeInclusion.mem_prodBlockOp_iff`, `CompositeInclusion.isMaximalMonotone_blockT`,
  `CompositeInclusion.couplingCLM_adjoint_apply`,
  `CompositeInclusion.lastDual_eq_neg_adjoint_couplingCLM`,
  `CompositeInclusion.isMaximalMonotone_prodBlockOp`,
  `CompositeInclusion.mem_extendedSolutionSet_iff_mem_prodBlockOp`,
  `CompositeInclusion.mem_extendedSolutionSet_iff_forall_inner_nonneg`,
  `CompositeInclusion.isClosed_extendedSolutionSet`,
  `CompositeInclusion.convex_extendedSolutionSet`
* `AlgMainTrace.ρ_pos`, `AlgMainTrace.sub_mem_A_of_not_lucky`,
  `AlgMainTrace.inner_sub_le_quarter_invBeta_of_mem_A`

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`):
* , , , ,
  , , :
  `CompositeInclusion.isMaximalMonotone_blockT`, `CompositeInclusion.couplingCLM`,
  `CompositeInclusion.prodBlockOp`, `CompositeInclusion.isMaximalMonotone_prodBlockOp`,
  `CompositeInclusion.mem_extendedSolutionSet_iff_mem_prodBlockOp`,
  `CompositeInclusion.mem_extendedSolutionSet_iff_forall_inner_nonneg`,
  `CompositeInclusion.isClosed_extendedSolutionSet`,
  `CompositeInclusion.convex_extendedSolutionSet`.
* , : `AlgMainTrace.ρ_pos`,
  `AlgMainTrace.sub_mem_A_of_not_lucky`, `AlgMainTrace.inner_sub_le_quarter_invBeta_of_mem_A`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

universe u

/-! ### 1. Maximal Monotonicity of `blockT`, Coupling Operator, and Extended Solution Set -/

namespace CompositeInclusion

section PreHilbert

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Stacked primal-to-dual continuous linear coupling operator
$G : H_0 \to \prod_{i \in \iota} H_i$ sending $z \mapsto (G_i z)_{i \in \iota}$. -/
noncomputable def couplingCLM (P : CompositeInclusion H₀ H) : H₀ →L[ℝ] PrimalSpace H :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ P.G i z
      map_add' := fun z₁ z₂ ↦ by ext i; simp
      map_smul' := fun c z ↦ by ext i; simp }
    (√(∑ i : ι, ‖P.G i‖ ^ 2))
    fun z ↦ by
      have hsq : ‖(WithLp.toLp 2 fun i ↦ P.G i z : PrimalSpace H)‖ ^ 2 ≤
          (√(∑ i : ι, ‖P.G i‖ ^ 2) * ‖z‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : ‖P.G i z‖ ≤ ‖P.G i‖ * ‖z‖ := (P.G i).le_opNorm z
        calc ‖P.G i z‖ ^ 2 ≤ (‖P.G i‖ * ‖z‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = ‖P.G i‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Coordinate evaluation of `CompositeInclusion.couplingCLM`. -/
@[simp]
theorem couplingCLM_apply (P : CompositeInclusion H₀ H) (z : H₀) (i : ι) :
    P.couplingCLM z i = P.G i z :=
  rfl

/-- Combined $L^2$-product operator $R \times S$ on $H_0 \times \prod_{i \in \iota} H_i$, where
$R = T_{\mathrm{none}}$ and $S = \prod_{i \in \iota} T_{\mathrm{some}\,i}$. -/
def prodBlockOp (P : CompositeInclusion H₀ H) :
    WithLp 2 (H₀ × PrimalSpace H) → Set (WithLp 2 (H₀ × PrimalSpace H)) :=
  MonotoneOperator.prodPairOp (P.blockT none) (depProdOp fun i ↦ P.blockT (some i))

/-- Definitional unfolding of `CompositeInclusion.prodBlockOp`. -/
theorem prodBlockOp_def (P : CompositeInclusion H₀ H) :
    P.prodBlockOp =
      MonotoneOperator.prodPairOp (P.blockT none) (depProdOp fun i ↦ P.blockT (some i)) :=
  rfl

/-- Membership characterization for `CompositeInclusion.prodBlockOp`. -/
@[simp, grind =]
theorem mem_prodBlockOp_iff (P : CompositeInclusion H₀ H)
    {z w : WithLp 2 (H₀ × PrimalSpace H)} :
    w ∈ P.prodBlockOp z ↔
      w.ofLp.1 ∈ P.blockT none z.ofLp.1 ∧ ∀ i, w.ofLp.2 i ∈ P.blockT (some i) (z.ofLp.2 i) := by
  rw [prodBlockOp_def, MonotoneOperator.mem_prodPairOp_iff, mem_depProdOp_iff]

end PreHilbert

section Hilbert

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]

/-- Each four-operator block sum $T_b = A_b + B_b + C_b + D_b$ is maximally monotone. -/
theorem isMaximalMonotone_blockT (P : CompositeInclusion H₀ H) (b : Option ι) :
    MonotoneOperator.IsMaximalMonotone (P.blockT b) := by
  have hAB : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd (P.A b) (MonotoneOperator.ofFun (P.B b))) :=
    (P.isMaximalMonotone_A b).add_ofFun_of_lipschitzWith (P.isMonotone_B b) (P.lipschitz_B b)
  have hABC : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd
        (MonotoneOperator.opAdd (P.A b) (MonotoneOperator.ofFun (P.B b)))
        (MonotoneOperator.ofFun (P.C b))) :=
    hAB.add_ofFun_of_lipschitzWith
      ((P.isCocoercive_C b).isMonotoneOperator (P.β_pos b))
      ((P.isCocoercive_C b).lipschitzWith (P.β_pos b))
  have hABCD : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd
        (MonotoneOperator.opAdd
          (MonotoneOperator.opAdd (P.A b) (MonotoneOperator.ofFun (P.B b)))
          (MonotoneOperator.ofFun (P.C b)))
        (MonotoneOperator.ofFun (P.D b))) :=
    isMaximalMonotone_opAdd_of_contDiff_lipschitz_fderiv hABC
      (P.contDiff_D b) (P.isMonotone_D b) (P.lipschitz_fderiv_D b)
  rw [MonotoneOperator.opAdd_assoc (P.A b), MonotoneOperator.opAdd_ofFun,
    MonotoneOperator.opAdd_assoc (P.A b), MonotoneOperator.opAdd_ofFun] at hABCD
  rwa [P.blockT_def]

/-- Adjoint formula $G^* w = \sum_{i \in \iota} G_i^* w_i$ for the stacked coupling operator. -/
theorem couplingCLM_adjoint_apply (P : CompositeInclusion H₀ H) (w : PrimalSpace H) :
    P.couplingCLM.adjoint w = ∑ i : ι, (P.G i).adjoint (w i) := by
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [couplingCLM_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The dependent dual vector $w_n = -\sum_{i \in \iota} G_i^* w_i$ equals $-G^* w$. -/
theorem lastDual_eq_neg_adjoint_couplingCLM (P : CompositeInclusion H₀ H) (w : PrimalSpace H) :
    P.lastDual w = -P.couplingCLM.adjoint w := by
  rw [P.lastDual_def, P.couplingCLM_adjoint_apply]

/-- The combined product operator $R \times S$ is maximally monotone. -/
theorem isMaximalMonotone_prodBlockOp (P : CompositeInclusion H₀ H) :
    MonotoneOperator.IsMaximalMonotone P.prodBlockOp :=
  (P.isMaximalMonotone_blockT none).prodPairOp
    (isMaximalMonotone_depProdOp fun i ↦ P.isMaximalMonotone_blockT (some i))

/-- Membership $(z, w) \in \mathcal{S}$ holds if and only if
$(-G^* w, w) \in (R \times S)(z, G z)$. -/
theorem mem_extendedSolutionSet_iff_mem_prodBlockOp (P : CompositeInclusion H₀ H) {γ : ℝ}
    {p : ExtendedSpace γ H₀ H} :
    p ∈ P.extendedSolutionSet γ ↔
      WithLp.toLp 2 (-P.couplingCLM.adjoint p.snd, p.snd) ∈
        P.prodBlockOp (WithLp.toLp 2 (p.fst, P.couplingCLM p.fst)) := by
  rw [P.mem_extendedSolutionSet_iff, P.mem_prodBlockOp_iff]
  simp only [couplingCLM_apply]
  constructor
  · intro h
    refine ⟨?_, fun i ↦ h (some i)⟩
    have hnone := h none
    simpa [P.lastDual_eq_neg_adjoint_couplingCLM] using hnone
  · rintro ⟨hnone, hsome⟩ b
    cases b with
    | none => simpa [P.lastDual_eq_neg_adjoint_couplingCLM] using hnone
    | some i => exact hsome i

/-- Minty variational characterization of the extended solution set $\mathcal{S}$ via the
monotonicity pairing of $R \times S$. -/
theorem mem_extendedSolutionSet_iff_forall_inner_nonneg (P : CompositeInclusion H₀ H) {γ : ℝ}
    {p : ExtendedSpace γ H₀ H} :
    p ∈ P.extendedSolutionSet γ ↔
      ∀ r : H₀, ∀ s : PrimalSpace H, ∀ u : H₀, ∀ v : PrimalSpace H,
        u ∈ P.blockT none r → (∀ i, v i ∈ P.blockT (some i) (s i)) →
          0 ≤ ⟪WithLp.toLp 2 (r, s) - WithLp.toLp 2 (p.fst, P.couplingCLM p.fst),
            WithLp.toLp 2 (u, v) - WithLp.toLp 2 (-P.couplingCLM.adjoint p.snd, p.snd)⟫_ℝ := by
  rw [P.mem_extendedSolutionSet_iff_mem_prodBlockOp]
  constructor
  · intro hp r s u v hu hv
    have huv : WithLp.toLp 2 (u, v) ∈ P.prodBlockOp (WithLp.toLp 2 (r, s)) :=
      P.mem_prodBlockOp_iff.mpr ⟨hu, hv⟩
    exact P.isMaximalMonotone_prodBlockOp.isSetMonotone huv hp
  · intro h
    refine P.isMaximalMonotone_prodBlockOp.mem_of_monotone fun y w hw ↦ ?_
    obtain ⟨hw1, hw2⟩ := P.mem_prodBlockOp_iff.mp hw
    have hy : y = WithLp.toLp 2 (y.ofLp.1, y.ofLp.2) := by
      apply (WithLp.ofLp_injective 2).eq_iff.mp
      exact Prod.mk.eta.symm
    have hw_eta : w = WithLp.toLp 2 (w.ofLp.1, w.ofLp.2) := by
      apply (WithLp.ofLp_injective 2).eq_iff.mp
      exact Prod.mk.eta.symm
    have hineq := h y.ofLp.1 y.ofLp.2 w.ofLp.1 w.ofLp.2 hw1 hw2
    rw [← hy, ← hw_eta] at hineq
    have hneg :
        ⟪WithLp.toLp 2 (p.fst, P.couplingCLM p.fst) - y,
          WithLp.toLp 2 (-P.couplingCLM.adjoint p.snd, p.snd) - w⟫_ℝ =
        ⟪y - WithLp.toLp 2 (p.fst, P.couplingCLM p.fst),
          w - WithLp.toLp 2 (-P.couplingCLM.adjoint p.snd, p.snd)⟫_ℝ := by
      rw [← neg_sub y, ← neg_sub w, inner_neg_left, inner_neg_right, neg_neg]
    rwa [hneg]

private theorem inner_prodBlockOp_eq (P : CompositeInclusion H₀ H) {γ : ℝ}
    (p : ExtendedSpace γ H₀ H) (r : H₀) (s : PrimalSpace H) (u : H₀) (v : PrimalSpace H) :
    ⟪WithLp.toLp 2 (r, s) - WithLp.toLp 2 (p.fst, P.couplingCLM p.fst),
      WithLp.toLp 2 (u, v) - WithLp.toLp 2 (-P.couplingCLM.adjoint p.snd, p.snd)⟫_ℝ =
      (⟪r, u⟫_ℝ + ⟪s, v⟫_ℝ) +
        (⟪P.couplingCLM r - s, p.snd⟫_ℝ - ⟪u + P.couplingCLM.adjoint v, p.fst⟫_ℝ) := by
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add]
  have hadj_p : ⟪p.fst, P.couplingCLM.adjoint p.snd⟫_ℝ = ⟪P.couplingCLM p.fst, p.snd⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right P.couplingCLM p.fst p.snd
  have hadj_r : ⟪r, P.couplingCLM.adjoint p.snd⟫_ℝ = ⟪P.couplingCLM r, p.snd⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right P.couplingCLM r p.snd
  have hadj_v : ⟪P.couplingCLM p.fst, v⟫_ℝ = ⟪p.fst, P.couplingCLM.adjoint v⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right P.couplingCLM p.fst v).symm
  rw [inner_sub_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_right,
    inner_sub_right, hadj_p, hadj_r, hadj_v, inner_sub_left, inner_add_left,
    real_inner_comm p.fst u, real_inner_comm p.fst (P.couplingCLM.adjoint v)]
  ring

/-- The extended solution set $\mathcal{S}$ is closed in `ExtendedSpace γ H₀ H` for $\gamma > 0$. -/
theorem isClosed_extendedSolutionSet (P : CompositeInclusion H₀ H) (γ : ℝ) [Fact (0 < γ)] :
    IsClosed (P.extendedSolutionSet γ) := by
  have heq : P.extendedSolutionSet γ =
      ⋂ (r : H₀) (s : PrimalSpace H) (u : H₀) (v : PrimalSpace H)
        (_ : u ∈ P.blockT none r) (_ : ∀ i, v i ∈ P.blockT (some i) (s i)),
        {p : ExtendedSpace γ H₀ H |
          0 ≤ (⟪r, u⟫_ℝ + ⟪s, v⟫_ℝ) +
            (⟪P.couplingCLM r - s, p.snd⟫_ℝ - ⟪u + P.couplingCLM.adjoint v, p.fst⟫_ℝ)} := by
    ext p
    simp only [P.mem_extendedSolutionSet_iff_forall_inner_nonneg, mem_iInter, Set.mem_ofPred_eq,
      P.inner_prodBlockOp_eq]
  rw [heq]
  refine isClosed_iInter fun r ↦ isClosed_iInter fun s ↦ isClosed_iInter fun u ↦
    isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous fun p : ExtendedSpace γ H₀ H ↦
      (⟪r, u⟫_ℝ + ⟪s, v⟫_ℝ) +
        (⟪P.couplingCLM r - s, p.snd⟫_ℝ - ⟪u + P.couplingCLM.adjoint v, p.fst⟫_ℝ) := by
    have h1 : Continuous fun p : ExtendedSpace γ H₀ H ↦ ⟪P.couplingCLM r - s, p.snd⟫_ℝ :=
      ((innerSL ℝ (P.couplingCLM r - s)).comp
        (WeightedHilbertProd.sndCLM γ H₀ (PrimalSpace H))).continuous
    have h2 : Continuous fun p : ExtendedSpace γ H₀ H ↦ ⟪u + P.couplingCLM.adjoint v, p.fst⟫_ℝ :=
      ((innerSL ℝ (u + P.couplingCLM.adjoint v)).comp
        (WeightedHilbertProd.fstCLM γ H₀ (PrimalSpace H))).continuous
    exact continuous_const.add (h1.sub h2)
  exact isClosed_le continuous_const hcont

/-- The extended solution set $\mathcal{S}$ is convex over $\mathbb{R}$. -/
theorem convex_extendedSolutionSet (P : CompositeInclusion H₀ H) (γ : ℝ) :
    Convex ℝ (P.extendedSolutionSet γ) := by
  have heq : P.extendedSolutionSet γ =
      ⋂ (r : H₀) (s : PrimalSpace H) (u : H₀) (v : PrimalSpace H)
        (_ : u ∈ P.blockT none r) (_ : ∀ i, v i ∈ P.blockT (some i) (s i)),
        {p : ExtendedSpace γ H₀ H |
          -(⟪r, u⟫_ℝ + ⟪s, v⟫_ℝ) ≤
            ⟪P.couplingCLM r - s, p.snd⟫_ℝ - ⟪u + P.couplingCLM.adjoint v, p.fst⟫_ℝ} := by
    ext p
    simp only [P.mem_extendedSolutionSet_iff_forall_inner_nonneg, mem_iInter, Set.mem_ofPred_eq,
      P.inner_prodBlockOp_eq]
    refine forall₄_congr fun r s u v ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    constructor <;> intro h <;> linarith
  rw [heq]
  refine convex_iInter fun r ↦ convex_iInter fun s ↦ convex_iInter fun u ↦
    convex_iInter fun v ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦ ?_
  let L : ExtendedSpace γ H₀ H →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ⟪P.couplingCLM r - s, p.snd⟫_ℝ - ⟪u + P.couplingCLM.adjoint v, p.fst⟫_ℝ
      map_add' := fun p q ↦ by
        simp only [WeightedHilbertProd.fst_add, WeightedHilbertProd.snd_add, inner_add_right]
        ring
      map_smul' := fun c p ↦ by
        simp only [WeightedHilbertProd.fst_smul, WeightedHilbertProd.snd_smul,
          real_inner_smul_right, RingHom.id_apply]
        ring }
  exact (convex_Ici (-(⟪r, u⟫_ℝ + ⟪s, v⟫_ℝ))).linear_preimage L

end Hilbert

end CompositeInclusion

/-! ### 2. Fundamental Block Graph Inclusion and Three-Point Monotone Inequality -/

namespace AlgMainTrace

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]
  {P : CompositeInclusion H₀ H} {cfg : SplittingThresholds}

/-- Every block step size $\rho_b^k$ in an execution trace is strictly positive. -/
theorem ρ_pos (tr : AlgMainTrace P cfg) (k : ℕ) (b : Option ι) : 0 < tr.ρ k b := by
  rcases tr.block_step k b with ⟨_, hρ, _, _⟩ | ⟨_, _, hρ, _⟩ | ⟨_, _, hρ, _⟩
  · exact hρ ▸ cfg.ρHat_pos
  · exact hρ
  · exact hρ

/-- On any non-lucky block step ($w_b^k \notin T_b(G_b z^k)$), the resolvent update satisfies the
graph inclusion $y_b^k - (B_b(x_b^k) + D_b(x_b^k)) - C_b(G_b z^k) \in A_b(x_b^k)$. -/
theorem sub_mem_A_of_not_lucky (tr : AlgMainTrace P cfg) (k : ℕ) {b : Option ι}
    (h : tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k))) :
    tr.y k b - (P.B b (tr.x k b) + P.D b (tr.x k b)) - P.C b (P.blockG b (tr.z k)) ∈
      P.A b (tr.x k b) := by
  rcases tr.block_step k b with ⟨hmem, -⟩ | ⟨_, _, hρ, hx, hy, _, _⟩ | ⟨_, hb, hρ, hx, hy⟩
  · exact (h hmem).elim
  · let u := P.blockG b (tr.z k)
    let wb := P.blockDual (tr.w k) b
    let s := u + tr.ρ k b • wb - tr.ρ k b • (P.B b u + P.C b u)
    let L := MonotoneOperator.linearization (P.D b) (fderiv ℝ (P.D b)) u
    have hM := isMaximalMonotone_opAdd_linearization (P.isMaximalMonotone_A b)
      (P.contDiff_D b) (P.isMonotone_D b) u
    have hmem := hM.sub_resolvent_mem hρ s
    change (tr.ρ k b)⁻¹ • (s - _) ∈
      MonotoneOperator.opAdd (P.A b) (MonotoneOperator.ofFun L) _ at hmem
    rw [← hx, MonotoneOperator.mem_opAdd_iff] at hmem
    obtain ⟨a, ha, v, hv, hsum⟩ := hmem
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    subst hv
    have hs_eq : (tr.ρ k b)⁻¹ • (s - tr.x k b) =
        (tr.ρ k b)⁻¹ • (u - tr.x k b) + (wb - P.B b u - P.C b u) := by
      have hs_sub : s - tr.x k b = (u - tr.x k b) + tr.ρ k b • (wb - P.B b u - P.C b u) := by
        dsimp only [s]
        rw [smul_sub, smul_sub, smul_add]
        abel
      rw [hs_sub, smul_add, inv_smul_smul₀ hρ.ne']
    have ha_eq : tr.y k b - (P.B b (tr.x k b) + P.D b (tr.x k b)) - P.C b u = a := by
      rw [hy]
      change (tr.ρ k b)⁻¹ • (u - tr.x k b) + wb + (P.B b (tr.x k b) - P.B b u) +
          (P.D b (tr.x k b) - L (tr.x k b)) - (P.B b (tr.x k b) + P.D b (tr.x k b)) -
          P.C b u = a
      rw [hs_eq] at hsum
      have h_a : a = ((tr.ρ k b)⁻¹ • (u - tr.x k b) + (wb - P.B b u - P.C b u)) -
          L (tr.x k b) := eq_sub_of_add_eq hsum
      rw [h_a]
      abel
    rwa [ha_eq]
  · let u := P.blockG b (tr.z k)
    let wb := P.blockDual (tr.w k) b
    let s := u + tr.ρ k b • wb - tr.ρ k b • (P.B b u + P.C b u)
    have hmem := (P.isMaximalMonotone_A b).sub_resolvent_mem hρ s
    change (tr.ρ k b)⁻¹ • (s - _) ∈ P.A b _ at hmem
    rw [← hx] at hmem
    have hD0 : P.D b (tr.x k b) = 0 := by
      rw [P.D_eq_zero_of_notMem b hb]
      rfl
    have hs_eq : (tr.ρ k b)⁻¹ • (s - tr.x k b) =
        tr.y k b - (P.B b (tr.x k b) + P.D b (tr.x k b)) - P.C b u := by
      have hs_sub : s - tr.x k b = (u - tr.x k b) + tr.ρ k b • (wb - P.B b u - P.C b u) := by
        dsimp only [s]
        rw [smul_sub, smul_sub, smul_add]
        abel
      rw [hs_sub, smul_add, inv_smul_smul₀ hρ.ne', hD0, hy]
      change (tr.ρ k b)⁻¹ • (u - tr.x k b) + (wb - P.B b u - P.C b u) =
        (tr.ρ k b)⁻¹ • (u - tr.x k b) + wb + (P.B b (tr.x k b) - P.B b u) -
          (P.B b (tr.x k b) + 0) - P.C b u
      abel
    rwa [← hs_eq]

/-- Fundamental block inner-product inequality: for every $(r, a) \in \mathrm{Gr}(A_b)$,
$\langle r - x_b^k, y_b^k - (B_b + C_b + D_b)(r) - a \rangle \le
\frac{1}{4\beta_b} \|x_b^k - G_b z^k\|^2$. -/
theorem inner_sub_le_quarter_invBeta_of_mem_A (tr : AlgMainTrace P cfg)
    (k : ℕ) (b : Option ι) {r a : BlockSpace H₀ H b} (ha : a ∈ P.A b r) :
    ⟪r - tr.x k b, tr.y k b - (P.B b r + P.C b r + P.D b r) - a⟫_ℝ ≤
      (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 := by
  by_cases hlucky : tr.blockW k b ∈ P.blockT b (P.blockG b (tr.z k))
  · rcases tr.block_step k b with ⟨_, _, hx, hy⟩ | ⟨hnmem, -⟩ | ⟨hnmem, -⟩
    · have hy_mem : tr.y k b ∈ P.blockT b (tr.x k b) := by
        rw [hx, hy]
        exact hlucky
      have hr_mem : a + (P.B b r + P.C b r + P.D b r) ∈ P.blockT b r := by
        rw [P.mem_blockT_iff, add_sub_cancel_right]
        exact ha
      have hmono := (P.isMaximalMonotone_blockT b).isSetMonotone hr_mem hy_mem
      have hneg : tr.y k b - (P.B b r + P.C b r + P.D b r) - a =
          -((a + (P.B b r + P.C b r + P.D b r)) - tr.y k b) := by abel
      rw [hneg, inner_neg_right]
      rw [hx] at hmono ⊢
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      linarith
    · exact (hnmem hlucky).elim
    · exact (hnmem hlucky).elim
  · have ha_x := tr.sub_mem_A_of_not_lucky k hlucky
    have hA_in :
        ⟪r - tr.x k b,
          tr.y k b - (P.B b (tr.x k b) + P.D b (tr.x k b)) - P.C b (P.blockG b (tr.z k)) - a⟫_ℝ ≤
          0 := by
      have hm := (P.isMaximalMonotone_A b).isSetMonotone ha ha_x
      have hneg :
          tr.y k b - (P.B b (tr.x k b) + P.D b (tr.x k b)) - P.C b (P.blockG b (tr.z k)) - a =
          -(a - (tr.y k b - (P.B b (tr.x k b) + P.D b (tr.x k b)) -
            P.C b (P.blockG b (tr.z k)))) := by abel
      rw [hneg, inner_neg_right]
      linarith
    have hB_in : ⟪r - tr.x k b, P.B b (tr.x k b) - P.B b r⟫_ℝ ≤ 0 := by
      have hm : 0 ≤ ⟪P.B b r - P.B b (tr.x k b), r - tr.x k b⟫_ℝ :=
        P.isMonotone_B b r (tr.x k b)
      rw [real_inner_comm, ← neg_sub (P.B b (tr.x k b)), inner_neg_right] at hm
      linarith
    have hD_in : ⟪r - tr.x k b, P.D b (tr.x k b) - P.D b r⟫_ℝ ≤ 0 := by
      have hm : 0 ≤ ⟪P.D b r - P.D b (tr.x k b), r - tr.x k b⟫_ℝ :=
        P.isMonotone_D b r (tr.x k b)
      rw [real_inner_comm, ← neg_sub (P.D b (tr.x k b)), inner_neg_right] at hm
      linarith
    have hC_in :
        ⟪r - tr.x k b, P.C b (P.blockG b (tr.z k)) - P.C b r⟫_ℝ ≤
          (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 :=
      (P.isCocoercive_C b).inner_sub_le_quarter_invBeta (P.β_pos b) r (tr.x k b)
        (P.blockG b (tr.z k))
    have hsplit :
        ⟪r - tr.x k b, tr.y k b - (P.B b r + P.C b r + P.D b r) - a⟫_ℝ =
          ⟪r - tr.x k b,
            tr.y k b - (P.B b (tr.x k b) + P.D b (tr.x k b)) -
              P.C b (P.blockG b (tr.z k)) - a⟫_ℝ +
            ⟪r - tr.x k b, P.B b (tr.x k b) - P.B b r⟫_ℝ +
            ⟪r - tr.x k b, P.D b (tr.x k b) - P.D b r⟫_ℝ +
            ⟪r - tr.x k b, P.C b (P.blockG b (tr.z k)) - P.C b r⟫_ℝ := by
      rw [← inner_add_right, ← inner_add_right, ← inner_add_right]
      congr 1
      abel
    linarith

end AlgMainTrace

end Papers.arxiv_2208_10680
