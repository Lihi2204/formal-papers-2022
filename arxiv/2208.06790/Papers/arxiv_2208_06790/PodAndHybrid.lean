module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalchin Efendiev, Wing Tat Leung, Wenyuan
   Li, Zecheng Zhang, "Hybrid explicit-implicit learning for multiscale problems with time
   dependent source", arXiv:2208.06790 (v1), https://arxiv.org/abs/2208.06790, DOI:
   https://doi.org/10.1016/j.cnsns.2022.107081. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.ModelReduction.SvdPod
public import Papers.arxiv_2208_06790.Defs

/-!
# POD Coordinate Reduction, Neural Network Space, and Hybrid Explicit-Implicit Model

This module formalizes Section 3's Proper Orthogonal Decomposition (POD) snapshot matrix and
coordinate reduction (`\label{minimization}` and `\label{PODdef}`), the target parameter-to-POD
trajectory map `h : W → ℝ^{l(N-1)}`, the feedforward neural-network hypothesis space `𝒩_{k, D}^σ`,
the hybrid explicit-implicit learned trajectory `u_{H, l}`, and Section 4's relative `L²` error
metrics `e₁, e₂, e₃, e₄` from Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, and Zecheng Zhang,
*Hybrid explicit-implicit learning for multiscale problems with time dependent source*
(`arXiv:2208.06790v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06790.coarseSnapshotMatrix`,
  `Papers.arxiv_2208_06790.coarseSnapshotMatrix_svd_eq`,
  `Papers.arxiv_2208_06790.coarseSnapshotMatrix_pod_optimal`,
  `Papers.arxiv_2208_06790.podCoordReduced`,
  `Papers.arxiv_2208_06790.podCoordReduced_orthonormal`,
  `Papers.arxiv_2208_06790.continuous_podTrajectoryProj`:
  snapshot matrix `S ∈ ℝ^{d₁ × ((N-1)M)}` (line 360), SVD relation `Y_lᵀ S Z = Σ_l`, POD
  best-rank-`l` optimality (`\label{minimization}`, line 343), reduced coordinate formula
  `(Pᵀ P)⁻¹ Pᵀ u` (`\label{PODdef}`, line 368), and continuity of the trajectory POD projector `𝒫`
  (line 670).
* `Papers.arxiv_2208_06790.podPackEquiv`, `Papers.arxiv_2208_06790.podTrajectoryProj`,
  `Papers.arxiv_2208_06790.podTrajectoryMap`:
  lexicographic output packing and target map `h : (Fin k → ℝ) → (Fin (l * (N - 1)) → ℝ)`
  (lines 392–395 and 659–670).
* `Papers.arxiv_2208_06790.neuralNetSpace`, `Papers.arxiv_2208_06790.podLift`,
  `Papers.arxiv_2208_06790.hybridLearnedTrajectory`,
  `Papers.arxiv_2208_06790.relErrorPercent`:
  feedforward neural-network space `𝒩_{k, D}^σ` (lines 378–400), POD coarse lifting `P u'`
  (line 370), hybrid explicit-implicit trajectory `u_{H, l}` (line 538 and Figure 3.1), and
  percentage relative `L²` errors `e₁..e₄` (lines 545–549).

## Source correspondence

* `paper17.tex` (`arXiv:2208.06790v1`):
  * Section 3, Equations `\label{minimization}` (line 343) and `\label{PODdef}`
    (line 368), snapshot matrix `S` (line 360), neural network layers (lines 378–396), and Figure
    `\label{flowchart}`.
  * Section 4, `u_{H, l}`, `u_{H, c}`, `u_{H, f}` and `e₁..e₄` (lines 537–549).
  * Appendix A, decomposition `h = 𝒫 ∘ h₂ ∘ h₁` and continuity of `𝒫`
    (lines 665–671).

## Formalization Notes

None in this module (in Equation `\label{minimization}`, `paper17.tex` line 343 writes dummy index
`y_l` inside `\sum_{i=1}^l`, which is formalized with the intended summation index `i : Fin l`).
-/

public section

open scoped InnerProductSpace BigOperators Matrix
open PaperLib

namespace Papers.arxiv_2208_06790

/-! ### 1. Snapshot Matrix, SVD Factorization, and POD Coordinates -/

section PodSnapshotModel

/-- Concatenated training coarse-solution snapshot matrix
`S = (u_{H, 1, 1}^2, ..., u_{H, 1, 1}^N, ..., u_{H, M, 1}^2, ..., u_{H, M, 1}^N)` of size
`d₁ × (M * (N - 1))` (`paper17.tex` lines 359–362). -/
def coarseSnapshotMatrix {d₁ M N : ℕ}
    (trainCols : Fin M → Fin (N - 1) → Fin d₁ → ℝ) :
    Matrix (Fin d₁) (Fin (M * (N - 1))) ℝ :=
  Matrix.of fun r col ↦
    let p := finProdFinEquiv.symm col
    trainCols p.1 p.2 r

@[simp, grind =]
theorem coarseSnapshotMatrix_apply {d₁ M N : ℕ}
    (trainCols : Fin M → Fin (N - 1) → Fin d₁ → ℝ) (r : Fin d₁) (m : Fin M) (s : Fin (N - 1)) :
    coarseSnapshotMatrix trainCols r (finProdFinEquiv (m, s)) = trainCols m s r := by
  simp only [coarseSnapshotMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- SVD matrix identity `Y_lᵀ * S * Z = Σ_l` and full reconstruction `S = Y_c * Σ_c * Zᵀ` for any
snapshot matrix `X : Matrix (Fin d) (Fin c) ℝ` (`paper17.tex` lines 347–355). -/
theorem coarseSnapshotMatrix_svd_eq {d c : ℕ} (X : Matrix (Fin d) (Fin c) ℝ)
    {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (ReducedOrder.snapshotCols X) σ a)
    {l : ℕ} (hl : l ≤ c) :
    (ReducedOrder.svdLeftMatrix X σ a l hl)ᵀ * X * ReducedOrder.svdRightMatrix a =
        ReducedOrder.svdSigmaMatrix c l σ ∧
      X = ReducedOrder.svdLeftMatrix X σ a c le_rfl *
        ReducedOrder.svdSigmaMatrix c c σ * (ReducedOrder.svdRightMatrix a)ᵀ :=
  ⟨ReducedOrder.transpose_svdLeftMatrix_mul_mul_svdRightMatrix heig hl,
    ReducedOrder.eq_svdLeftMatrix_mul_svdSigmaMatrix_mul_transpose heig⟩

/-- **POD Minimization Optimality (`\label{minimization}`, `paper17.tex` lines 342–356).**
The leading `l` spatial covariance eigenvectors `y_i = svdLeftMode X σ a i` minimize the sum of
squared Euclidean projection residuals `∑_j ‖x_j - ∑_{i=1}^l ⟪x_j, ψ_i⟫ ψ_i‖²` among all
orthonormal `l`-frames `ψ` in `EuclideanSpace ℝ (Fin d)`. -/
theorem coarseSnapshotMatrix_pod_optimal {d c : ℕ} (X : Matrix (Fin d) (Fin c) ℝ)
    {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (ReducedOrder.snapshotCols X) σ a)
    {l : ℕ} (hl : l ≤ c) {ψ : Fin l → EuclideanSpace ℝ (Fin d)} (hψ : Orthonormal ℝ ψ) :
    ∑ j : Fin c,
        ‖ReducedOrder.snapshotCols X j -
          ∑ i : Fin l,
            ⟪ReducedOrder.snapshotCols X j,
              WithLp.toLp 2 (ReducedOrder.svdLeftMode X σ a (Fin.castLE hl i))⟫_ℝ •
              WithLp.toLp 2 (ReducedOrder.svdLeftMode X σ a (Fin.castLE hl i))‖ ^ 2 ≤
      ∑ j : Fin c,
        ‖ReducedOrder.snapshotCols X j -
          ∑ i : Fin l, ⟪ReducedOrder.snapshotCols X j, ψ i⟫_ℝ • ψ i‖ ^ 2 :=
  ReducedOrder.sum_norm_sub_sum_inner_svdLeftMode_sq_le heig hl hψ

/-- Reduced-dimensional POD coordinate map `u' = (Pᵀ P)⁻¹ Pᵀ u ∈ ℝ^l` (`\label{PODdef}`,
`paper17.tex` line 368). -/
noncomputable def podCoordReduced {d₁ l : ℕ} (P : Matrix (Fin d₁) (Fin l) ℝ)
    (u : Fin d₁ → ℝ) : Fin l → ℝ :=
  ReducedOrder.podCoordProj P u

theorem podCoordReduced_def {d₁ l : ℕ} (P : Matrix (Fin d₁) (Fin l) ℝ) (u : Fin d₁ → ℝ) :
    podCoordReduced P u = (Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u) :=
  ReducedOrder.podCoordProj_def P u

@[simp, grind =]
theorem podCoordReduced_eq_podCoordProj {d₁ l : ℕ} (P : Matrix (Fin d₁) (Fin l) ℝ)
    (u : Fin d₁ → ℝ) :
    podCoordReduced P u = ReducedOrder.podCoordProj P u := by
  rfl

/-- When the POD basis matrix `P` has orthonormal columns (`Pᵀ * P = 1`), `(Pᵀ P)⁻¹ Pᵀ u` reduces
to `Pᵀ *ᵥ u`. -/
theorem podCoordReduced_orthonormal {d₁ l : ℕ} {P : Matrix (Fin d₁) (Fin l) ℝ}
    (hP : Pᵀ * P = 1) (u : Fin d₁ → ℝ) :
    podCoordReduced P u = Pᵀ *ᵥ u :=
  ReducedOrder.podCoordProj_eq_transpose_mulVec hP u

end PodSnapshotModel

/-! ### 2. Flattened POD Trajectory Map `h : W → ℝ^{l(N-1)}` and Continuity of `𝒫` -/

section TrajectoryAndNetwork

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lexicographic flattening equivalence `(Fin (N - 1) × Fin l) ≃ Fin (l * (N - 1))` ordering the
POD coordinate outputs as `(u^{2, ′}_1, ..., u^{2, ′}_l, ..., u^{N, ′}_1, ..., u^{N, ′}_l)`
(`paper17.tex` lines 394 and 661). -/
def podPackEquiv (l N : ℕ) : Fin (N - 1) × Fin l ≃ Fin (l * (N - 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (N - 1) l))

@[simp, grind =]
theorem podPackEquiv_apply_val (l N : ℕ) (s : Fin (N - 1)) (j : Fin l) :
    (podPackEquiv l N (s, j)).val = s.val * l + j.val := by
  simp only [podPackEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val]
  ring

/-- POD reduced-coordinate projection map `𝒫` (`paper17.tex` lines 368 and 670): maps a sequence
of coarse components `(u_1^2, ..., u_1^N) : Fin (N - 1) → V₁` (with basis `b₁ : Basis (Fin d₁) ℝ V₁`
and POD basis matrix `P : Matrix (Fin d₁) (Fin l) ℝ`) to the flattened vector in
`Fin (l * (N - 1)) → ℝ` via `(Pᵀ P)⁻¹ Pᵀ`. -/
noncomputable def podTrajectoryProj {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (N : ℕ) (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (u₁_seq : Fin (N - 1) → V₁) : Fin (l * (N - 1)) → ℝ :=
  fun idx ↦
    let p := (podPackEquiv l N).symm idx
    ReducedOrder.podCoordProj P (b₁.equivFun (u₁_seq p.1)) p.2

theorem podTrajectoryProj_def {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (N : ℕ) (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (u₁_seq : Fin (N - 1) → V₁) :
    podTrajectoryProj N b₁ P u₁_seq = fun idx ↦
      let p := (podPackEquiv l N).symm idx
      ReducedOrder.podCoordProj P (b₁.equivFun (u₁_seq p.1)) p.2 := by
  rfl

@[simp, grind =]
theorem podTrajectoryProj_pack {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (N : ℕ) (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (u₁_seq : Fin (N - 1) → V₁) (s : Fin (N - 1)) (j : Fin l) :
    podTrajectoryProj N b₁ P u₁_seq (podPackEquiv l N (s, j)) =
      ReducedOrder.podCoordProj P (b₁.equivFun (u₁_seq s)) j := by
  simp [podTrajectoryProj_def]

/-- Continuity of the POD trajectory projection `𝒫 : (Fin (N - 1) → V₁) → (Fin (l * (N - 1)) → ℝ)`
(`paper17.tex` Appendix A line 671: "The map `𝒫` is a projection, thus continuous"). -/
theorem continuous_podTrajectoryProj {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (N : ℕ) (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ) :
    Continuous (podTrajectoryProj N b₁ P) := by
  have : FiniteDimensional ℝ V₁ := Module.Finite.of_basis b₁
  rw [continuous_pi_iff]
  intro idx
  let p := (podPackEquiv l N).symm idx
  have hbasis_cont : Continuous (b₁.equivFun.toLinearMap : V₁ → Fin d₁ → ℝ) :=
    b₁.equivFun.toLinearMap.continuous_of_finiteDimensional
  change Continuous fun u₁_seq : Fin (N - 1) → V₁ ↦
    ReducedOrder.podCoordProj P (b₁.equivFun (u₁_seq p.1)) p.2
  exact (continuous_apply p.2).comp
    ((ReducedOrder.continuous_podCoordProj P).comp (hbasis_cont.comp (continuous_apply p.1)))

/-- Parameter-to-POD-output target mapping `h : (Fin k → ℝ) → (Fin (l * (N - 1)) → ℝ)`
(`paper17.tex` lines 392–395 and 659–670), mapping parameter `w` to the flattened POD coordinate
history `(u^{2, ′}_{H, w, 1}, ..., u^{N, ′}_{H, w, 1})` of the partially explicit trajectory at
steps `n = 2, ..., N`. -/
noncomputable def podTrajectoryMap {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ)
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (g_param : (Fin k → ℝ) → ℕ → H) (w : Fin k → ℝ) : Fin (l * (N - 1)) → ℝ :=
  podTrajectoryProj N b₁ P fun s : Fin (N - 1) ↦
    ⟨(peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) (s.val + 2)).1,
      peTrajectory_fst_mem hdisj f hf hΔt u₁_init u₂_init (g_param w) (by omega)⟩

theorem podTrajectoryMap_def {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ)
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (g_param : (Fin k → ℝ) → ℕ → H) (w : Fin k → ℝ) :
    podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param w =
      podTrajectoryProj N b₁ P fun s : Fin (N - 1) ↦
        ⟨(peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) (s.val + 2)).1,
          peTrajectory_fst_mem hdisj f hf hΔt u₁_init u₂_init (g_param w) (by omega)⟩ := by
  rfl

/-- Space `𝒩_{k, D}^σ` of feedforward neural network functions `(Fin k → ℝ) → (Fin D → ℝ)` with
activation `σ` on every hidden layer and the identity on the output layer (`paper17.tex` lines
378–400). -/
def neuralNetSpace (σ : ℝ → ℝ) (k D : ℕ) : Set ((Fin k → ℝ) → (Fin D → ℝ)) :=
  Set.range fun c : NeuralNetwork.ANNChain k D ↦ c.realize σ

@[simp, grind =]
theorem mem_neuralNetSpace_iff (σ : ℝ → ℝ) (k D : ℕ) (ĥ : (Fin k → ℝ) → (Fin D → ℝ)) :
    ĥ ∈ neuralNetSpace σ k D ↔ ∃ c : NeuralNetwork.ANNChain k D, c.realize σ = ĥ := Iff.rfl

/-- Equivalence between `neuralNetSpace σ k D` and bundled `NeuralNetwork.ANN` realizations via
`ANN.realizeAt`. -/
theorem mem_neuralNetSpace_iff_exists_ann (σ : ℝ → ℝ) (k D : ℕ) (ĥ : (Fin k → ℝ) → (Fin D → ℝ)) :
    ĥ ∈ neuralNetSpace σ k D ↔
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = k) (hout : Φ.outDim = D),
        Φ.realizeAt σ hin hout = ĥ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨k, D, c⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨m, n, c⟩, hin, hout, rfl⟩
    change m = k at hin
    change n = D at hout
    subst hin; subst hout
    exact ⟨c, rfl⟩

/-- Every network map `ĥ ∈ neuralNetSpace σ k D` is continuous whenever `σ` is continuous. -/
theorem continuous_of_mem_neuralNetSpace {σ : ℝ → ℝ} (hσ : Continuous σ) {k D : ℕ}
    {ĥ : (Fin k → ℝ) → (Fin D → ℝ)} (hĥ : ĥ ∈ neuralNetSpace σ k D) :
    Continuous ĥ := by
  obtain ⟨c, rfl⟩ := hĥ
  exact c.continuous_realize hσ

/-- POD coarse lifting `u_{H, 1}^n = P u_{H, 1}^{n, ′}` (`paper17.tex` line 370) back into `H` via
basis `b₁ : Module.Basis (Fin d₁) ℝ V₁`. -/
noncomputable def podLift {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ) (coord : Fin l → ℝ) : H :=
  (b₁.equivFun.symm (P *ᵥ coord) : V₁)

theorem podLift_def {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ) (coord : Fin l → ℝ) :
    podLift b₁ P coord = (b₁.equivFun.symm (P *ᵥ coord) : V₁) := by
  rfl

theorem podLift_mem {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ) (coord : Fin l → ℝ) :
    podLift b₁ P coord ∈ V₁ :=
  (b₁.equivFun.symm (P *ᵥ coord)).2

theorem equivFun_podLift {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ) (coord : Fin l → ℝ) :
    b₁.equivFun ⟨podLift b₁ P coord, podLift_mem b₁ P coord⟩ = P *ᵥ coord := by
  have heq : (⟨podLift b₁ P coord, podLift_mem b₁ P coord⟩ : V₁) =
      b₁.equivFun.symm (P *ᵥ coord) := Subtype.ext rfl
  rw [heq, LinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem repr_podLift {V₁ : Submodule ℝ H} {d₁ l : ℕ}
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ) (coord : Fin l → ℝ) :
    ⇑(b₁.repr ⟨podLift b₁ P coord, podLift_mem b₁ P coord⟩) = P *ᵥ coord := by
  rw [← Module.Basis.equivFun_apply]
  exact equivFun_podLift b₁ P coord

/-- Hybrid explicit-implicit learned trajectory `u_{H, l}^n = (u_{H, l, 1}^n, u_{H, l, 2}^n)`
(`paper17.tex` lines 370, 538, and Figure 3.1): uses `(u_1^0, u_2^0)` at `n = 0`, `(u_1^1, u_2^1)`
at `n = 1`, lifts predicted POD coordinates `pred` via `P` to obtain `u_{H, l, 1}^{m + 2}`, and
evolves `u_{H, l, 2}^{m + 2}` explicitly via `\label{pe2}` (`explicitStep₂`). -/
noncomputable def hybridLearnedTrajectory {V₁ : Submodule ℝ H} (V₂ : Submodule ℝ H)
    [FiniteDimensional ℝ V₂] (f : H → H) (Δt : ℝ) (u₁_init u₂_init u₁_one u₂_one : H)
    {d₁ l N : ℕ} (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (pred : Fin (l * (N - 1)) → ℝ) (g : ℕ → H) : ℕ → H × H
  | 0 => (u₁_init, u₂_init)
  | 1 => (u₁_one, u₂_one)
  | m + 2 =>
      let prev := hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g m
      let curr := hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g (m + 1)
      let next₁ :=
        if hm : m < N - 1 then
          podLift b₁ P fun j : Fin l ↦ pred (podPackEquiv l N (⟨m, hm⟩, j))
        else 0
      let next₂ := explicitStep₂ V₂ f Δt next₁ curr.1 prev.1 curr.2 (g (m + 1))
      (next₁, next₂)

@[simp, grind =]
theorem hybridLearnedTrajectory_zero {V₁ : Submodule ℝ H} (V₂ : Submodule ℝ H)
    [FiniteDimensional ℝ V₂] (f : H → H) (Δt : ℝ) (u₁_init u₂_init u₁_one u₂_one : H)
    {d₁ l N : ℕ} (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (pred : Fin (l * (N - 1)) → ℝ) (g : ℕ → H) :
    hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g 0 =
      (u₁_init, u₂_init) := by
  rfl

@[simp, grind =]
theorem hybridLearnedTrajectory_one {V₁ : Submodule ℝ H} (V₂ : Submodule ℝ H)
    [FiniteDimensional ℝ V₂] (f : H → H) (Δt : ℝ) (u₁_init u₂_init u₁_one u₂_one : H)
    {d₁ l N : ℕ} (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (pred : Fin (l * (N - 1)) → ℝ) (g : ℕ → H) :
    hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g 1 =
      (u₁_one, u₂_one) := by
  rfl

@[simp, grind =]
theorem hybridLearnedTrajectory_succ_succ {V₁ : Submodule ℝ H} (V₂ : Submodule ℝ H)
    [FiniteDimensional ℝ V₂] (f : H → H) (Δt : ℝ) (u₁_init u₂_init u₁_one u₂_one : H)
    {d₁ l N : ℕ} (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (pred : Fin (l * (N - 1)) → ℝ) (g : ℕ → H) (m : ℕ) :
    hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g (m + 2) =
      let prev := hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g m
      let curr := hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g (m + 1)
      let next₁ :=
        if hm : m < N - 1 then
          podLift b₁ P fun j : Fin l ↦ pred (podPackEquiv l N (⟨m, hm⟩, j))
        else 0
      let next₂ := explicitStep₂ V₂ f Δt next₁ curr.1 prev.1 curr.2 (g (m + 1))
      (next₁, next₂) := by
  rfl

/-- Step equation `\label{pe2}` satisfied by the explicit component `u_{H, l, 2}^{m + 2}` of
`hybridLearnedTrajectory` whenever `Δt ≠ 0`. -/
theorem hybridLearnedTrajectory_succ_succ_spec {V₁ : Submodule ℝ H} (V₂ : Submodule ℝ H)
    [FiniteDimensional ℝ V₂] (f : H → H) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (u₁_init u₂_init u₁_one u₂_one : H) {d₁ l N : ℕ}
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (pred : Fin (l * (N - 1)) → ℝ) (g : ℕ → H) (m : ℕ) :
    let prev := hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g m
    let curr := hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g (m + 1)
    let next := hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g (m + 2)
    next.1 ∈ V₁ ∧ next.2 ∈ V₂ ∧
      ∀ v₂ ∈ V₂,
        ⟪Δt⁻¹ • (curr.1 - prev.1) + Δt⁻¹ • (next.2 - curr.2), v₂⟫_ℝ +
          ⟪f (next.1 + curr.2), v₂⟫_ℝ = ⟪g (m + 1), v₂⟫_ℝ := by
  intro prev curr next
  have hmem₁ : next.1 ∈ V₁ := by
    change (if hm : m < N - 1 then podLift b₁ P _ else 0) ∈ V₁
    split_ifs with hm
    · exact podLift_mem b₁ P _
    · exact V₁.zero_mem
  exact ⟨hmem₁, explicitStep₂_mem V₂ f Δt next.1 curr.1 prev.1 curr.2 (g (m + 1)),
    fun _ hv₂ ↦ explicitStep₂_spec V₂ f hΔt next.1 curr.1 prev.1 curr.2 (g (m + 1)) hv₂⟩

end TrajectoryAndNetwork

section RelativeErrors

variable {E : Type*} [NormedAddCommGroup E]

/-- Percentage relative norm error `(‖u_approx - u_ref‖ / ‖u_ref‖) * 100` (`paper17.tex` Section 4
lines 545–549, defining `e₁, e₂, e₃, e₄` depending on the pair `(u_approx, u_ref)`). -/
noncomputable def relErrorPercent (u_approx u_ref : E) : ℝ :=
  (‖u_approx - u_ref‖ / ‖u_ref‖) * 100

theorem relErrorPercent_def (u_approx u_ref : E) :
    relErrorPercent u_approx u_ref = (‖u_approx - u_ref‖ / ‖u_ref‖) * 100 := by
  rfl

@[simp, grind =]
theorem relErrorPercent_apply (u_approx u_ref : E) :
    relErrorPercent u_approx u_ref = (‖u_approx - u_ref‖ / ‖u_ref‖) * 100 := by
  rfl

theorem relErrorPercent_self (u : E) :
    relErrorPercent u u = 0 := by
  simp [relErrorPercent_apply]

end RelativeErrors

end Papers.arxiv_2208_06790

end
