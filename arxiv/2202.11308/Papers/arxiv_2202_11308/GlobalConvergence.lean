module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuasiFejer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Papers.arxiv_2202_11308.Defs
public import Papers.arxiv_2202_11308.GlobalFlows
public import Papers.arxiv_2202_11308.WielandtHoffman
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.OmegaLimitCompact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2202_11308.BartaStiefel
import Papers.arxiv_2202_11308.StiefelManifold

/-!
# Global Convergence and Stable Manifolds for Oja's Flow and Stiefel LLG Flows

Formalization of Section 5.1 (Theorem 5.1, , `\eqref{eq:convergenceODE}`)
and Section 5.2.2 Definition 5.1 of Jian-Guo Liu and Zibu Liu,
*Convergence of Oja's online principal component flow* (`arXiv:2202.11308`).

## Source correspondence

- Definition 5.1 (, Section 5.2.2): `stableManifold`, `mem_stableManifold_iff`,
  `mem_stableManifold_iff_tendsto`, `manifoldStableManifold`, `ojaStableManifold`,
  `mem_ojaStableManifold_iff_tendsto`.
- Theorem 5.1 (, `\eqref{eq:convergenceODE}`, Section 5.1):
  `ojaFlowSol_eq_const_of_mem_signedPermSet`, `ojaLLGSol_eq_const_of_mem_signedPermSet`,
  `brockettLLGSol_eq_const_of_mem_signedPermSet`,
  `hasDerivAt_neg_weightedRayleighQuotient_ojaLLGSol`,
  `hasDerivAt_neg_weightedRayleighQuotient_brockettLLGSol`,
  `brockettField_diagonal_eq_zero_iff_mem_signedPermSet`, `tendsto_ojaLLGSol`,
  `tendsto_brockettLLGSol`, `tendsto_ojaFlowSol`, `tendsto_ojaFlowSol_mem_ojaStableManifold`.

## Formalization Notes

None (Theorem 5.1 cites `\eqref{def:Rmanifold}` in place of `\eqref{def:E}` for `E`, and uses
the repaired free energy `-\mathcal{E}` and corrected `\eqref{eq:LLGg}` norm factor already
incorporated in `ojaLLGSol` and `brockettLLGSol`).
-/

public section

noncomputable section

open Filter Manifold Matrix Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2202_11308

section StableManifolds

/-- The stable manifold `W^s(a) = {x | L_ω(x) = {a}}` of `a` under `Φ : X → ℝ → X`
(Definition ). -/
def stableManifold {X : Type*} [TopologicalSpace X] (Φ : X → ℝ → X) (a : X) : Set X :=
  {x : X | ODE.omegaLimitSet (Φ x) = {a}}

theorem stableManifold_def {X : Type*} [TopologicalSpace X] (Φ : X → ℝ → X) (a : X) :
    stableManifold Φ a = {x : X | ODE.omegaLimitSet (Φ x) = {a}} := by rfl

@[simp, grind =]
theorem mem_stableManifold_iff {X : Type*} [TopologicalSpace X] (Φ : X → ℝ → X) (a x : X) :
    x ∈ stableManifold Φ a ↔ ODE.omegaLimitSet (Φ x) = {a} := by rfl

/-- In a Hausdorff space, `Φ x t → a` implies `x ∈ stableManifold Φ a`. -/
theorem mem_stableManifold_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {Φ : X → ℝ → X} {a x : X} (h : Tendsto (Φ x) atTop (𝓝 a)) : x ∈ stableManifold Φ a :=
  ODE.omegaLimitSet_eq_singleton_of_tendsto h

/-- A fixed point (`∀ t, Φ a t = a`) in a Hausdorff space belongs to `stableManifold Φ a`. -/
theorem self_mem_stableManifold_of_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {Φ : X → ℝ → X} {a : X} (ha : ∀ t : ℝ, Φ a t = a) : a ∈ stableManifold Φ a :=
  mem_stableManifold_of_tendsto (tendsto_const_nhds.congr fun t ↦ (ha t).symm)

/-- In a Hausdorff space with compact `closure (Φ x '' Set.Ici t₀)`,
`x ∈ stableManifold Φ a ↔ Tendsto (Φ x) atTop (𝓝 a)`. -/
theorem mem_stableManifold_iff_tendsto_of_isCompact_closure {X : Type*}
    [TopologicalSpace X] [T2Space X] {Φ : X → ℝ → X} {a x : X} {t₀ : ℝ}
    (hcomp : IsCompact (closure (Φ x '' Set.Ici t₀))) :
    x ∈ stableManifold Φ a ↔ Tendsto (Φ x) atTop (𝓝 a) := by
  refine ⟨fun hx ↦ ?_, mem_stableManifold_of_tendsto⟩
  rw [mem_stableManifold_iff] at hx
  rw [tendsto_nhds]
  exact fun U hU haU ↦
    ODE.eventually_mem_of_isOpen_of_isCompact_closure hcomp hU (by rw [hx]; simp [haU])

/-- Equivalence `x ∈ stableManifold Φ a ↔ Φ x t → a` for compact `closure (Φ x '' Ici 0)`. -/
theorem mem_stableManifold_iff_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {Φ : X → ℝ → X} {a x : X} (hcomp : IsCompact (closure (Φ x '' Set.Ici 0))) :
    x ∈ stableManifold Φ a ↔ Tendsto (Φ x) atTop (𝓝 a) :=
  mem_stableManifold_iff_tendsto_of_isCompact_closure hcomp

/-- On a compact Hausdorff space, `x ∈ stableManifold Φ a ↔ Tendsto (Φ x) atTop (𝓝 a)`. -/
theorem mem_stableManifold_iff_tendsto_of_compactSpace {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] (Φ : X → ℝ → X) (a x : X) :
    x ∈ stableManifold Φ a ↔ Tendsto (Φ x) atTop (𝓝 a) :=
  mem_stableManifold_iff_tendsto
    (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))

/-- On a proper metric space, for a forward-bounded trajectory,
`x ∈ stableManifold Φ a ↔ Tendsto (Φ x) atTop (𝓝 a)`. -/
theorem mem_stableManifold_iff_tendsto_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {Φ : X → ℝ → X} {a x : X} (hbdd : Bornology.IsBounded (Φ x '' Set.Ici 0)) :
    x ∈ stableManifold Φ a ↔ Tendsto (Φ x) atTop (𝓝 a) :=
  mem_stableManifold_iff_tendsto hbdd.isCompact_closure

section ManifoldStableManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 1 M] [BoundarylessManifold I M]
  (V : (x : M) → TangentSpace I x)
  (hV : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
  (hcomplete : TauCeti.IsCompleteVectorField V)

/-- Smooth-manifold stable manifold `W^s(a)` of `a ∈ M` for a complete `C¹` vector field `V`
via `TauCeti.globalFlow` (Definition ). -/
def manifoldStableManifold (a : M) : Set M :=
  stableManifold (fun x t ↦ TauCeti.globalFlow V hV hcomplete t x) a

theorem manifoldStableManifold_def (a : M) :
    manifoldStableManifold V hV hcomplete a =
      stableManifold (fun x t ↦ TauCeti.globalFlow V hV hcomplete t x) a := by rfl

@[simp, grind =]
theorem mem_manifoldStableManifold_iff (a x : M) :
    x ∈ manifoldStableManifold V hV hcomplete a ↔
      ODE.omegaLimitSet (fun t ↦ TauCeti.globalFlow V hV hcomplete t x) = {a} := by rfl

/-- On a compact boundaryless manifold, `x ∈ manifoldStableManifold V hV hcomplete a` iff
the global flow from `x` converges to `a`. -/
theorem mem_manifoldStableManifold_iff_tendsto_of_compactSpace [CompactSpace M] (a x : M) :
    x ∈ manifoldStableManifold V hV hcomplete a ↔
      Tendsto (fun t ↦ TauCeti.globalFlow V hV hcomplete t x) atTop (𝓝 a) :=
  mem_stableManifold_iff_tendsto_of_compactSpace
    (fun y t ↦ TauCeti.globalFlow V hV hcomplete t y) a x

/-- An equilibrium `a` (`V a = 0`) belongs to `manifoldStableManifold V hV hcomplete a`. -/
theorem mem_manifoldStableManifold_self_of_eq_zero {a : M} (ha : V a = 0) :
    a ∈ manifoldStableManifold V hV hcomplete a :=
  self_mem_stableManifold_of_eq ((TauCeti.forall_globalFlow_eq_self_iff hV hcomplete a).mpr ha)

end ManifoldStableManifold

section OjaStableManifold

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)

/-- Stable manifold `W^s(Q_eq) ⊆ O(n)` of `Q_eq` under Oja's flow `ojaFlowSol A hA`
(Definition ). -/
def ojaStableManifold (Q_eq : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Q₀ | ∃ hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ,
    ODE.omegaLimitSet (ojaFlowSol A hA Q₀ hQ₀) = {Q_eq}}

theorem ojaStableManifold_def (Q_eq : Matrix (Fin n) (Fin n) ℝ) :
    ojaStableManifold A hA Q_eq =
      {Q₀ | ∃ hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        ODE.omegaLimitSet (ojaFlowSol A hA Q₀ hQ₀) = {Q_eq}} := by rfl

theorem mem_ojaStableManifold_iff (Q_eq Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    Q₀ ∈ ojaStableManifold A hA Q_eq ↔
      ∃ hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        ODE.omegaLimitSet (ojaFlowSol A hA Q₀ hQ₀) = {Q_eq} := by rfl

/-- Every point of `ojaStableManifold A hA Q_eq` lies in `O(n)`. -/
theorem mem_orthogonalGroup_of_mem_ojaStableManifold {Q_eq Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (h : Q₀ ∈ ojaStableManifold A hA Q_eq) : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := h.1

/-- Membership in `ojaStableManifold A hA Q_eq` given `Q₀ ∈ O(n)`. -/
theorem mem_ojaStableManifold_iff_of_mem {Q_eq Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q₀ ∈ ojaStableManifold A hA Q_eq ↔ ODE.omegaLimitSet (ojaFlowSol A hA Q₀ hQ₀) = {Q_eq} :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hQ₀, h⟩⟩

/-- For `Q₀ ∈ O(n)`, `Q₀ ∈ ojaStableManifold A hA Q_eq` iff `ojaFlowSol A hA Q₀ hQ₀ t → Q_eq`. -/
theorem mem_ojaStableManifold_iff_tendsto {Q_eq Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q₀ ∈ ojaStableManifold A hA Q_eq ↔ Tendsto (ojaFlowSol A hA Q₀ hQ₀) atTop (𝓝 Q_eq) := by
  have hcomp : IsCompact (closure (ojaFlowSol A hA Q₀ hQ₀ '' Set.Ici 0)) :=
    (isCompact_orthogonalGroup n).of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨t, _, rfl⟩; exact mem_orthogonalGroup_ojaFlowSol A hA Q₀ hQ₀ t)
        (isCompact_orthogonalGroup n).isClosed)
  rw [mem_ojaStableManifold_iff_of_mem A hA hQ₀,
    ← mem_stableManifold_iff (fun _ ↦ ojaFlowSol A hA Q₀ hQ₀) Q_eq Q₀]
  exact mem_stableManifold_iff_tendsto (Φ := fun _ ↦ ojaFlowSol A hA Q₀ hQ₀) (x := Q₀) hcomp

/-- Existential form of `mem_ojaStableManifold_iff_tendsto`. -/
theorem mem_ojaStableManifold_iff_exists_tendsto (Q_eq Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    Q₀ ∈ ojaStableManifold A hA Q_eq ↔
      ∃ hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        Tendsto (ojaFlowSol A hA Q₀ hQ₀) atTop (𝓝 Q_eq) :=
  ⟨fun h ↦ ⟨h.1, (mem_ojaStableManifold_iff_tendsto A hA h.1).mp h⟩,
    fun ⟨hQ₀, ht⟩ ↦ (mem_ojaStableManifold_iff_tendsto A hA hQ₀).mpr ht⟩

/-- Equivalence between `ojaStableManifold` and `stableManifold` on the compact group `O(n)`. -/
theorem mem_ojaStableManifold_iff_mem_stableManifold
    (Q_eq Q₀ : Matrix.orthogonalGroup (Fin n) ℝ) :
    Q₀.1 ∈ ojaStableManifold A hA Q_eq.1 ↔
      Q₀ ∈ stableManifold
        (fun (Q : Matrix.orthogonalGroup (Fin n) ℝ) t ↦
          (⟨ojaFlowSol A hA Q.1 Q.2 t, mem_orthogonalGroup_ojaFlowSol A hA Q.1 Q.2 t⟩ :
            Matrix.orthogonalGroup (Fin n) ℝ))
        Q_eq := by
  have hcs : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup n)
  rw [mem_ojaStableManifold_iff_tendsto A hA Q₀.2,
    mem_stableManifold_iff_tendsto_of_compactSpace _ Q_eq Q₀, tendsto_subtype_rng]

end OjaStableManifold

end StableManifolds

section EquilibriumConstancy

variable {n : ℕ}

private lemma permMatrix_apply_eq (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]

private lemma offDiag_conj_diagonal_eq_zero_of_mem_signedPermSet (lmb : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ signedPermSet n) {k j : Fin n} (hkj : k ≠ j) :
    (Qᵀ * Matrix.diagonal lmb * Q) k j = 0 := by
  rw [mem_signedPermSet_iff] at hQ
  rcases hQ with ⟨ε, σ, _, rfl⟩
  have hentry (a b : Fin n) : (Matrix.diagonal ε * σ.permMatrix ℝ) a b =
      if σ a = b then ε a else 0 := by
    simp only [Matrix.diagonal_mul, permMatrix_apply_eq]; split_ifs <;> ring
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, hentry]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · by_cases hxk : σ x = k <;> simp [hxk, hkj]
  · intro y _ hyx; simp [hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma mul_diagonal_comm_of_offDiag_eq_zero (M : Matrix (Fin n) (Fin n) ℝ)
    (mu : Fin n → ℝ) (hM : ∀ k j : Fin n, k ≠ j → M k j = 0) :
    M * Matrix.diagonal mu = Matrix.diagonal mu * M := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hM i j hij]

/-- On `signedPermSet n`, `ojaSkew (Matrix.diagonal lmb) Q = 0`. -/
theorem ojaSkew_eq_zero_of_mem_signedPermSet (lmb : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ signedPermSet n) :
    ojaSkew (Matrix.diagonal lmb) Q = 0 := by
  ext r c
  rw [ojaSkew_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · exact offDiag_conj_diagonal_eq_zero_of_mem_signedPermSet lmb hQ h1.ne'
  · rw [offDiag_conj_diagonal_eq_zero_of_mem_signedPermSet lmb hQ h2.ne, neg_zero]
  · rfl

/-- Every `Q ∈ signedPermSet n` is an equilibrium of `ojaFlowField (Matrix.diagonal lmb)`. -/
theorem ojaFlowField_eq_zero_of_mem_signedPermSet (lmb : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ signedPermSet n) :
    ojaFlowField (Matrix.diagonal lmb) Q = 0 := by
  rw [ojaFlowField_def, ojaSkew_eq_zero_of_mem_signedPermSet lmb hQ, Matrix.mul_zero]

/-- Every `Q ∈ signedPermSet n` is an equilibrium of `ojaLLGField (Matrix.diagonal lmb) N S`. -/
theorem ojaLLGField_eq_zero_of_mem_signedPermSet (lmb : Fin n → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ signedPermSet n) :
    ojaLLGField (Matrix.diagonal lmb) N S Q = 0 := by
  rw [ojaLLGField_def, ojaFlowField_eq_zero_of_mem_signedPermSet lmb hQ]; simp

/-- Every `Q ∈ signedPermSet n` is an equilibrium of
`brockettField (Matrix.diagonal lmb) (Matrix.diagonal mu)`. -/
theorem brockettField_eq_zero_of_mem_signedPermSet (lmb mu : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ signedPermSet n) :
    brockettField (Matrix.diagonal lmb) (Matrix.diagonal mu) Q = 0 := by
  rw [brockettField_eq_mul_skew (mem_orthogonalGroup_of_mem_signedPermSet hQ)]
  have hcomm : (Qᵀ * Matrix.diagonal lmb * Q) * Matrix.diagonal mu =
      Matrix.diagonal mu * (Qᵀ * Matrix.diagonal lmb * Q) :=
    mul_diagonal_comm_of_offDiag_eq_zero _ mu
      fun _ _ hkj ↦ offDiag_conj_diagonal_eq_zero_of_mem_signedPermSet lmb hQ hkj
  simp only [Matrix.mul_assoc] at hcomm ⊢
  rw [hcomm, sub_self, Matrix.mul_zero]

/-- Every `Q ∈ signedPermSet n` is an equilibrium of
`brockettLLGField (Matrix.diagonal lmb) (Matrix.diagonal mu) S`. -/
theorem brockettLLGField_eq_zero_of_mem_signedPermSet (lmb mu : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ signedPermSet n) :
    brockettLLGField (Matrix.diagonal lmb) (Matrix.diagonal mu) S Q = 0 := by
  rw [brockettLLGField_def, brockettField_eq_zero_of_mem_signedPermSet lmb mu hQ]; simp

/-- If `Q₀ ∈ signedPermSet n`, then `ojaFlowSol (Matrix.diagonal lmb)` stays constant at `Q₀`. -/
theorem ojaFlowSol_eq_const_of_mem_signedPermSet (lmb : Fin n → ℝ)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀_mem : Q₀ ∈ signedPermSet n)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t = Q₀ :=
  (congrFun (eq_ojaFlowSol (Matrix.isSymm_diagonal lmb) hQ₀ rfl fun s ↦ by
    rw [ojaFlowField_eq_zero_of_mem_signedPermSet lmb hQ₀_mem]; exact hasDerivAt_const s Q₀) t).symm

/-- If `Q₀ ∈ signedPermSet n`, then `ojaLLGSol (Matrix.diagonal lmb)` stays constant at `Q₀`. -/
theorem ojaLLGSol_eq_const_of_mem_signedPermSet (lmb : Fin n → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀_mem : Q₀ ∈ signedPermSet n)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    ojaLLGSol (Matrix.diagonal lmb) N (Matrix.isSymm_diagonal lmb) S hS_lip hS_skew Q₀ hQ₀ t =
      Q₀ :=
  (congrFun (eq_ojaLLGSol_of_mem_orthogonalGroup (Matrix.isSymm_diagonal lmb) hQ₀ rfl
    (fun s ↦ by rw [ojaLLGField_eq_zero_of_mem_signedPermSet lmb N S hQ₀_mem]
                exact hasDerivAt_const s Q₀)
    (fun _ ↦ hQ₀)) t).symm

/-- If `Q₀ ∈ signedPermSet n`, `brockettLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)`
stays constant at `Q₀`. -/
theorem brockettLLGSol_eq_const_of_mem_signedPermSet (lmb mu : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀_mem : Q₀ ∈ signedPermSet n)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    brockettLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
      (Matrix.isSymm_diagonal lmb) (Matrix.isSymm_diagonal mu) S hS_lip hS_skew Q₀ hQ₀ t = Q₀ :=
  (congrFun (eq_brockettLLGSol_of_mem_orthogonalGroup (Matrix.isSymm_diagonal lmb)
    (Matrix.isSymm_diagonal mu) hQ₀ rfl
    (fun s ↦ by rw [brockettLLGField_eq_zero_of_mem_signedPermSet lmb mu S hQ₀_mem]
                exact hasDerivAt_const s Q₀)
    (fun _ ↦ hQ₀)) t).symm

end EquilibriumConstancy

section DissipationAndEquilibria

variable {n : ℕ}

private lemma frobenius_inner_smul_right (r : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private lemma hasDerivAt_weightedRayleighQuotient_comp
    {A N : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hN : N.IsSymm)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {Q' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s ↦ weightedRayleighQuotient A N (Q s)) ⟪2 • (A * Q t * N), Q'⟫_ℝ t := by
  have hL :=
    (hasDerivAt_matrix_mul (hasDerivAt_const t N) (hasDerivAt_matrix_transpose hQ)).mul_const A
  have hd := hasDerivAt_matrix_iff.mp (hasDerivAt_matrix_mul hL hQ)
  have h2 : HasDerivAt (fun s ↦ (N * (Q s)ᵀ * A * Q s).trace)
      ((N * Q'ᵀ * A * Q t + N * (Q t)ᵀ * A * Q').trace) t := by
    simpa only [Matrix.zero_mul, zero_add, Matrix.trace, Matrix.diag] using
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd i i
  simp_rw [weightedRayleighQuotient_def]
  refine h2.congr_deriv ?_
  have htr : (N * Q'ᵀ * A * Q t).trace = (N * (Q t)ᵀ * A * Q').trace := by
    calc (N * Q'ᵀ * A * Q t).trace = (N * Q'ᵀ * A * Q t)ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = ((Q t)ᵀ * A * Q' * N).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hN.eq, Matrix.mul_assoc]
      _ = (N * (Q t)ᵀ * A * Q').trace := by
        rw [Matrix.trace_mul_comm _ N]; simp only [Matrix.mul_assoc]
  rw [Matrix.trace_add, htr, ← two_mul, two_smul, inner_add_left,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, hA.eq, hN.eq]
  simp only [Matrix.mul_assoc, two_mul]

private lemma frobenius_inner_two_smul_mul_right {A N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (Q X : Matrix (Fin n) (Fin n) ℝ) :
    ⟪2 • (A * Q * N), X⟫_ℝ = 2 * (N * Qᵀ * A * X).trace := by
  rw [two_smul, inner_add_left, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
    hA.eq, hN.eq]
  simp only [Matrix.mul_assoc]; ring

private lemma inner_two_smul_mul_diagonal_ojaFlowField {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (mu : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    -⟪2 • (A * Q * Matrix.diagonal mu), ojaFlowField A Q⟫_ℝ =
      -2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) * (Q.col k ⬝ᵥ (A *ᵥ Q.col j)) ^ 2 := by
  have hg : gradient (fun M ↦ -weightedRayleighQuotient A (Matrix.diagonal mu) M) Q =
      -(2 • (A * Q * Matrix.diagonal mu)) := by
    have h0 : HasGradientAt (fun M ↦ -weightedRayleighQuotient A (Matrix.diagonal mu) M)
        (-(2 • (A * Q * Matrix.diagonal mu))) Q := by
      rw [hasGradientAt_iff_isLittleO_nhds_zero]
      refine (hasGradientAt_iff_isLittleO_nhds_zero.mp
        (hasGradientAt_weightedRayleighQuotient hA (Matrix.isSymm_diagonal mu) Q)).neg_left.congr'
        (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
      simp only [inner_neg_left]; ring
    exact h0.gradient
  rw [← inner_neg_left, ← hg, inner_gradient_neg_weightedRayleighQuotient_ojaFlowField hA mu Q]

/-- Energy dissipation along `ojaLLGSol`: the Hamiltonian cross terms from `Q * S(Q)` and
`ojaFlowField` cancel, leaving the exact Oja Lyapunov dissipation rate. -/
theorem hasDerivAt_neg_weightedRayleighQuotient_ojaLLGSol
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (mu : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ -weightedRayleighQuotient A (Matrix.diagonal mu)
        (ojaLLGSol A (Matrix.diagonal mu) hA S hS_lip hS_skew Q₀ hQ₀ s))
      (-2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) *
          ((ojaLLGSol A (Matrix.diagonal mu) hA S hS_lip hS_skew Q₀ hQ₀ t).col k ⬝ᵥ
            (A *ᵥ (ojaLLGSol A (Matrix.diagonal mu) hA S hS_lip hS_skew Q₀ hQ₀ t).col j)) ^ 2)
      t := by
  let Q := ojaLLGSol A (Matrix.diagonal mu) hA S hS_lip hS_skew Q₀ hQ₀
  refine (hasDerivAt_weightedRayleighQuotient_comp hA (Matrix.isSymm_diagonal mu)
    (hasDerivAt_ojaLLGSol A (Matrix.diagonal mu) hA S hS_lip hS_skew Q₀ hQ₀ t)).neg.congr_deriv ?_
  rw [ojaLLGField_def, inner_add_right, inner_sub_right,
    frobenius_inner_smul_right, frobenius_inner_smul_right,
    frobenius_inner_two_smul_mul_right hA (Matrix.isSymm_diagonal mu) (Q t) (Q t * S (Q t)),
    frobenius_inner_two_smul_mul_right hA (Matrix.isSymm_diagonal mu) (Q t) (ojaFlowField A (Q t))]
  have hcancel : -((2 * (Matrix.diagonal mu * (Q t)ᵀ * A * ojaFlowField A (Q t)).trace) *
        (2 * (Matrix.diagonal mu * (Q t)ᵀ * A * (Q t * S (Q t))).trace) -
      (2 * (Matrix.diagonal mu * (Q t)ᵀ * A * Q t * S (Q t)).trace) *
        (2 * (Matrix.diagonal mu * (Q t)ᵀ * A * ojaFlowField A (Q t)).trace) +
      2 * (Matrix.diagonal mu * (Q t)ᵀ * A * ojaFlowField A (Q t)).trace) =
      -(2 * (Matrix.diagonal mu * (Q t)ᵀ * A * ojaFlowField A (Q t)).trace) := by
    simp only [Matrix.mul_assoc]; ring
  rw [hcancel, ← frobenius_inner_two_smul_mul_right hA (Matrix.isSymm_diagonal mu)
    (Q t) (ojaFlowField A (Q t)), inner_two_smul_mul_diagonal_ojaFlowField hA mu (Q t)]

/-- Non-positivity of the energy derivative along `ojaLLGSol` when `Antitone mu`. -/
theorem deriv_neg_weightedRayleighQuotient_ojaLLGSol_nonpos
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) {mu : Fin n → ℝ} (hmu : Antitone mu)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    deriv (fun s ↦ -weightedRayleighQuotient A (Matrix.diagonal mu)
      (ojaLLGSol A (Matrix.diagonal mu) hA S hS_lip hS_skew Q₀ hQ₀ s)) t ≤ 0 := by
  rw [(hasDerivAt_neg_weightedRayleighQuotient_ojaLLGSol A hA mu S hS_lip hS_skew Q₀ hQ₀ t).deriv]
  have hsum : 0 ≤ ∑ j : Fin n, ∑ k ∈ Finset.Iio j, (mu k - mu j) *
      ((ojaLLGSol A (Matrix.diagonal mu) hA S hS_lip hS_skew Q₀ hQ₀ t).col k ⬝ᵥ
        (A *ᵥ (ojaLLGSol A (Matrix.diagonal mu) hA S hS_lip hS_skew Q₀ hQ₀ t).col j)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k hk ↦
      mul_nonneg (sub_nonneg.mpr (hmu (Finset.mem_Iio.mp hk).le)) (sq_nonneg _)
  linarith

/-- Energy dissipation along `brockettLLGSol`: `(d/dt)(-ℰ(brockettLLGSol ... t)) = -‖B‖^2`. -/
theorem hasDerivAt_neg_weightedRayleighQuotient_brockettLLGSol
    (A N : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hN : N.IsSymm)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ -weightedRayleighQuotient A N
        (brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ s))
      (-‖brockettField A N (brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ t)‖ ^ 2) t := by
  let Q := brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀
  have hQt := mem_orthogonalGroup_brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ t
  have hB_mem : brockettField A N (Q t) ∈ stiefelTangentSubspace (Q t) := by
    rw [mem_stiefelTangentSubspace_iff_exists_skew hQt]
    exact ⟨_, by rw [brockettSkew_transpose hA hN (Q t), add_neg_cancel],
      brockettField_eq_mul_skew hQt⟩
  have hQS_mem : Q t * S (Q t) ∈ stiefelTangentSubspace (Q t) := by
    rw [mem_stiefelTangentSubspace_iff_exists_skew hQt]
    exact ⟨S (Q t), by rw [hS_skew (Q t) hQt, add_neg_cancel], rfl⟩
  have hV_mem : brockettLLGField A N S (Q t) ∈ stiefelTangentSubspace (Q t) := by
    rw [brockettLLGField_def]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hQS_mem)
      (Submodule.smul_mem _ _ hB_mem)) hB_mem
  refine (hasDerivAt_weightedRayleighQuotient_comp hA hN
    (hasDerivAt_brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ t)).neg.congr_deriv ?_
  rw [← gradient_weightedRayleighQuotient hA hN (Q t),
    ← frobenius_inner_stiefelTangentProj_left hQt _ hV_mem,
    stiefelTangentProj_gradient_weightedRayleighQuotient hA hN (Q t),
    brockettLLGField_def, inner_add_right, inner_sub_right,
    frobenius_inner_smul_right, frobenius_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Non-positivity of the energy derivative along `brockettLLGSol`. -/
theorem deriv_neg_weightedRayleighQuotient_brockettLLGSol_nonpos
    (A N : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hN : N.IsSymm)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    deriv (fun s ↦ -weightedRayleighQuotient A N
      (brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ s)) t ≤ 0 := by
  rw [(hasDerivAt_neg_weightedRayleighQuotient_brockettLLGSol A N hA hN S hS_lip hS_skew
    Q₀ hQ₀ t).deriv]
  linarith [sq_nonneg ‖brockettField A N
    (brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ t)‖]

/-- For injective `lmb`, injective `mu`, and `Q ∈ O(n)`,
`brockettField (Matrix.diagonal lmb) (Matrix.diagonal mu) Q = 0` iff `Q ∈ signedPermSet n`. -/
theorem brockettField_diagonal_eq_zero_iff_mem_signedPermSet {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : Function.Injective mu)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    brockettField (Matrix.diagonal lmb) (Matrix.diagonal mu) Q = 0 ↔ Q ∈ signedPermSet n := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  let M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * Matrix.diagonal lmb * Q
  have hzero_iff : brockettField (Matrix.diagonal lmb) (Matrix.diagonal mu) Q = 0 ↔
      M * Matrix.diagonal mu - Matrix.diagonal mu * M = 0 := by
    rw [brockettField_eq_mul_skew hQ]
    have hassoc : Qᵀ * Matrix.diagonal lmb * Q * Matrix.diagonal mu -
        Matrix.diagonal mu * Qᵀ * Matrix.diagonal lmb * Q =
        M * Matrix.diagonal mu - Matrix.diagonal mu * M := by simp only [M, Matrix.mul_assoc]
    rw [hassoc]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_zero]⟩
    calc M * Matrix.diagonal mu - Matrix.diagonal mu * M
        = (Qᵀ * Q) * (M * Matrix.diagonal mu - Matrix.diagonal mu * M) := by
          rw [hQtQ, Matrix.one_mul]
      _ = Qᵀ * (Q * (M * Matrix.diagonal mu - Matrix.diagonal mu * M)) := by
          rw [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  rw [hzero_iff, sub_eq_zero, mem_signedPermSet_iff_offDiag_eq_zero hlmb hQ]
  refine ⟨fun hcomm k j hkj ↦ ?_, mul_diagonal_comm_of_offDiag_eq_zero M mu⟩
  have hentry := congr_fun (congr_fun hcomm k) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
  exact (mul_eq_zero.mp (by linarith : (mu j - mu k) * M k j = 0)).resolve_left
    (sub_ne_zero.mpr (hmu.ne hkj.symm))

end DissipationAndEquilibria

section GlobalConvergence

private lemma eq_singleton_of_isConnected_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hconn : IsConnected S) (hfin : S.Finite) : ∃ a ∈ S, S = {a} := by
  obtain ⟨a, ha⟩ := hconn.nonempty
  refine ⟨a, ha, Set.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ ?_⟩⟩
  by_contra hba
  have hsub : S ⊆ ({a} : Set X)ᶜ ∪ (S \ {a})ᶜ := fun x _ ↦
    (eq_or_ne x a).elim (fun h ↦ Or.inr (fun hx' ↦ hx'.2 h)) fun h ↦ Or.inl h
  obtain ⟨c, hcS, hcU, hcV⟩ := hconn.isPreconnected ({a} : Set X)ᶜ (S \ {a})ᶜ
    isClosed_singleton.isOpen_compl (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl hsub
    ⟨b, hb, hba⟩ ⟨a, ha, fun h ↦ h.2 rfl⟩
  exact hcV ⟨hcS, hcU⟩

private lemma exists_tendsto_of_antitoneOn_bddBelow {H : ℝ → ℝ} {t₀ : ℝ}
    (hH : AntitoneOn H (Set.Ici t₀)) (hbdd : BddBelow (H '' Set.Ici t₀)) :
    ∃ L : ℝ, Tendsto H atTop (𝓝 L) := by
  have hne : (H '' Set.Ici t₀).Nonempty := ⟨H t₀, t₀, le_rfl, rfl⟩
  refine ⟨sInf (H '' Set.Ici t₀), tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · exact (eventually_ge_atTop t₀).mono fun t ht ↦ ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
    exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hH ht₁ (ht₁.trans ht) ht).trans_lt hlt

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : β))
  | insert a s ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun x ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_signedPermSet_of_lyapunov {n : ℕ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {V W : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hQ_mem : ∀ t ≥ 0, Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hf_cont : ContinuousOn f (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hQ_deriv : ∀ t ≥ 0, HasDerivAt Q (f (Q t)) t)
    (hV_cont : Continuous V) (hW_cont : Continuous W)
    (hW_nonneg : ∀ M ∈ Matrix.orthogonalGroup (Fin n) ℝ, 0 ≤ W M)
    (hV_deriv : ∀ t ≥ 0, HasDerivAt (fun s ↦ V (Q s)) (-W (Q t)) t)
    (hW_zero : ∀ M ∈ Matrix.orthogonalGroup (Fin n) ℝ, W M = 0 → M ∈ signedPermSet n) :
    ∃ Q_star ∈ signedPermSet n, Tendsto Q atTop (𝓝 Q_star) := by
  have hO_comp : IsCompact (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_orthogonalGroup n
  have hQ_cont : ContinuousOn Q (Set.Ici 0) :=
    fun t ht ↦ (hQ_deriv t ht).continuousAt.continuousWithinAt
  have hVQ_anti : AntitoneOn (fun t ↦ V (Q t)) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (hV_cont.continuousOn.comp hQ_cont (Set.mapsTo_univ _ _))
      (fun t ht ↦ (hV_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hV_deriv t (interior_subset ht)).deriv]
        exact neg_nonpos.mpr (hW_nonneg _ (hQ_mem t (interior_subset ht))))
  have hVQ_bdd : BddBelow ((fun t ↦ V (Q t)) '' Set.Ici 0) := by
    obtain ⟨m, hm⟩ := (hO_comp.image hV_cont).bddBelow
    exact ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hm ⟨Q t, hQ_mem t ht, rfl⟩⟩
  obtain ⟨L, hL⟩ := exists_tendsto_of_antitoneOn_bddBelow hVQ_anti hVQ_bdd
  obtain ⟨C, hC⟩ := (hO_comp.image_of_continuousOn hf_cont).isBounded.exists_norm_le
  have hQ_lip : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), ‖Q t - Q s‖ ≤ C * ‖t - s‖ :=
    fun s hs t ht ↦ by
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ (hQ_deriv r hr).hasDerivWithinAt)
          (fun r hr ↦ hC _ ⟨Q r, hQ_mem r hr, rfl⟩) hs ht
  let e := colFramePiLpToMatrix n
  have he_cont : Continuous e := by
    rw [show (e : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) →
        Matrix (Fin n) (Fin n) ℝ) = fun u ↦ colFrameToMatrix n u.ofLp from
      funext (colFramePiLpToMatrix_apply n)]
    exact (colFrameToMatrix n).continuous.comp
      (continuous_pi_iff.mpr fun j ↦ PiLp.continuous_apply 2 _ j)
  have he_symm_cont : Continuous e.symm := by
    rw [show (e.symm : Matrix (Fin n) (Fin n) ℝ →
        PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) =
        fun M ↦ WithLp.toLp 2 ((colFrameToMatrix n).symm M) from
      funext (colFramePiLpToMatrix_symm_apply n)]
    exact (PiLp.continuous_toLp 2 _).comp (colFrameToMatrix n).symm.continuous
  let q : ℝ → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) := fun t ↦ e.symm (Q t)
  have hQe (t : ℝ) : e (q t) = Q t := e.apply_symm_apply (Q t)
  have hq_cont : ContinuousOn q (Set.Ici 0) :=
    he_symm_cont.continuousOn.comp hQ_cont (Set.mapsTo_univ _ _)
  have hq_uc : UniformContinuousOn q (Set.Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let C₁ : ℝ := max C 1
    have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    refine ⟨ε / C₁, div_pos hε hC₁, fun s hs t ht hst ↦ ?_⟩
    rw [dist_eq_norm] at hst ⊢
    calc ‖q s - q t‖ = ‖e.symm (Q s - Q t)‖ := by simp [q, map_sub]
      _ = ‖Q s - Q t‖ := e.symm.norm_map _
      _ ≤ C * ‖s - t‖ := hQ_lip t ht s hs
      _ ≤ C₁ * ‖s - t‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hst hC₁
      _ = ε := mul_div_cancel₀ ε hC₁.ne'
  let K_E := e.symm '' (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  have hK_E_comp : IsCompact K_E := hO_comp.image he_symm_cont
  have hq_mem : ∀ t ∈ Set.Ici (0 : ℝ), q t ∈ K_E := fun t ht ↦ ⟨Q t, hQ_mem t ht, rfl⟩
  have hWQ_uc : UniformContinuousOn (fun t ↦ -W (Q t)) (Set.Ici 0) := by
    rw [show (fun t ↦ -W (Q t)) = (fun x : ℝ ↦ -x) ∘ ((fun u ↦ W (e u)) ∘ q) from
      funext fun t ↦ by simp [hQe t]]
    exact uniformContinuous_neg.comp_uniformContinuousOn
      ((hK_E_comp.uniformContinuousOn_of_continuous (hW_cont.comp he_cont).continuousOn).comp
        hq_uc hq_mem)
  have hW_lim : Tendsto (fun t ↦ W (Q t)) atTop (𝓝 0) := by
    simpa only [neg_neg, neg_zero] using
      (ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hL hV_deriv hWQ_uc).neg
  have hω_sub : ODE.omegaLimitSet q ⊆ e ⁻¹' signedPermSet n := by
    intro u hu
    obtain ⟨t, ht0, ht_top, hqt_lim⟩ :=
      (ODE.mem_omegaLimitSet_iff_exists_seq_ge (X := PiLp 2 _) 0).mp hu
    have hQt_lim : Tendsto (fun k ↦ Q (t k)) atTop (𝓝 (e u)) := by
      simpa only [Function.comp_def, hQe] using he_cont.continuousAt.tendsto.comp hqt_lim
    have heu_O : e u ∈ (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      hO_comp.isClosed.mem_of_tendsto hQt_lim (Eventually.of_forall fun k ↦ hQ_mem (t k) (ht0 k))
    exact hW_zero (e u) heu_O
      (tendsto_nhds_unique (hW_cont.continuousAt.tendsto.comp hQt_lim) (hW_lim.comp ht_top))
  have hcomp_E : IsCompact (closure (q '' Set.Ici 0)) :=
    hK_E_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hq_mem t ht) hK_E_comp.isClosed)
  obtain ⟨q_star, hq_star_mem, hω_eq⟩ := eq_singleton_of_isConnected_of_finite
    (ODE.isConnected_omegaLimitSet_of_isCompact_closure hq_cont hcomp_E)
    (((finite_signedPermSet n).preimage e.injective.injOn).subset hω_sub)
  refine ⟨e q_star, hω_sub hq_star_mem, ?_⟩
  have hq_lim : Tendsto q atTop (𝓝 q_star) :=
    (mem_stableManifold_iff_tendsto (Φ := fun _ ↦ q) (x := q_star) hcomp_E).mp hω_eq
  simpa only [Function.comp_def, hQe] using he_cont.continuousAt.tendsto.comp hq_lim

variable {n : ℕ}

private lemma continuousOn_of_lipschitzOn_closedBall
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1))) :
    ContinuousOn S (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  hS_lip.choose_spec.continuousOn.mono fun _ hQ ↦ mem_closedBall_of_mem_orthogonalGroup hQ

private lemma continuous_weightedRayleighQuotient (A N : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (weightedRayleighQuotient A N) := by
  rw [show weightedRayleighQuotient A N = fun Q ↦ (N * Qᵀ * A * Q).trace from
    funext (weightedRayleighQuotient_def A N)]
  exact continuous_matrixTrace.comp
    (((continuous_const.mul continuous_matrixTranspose).mul continuous_const).mul continuous_id)

/-- **Theorem 5.1 for the `\tilde{g}`-LLG flow `ojaLLGSol`**:
for injective `lmb`, strictly decreasing `mu`, and Lipschitz/skew `S`, every solution from
`Q₀ ∈ O(n)` converges as `t → ∞` to some equilibrium `Q_* ∈ signedPermSet n`. -/
theorem tendsto_ojaLLGSol {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : StrictAnti mu)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ Q_star ∈ signedPermSet n,
      Tendsto (ojaLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
        (Matrix.isSymm_diagonal lmb) S hS_lip hS_skew Q₀ hQ₀) atTop (𝓝 Q_star) := by
  let A := Matrix.diagonal lmb
  let N := Matrix.diagonal mu
  let W : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦
    2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j, (mu k - mu j) * (M.col k ⬝ᵥ (A *ᵥ M.col j)) ^ 2
  have hS_cont := continuousOn_of_lipschitzOn_closedBall hS_lip
  have hf_cont : ContinuousOn (ojaLLGField A N S)
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    rw [show ojaLLGField A N S = fun M ↦
        (2 * (N * Mᵀ * A * ojaFlowField A M).trace) • (M * S M) -
          (2 * (N * Mᵀ * A * M * S M).trace) • ojaFlowField A M + ojaFlowField A M from
      funext (ojaLLGField_def A N S)]
    have hF : ContinuousOn (ojaFlowField A)
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      (continuous_ojaFlowField A).continuousOn
    have htr1 : ContinuousOn (fun M ↦ 2 * (N * Mᵀ * A * ojaFlowField A M).trace)
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      continuousOn_const.mul <| continuous_matrixTrace.continuousOn.comp
        (((continuousOn_const.mul continuous_matrixTranspose.continuousOn).mul
          continuousOn_const).mul hF) (Set.mapsTo_univ _ _)
    have htr2 : ContinuousOn (fun M ↦ 2 * (N * Mᵀ * A * M * S M).trace)
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      continuousOn_const.mul <| continuous_matrixTrace.continuousOn.comp
        ((((continuousOn_const.mul continuous_matrixTranspose.continuousOn).mul
          continuousOn_const).mul continuousOn_id).mul hS_cont) (Set.mapsTo_univ _ _)
    exact ((htr1.smul (continuousOn_id.mul hS_cont)).sub (htr2.smul hF)).add hF
  have hW_cont : Continuous W := by
    have hdot (k j : Fin n) : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
        M.col k ⬝ᵥ (A *ᵥ M.col j) := by
      rw [show (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.col k ⬝ᵥ (A *ᵥ M.col j)) =
          fun M ↦ ∑ r : Fin n, M r k * ∑ c : Fin n, A r c * M c j from
        funext fun M ↦ by simp [dotProduct, Matrix.mulVec]]
      exact continuous_sum_finset Finset.univ fun r _ ↦ (continuous_matrixEntry r k).mul <|
        continuous_sum_finset Finset.univ fun c _ ↦
          continuous_const.mul (continuous_matrixEntry c j)
    exact continuous_const.mul <| continuous_sum_finset Finset.univ fun j _ ↦
      continuous_sum_finset (Finset.Iio j) fun k _ ↦ continuous_const.mul ((hdot k j).pow 2)
  have hW_nonneg : ∀ M ∈ Matrix.orthogonalGroup (Fin n) ℝ, 0 ≤ W M := fun M _ ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k hk ↦
      mul_nonneg (sub_nonneg.mpr (hmu (Finset.mem_Iio.mp hk)).le) (sq_nonneg _))
  have hW_zero : ∀ M ∈ Matrix.orthogonalGroup (Fin n) ℝ, W M = 0 → M ∈ signedPermSet n := by
    intro M hM hWM
    exact (sum_weightedRayleigh_dissipation_eq_zero_iff hlmb hmu hM).mp
      (by dsimp only [W] at hWM; linarith)
  exact tendsto_signedPermSet_of_lyapunov
    (fun t _ ↦ mem_orthogonalGroup_ojaLLGSol A N (Matrix.isSymm_diagonal lmb)
      S hS_lip hS_skew Q₀ hQ₀ t)
    hf_cont
    (fun t _ ↦ hasDerivAt_ojaLLGSol A N (Matrix.isSymm_diagonal lmb) S hS_lip hS_skew Q₀ hQ₀ t)
    (continuous_weightedRayleighQuotient A N).neg hW_cont hW_nonneg
    (fun t _ ↦ by
      dsimp only [A, N, W]
      simpa only [Pi.neg_apply, neg_mul] using
        hasDerivAt_neg_weightedRayleighQuotient_ojaLLGSol (Matrix.diagonal lmb)
          (Matrix.isSymm_diagonal lmb) mu S hS_lip hS_skew Q₀ hQ₀ t)
    hW_zero

/-- Stable-manifold formulation of `tendsto_ojaLLGSol` on `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem tendsto_ojaLLGSol_mem_stableManifold {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : StrictAnti mu)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ Q_star ∈ signedPermSet n,
      Tendsto (ojaLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
        (Matrix.isSymm_diagonal lmb) S hS_lip hS_skew Q₀.1 Q₀.2) atTop (𝓝 Q_star) ∧
      ∃ hQ_star : Q_star ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        Q₀ ∈ stableManifold
          (fun (Q : Matrix.orthogonalGroup (Fin n) ℝ) t ↦
            (⟨ojaLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
                (Matrix.isSymm_diagonal lmb) S hS_lip hS_skew Q.1 Q.2 t,
              mem_orthogonalGroup_ojaLLGSol _ _ _ S hS_lip hS_skew Q.1 Q.2 t⟩ :
              Matrix.orthogonalGroup (Fin n) ℝ))
          ⟨Q_star, hQ_star⟩ := by
  obtain ⟨Q_star, hQ_star_mem, hlim⟩ := tendsto_ojaLLGSol hlmb hmu S hS_lip hS_skew Q₀.1 Q₀.2
  exact ⟨Q_star, hQ_star_mem, hlim, mem_orthogonalGroup_of_mem_signedPermSet hQ_star_mem,
    mem_stableManifold_of_tendsto (tendsto_subtype_rng.mpr hlim)⟩

/-- `ContDiff ℝ 1 S` convenience corollary of `tendsto_ojaLLGSol`. -/
theorem tendsto_ojaLLGSol_of_contDiff {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : StrictAnti mu)
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} (hS : ContDiff ℝ 1 S)
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ Q_star ∈ signedPermSet n,
      Tendsto (ojaLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
        (Matrix.isSymm_diagonal lmb) S
        (exists_lipschitzOnWith_closedBall_of_contDiff hS 0 (Real.sqrt n + 1))
        hS_skew Q₀ hQ₀) atTop (𝓝 Q_star) :=
  tendsto_ojaLLGSol hlmb hmu S
    (exists_lipschitzOnWith_closedBall_of_contDiff hS 0 (Real.sqrt n + 1)) hS_skew Q₀ hQ₀

/-- **Theorem 5.1 for the `g_e`-LLG flow `brockettLLGSol`**:
for injective `lmb`, injective `mu`, and Lipschitz/skew `S`, every solution from `Q₀ ∈ O(n)`
converges as `t → ∞` to some equilibrium `Q_* ∈ signedPermSet n`. -/
theorem tendsto_brockettLLGSol {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : Function.Injective mu)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ Q_star ∈ signedPermSet n,
      Tendsto (brockettLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
        (Matrix.isSymm_diagonal lmb) (Matrix.isSymm_diagonal mu)
        S hS_lip hS_skew Q₀ hQ₀) atTop (𝓝 Q_star) := by
  let A := Matrix.diagonal lmb
  let N := Matrix.diagonal mu
  let W : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦ ‖brockettField A N M‖ ^ 2
  have hS_cont := continuousOn_of_lipschitzOn_closedBall hS_lip
  have hf_cont : ContinuousOn (brockettLLGField A N S)
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    rw [show brockettLLGField A N S = fun M ↦
        (‖brockettField A N M‖ ^ 2) • (M * S M) -
          (⟪brockettField A N M, M * S M⟫_ℝ) • brockettField A N M + brockettField A N M from
      funext (brockettLLGField_def A N S)]
    have hB : ContinuousOn (brockettField A N)
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      (continuous_brockettField A N).continuousOn
    have hQS := continuousOn_id.mul hS_cont
    have h1 :=
      ((continuous_norm.comp (continuous_brockettField A N)).pow 2).continuousOn.smul hQS
    have hinner : ContinuousOn (fun M ↦ ⟪brockettField A N M, M * S M⟫_ℝ)
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      hB.inner hQS
    exact (h1.sub (hinner.smul hB)).add hB
  have hW_cont : Continuous W := (continuous_norm.comp (continuous_brockettField A N)).pow 2
  have hW_zero : ∀ M ∈ Matrix.orthogonalGroup (Fin n) ℝ, W M = 0 → M ∈ signedPermSet n :=
    fun M hM hWM ↦ (brockettField_diagonal_eq_zero_iff_mem_signedPermSet hlmb hmu hM).mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hWM))
  exact tendsto_signedPermSet_of_lyapunov
    (fun t _ ↦ mem_orthogonalGroup_brockettLLGSol A N (Matrix.isSymm_diagonal lmb)
      (Matrix.isSymm_diagonal mu) S hS_lip hS_skew Q₀ hQ₀ t)
    hf_cont
    (fun t _ ↦ hasDerivAt_brockettLLGSol A N (Matrix.isSymm_diagonal lmb)
      (Matrix.isSymm_diagonal mu) S hS_lip hS_skew Q₀ hQ₀ t)
    (continuous_weightedRayleighQuotient A N).neg hW_cont (fun _ _ ↦ sq_nonneg _)
    (fun t _ ↦ by
      dsimp only [A, N, W]
      simpa only [Pi.neg_apply] using hasDerivAt_neg_weightedRayleighQuotient_brockettLLGSol
        (Matrix.diagonal lmb) (Matrix.diagonal mu) (Matrix.isSymm_diagonal lmb)
        (Matrix.isSymm_diagonal mu) S hS_lip hS_skew Q₀ hQ₀ t)
    hW_zero

/-- Stable-manifold formulation of `tendsto_brockettLLGSol` on
`Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem tendsto_brockettLLGSol_mem_stableManifold {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : Function.Injective mu)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ Q_star ∈ signedPermSet n,
      Tendsto (brockettLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
        (Matrix.isSymm_diagonal lmb) (Matrix.isSymm_diagonal mu)
        S hS_lip hS_skew Q₀.1 Q₀.2) atTop (𝓝 Q_star) ∧
      ∃ hQ_star : Q_star ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        Q₀ ∈ stableManifold
          (fun (Q : Matrix.orthogonalGroup (Fin n) ℝ) t ↦
            (⟨brockettLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
                (Matrix.isSymm_diagonal lmb) (Matrix.isSymm_diagonal mu)
                S hS_lip hS_skew Q.1 Q.2 t,
              mem_orthogonalGroup_brockettLLGSol _ _ _ _ S hS_lip hS_skew Q.1 Q.2 t⟩ :
              Matrix.orthogonalGroup (Fin n) ℝ))
          ⟨Q_star, hQ_star⟩ := by
  obtain ⟨Q_star, hQ_star_mem, hlim⟩ := tendsto_brockettLLGSol hlmb hmu S hS_lip hS_skew Q₀.1 Q₀.2
  exact ⟨Q_star, hQ_star_mem, hlim, mem_orthogonalGroup_of_mem_signedPermSet hQ_star_mem,
    mem_stableManifold_of_tendsto (tendsto_subtype_rng.mpr hlim)⟩

/-- `ContDiff ℝ 1 S` convenience corollary of `tendsto_brockettLLGSol`. -/
theorem tendsto_brockettLLGSol_of_contDiff {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : Function.Injective mu)
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} (hS : ContDiff ℝ 1 S)
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ Q_star ∈ signedPermSet n,
      Tendsto (brockettLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
        (Matrix.isSymm_diagonal lmb) (Matrix.isSymm_diagonal mu) S
        (exists_lipschitzOnWith_closedBall_of_contDiff hS 0 (Real.sqrt n + 1))
        hS_skew Q₀ hQ₀) atTop (𝓝 Q_star) :=
  tendsto_brockettLLGSol hlmb hmu S
    (exists_lipschitzOnWith_closedBall_of_contDiff hS 0 (Real.sqrt n + 1)) hS_skew Q₀ hQ₀

/-- Setting `S = 0` in `ojaLLGSol` recovers `ojaFlowSol`. -/
theorem ojaLLGSol_zero_eq_ojaFlowSol (A N : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hS_lip : ∃ K : ℝ≥0,
      LipschitzOnWith K (fun _ : Matrix (Fin n) (Fin n) ℝ ↦ (0 : Matrix (Fin n) (Fin n) ℝ))
        (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ((0 : Matrix (Fin n) (Fin n) ℝ))ᵀ = -(0 : Matrix (Fin n) (Fin n) ℝ))
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ojaLLGSol A N hA (fun _ ↦ 0) hS_lip hS_skew Q₀ hQ₀ = ojaFlowSol A hA Q₀ hQ₀ := by
  refine eq_ojaFlowSol hA hQ₀ (ojaLLGSol_zero A N hA (fun _ ↦ 0) hS_lip hS_skew Q₀ hQ₀) ?_
  intro t
  have h := hasDerivAt_ojaLLGSol A N hA (fun _ ↦ 0) hS_lip hS_skew Q₀ hQ₀ t
  rwa [ojaLLGField_zero] at h

/-- **Theorem 5.1 (, `\eqref{eq:convergenceODE}`) for Oja's flow
`ojaFlowSol`**: for injective `lmb`, every trajectory from `Q₀ ∈ O(n)` converges as `t → ∞` to
some equilibrium `Q_* ∈ signedPermSet n`. -/
theorem tendsto_ojaFlowSol {lmb : Fin n → ℝ} (hlmb : Function.Injective lmb)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ Q_star ∈ signedPermSet n,
      Tendsto (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
        atTop (𝓝 Q_star) := by
  let mu : Fin n → ℝ := fun i ↦ -(i : ℝ)
  have hmu : StrictAnti mu := fun _ _ h ↦ neg_lt_neg (Nat.cast_lt.mpr h)
  have hS_lip : ∃ K : ℝ≥0,
      LipschitzOnWith K (fun _ : Matrix (Fin n) (Fin n) ℝ ↦ (0 : Matrix (Fin n) (Fin n) ℝ))
        (Metric.closedBall 0 (Real.sqrt n + 1)) := ⟨0, (LipschitzWith.const' 0).lipschitzOnWith⟩
  have hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ((0 : Matrix (Fin n) (Fin n) ℝ))ᵀ = -(0 : Matrix (Fin n) (Fin n) ℝ) := fun _ _ ↦ by simp
  obtain ⟨Q_star, hQ_star_mem, hlim⟩ :=
    tendsto_ojaLLGSol hlmb hmu (fun _ ↦ 0) hS_lip hS_skew Q₀ hQ₀
  rw [ojaLLGSol_zero_eq_ojaFlowSol] at hlim
  exact ⟨Q_star, hQ_star_mem, hlim⟩

/-- Stable-manifold formulation of `tendsto_ojaFlowSol`: every `Q₀ ∈ O(n)` lies in
`ojaStableManifold (Matrix.diagonal lmb) _ Q_*` for some equilibrium `Q_* ∈ signedPermSet n`. -/
theorem tendsto_ojaFlowSol_mem_ojaStableManifold {lmb : Fin n → ℝ} (hlmb : Function.Injective lmb)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ Q_star ∈ signedPermSet n,
      Q₀ ∈ ojaStableManifold (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q_star ∧
      Tendsto (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
        atTop (𝓝 Q_star) := by
  obtain ⟨Q_star, hQ_star_mem, hlim⟩ := tendsto_ojaFlowSol hlmb Q₀ hQ₀
  exact ⟨Q_star, hQ_star_mem, (mem_ojaStableManifold_iff_tendsto (Matrix.diagonal lmb)
    (Matrix.isSymm_diagonal lmb) hQ₀).mpr hlim, hlim⟩

/-- Non-vacuity witness for Theorem 5.1 on `n = 2` with nontrivial skew-symmetric `S ≠ 0`
and non-equilibrium initial datum `Q₀ ∈ O(2) \ signedPermSet 2`. -/
theorem ojaLLG_nontrivial_convergence_witness :
    let lmb : Fin 2 → ℝ := ![2, 1]
    let mu : Fin 2 → ℝ := ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![0, 1], ![-1, 0]]
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
    Function.Injective lmb ∧ StrictAnti mu ∧
      Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Q₀ ∉ signedPermSet 2 ∧
      (∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt 2 + 1))) ∧
      (∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (S Q)ᵀ = -S Q) ∧
      ∀ hS_lip hS_skew hQ₀,
        (∃ Q_star ∈ signedPermSet 2,
          Tendsto (ojaLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
            (Matrix.isSymm_diagonal lmb) S hS_lip hS_skew Q₀ hQ₀) atTop (𝓝 Q_star)) ∧
        (∃ Q_star ∈ signedPermSet 2,
          Tendsto (brockettLLGSol (Matrix.diagonal lmb) (Matrix.diagonal mu)
            (Matrix.isSymm_diagonal lmb) (Matrix.isSymm_diagonal mu)
            S hS_lip hS_skew Q₀ hQ₀) atTop (𝓝 Q_star)) ∧
        (∃ Q_star ∈ signedPermSet 2,
          Q₀ ∈ ojaStableManifold (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q_star) := by
  dsimp only
  let lmb : Fin 2 → ℝ := ![2, 1]
  let mu : Fin 2 → ℝ := ![1, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of ![![0, 1], ![-1, 0]]
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
  have hlmb : Function.Injective lmb := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, lmb, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.reduceFinMk] at hij <;>
      first | rfl | norm_num at hij
  have hmu : StrictAnti mu := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, mu, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.reduceFinMk] at hij ⊢ <;>
      first | exact absurd hij (by decide) | norm_num
  have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hnot : Q₀ ∉ signedPermSet 2 := by
    intro hmem; rw [mem_signedPermSet_iff] at hmem; rcases hmem with ⟨ε, σ, hε, hQeq⟩
    have h00 := congr_fun (congr_fun hQeq 0) 0
    simp only [Q₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.diagonal_mul,
      permMatrix_apply_eq] at h00
    by_cases hσ : σ 0 = 0
    · simp only [hσ, ↓reduceIte, mul_one] at h00; rcases hε 0 with h | h <;> linarith
    · simp only [hσ, ↓reduceIte, mul_zero] at h00; norm_num at h00
  exact ⟨hlmb, hmu, hQ₀, hnot, ⟨0, (LipschitzWith.const' _).lipschitzOnWith⟩,
    fun _ _ ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] <;> norm_num,
    fun hLip hSkew hQ ↦ ⟨tendsto_ojaLLGSol hlmb hmu S hLip hSkew Q₀ hQ,
      tendsto_brockettLLGSol hlmb hmu.injective S hLip hSkew Q₀ hQ,
      let ⟨Q_star, hQ_star, hmem, _⟩ := tendsto_ojaFlowSol_mem_ojaStableManifold hlmb Q₀ hQ
      ⟨Q_star, hQ_star, hmem⟩⟩⟩

end GlobalConvergence

end Papers.arxiv_2202_11308
