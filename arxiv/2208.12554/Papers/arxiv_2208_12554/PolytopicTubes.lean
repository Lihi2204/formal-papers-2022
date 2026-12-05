module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12554.VertexConfig
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polytopic Robust Forward Invariant Tubes and Contractive Templates

Formalizes Sections 2 and 4 of Villanueva, Müller, and Houska, *Configuration-Constrained Tube
MPC*, `arXiv:2208.12554`, under standard Lean axioms.

## Main declarations

- `matrixPolytope`, `closedLoopProp`, `IsRCI`, `IsRFITFin`, `IsRFITInf`, `setPropagationMap`:
  uncertain linear dynamics, closed-loop set propagation $f(X, \mu)$, robust control invariant
  sets (`def::rci`), robust forward invariant tubes (`def::rfit`), and the set-to-set propagation
  map $F(X)$.
- `isRCI_iff_dynamics_isRobustControlInvariantSet`: bridge to
  `Dynamics.IsRobustControlInvariantSet`.
- `disturbanceBound`, `feasibleTubeTransitionSet`: tight polytopic disturbance bound $\overline w$
  and the convex configuration-constrained transition set $\mathcal{F}$.
- `mem_setPropagationMap_iff_mem_feasibleTubeTransitionSet`: Corollary 4 (`cor::F`), exact
  characterization $P(Y, y^+) \in F(P(Y, y)) \iff (y, y^+) \in \mathcal{F}$.
- `simplex_affine_interpolation`: Remark 4 (`rem::ControlLaws`), exact affine interpolation of
  arbitrary vertex controls on an $n_x$-simplex.
- `IsContractiveTemplate`, `smul_polyhedron_eq`, `subset_state_iff_vertices_mem`,
  `exists_contractive_iff_feasibility`: Assumption 1 (`ass::contractive`) and Remark 5 (`rem::Y`).
- `contractionRate`, `contractionRate_mem_and_lt_one`,
  `exists_exponentially_convergent_tube_of_rate`, `exists_exponentially_convergent_tube`:
  Lemma 2 (`lem::gamma`), existence of $\gamma$-exponentially convergent feasible tubes.

## Source correspondence

Formalizes Section 2 (`def::rci`, `def::rfit`, $f$, $F$) and Section 4 (`cor::F`,
`rem::ControlLaws`, `ass::contractive`, `rem::Y`, and `lem::gamma`) of `arXiv:2208.12554`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set
open scoped Pointwise

section UncertainLinearSystems

variable {nx nu nw l : ℕ}

section Defs

variable (Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ)
  (Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ) (C : Matrix (Fin nx) (Fin nw) ℝ)
  (U : Set (Fin nu → ℝ)) (W : Set (Fin nw → ℝ))

/-- The matrix polytope $\Delta = \mathrm{conv}([\overline A_1, \overline B_1], \dots,
[\overline A_l, \overline B_l])$ of uncertain system matrices. -/
def matrixPolytope :
    Set (Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ) :=
  convexHull ℝ (Set.range fun j ↦ (Abar j, Bbar j))

theorem matrixPolytope_def :
    matrixPolytope Abar Bbar = convexHull ℝ (Set.range fun j ↦ (Abar j, Bbar j)) := by rfl

theorem vertex_mem_matrixPolytope (j : Fin l) :
    (Abar j, Bbar j) ∈ matrixPolytope Abar Bbar :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

theorem convex_matrixPolytope : Convex ℝ (matrixPolytope Abar Bbar) :=
  convex_convexHull ℝ _

/-- The closed-loop set propagation map
$f(X, \mu) = \{ A x + B \mu(x) + C w \mid x \in X, w \in \mathbb{W}, [A, B] \in \Delta \}$. -/
def closedLoopProp (X : Set (Fin nx → ℝ)) (μ : (Fin nx → ℝ) → (Fin nu → ℝ)) :
    Set (Fin nx → ℝ) :=
  {z | ∃ x ∈ X, ∃ w ∈ W, ∃ AB ∈ matrixPolytope Abar Bbar,
    z = AB.1 *ᵥ x + AB.2 *ᵥ μ x + C *ᵥ w}

theorem closedLoopProp_def (X : Set (Fin nx → ℝ)) (μ : (Fin nx → ℝ) → (Fin nu → ℝ)) :
    closedLoopProp Abar Bbar C W X μ =
      {z | ∃ x ∈ X, ∃ w ∈ W, ∃ AB ∈ matrixPolytope Abar Bbar,
        z = AB.1 *ᵥ x + AB.2 *ᵥ μ x + C *ᵥ w} := by rfl

/-- A set $X_{\mathrm{s}} \subseteq \mathbb{R}^{n_x}$ is *robust control invariant* (RCI) if there
exists a control law $\mu_{\mathrm{s}} : \mathbb{R}^{n_x} \to \mathbb{U}$ such that
$f(X_{\mathrm{s}}, \mu_{\mathrm{s}}) \subseteq X_{\mathrm{s}}$. -/
def IsRCI (Xs : Set (Fin nx → ℝ)) : Prop :=
  ∃ μ : (Fin nx → ℝ) → (Fin nu → ℝ),
    (∀ x, μ x ∈ U) ∧ closedLoopProp Abar Bbar C W Xs μ ⊆ Xs

theorem isRCI_def (Xs : Set (Fin nx → ℝ)) :
    IsRCI Abar Bbar C U W Xs =
      (∃ μ : (Fin nx → ℝ) → (Fin nu → ℝ),
        (∀ x, μ x ∈ U) ∧ closedLoopProp Abar Bbar C W Xs μ ⊆ Xs) := by rfl

/-- A finite sequence of sets $X_0, \dots, X_N \subseteq \mathbb{R}^{n_x}$ is a *robust forward
invariant tube* (RFIT) if there exist control laws $\mu_0, \dots, \mu_{N-1}$ taking values in
$\mathbb{U}$ with $f(X_k, \mu_k) \subseteq X_{k+1}$ for all $k < N$. -/
def IsRFITFin (N : ℕ) (X : Fin (N + 1) → Set (Fin nx → ℝ)) : Prop :=
  ∃ μ : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ),
    (∀ k x, μ k x ∈ U) ∧
      ∀ k : Fin N, closedLoopProp Abar Bbar C W (X k.castSucc) (μ k) ⊆ X k.succ

theorem isRFITFin_def (N : ℕ) (X : Fin (N + 1) → Set (Fin nx → ℝ)) :
    IsRFITFin Abar Bbar C U W N X =
      (∃ μ : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ),
        (∀ k x, μ k x ∈ U) ∧
          ∀ k : Fin N, closedLoopProp Abar Bbar C W (X k.castSucc) (μ k) ⊆ X k.succ) := by rfl

/-- An infinite sequence of sets $(X_k)_{k \in \mathbb{N}}$ in $\mathbb{R}^{n_x}$ is a *robust
forward invariant tube* (RFIT) if there exists a sequence of control laws $\mu_k$ taking values in
$\mathbb{U}$ with $f(X_k, \mu_k) \subseteq X_{k+1}$ for all $k \in \mathbb{N}$. -/
def IsRFITInf (X : ℕ → Set (Fin nx → ℝ)) : Prop :=
  ∃ μ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ),
    (∀ k x, μ k x ∈ U) ∧ ∀ k : ℕ, closedLoopProp Abar Bbar C W (X k) (μ k) ⊆ X (k + 1)

theorem isRFITInf_def (X : ℕ → Set (Fin nx → ℝ)) :
    IsRFITInf Abar Bbar C U W X =
      (∃ μ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ),
        (∀ k x, μ k x ∈ U) ∧
          ∀ k : ℕ, closedLoopProp Abar Bbar C W (X k) (μ k) ⊆ X (k + 1)) := by rfl

/-- The set-to-set propagation map $F(X)$ consisting of all sets $X^+ \subseteq \mathbb{R}^{n_x}$
such that every $x \in X$ admits $u \in \mathbb{U}$ steering all uncertain next states
$A x + B u + C w$ into $X^+$. -/
def setPropagationMap (X : Set (Fin nx → ℝ)) : Set (Set (Fin nx → ℝ)) :=
  {Xplus | ∀ x ∈ X, ∃ u ∈ U, ∀ AB ∈ matrixPolytope Abar Bbar, ∀ w ∈ W,
    AB.1 *ᵥ x + AB.2 *ᵥ u + C *ᵥ w ∈ Xplus}

theorem setPropagationMap_def (X : Set (Fin nx → ℝ)) :
    setPropagationMap Abar Bbar C U W X =
      {Xplus | ∀ x ∈ X, ∃ u ∈ U, ∀ AB ∈ matrixPolytope Abar Bbar, ∀ w ∈ W,
        AB.1 *ᵥ x + AB.2 *ᵥ u + C *ᵥ w ∈ Xplus} := by rfl

end Defs

variable {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ}
  {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ} {C : Matrix (Fin nx) (Fin nw) ℝ}
  {U : Set (Fin nu → ℝ)} {W : Set (Fin nw → ℝ)}

@[simp]
theorem mem_closedLoopProp_iff {X : Set (Fin nx → ℝ)}
    {μ : (Fin nx → ℝ) → (Fin nu → ℝ)} {z : Fin nx → ℝ} :
    z ∈ closedLoopProp Abar Bbar C W X μ ↔
      ∃ x ∈ X, ∃ w ∈ W, ∃ AB ∈ matrixPolytope Abar Bbar,
        z = AB.1 *ᵥ x + AB.2 *ᵥ μ x + C *ᵥ w := by rfl

@[simp]
theorem isRCI_iff {Xs : Set (Fin nx → ℝ)} :
    IsRCI Abar Bbar C U W Xs ↔
      ∃ μ : (Fin nx → ℝ) → (Fin nu → ℝ),
        (∀ x, μ x ∈ U) ∧ closedLoopProp Abar Bbar C W Xs μ ⊆ Xs := by rfl

@[simp]
theorem isRFITFin_iff {N : ℕ} {X : Fin (N + 1) → Set (Fin nx → ℝ)} :
    IsRFITFin Abar Bbar C U W N X ↔
      ∃ μ : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ),
        (∀ k x, μ k x ∈ U) ∧
          ∀ k : Fin N, closedLoopProp Abar Bbar C W (X k.castSucc) (μ k) ⊆ X k.succ := by rfl

@[simp]
theorem isRFITInf_iff {X : ℕ → Set (Fin nx → ℝ)} :
    IsRFITInf Abar Bbar C U W X ↔
      ∃ μ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ),
        (∀ k x, μ k x ∈ U) ∧
          ∀ k : ℕ, closedLoopProp Abar Bbar C W (X k) (μ k) ⊆ X (k + 1) := by rfl

@[simp]
theorem mem_setPropagationMap_iff {X Xplus : Set (Fin nx → ℝ)} :
    Xplus ∈ setPropagationMap Abar Bbar C U W X ↔
      ∀ x ∈ X, ∃ u ∈ U, ∀ AB ∈ matrixPolytope Abar Bbar, ∀ w ∈ W,
        AB.1 *ᵥ x + AB.2 *ᵥ u + C *ᵥ w ∈ Xplus := by rfl

/-- Equivalence between existence of an admissible control law $\mu \in \mathcal{U}$ with
$f(X, \mu) \subseteq X^+$ and membership $X^+ \in F(X)$. -/
theorem exists_controlLaw_subset_iff_mem_setPropagationMap
    {X Xplus : Set (Fin nx → ℝ)} (hUne : U.Nonempty) :
    (∃ μ : (Fin nx → ℝ) → (Fin nu → ℝ),
        (∀ x, μ x ∈ U) ∧ closedLoopProp Abar Bbar C W X μ ⊆ Xplus) ↔
      Xplus ∈ setPropagationMap Abar Bbar C U W X := by
  classical
  constructor
  · rintro ⟨μ, hμU, hsub⟩ x hx
    exact ⟨μ x, hμU x, fun AB hAB w hw ↦ hsub ⟨x, hx, w, hw, AB, hAB, rfl⟩⟩
  · intro hF
    rw [mem_setPropagationMap_iff] at hF
    obtain ⟨u₀, hu₀⟩ := hUne
    refine ⟨fun x ↦ if hx : x ∈ X then (hF x hx).choose else u₀, fun x ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hx
      · exact (hF x hx).choose_spec.1
      · exact hu₀
    · rintro z ⟨x, hx, w, hw, AB, hAB, rfl⟩
      dsimp only
      simp only [hx, ↓reduceDIte]
      exact (hF x hx).choose_spec.2 AB hAB w hw

/-- Characterization of robust control invariance via the set-to-set propagation map $F$:
$X_{\mathrm{s}}$ is RCI if and only if $X_{\mathrm{s}} \in F(X_{\mathrm{s}})$. -/
theorem isRCI_iff_mem_setPropagationMap {Xs : Set (Fin nx → ℝ)} (hUne : U.Nonempty) :
    IsRCI Abar Bbar C U W Xs ↔ Xs ∈ setPropagationMap Abar Bbar C U W Xs :=
  exists_controlLaw_subset_iff_mem_setPropagationMap hUne

/-- Bridge between `IsRCI` and the canonical `Dynamics.IsRobustControlInvariantSet` predicate on
the product disturbance space $\Delta \times \mathbb{W}$. -/
theorem isRCI_iff_dynamics_isRobustControlInvariantSet {Xs : Set (Fin nx → ℝ)}
    (hUne : U.Nonempty) :
    IsRCI Abar Bbar C U W Xs ↔
      Dynamics.IsRobustControlInvariantSet
        (fun x u
            (d : (Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ) ×
              (Fin nw → ℝ)) ↦
          d.1.1 *ᵥ x + d.1.2 *ᵥ u + C *ᵥ d.2)
        Set.univ U (matrixPolytope Abar Bbar ×ˢ W) Xs := by
  rw [isRCI_iff_mem_setPropagationMap hUne, mem_setPropagationMap_iff,
    Dynamics.isRobustControlInvariantSet_iff]
  simp only [Set.subset_univ, true_and, Set.mem_prod]
  constructor
  · intro h x hx
    obtain ⟨u, hu, hstep⟩ := h x hx
    exact ⟨u, hu, fun d ⟨hAB, hw⟩ ↦ hstep d.1 hAB d.2 hw⟩
  · intro h x hx
    obtain ⟨u, hu, hstep⟩ := h x hx
    exact ⟨u, hu, fun AB hAB w hw ↦ hstep (AB, w) ⟨hAB, hw⟩⟩

/-- Finite-horizon RFIT characterization via $F$. -/
theorem isRFITFin_iff_forall_mem_setPropagationMap {N : ℕ}
    {X : Fin (N + 1) → Set (Fin nx → ℝ)} (hUne : U.Nonempty) :
    IsRFITFin Abar Bbar C U W N X ↔
      ∀ k : Fin N, X k.succ ∈ setPropagationMap Abar Bbar C U W (X k.castSucc) := by
  constructor
  · rintro ⟨μ, hμU, hsub⟩ k
    exact (exists_controlLaw_subset_iff_mem_setPropagationMap hUne).mp ⟨μ k, hμU k, hsub k⟩
  · intro h
    choose μ hμU hsub using
      fun k ↦ (exists_controlLaw_subset_iff_mem_setPropagationMap hUne).mpr (h k)
    exact ⟨μ, hμU, hsub⟩

/-- Infinite-horizon RFIT characterization via $F$. -/
theorem isRFITInf_iff_forall_mem_setPropagationMap {X : ℕ → Set (Fin nx → ℝ)}
    (hUne : U.Nonempty) :
    IsRFITInf Abar Bbar C U W X ↔
      ∀ k : ℕ, X (k + 1) ∈ setPropagationMap Abar Bbar C U W (X k) := by
  constructor
  · rintro ⟨μ, hμU, hsub⟩ k
    exact (exists_controlLaw_subset_iff_mem_setPropagationMap hUne).mp ⟨μ k, hμU k, hsub k⟩
  · intro h
    choose μ hμU hsub using
      fun k ↦ (exists_controlLaw_subset_iff_mem_setPropagationMap hUne).mpr (h k)
    exact ⟨μ, hμU, hsub⟩

end UncertainLinearSystems

section DisturbanceAndTransitionSet

variable {m nx nu nw l : ℕ}

section Defs

variable (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
  (Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ)
  (Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ)
  (C : Matrix (Fin nx) (Fin nw) ℝ)
  (U : Set (Fin nu → ℝ)) (W : Set (Fin nw → ℝ))

/-- The tight disturbance support vector $\overline w \in \mathbb{R}^m$ defined componentwise by
$\overline w_i = \sup_{w \in \mathbb{W}} (Y C w)_i$. -/
noncomputable def disturbanceBound : Fin m → ℝ :=
  fun i ↦ sSup ((fun w ↦ (Y *ᵥ (C *ᵥ w)) i) '' W)

theorem disturbanceBound_def :
    disturbanceBound Y C W = fun i ↦ sSup ((fun w ↦ (Y *ᵥ (C *ᵥ w)) i) '' W) := by rfl

@[simp]
theorem disturbanceBound_apply (i : Fin m) :
    disturbanceBound Y C W i = sSup ((fun w ↦ (Y *ᵥ (C *ᵥ w)) i) '' W) := by rfl

/-- The configuration-constrained feasible transition set $\mathcal{F} \subseteq
\mathbb{Y}_{\mathcal{V}} \times \mathbb{Y}_{\mathcal{V}}$ of pairs $(y, y^+)$ admitting
vertex controls $u_I \in \mathbb{U}$ such that
$Y \overline A_j V_I y + Y \overline B_j u_I + \overline w \le y^+$ for all $I \in \mathcal{V}$
and $j \in \{1, \dots, l\}$. -/
def feasibleTubeTransitionSet : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {p | p.1 ∈ configDomain Y (vertexIndexSet Y σ) ∧
    p.2 ∈ configDomain Y (vertexIndexSet Y σ) ∧
    ∃ u : {I // I ∈ vertexIndexSet Y σ} → (Fin nu → ℝ),
      (∀ I, u I ∈ U) ∧
      ∀ I, ∀ j : Fin l,
        Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ p.1)) +
          Y *ᵥ (Bbar j *ᵥ u I) + disturbanceBound Y C W ≤ p.2}

theorem feasibleTubeTransitionSet_def :
    feasibleTubeTransitionSet Y σ Abar Bbar C U W =
      {p | p.1 ∈ configDomain Y (vertexIndexSet Y σ) ∧
        p.2 ∈ configDomain Y (vertexIndexSet Y σ) ∧
        ∃ u : {I // I ∈ vertexIndexSet Y σ} → (Fin nu → ℝ),
          (∀ I, u I ∈ U) ∧
          ∀ I, ∀ j : Fin l,
            Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ p.1)) +
              Y *ᵥ (Bbar j *ᵥ u I) + disturbanceBound Y C W ≤ p.2} := by rfl

end Defs

private lemma isGreatest_disturbance_coord (Y : Matrix (Fin m) (Fin nx) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ) {W : Set (Fin nw → ℝ)}
    (hWcomp : IsCompact W) (hWne : W.Nonempty) (i : Fin m) :
    ∃ w₀ ∈ W, IsGreatest ((fun w ↦ (Y *ᵥ (C *ᵥ w)) i) '' W) ((Y *ᵥ (C *ᵥ w₀)) i) := by
  have hg_cont : Continuous (fun w : Fin nw → ℝ ↦ (Y *ᵥ (C *ᵥ w)) i) :=
    (continuous_apply i).comp
      (LinearMap.continuous_of_finiteDimensional (Y.mulVecLin.comp C.mulVecLin))
  obtain ⟨w₀, hw₀W, hw₀max⟩ := hWcomp.exists_isMaxOn hWne hg_cont.continuousOn
  exact ⟨w₀, hw₀W, ⟨w₀, hw₀W, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hw₀max hw⟩

/-- When $\mathbb{W}$ is compact and nonempty, every coordinate of $\overline w$ is attained at
some disturbance vector $w \in \mathbb{W}$. -/
theorem exists_disturbance_eq_disturbanceBound (Y : Matrix (Fin m) (Fin nx) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ) {W : Set (Fin nw → ℝ)}
    (hWcomp : IsCompact W) (hWne : W.Nonempty) (i : Fin m) :
    ∃ w ∈ W, (Y *ᵥ (C *ᵥ w)) i = disturbanceBound Y C W i := by
  obtain ⟨w₀, hw₀W, hgreat⟩ := isGreatest_disturbance_coord Y C hWcomp hWne i
  exact ⟨w₀, hw₀W, by rw [disturbanceBound_apply, hgreat.csSup_eq]⟩

/-- When $\mathbb{W}$ is compact and nonempty, $Y C w \le \overline w$ for every
$w \in \mathbb{W}$. -/
theorem mulVec_disturbance_le_disturbanceBound (Y : Matrix (Fin m) (Fin nx) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ) {W : Set (Fin nw → ℝ)}
    (hWcomp : IsCompact W) (hWne : W.Nonempty) {w : Fin nw → ℝ} (hw : w ∈ W) :
    Y *ᵥ (C *ᵥ w) ≤ disturbanceBound Y C W := by
  intro i
  obtain ⟨w₀, _, hgreat⟩ := isGreatest_disturbance_coord Y C hWcomp hWne i
  rw [disturbanceBound_apply, hgreat.csSup_eq]
  exact hgreat.2 ⟨w, hw, rfl⟩

/-- The tight polytopic disturbance enclosure $C \mathbb{W} \subseteq P(Y, \overline w)$. -/
theorem disturbance_image_subset_polyhedron (Y : Matrix (Fin m) (Fin nx) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ) {W : Set (Fin nw → ℝ)}
    (hWcomp : IsCompact W) (hWne : W.Nonempty) :
    (fun w ↦ C *ᵥ w) '' W ⊆ Y.halfspacePolyhedron (disturbanceBound Y C W) := by
  rintro _ ⟨w, hw, rfl⟩
  exact Matrix.mem_halfspacePolyhedron_iff.mpr
    (mulVec_disturbance_le_disturbanceBound Y C hWcomp hWne hw)

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ}
  {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ}
  {U : Set (Fin nu → ℝ)} {W : Set (Fin nw → ℝ)}

@[simp]
theorem mem_feasibleTubeTransitionSet_iff {p : (Fin m → ℝ) × (Fin m → ℝ)} :
    p ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W ↔
      p.1 ∈ configDomain Y (vertexIndexSet Y σ) ∧
      p.2 ∈ configDomain Y (vertexIndexSet Y σ) ∧
      ∃ u : {I // I ∈ vertexIndexSet Y σ} → (Fin nu → ℝ),
        (∀ I, u I ∈ U) ∧
        ∀ I, ∀ j : Fin l,
          Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ p.1)) +
            Y *ᵥ (Bbar j *ᵥ u I) + disturbanceBound Y C W ≤ p.2 := by rfl

/-- The transition set $\mathcal{F}$ is convex whenever the input constraint set $\mathbb{U}$ is
convex. -/
theorem convex_feasibleTubeTransitionSet (hUconv : Convex ℝ U) :
    Convex ℝ (feasibleTubeTransitionSet Y σ Abar Bbar C U W) := by
  rintro ⟨y₁, y₁'⟩ ⟨hy₁, hy₁', u₁, hu₁U, hu₁⟩ ⟨y₂, y₂'⟩ ⟨hy₂, hy₂', u₂, hu₂U, hu₂⟩ a b ha hb hab
  have hconv := convex_configDomain Y (vertexIndexSet Y σ)
  refine ⟨hconv hy₁ hy₂ ha hb hab, hconv hy₁' hy₂' ha hb hab,
    fun I ↦ a • u₁ I + b • u₂ I, fun I ↦ hUconv (hu₁U I) (hu₂U I) ha hb hab, fun I j k ↦ ?_⟩
  have h1k := hu₁ I j k
  have h2k := hu₂ I j k
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul] at h1k h2k ⊢
  have hw : (a + b) * disturbanceBound Y C W k = disturbanceBound Y C W k := by rw [hab, one_mul]
  have hcomb :
      a * ((Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ y₁))) k +
          (Y *ᵥ (Bbar j *ᵥ u₁ I)) k + disturbanceBound Y C W k) +
        b * ((Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ y₂))) k +
          (Y *ᵥ (Bbar j *ᵥ u₂ I)) k + disturbanceBound Y C W k) ≤
        a * y₁' k + b * y₂' k :=
    add_le_add (mul_le_mul_of_nonneg_left h1k ha) (mul_le_mul_of_nonneg_left h2k hb)
  linarith

/-- Right-monotonicity of $\mathcal{F}$ inside the vertex configuration domain
$\mathbb{Y}_{\mathcal{V}}$. -/
theorem feasibleTubeTransitionSet_mono_right {y y₁ y₂ : Fin m → ℝ}
    (hmem : (y, y₁) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W)
    (hle : y₁ ≤ y₂) (hy₂ : y₂ ∈ configDomain Y (vertexIndexSet Y σ)) :
    (y, y₂) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W := by
  rcases hmem with ⟨hy, _, u, huU, hu⟩
  exact ⟨hy, hy₂, u, huU, fun I j ↦ le_trans (hu I j) hle⟩

end DisturbanceAndTransitionSet

section VertexControlLaws

variable {m nx nu nw l : ℕ}

/-- The template parameter $\sigma$ belongs to its own vertex configuration domain
$\mathbb{Y}_{\mathcal{V}}$. -/
theorem self_mem_vertexConfigDomain (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ) :
    σ ∈ configDomain Y (vertexIndexSet Y σ) :=
  mem_configDomain_iff.mpr fun _ hI ↦ (mem_vertexIndexSet_iff.mp hI).2

/-- Any $n_x + 1$ affinely independent vertices $v_0, \dots, v_{n_x} \in \mathbb{R}^{n_x}$ of a
simplex and arbitrary vertex controls $u_0, \dots, u_{n_x} \in \mathbb{R}^{n_u}$ can be
interpolated exactly by an affine feedback law $\mu(x) = K x + k$. -/
theorem simplex_affine_interpolation (v : Fin (nx + 1) → (Fin nx → ℝ))
    (hv : AffineIndependent ℝ v) (u : Fin (nx + 1) → (Fin nu → ℝ)) :
    ∃ K : Matrix (Fin nu) (Fin nx) ℝ, ∃ k : Fin nu → ℝ,
      ∀ i : Fin (nx + 1), K *ᵥ v i + k = u i := by
  have hv_lin := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
  let f : Fin nx → {i : Fin (nx + 1) // i ≠ 0} := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.succ_injective _ (congrArg Subtype.val h)
  have hli : LinearIndependent ℝ (fun j : Fin nx ↦ v j.succ - v 0) := hv_lin.comp f hf_inj
  let b : Module.Basis (Fin nx) ℝ (Fin nx → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' (fun j : Fin nx ↦ v j.succ - v 0) hli (by simp)
  let L : (Fin nx → ℝ) →ₗ[ℝ] (Fin nu → ℝ) := b.constr ℝ fun j ↦ u j.succ - u 0
  refine ⟨LinearMap.toMatrix' L, u 0 - L (v 0), fun i ↦ ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  refine Fin.cases (by simp) (fun j ↦ ?_) i
  have hbj : b j = v j.succ - v 0 :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hli _) j
  have hLj : L (v j.succ) - L (v 0) = u j.succ - u 0 := by
    rw [← map_sub, ← hbj]
    exact b.constr_basis ℝ _ j
  calc
    L (v j.succ) + (u 0 - L (v 0)) = (L (v j.succ) - L (v 0)) + u 0 := by abel
    _ = (u j.succ - u 0) + u 0 := by rw [hLj]
    _ = u j.succ := sub_add_cancel _ _

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ}
  {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ}
  {U : Set (Fin nu → ℝ)} {W : Set (Fin nw → ℝ)}

/-- An entirely simple nonempty bounded template polytope $P(Y, \sigma)$ has at least one vertex
index in $\mathcal{V}$. -/
theorem vertexIndexSet_nonempty
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ))
    (hsimple : IsEntirelySimple Y σ) :
    (vertexIndexSet Y σ).Nonempty := by
  obtain ⟨I, hI, _⟩ := exists_mem_normalConeAt_vertexMatrix hne hbdd hsimple 0
  exact ⟨I, hI⟩

/-- Convex-combination weight representation of points in a configuration-constrained polytope
$P(Y, y)$ ($y \in \mathbb{Y}_{\mathcal{V}}$) in terms of the vertex maps $V_I y$. -/
theorem exists_convex_weights_of_mem_polyhedron
    (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    [Fintype {I // I ∈ vertexIndexSet Y σ}]
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ))
    (hsimple : IsEntirelySimple Y σ)
    {y : Fin m → ℝ} (hy : y ∈ configDomain Y (vertexIndexSet Y σ))
    {x : Fin nx → ℝ} (hx : x ∈ Y.halfspacePolyhedron y) :
    ∃ θ : {I // I ∈ vertexIndexSet Y σ} → ℝ,
      (∀ I, 0 ≤ θ I) ∧ (∑ I, θ I = 1) ∧ ∑ I, θ I • (vertexMatrix Y I.1 *ᵥ y) = x := by
  classical
  let S : Set (Fin nx → ℝ) :=
    {z | ∃ θ : {I // I ∈ vertexIndexSet Y σ} → ℝ,
      (∀ I, 0 ≤ θ I) ∧ (∑ I, θ I = 1) ∧ ∑ I, θ I • (vertexMatrix Y I.1 *ᵥ y) = z}
  have hS_conv : Convex ℝ S := by
    rintro z₁ ⟨θ₁, hθ₁0, hθ₁1, rfl⟩ z₂ ⟨θ₂, hθ₂0, hθ₂1, rfl⟩ a b ha hb hab
    refine ⟨fun I ↦ a * θ₁ I + b * θ₂ I,
      fun I ↦ add_nonneg (mul_nonneg ha (hθ₁0 I)) (mul_nonneg hb (hθ₂0 I)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hθ₁1, hθ₂1, mul_one,
        mul_one, hab]
    · simp only [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  have hS_sub : ((fun I ↦ vertexMatrix Y I *ᵥ y) '' vertexIndexSet Y σ) ⊆ S := by
    rintro _ ⟨I, hI, rfl⟩
    refine ⟨Pi.single ⟨I, hI⟩ (1 : ℝ), fun J ↦ ?_, by simp, ?_⟩
    · by_cases hJ : J = ⟨I, hI⟩
      · subst hJ; simp
      · simp [Pi.single_eq_of_ne hJ]
    · rw [Fintype.sum_eq_single ⟨I, hI⟩]
      · simp
      · intro J hJ; simp [Pi.single_eq_of_ne hJ]
  rw [polyhedron_eq_convexHull_vertices hne hbdd hsimple hy] at hx
  exact convexHull_min hS_sub hS_conv hx

/-- One-step robust propagation of a vertex control law $\mu(x) = \sum_{I \in \mathcal{V}}
\theta_I u_I$ across the matrix polytope $\Delta$ and compact disturbance set $\mathbb{W}$. -/
theorem vertexControl_step_mem_polyhedron
    (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    [Fintype {I // I ∈ vertexIndexSet Y σ}]
    (hWcomp : IsCompact W) (hWne : W.Nonempty)
    {y yPlus : Fin m → ℝ} {x : Fin nx → ℝ}
    {θ : {I // I ∈ vertexIndexSet Y σ} → ℝ}
    (hθ0 : ∀ I, 0 ≤ θ I) (hθ1 : ∑ I, θ I = 1)
    (hx : ∑ I, θ I • (vertexMatrix Y I.1 *ᵥ y) = x)
    {u : {I // I ∈ vertexIndexSet Y σ} → (Fin nu → ℝ)}
    (hu : ∀ I, ∀ j : Fin l,
      Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ y)) +
        Y *ᵥ (Bbar j *ᵥ u I) + disturbanceBound Y C W ≤ yPlus)
    {AB : Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ}
    (hAB : AB ∈ matrixPolytope Abar Bbar) {w : Fin nw → ℝ} (hw : w ∈ W) :
    AB.1 *ᵥ x + AB.2 *ᵥ (∑ I, θ I • u I) + C *ᵥ w ∈ Y.halfspacePolyhedron yPlus := by
  let ux : Fin nu → ℝ := ∑ I, θ I • u I
  let S : Set (Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ) :=
    {M | Y *ᵥ (M.1 *ᵥ x + M.2 *ᵥ ux) + disturbanceBound Y C W ≤ yPlus}
  have hS_conv : Convex ℝ S := by
    rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ a b ha hb hab k
    have h1k := h₁ k
    have h2k := h₂ k
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul] at h1k h2k ⊢
    have hw_eq : (a + b) * disturbanceBound Y C W k = disturbanceBound Y C W k := by
      rw [hab, one_mul]
    have hlin := add_le_add (mul_le_mul_of_nonneg_left h1k ha) (mul_le_mul_of_nonneg_left h2k hb)
    have hrhs : a * yPlus k + b * yPlus k = yPlus k := by rw [← add_mul, hab, one_mul]
    linarith
  have hrange_sub : Set.range (fun j ↦ (Abar j, Bbar j)) ⊆ S := by
    rintro _ ⟨j, rfl⟩ k
    have hAx : Y *ᵥ (Abar j *ᵥ x) =
        ∑ I, θ I • (Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ y))) := by
      rw [← hx]; simp only [← Matrix.mulVecLin_apply, map_sum, map_smul]
    have hBu : Y *ᵥ (Bbar j *ᵥ ux) = ∑ I, θ I • (Y *ᵥ (Bbar j *ᵥ u I)) := by
      simp only [ux, ← Matrix.mulVecLin_apply, map_sum, map_smul]
    have hsum_w : (∑ I, θ I * disturbanceBound Y C W k) = disturbanceBound Y C W k := by
      rw [← Finset.sum_mul, hθ1, one_mul]
    have hsum_y : (∑ I, θ I * yPlus k) = yPlus k := by
      rw [← Finset.sum_mul, hθ1, one_mul]
    simp only [Pi.add_apply, Matrix.mulVec_add]
    rw [hAx, hBu, ← hsum_w, ← hsum_y]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    have hIk := hu I j k
    simp only [Pi.add_apply] at hIk
    nlinarith [hθ0 I]
  have hAB_S : AB ∈ S := by
    rw [matrixPolytope_def] at hAB
    exact convexHull_min hrange_sub hS_conv hAB
  rw [Matrix.mem_halfspacePolyhedron_iff]
  intro k
  have hwk := mulVec_disturbance_le_disturbanceBound Y C hWcomp hWne hw k
  have hABk := hAB_S k
  simp only [Matrix.mulVec_add, Pi.add_apply] at hABk ⊢
  linarith

/-- For an entirely simple nonempty bounded template polytope $P(Y, \sigma)$ and parameters
$y, y^+ \in \mathbb{Y}_{\mathcal{V}}$, the set propagation condition
$P(Y, y^+) \in F(P(Y, y))$ holds if and only if $(y, y^+) \in \mathcal{F}$. -/
theorem mem_setPropagationMap_iff_mem_feasibleTubeTransitionSet
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ))
    (hsimple : IsEntirelySimple Y σ) (hUconv : Convex ℝ U)
    (hWcomp : IsCompact W) (hWne : W.Nonempty)
    {y yPlus : Fin m → ℝ}
    (hy : y ∈ configDomain Y (vertexIndexSet Y σ))
    (hyPlus : yPlus ∈ configDomain Y (vertexIndexSet Y σ)) :
    Y.halfspacePolyhedron yPlus ∈ setPropagationMap Abar Bbar C U W (Y.halfspacePolyhedron y) ↔
      (y, yPlus) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W := by
  classical
  constructor
  · intro hF
    refine ⟨hy, hyPlus, ?_⟩
    choose u huU huStep using fun I : {I // I ∈ vertexIndexSet Y σ} ↦
      hF (vertexMatrix Y I.1 *ᵥ y) ((mem_vertexConfigDomain_iff hsimple).mp hy I.1 I.2)
    refine ⟨u, huU, fun I j k ↦ ?_⟩
    obtain ⟨w, hwW, hwk⟩ := exists_disturbance_eq_disturbanceBound Y C hWcomp hWne k
    have hk := (Matrix.mem_halfspacePolyhedron_iff.mp
      (huStep I (Abar j, Bbar j) (vertex_mem_matrixPolytope Abar Bbar j) w hwW)) k
    simp only [Matrix.mulVec_add, Pi.add_apply] at hk ⊢
    linarith
  · rintro ⟨_, _, u, huU, hu⟩ x hx
    obtain ⟨θ, hθ0, hθ1, hθx⟩ :=
      exists_convex_weights_of_mem_polyhedron Y σ hne hbdd hsimple hy hx
    exact ⟨∑ I, θ I • u I,
      hUconv.sum_mem (fun I _ ↦ hθ0 I) hθ1 (fun I _ ↦ huU I),
      fun AB hAB w hw ↦
        vertexControl_step_mem_polyhedron Y σ hWcomp hWne hθ0 hθ1 hθx hu hAB hw⟩

end VertexControlLaws

section ContractiveTubes

variable {m nx nu nw l : ℕ}

/-- A template polytope $P(Y, \sigma)$ is *$\beta$-contractive* (and state-feasible) if it is
nonempty, bounded, entirely simple, contained in $\mathbb{X}$, and satisfies
$\beta \cdot P(Y, \sigma) \in F(P(Y, \sigma))$ for a factor $0 \le \beta < 1$. -/
structure IsContractiveTemplate (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ)
    (Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nx) (Fin nw) ℝ)
    (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) (W : Set (Fin nw → ℝ))
    (β : ℝ) : Prop where
  /-- The template polyhedron $P(Y, \sigma)$ is nonempty. -/
  nonempty : (Y.halfspacePolyhedron σ).Nonempty
  /-- The template polyhedron $P(Y, \sigma)$ is bounded. -/
  isBounded : Bornology.IsBounded (Y.halfspacePolyhedron σ)
  /-- The template polyhedron $P(Y, \sigma)$ is entirely simple. -/
  isEntirelySimple : IsEntirelySimple Y σ
  /-- The template polyhedron satisfies the state constraint $P(Y, \sigma) \subseteq \mathbb{X}$. -/
  subset_state : Y.halfspacePolyhedron σ ⊆ X
  /-- The contraction factor satisfies $0 \le \beta$. -/
  beta_nonneg : 0 ≤ β
  /-- The contraction factor satisfies $\beta < 1$. -/
  beta_lt_one : β < 1
  /-- One-step contractivity: $\beta \cdot P(Y, \sigma) \in F(P(Y, \sigma))$. -/
  contractive :
    (β • Y.halfspacePolyhedron σ) ∈ setPropagationMap Abar Bbar C U W (Y.halfspacePolyhedron σ)

/-- The contraction constant
$\gamma = \inf \{ \gamma' \ge 0 \mid \beta \sigma - y_{\mathrm{s}} \le
\gamma' (\sigma - y_{\mathrm{s}}) \}$. -/
noncomputable def contractionRate (β : ℝ) (σ ys : Fin m → ℝ) : ℝ :=
  sInf {γ' : ℝ | 0 ≤ γ' ∧ β • σ - ys ≤ γ' • (σ - ys)}

theorem contractionRate_def (β : ℝ) (σ ys : Fin m → ℝ) :
    contractionRate β σ ys = sInf {γ' : ℝ | 0 ≤ γ' ∧ β • σ - ys ≤ γ' • (σ - ys)} := by rfl

/-- When $\beta < 1$, $\sigma > 0$ componentwise, and $y_{\mathrm{s}} \le \sigma$, the contraction
constant $\gamma = \mathrm{contractionRate}(\beta, \sigma, y_{\mathrm{s}})$ attains the minimum of
$\{ \gamma' \ge 0 \mid \beta \sigma - y_{\mathrm{s}} \le \gamma' (\sigma - y_{\mathrm{s}}) \}$ and
satisfies $0 \le \gamma < 1$. -/
theorem contractionRate_mem_and_lt_one {β : ℝ} {σ ys : Fin m → ℝ}
    (hβ1 : β < 1) (hσ_pos : ∀ i, 0 < σ i) (hys_le : ys ≤ σ) :
    0 ≤ contractionRate β σ ys ∧
      contractionRate β σ ys < 1 ∧
      β • σ - ys ≤ contractionRate β σ ys • (σ - ys) ∧
      IsLeast {γ' : ℝ | 0 ≤ γ' ∧ β • σ - ys ≤ γ' • (σ - ys)} (contractionRate β σ ys) := by
  classical
  let S : Set ℝ := {γ' : ℝ | 0 ≤ γ' ∧ β • σ - ys ≤ γ' • (σ - ys)}
  let c : Fin m → ℝ := fun i ↦
    if ys i < σ i then max 0 ((β * σ i - ys i) / (σ i - ys i)) else 0
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ by
    dsimp only [c]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hc_lt_one : ∀ i, c i < 1 := fun i ↦ by
    dsimp only [c]; split_ifs with hlt
    · refine max_lt zero_lt_one ?_
      rw [div_lt_one (sub_pos.mpr hlt)]
      nlinarith [hσ_pos i]
    · exact zero_lt_one
  let γStar : ℝ :=
    if hne : (Finset.univ : Finset (Fin m)).Nonempty then Finset.univ.sup' hne c else 0
  have hγStar_nonneg : 0 ≤ γStar := by
    dsimp only [γStar]; split_ifs with hne
    · obtain ⟨i₀, hi₀⟩ := hne; exact le_trans (hc_nonneg i₀) (Finset.le_sup' c hi₀)
    · exact le_rfl
  have hγStar_lt_one : γStar < 1 := by
    dsimp only [γStar]; split_ifs with hne
    · exact (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hc_lt_one i
    · exact zero_lt_one
  have hc_le_γStar : ∀ i, c i ≤ γStar := fun i ↦ by
    dsimp only [γStar]; split_ifs with hne
    · exact Finset.le_sup' c (Finset.mem_univ i)
    · exact (hne ⟨i, Finset.mem_univ i⟩).elim
  have hγStar_mem : γStar ∈ S := by
    refine ⟨hγStar_nonneg, fun i ↦ ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases (hys_le i).eq_or_lt with heq | hlt
    · rw [heq, sub_self, mul_zero]; nlinarith [hσ_pos i]
    · have hci : (β * σ i - ys i) / (σ i - ys i) ≤ γStar := by
        have h1 : (β * σ i - ys i) / (σ i - ys i) ≤ c i := by
          dsimp only [c]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          exact le_max_right _ _
        exact le_trans h1 (hc_le_γStar i)
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hci
  have hγStar_least : IsLeast S γStar := by
    refine ⟨hγStar_mem, fun γ' ⟨hγ'0, hγ'le⟩ ↦ ?_⟩
    dsimp only [γStar]; split_ifs with hne
    · refine Finset.sup'_le hne c fun i _ ↦ ?_
      dsimp only [c]; split_ifs with hlt
      · refine max_le hγ'0 ((div_le_iff₀ (sub_pos.mpr hlt)).mpr ?_)
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hγ'le i
      · exact hγ'0
    · exact hγ'0
  have heq : contractionRate β σ ys = γStar := by
    rw [contractionRate_def]; exact hγStar_least.csInf_eq
  rw [heq]
  exact ⟨hγStar_nonneg, hγStar_lt_one, hγStar_mem.2, hγStar_least⟩

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ}
  {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ}
  {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {W : Set (Fin nw → ℝ)} {β : ℝ}

/-- Positive or zero scaling of a nonempty bounded template polyhedron scales its right-hand side:
$\beta \cdot P(Y, \sigma) = P(Y, \beta \sigma)$ for all $\beta \ge 0$. -/
theorem smul_polyhedron_eq
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ)) (hβ : 0 ≤ β) :
    β • Y.halfspacePolyhedron σ = Y.halfspacePolyhedron (β • σ) := by
  rcases hβ.eq_or_lt with rfl | hβpos
  · ext x
    simp only [Set.mem_smul_set, zero_smul, Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rw [Matrix.mulVec_zero]
    · intro hx
      have hx0 : x = 0 := by
        by_contra hne0
        obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin nx → ℝ)).mp
          (isBounded_of_bounded_template hne hbdd 0)
        have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne0
        let t : ℝ := (max R 0 + 1) / ‖x‖
        have ht_nonneg : 0 ≤ t := by positivity
        have htx_mem : t • x ∈ Y.halfspacePolyhedron 0 := by
          rw [Matrix.mem_halfspacePolyhedron_iff]
          intro i
          simpa [Matrix.mulVec_smul] using mul_le_mul_of_nonneg_left (hx i) ht_nonneg
        have hball : ‖t • x‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR htx_mem
        have hnorm_tx : ‖t • x‖ = max R 0 + 1 := by
          rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
          exact div_mul_cancel₀ _ hnorm_pos.ne'
        linarith [le_max_left R 0]
      obtain ⟨x₀, hx₀⟩ := hne
      exact ⟨x₀, hx₀, hx0.symm⟩
  · ext x
    simp only [Set.mem_smul_set, Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      simpa [Matrix.mulVec_smul] using mul_le_mul_of_nonneg_left (hz i) hβpos.le
    · intro hx
      refine ⟨β⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hβpos.ne' x⟩
      have hxi := hx i
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hxi ⊢
      calc
        β⁻¹ * (Y *ᵥ x) i ≤ β⁻¹ * (β * σ i) :=
          mul_le_mul_of_nonneg_left hxi (inv_nonneg.mpr hβpos.le)
        _ = σ i := inv_mul_cancel_left₀ hβpos.ne' (σ i)

/-- Vertex characterization of convex state constraints: for a convex state set $\mathbb{X}$ and
$y \in \mathbb{Y}_{\mathcal{V}}$, $P(Y, y) \subseteq \mathbb{X}$ holds if and only if every
vertex $V_I y$ ($I \in \mathcal{V}$) belongs to $\mathbb{X}$. -/
theorem subset_state_iff_vertices_mem
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ))
    (hsimple : IsEntirelySimple Y σ) (hXconv : Convex ℝ X)
    {y : Fin m → ℝ} (hy : y ∈ configDomain Y (vertexIndexSet Y σ)) :
    Y.halfspacePolyhedron y ⊆ X ↔
      ∀ I ∈ vertexIndexSet Y σ, vertexMatrix Y I *ᵥ y ∈ X := by
  rw [polyhedron_eq_convexHull_vertices hne hbdd hsimple hy]
  constructor
  · intro hsub I hI; exact hsub (subset_convexHull ℝ _ ⟨I, hI, rfl⟩)
  · intro hv; exact convexHull_min (by rintro _ ⟨I, hI, rfl⟩; exact hv I hI) hXconv

/-- Existence of a feasible $\beta$-contractive configuration-constrained polytope
$P(Y, y) \subseteq \mathbb{X}$ ($y \in \mathbb{Y}_{\mathcal{V}}$) is equivalent to feasibility of
the associated convex linear-inequality system in $(y, u)$. -/
theorem exists_contractive_iff_feasibility
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ))
    (hsimple : IsEntirelySimple Y σ)
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U)
    (hWcomp : IsCompact W) (hWne : W.Nonempty) (hβ : 0 ≤ β) :
    (∃ y ∈ configDomain Y (vertexIndexSet Y σ),
        Y.halfspacePolyhedron y ⊆ X ∧
        (β • Y.halfspacePolyhedron y) ∈
          setPropagationMap Abar Bbar C U W (Y.halfspacePolyhedron y)) ↔
      ∃ y : Fin m → ℝ, ∃ u : {I // I ∈ vertexIndexSet Y σ} → (Fin nu → ℝ),
        vertexConfigMatrix Y σ *ᵥ y ≤ 0 ∧
        (∀ I, u I ∈ U) ∧
        (∀ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 *ᵥ y ∈ X) ∧
        ∀ I, ∀ j : Fin l,
          Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ y)) +
            Y *ᵥ (Bbar j *ᵥ u I) + disturbanceBound Y C W ≤ β • y := by
  have hsmul_eq : ∀ y ∈ configDomain Y (vertexIndexSet Y σ),
      β • Y.halfspacePolyhedron y = Y.halfspacePolyhedron (β • y) := by
    intro y hy
    obtain ⟨I₀, hI₀⟩ := vertexIndexSet_nonempty hne hbdd hsimple
    have hy_ne : (Y.halfspacePolyhedron y).Nonempty :=
      ⟨vertexMatrix Y I₀ *ᵥ y, (mem_vertexConfigDomain_iff hsimple).mp hy I₀ hI₀⟩
    exact smul_polyhedron_eq hy_ne (isBounded_of_bounded_template hne hbdd y) hβ
  constructor
  · rintro ⟨y, hy, hsubX, hcontr⟩
    have hβy : β • y ∈ configDomain Y (vertexIndexSet Y σ) :=
      (configDomain_isPolyhedralCone Y (vertexIndexSet Y σ)).smul_mem hβ hy
    rw [hsmul_eq y hy, mem_setPropagationMap_iff_mem_feasibleTubeTransitionSet hne hbdd hsimple
      hUconv hWcomp hWne hy hβy] at hcontr
    rcases hcontr with ⟨_, _, u, huU, hu⟩
    have hvX := (subset_state_iff_vertices_mem hne hbdd hsimple hXconv hy).mp hsubX
    exact ⟨y, u, (mem_vertexConfigDomain_iff_matrix_le hsimple).mp hy, huU,
      fun I ↦ hvX I.1 I.2, hu⟩
  · rintro ⟨y, u, hEy, huU, hvX, hu⟩
    have hy : y ∈ configDomain Y (vertexIndexSet Y σ) :=
      (mem_vertexConfigDomain_iff_matrix_le hsimple).mpr hEy
    have hβy : β • y ∈ configDomain Y (vertexIndexSet Y σ) :=
      (configDomain_isPolyhedralCone Y (vertexIndexSet Y σ)).smul_mem hβ hy
    refine ⟨y, hy,
      (subset_state_iff_vertices_mem hne hbdd hsimple hXconv hy).mpr fun I hI ↦ hvX ⟨I, hI⟩, ?_⟩
    rw [hsmul_eq y hy, mem_setPropagationMap_iff_mem_feasibleTubeTransitionSet hne hbdd hsimple
      hUconv hWcomp hWne hy hβy]
    exact ⟨hy, hβy, u, huU, hu⟩

/-- For a $\beta$-contractive template polytope $P(Y, \sigma)$, the scaled pair
$(\sigma, \beta \sigma)$ belongs to the feasible transition set $\mathcal{F}$. -/
theorem contractive_scale_mem_feasibleTubeTransitionSet
    (hC : IsContractiveTemplate Y σ Abar Bbar C X U W β)
    (hUconv : Convex ℝ U) (hWcomp : IsCompact W) (hWne : W.Nonempty) :
    (σ, β • σ) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W := by
  have hσ : σ ∈ configDomain Y (vertexIndexSet Y σ) := self_mem_vertexConfigDomain Y σ
  have hβσ : β • σ ∈ configDomain Y (vertexIndexSet Y σ) :=
    (configDomain_isPolyhedralCone Y (vertexIndexSet Y σ)).smul_mem hC.beta_nonneg hσ
  have hcontr := hC.contractive
  rw [smul_polyhedron_eq hC.nonempty hC.isBounded hC.beta_nonneg] at hcontr
  exact (mem_setPropagationMap_iff_mem_feasibleTubeTransitionSet hC.nonempty hC.isBounded
    hC.isEntirelySimple hUconv hWcomp hWne hσ hβσ).mp hcontr

/-- Exponentially convergent feasible tube construction for any contraction factor
$\gamma \in [0, 1]$ satisfying $\beta \sigma - y_{\mathrm{s}} \le
\gamma (\sigma - y_{\mathrm{s}})$. -/
theorem exists_exponentially_convergent_tube_of_rate {ys : Fin m → ℝ} {γ : ℝ}
    (hUconv : Convex ℝ U)
    (hσ_feas : (σ, β • σ) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W)
    (hys_feas : (ys, ys) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ_ineq : β • σ - ys ≤ γ • (σ - ys)) :
    ∃ y : ℕ → Fin m → ℝ,
      (∀ x₀ ∈ Y.halfspacePolyhedron σ, Y *ᵥ x₀ ≤ y 0) ∧
      (∀ k : ℕ, (y k, y (k + 1)) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W) ∧
      (∀ k : ℕ, ‖y k - ys‖ ≤ γ ^ k * ‖σ - ys‖) := by
  let y : ℕ → Fin m → ℝ := fun k ↦ (γ ^ k) • σ + (1 - γ ^ k) • ys
  have hpow0 : ∀ k : ℕ, 0 ≤ γ ^ k := fun k ↦ pow_nonneg hγ0 k
  have hpow1 : ∀ k : ℕ, γ ^ k ≤ 1 := fun k ↦ pow_le_one₀ hγ0 hγ1
  have hconvF := convex_feasibleTubeTransitionSet (Y := Y) (σ := σ) (Abar := Abar)
    (Bbar := Bbar) (C := C) (W := W) hUconv
  have hconvY := convex_configDomain Y (vertexIndexSet Y σ)
  refine ⟨y, fun x₀ hx₀ ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa [y] using Matrix.mem_halfspacePolyhedron_iff.mp hx₀
  · have hcomb := hconvF hσ_feas hys_feas (hpow0 k) (sub_nonneg.mpr (hpow1 k)) (add_sub_cancel _ _)
    have hpair : (γ ^ k) • (σ, β • σ) + (1 - γ ^ k) • (ys, ys) =
        (y k, (γ ^ k) • (β • σ) + (1 - γ ^ k) • ys) := rfl
    rw [hpair] at hcomb
    have hle : (γ ^ k) • (β • σ) + (1 - γ ^ k) • ys ≤ y (k + 1) := by
      intro i
      have hi := hγ_ineq i
      simp only [y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hmul := mul_le_mul_of_nonneg_left hi (hpow0 k)
      rw [pow_succ']; linarith
    have hy_next : y (k + 1) ∈ configDomain Y (vertexIndexSet Y σ) :=
      hconvY hσ_feas.1 hys_feas.1 (hpow0 (k + 1)) (sub_nonneg.mpr (hpow1 (k + 1)))
        (add_sub_cancel _ _)
    exact feasibleTubeTransitionSet_mono_right hcomb hle hy_next
  · have hsub : y k - ys = (γ ^ k) • (σ - ys) := by
      ext i; simp only [y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (hpow0 k)]

/-- For a $\beta$-contractive template polytope $P(Y, \sigma)$ with $\sigma > 0$ componentwise,
$y_{\mathrm{s}} \le \sigma$, and $(y_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathcal{F}$, the
contraction constant $\gamma = \mathrm{contractionRate}(\beta, \sigma, y_{\mathrm{s}})$
satisfies $0 \le \gamma < 1$ and there exists a feasible tube sequence $(y_k)_{k \in \mathbb{N}}$
enclosing $P(Y, \sigma)$ at $k = 0$ and converging $\gamma$-exponentially to $y_{\mathrm{s}}$ in
the $\ell_\infty$ norm. -/
theorem exists_exponentially_convergent_tube {ys : Fin m → ℝ}
    (hC : IsContractiveTemplate Y σ Abar Bbar C X U W β)
    (hσ_pos : ∀ i, 0 < σ i) (hUconv : Convex ℝ U)
    (hWcomp : IsCompact W) (hWne : W.Nonempty)
    (hys_le : ys ≤ σ)
    (hys_feas : (ys, ys) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W) :
    0 ≤ contractionRate β σ ys ∧ contractionRate β σ ys < 1 ∧
      ∃ y : ℕ → Fin m → ℝ,
        (∀ x₀ ∈ Y.halfspacePolyhedron σ, Y *ᵥ x₀ ≤ y 0) ∧
        (∀ k : ℕ, (y k, y (k + 1)) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W) ∧
        (∀ k : ℕ, ‖y k - ys‖ ≤ (contractionRate β σ ys) ^ k * ‖σ - ys‖) := by
  obtain ⟨hγ0, hγ1, hγ_ineq, _⟩ := contractionRate_mem_and_lt_one hC.beta_lt_one hσ_pos hys_le
  have hσ_feas := contractive_scale_mem_feasibleTubeTransitionSet hC hUconv hWcomp hWne
  exact ⟨hγ0, hγ1,
    exists_exponentially_convergent_tube_of_rate hUconv hσ_feas hys_feas hγ0 hγ1.le hγ_ineq⟩

end ContractiveTubes

end Papers.arxiv_2208_12554
