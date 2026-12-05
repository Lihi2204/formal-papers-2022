module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taduri Srinivasa Siva Rama Krishna Rao,
   "Orthogonality for biadjoints of operators", arXiv:2212.05109,
   https://arxiv.org/abs/2212.05109v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Papers.arxiv_2212_05109.Defs

/-!
# Minimax Distance Formulae for Biadjoints of Operators

This module formalizes Proposition 1 and Remarks 2 and 3 of T. S. S. R. K. Rao,
*Orthogonality for biadjoints of operators* (`arXiv:2212.05109`, Section 2):

1. **Sufficient condition and minimax identities (`proposition_1_orthogonality`,
   `proposition_1_distance`, `proposition_1_minimax`)**: if $\Lambda \in X^{**}_1$ satisfies
   $\|T\| = \|T^{**}\| = \|T^{**}(\Lambda)\|$ and $T^{**}(\Lambda) \perp Z^{\bot\bot}$, then
   $T^{**} \perp \mathcal{L}(X^{**}, Z^{\bot\bot})$, $T \perp \mathcal{L}(X, Z)$,
   $$\|T\| = \|T^{**}\| = d(T, \mathcal{L}(X, Z)) = d(T^{**}, \mathcal{L}(X^{**}, Z^{\bot\bot})),$$
   and
   $$d(T^{**}, \mathcal{L}(X^{**}, Z^{\bot\bot})) =
     \sup_{\tau \in X^{**}_1} d(T^{**}(\tau), Z^{\bot\bot}) = d(T^{**}(\Lambda), Z^{\bot\bot}).$$
2. **Compact-operator counterpart (`remark_2_compact_orthogonality`,
   `remark_2_compact_distance`, `remark_2_compact_minimax`)**: orthogonality, distance, and
   minimax equalities hold relative to $\mathcal{K}(X, Z)$ and
   $\mathcal{K}(X^{**}, Z^{\bot\bot})$, and when $T$ is compact, $T^{**}(\Lambda) = J_Y y_0$ with
   $y_0 \perp Z$ and $\|T^{**}(\Lambda)\| = d(y_0, Z)$.
3. **Minimax equality from primal supremum (`remark_3_minimax_of_primal_sup`)**: if
   $d(T, \mathcal{L}(X, Z)) = \sup_{x \in X_1} d(T x, Z)$, then
   $d(T^{**}, \mathcal{L}(X^{**}, Z^{\bot\bot})) =
   \sup_{\tau \in X^{**}_1} d(T^{**}(\tau), Z^{\bot\bot})$.

## Main declarations

* `Papers.arxiv_2212_05109.infDist_biadjoint_bidualRangeSubmodule_le`:
  $d(T^{**}, \mathcal{L}(X^{**}, Z^{\bot\bot})) \le d(T, \mathcal{L}(X, Z))$.
* `Papers.arxiv_2212_05109.sSup_infDist_bidualAnnihilator_le`:
  $\sup_{\tau \in X^{**}_1} d(T^{**}(\tau), Z^{\bot\bot}) \le
  d(T^{**}, \mathcal{L}(X^{**}, Z^{\bot\bot}))$.
* `Papers.arxiv_2212_05109.proposition_1_orthogonality`,
  `Papers.arxiv_2212_05109.proposition_1_distance`,
  `Papers.arxiv_2212_05109.proposition_1_minimax`.
* `Papers.arxiv_2212_05109.remark_2_compact_orthogonality`,
  `Papers.arxiv_2212_05109.remark_2_compact_distance`,
  `Papers.arxiv_2212_05109.remark_2_compact_minimax`,
  `Papers.arxiv_2212_05109.remark_3_minimax_of_primal_sup`.

## Source correspondence

* `main.tex` Section 2 (`lines 106–146`): Proposition 1, Remark 2,
  and Remark 3.
-/

public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2212_05109

section Inequalities

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- For every `T : X →L[𝕜] Y` and submodule `Z ⊆ Y`,
`d(T**, ℒ(X**, Z⊥⊥)) ≤ d(T, ℒ(X, Z))` (`main.tex` line 142). -/
theorem infDist_biadjoint_bidualRangeSubmodule_le (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y) :
    Metric.infDist (biadjoint T)
        (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
          Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) ≤
      Metric.infDist T (rangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) := by
  have hne : (rangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)).Nonempty :=
    ⟨0, (rangeSubmodule 𝕜 Z).zero_mem⟩
  refine (Metric.le_infDist hne).mpr fun R hR ↦ ?_
  have hmem : biadjoint R ∈
      rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :=
    (mem_rangeSubmodule_iff 𝕜).mpr (biadjoint_mem_bidualAnnihilator 𝕜 hR)
  calc
    Metric.infDist (biadjoint T)
        (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
          Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) ≤
        dist (biadjoint T) (biadjoint R) :=
      Metric.infDist_le_dist_of_mem hmem
    _ = ‖biadjoint (T - R)‖ := by rw [dist_eq_norm, biadjoint_sub]
    _ = dist T R := by rw [opNorm_biadjoint, dist_eq_norm]

/-- For every `τ ∈ X**_1`, `d(T**(τ), Z⊥⊥) ≤ d(T**, ℒ(X**, Z⊥⊥))` (`main.tex` line 129). -/
theorem infDist_biadjoint_apply_le_infDist_bidualRangeSubmodule (T : X →L[𝕜] Y)
    (Z : Submodule 𝕜 Y) {τ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hτ : τ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) :
    Metric.infDist (biadjoint T τ)
        (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) ≤
      Metric.infDist (biadjoint T)
        (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
          Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) := by
  have hne : (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
      Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))).Nonempty :=
    ⟨0, (rangeSubmodule 𝕜 (bidualAnnihilator 𝕜 Z)).zero_mem⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hτ
  refine (Metric.le_infDist hne).mpr fun S hS ↦ ?_
  calc
    Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _) ≤
        dist (biadjoint T τ) (S τ) :=
      Metric.infDist_le_dist_of_mem ((mem_rangeSubmodule_iff 𝕜).mp hS τ)
    _ = ‖(biadjoint T - S) τ‖ := by rw [dist_eq_norm, sub_apply]
    _ ≤ ‖biadjoint T - S‖ * ‖τ‖ := (biadjoint T - S).le_opNorm τ
    _ ≤ ‖biadjoint T - S‖ * 1 :=
      mul_le_mul_of_nonneg_left hτ (norm_nonneg _)
    _ = dist (biadjoint T) S := by rw [mul_one, dist_eq_norm]

/-- The supremum of `d(T**(τ), Z⊥⊥)` over `τ ∈ X**_1` is bounded above by
`d(T**, ℒ(X**, Z⊥⊥))` (`main.tex` line 130). -/
theorem sSup_infDist_bidualAnnihilator_le (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y) :
    sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
        Metric.infDist (biadjoint T τ)
          (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
        Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) ≤
      Metric.infDist (biadjoint T)
        (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
          Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) := by
  have hne : ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
      Metric.infDist (biadjoint T τ)
        (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
      Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1).Nonempty :=
    ⟨_, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact infDist_biadjoint_apply_le_infDist_bidualRangeSubmodule T Z hτ

end Inequalities

/-! ### Proposition 1, Remark 2, and Remark 3 -/

section Proposition1AndRemarks

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Proposition 1(1)** (`arXiv:2212.05109`, `main.tex:106–111`): if `Λ ∈ X**_1` satisfies
`‖T‖ = ‖T**‖ = ‖T**(Λ)‖` and `T**(Λ) ⊥ Z⊥⊥`, then `T** ⊥ ℒ(X**, Z⊥⊥)` and `T ⊥ ℒ(X, Z)`. -/
theorem proposition_1_orthogonality (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y)
    {Λ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΛ_ball : Λ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
    (hΛ_norm : ‖biadjoint T‖ = ‖biadjoint T Λ‖)
    (hΛ_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z)) :
    BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T)
        (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) ∧
      BirkhoffJamesOrthogonalSubspace 𝕜 T (rangeSubmodule 𝕜 (X := X) Z) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hΛ_ball
  have hbi_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T)
      (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) := by
    rw [birkhoffJamesOrthogonalSubspace_def]
    intro S hS
    calc
      ‖biadjoint T‖ = ‖biadjoint T Λ‖ := hΛ_norm
      _ ≤ ‖biadjoint T Λ + S Λ‖ :=
        (birkhoffJamesOrthogonalSubspace_def 𝕜 _ _).mp hΛ_orth (S Λ)
          ((mem_rangeSubmodule_iff 𝕜).mp hS Λ)
      _ = ‖(biadjoint T + S) Λ‖ := by rw [add_apply]
      _ ≤ ‖biadjoint T + S‖ * ‖Λ‖ := (biadjoint T + S).le_opNorm Λ
      _ ≤ ‖biadjoint T + S‖ * 1 := mul_le_mul_of_nonneg_left hΛ_ball (norm_nonneg _)
      _ = ‖biadjoint T + S‖ := mul_one _
  refine ⟨hbi_orth, (birkhoffJamesOrthogonalSubspace_def 𝕜 _ _).mpr fun R hR ↦ ?_⟩
  calc
    ‖T‖ = ‖biadjoint T‖ := (opNorm_biadjoint T).symm
    _ ≤ ‖biadjoint T + biadjoint R‖ :=
      (birkhoffJamesOrthogonalSubspace_def 𝕜 _ _).mp hbi_orth (biadjoint R)
        ((mem_rangeSubmodule_iff 𝕜).mpr (biadjoint_mem_bidualAnnihilator 𝕜 hR))
    _ = ‖biadjoint (T + R)‖ := by rw [biadjoint_add]
    _ = ‖T + R‖ := opNorm_biadjoint (T + R)

/-- **Proposition 1(2)** (`arXiv:2212.05109`, `main.tex:112–113`): under the hypotheses of
Proposition 1, `‖T‖ = ‖T**‖ = d(T, ℒ(X, Z)) = d(T**, ℒ(X**, Z⊥⊥))`. -/
theorem proposition_1_distance (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y)
    {Λ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΛ_ball : Λ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
    (hΛ_norm : ‖biadjoint T‖ = ‖biadjoint T Λ‖)
    (hΛ_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z)) :
    ‖T‖ = ‖biadjoint T‖ ∧
      ‖biadjoint T‖ = Metric.infDist T (rangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) ∧
      Metric.infDist T (rangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) =
        Metric.infDist (biadjoint T)
          (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
            Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) := by
  obtain ⟨hbi_orth, hT_orth⟩ :=
    proposition_1_orthogonality T Z hΛ_ball hΛ_norm hΛ_orth
  have h1 : ‖T‖ = ‖biadjoint T‖ := (opNorm_biadjoint T).symm
  have h2 : Metric.infDist T (rangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) = ‖T‖ :=
    (birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 T
      (rangeSubmodule 𝕜 (X := X) Z)).mp hT_orth
  have h3 : Metric.infDist (biadjoint T)
      (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
        Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) =
      ‖biadjoint T‖ :=
    (birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 (biadjoint T)
      (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X))
        (bidualAnnihilator 𝕜 Z))).mp hbi_orth
  exact ⟨h1, h1.symm.trans h2.symm, h2.trans (h1.trans h3.symm)⟩

/-- **Proposition 1(3)** (`arXiv:2212.05109`, `main.tex:114–115`): under the hypotheses of
Proposition 1,
`d(T**, ℒ(X**, Z⊥⊥)) = sup_{τ ∈ X**_1} d(T**(τ), Z⊥⊥) = d(T**(Λ), Z⊥⊥)`. -/
theorem proposition_1_minimax (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y)
    {Λ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΛ_ball : Λ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
    (hΛ_norm : ‖biadjoint T‖ = ‖biadjoint T Λ‖)
    (hΛ_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z)) :
    Metric.infDist (biadjoint T)
        (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
          Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) =
      sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
          Metric.infDist (biadjoint T τ)
            (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
          Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) ∧
      sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
          Metric.infDist (biadjoint T τ)
            (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
          Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) =
        Metric.infDist (biadjoint T Λ)
          (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) := by
  let bidualRange :=
    rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)
  obtain ⟨h1, h2, h3⟩ := proposition_1_distance T Z hΛ_ball hΛ_norm hΛ_orth
  have hdist_Λ : Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) =
      ‖biadjoint T Λ‖ :=
    (birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 (biadjoint T Λ)
      (bidualAnnihilator 𝕜 Z)).mp hΛ_orth
  have hupper : sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
      Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
      Metric.closedBall 0 1) ≤
      Metric.infDist (biadjoint T) (bidualRange : Set _) :=
    sSup_infDist_bidualAnnihilator_le T Z
  have hlower : Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) ≤
      sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
        Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
        Metric.closedBall 0 1) := by
    refine le_csSup ?_ (mem_image_of_mem _ hΛ_ball)
    refine ⟨Metric.infDist (biadjoint T) (bidualRange : Set _), ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact infDist_biadjoint_apply_le_infDist_bidualRangeSubmodule T Z hτ
  have hchain : Metric.infDist (biadjoint T) (bidualRange : Set _) =
      Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) := by
    calc
      Metric.infDist (biadjoint T) (bidualRange : Set _) =
          ‖biadjoint T‖ := h3.symm.trans h2.symm
      _ = ‖biadjoint T Λ‖ := hΛ_norm
      _ = Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) := hdist_Λ.symm
  have hsSup_eq : sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
      Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
      Metric.closedBall 0 1) =
      Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) :=
    le_antisymm (hupper.trans hchain.le) hlower
  exact ⟨hchain.trans hsSup_eq.symm, hsSup_eq⟩

end Proposition1AndRemarks

section Remark2

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Remark 2** (`arXiv:2212.05109`, `main.tex:136–140`): when `T` is also a compact operator
into a normed space `Y`, the orthogonality and distance conclusions hold for compact operators,
`T**(Λ) ⊥ J_Y(Z)` with `‖T**(Λ)‖ = d(T**(Λ), J_Y(Z))`, and `T**(Λ) = J_Y y₀` for some `y₀ ∈ Y`
with `y₀ ⊥ Z` and `‖T**(Λ)‖ = d(y₀, Z)`. -/
theorem remark_2_compact_orthogonality
    (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y) (hT_comp : IsCompactOperator T)
    {Λ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΛ_ball : Λ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
    (hΛ_norm : ‖biadjoint T‖ = ‖biadjoint T Λ‖)
    (hΛ_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z)) :
    BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T)
        (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) ∧
      BirkhoffJamesOrthogonalSubspace 𝕜 T (compactRangeSubmodule 𝕜 (X := X) Z) ∧
      ‖T‖ = Metric.infDist T (compactRangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) ∧
      BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ)
        (Z.map (NormedSpace.inclusionInDoubleDual 𝕜 Y).toLinearMap) ∧
      ‖biadjoint T Λ‖ =
        Metric.infDist (biadjoint T Λ)
          ((NormedSpace.inclusionInDoubleDual 𝕜 Y) '' (Z : Set Y)) ∧
      ∃ y₀ : Y, NormedSpace.inclusionInDoubleDual 𝕜 Y y₀ = biadjoint T Λ ∧
        BirkhoffJamesOrthogonalSubspace 𝕜 y₀ Z ∧
        ‖biadjoint T Λ‖ = Metric.infDist y₀ (Z : Set Y) := by
  obtain ⟨hbi_orth, hT_orth⟩ :=
    proposition_1_orthogonality T Z hΛ_ball hΛ_norm hΛ_orth
  have hbi_comp_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T)
      (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) :=
    birkhoffJamesOrthogonalSubspace_mono 𝕜
      (fun _ hR ↦ (mem_rangeSubmodule_iff 𝕜).mpr ((mem_compactRangeSubmodule_iff 𝕜).mp hR).1)
      hbi_orth
  have hT_comp_orth : BirkhoffJamesOrthogonalSubspace 𝕜 T (compactRangeSubmodule 𝕜 (X := X) Z) :=
    birkhoffJamesOrthogonalSubspace_mono 𝕜
      (fun _ hR ↦ (mem_rangeSubmodule_iff 𝕜).mpr ((mem_compactRangeSubmodule_iff 𝕜).mp hR).1)
      hT_orth
  have hT_comp_dist : ‖T‖ =
      Metric.infDist T (compactRangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) :=
    ((birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 T
      (compactRangeSubmodule 𝕜 (X := X) Z)).mp hT_comp_orth).symm
  have hΛ_JY_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ)
      (Z.map (NormedSpace.inclusionInDoubleDual 𝕜 Y).toLinearMap) := by
    rw [birkhoffJamesOrthogonalSubspace_def]
    rintro _ ⟨z, hz, rfl⟩
    exact (birkhoffJamesOrthogonalSubspace_def 𝕜 _ _).mp hΛ_orth _
      (inclusionInDoubleDual_mem_bidualAnnihilator_of_mem 𝕜 hz)
  have hΛ_JY_dist : ‖biadjoint T Λ‖ =
      Metric.infDist (biadjoint T Λ)
        ((NormedSpace.inclusionInDoubleDual 𝕜 Y) '' (Z : Set Y)) := by
    have hset :
        (Z.map (NormedSpace.inclusionInDoubleDual 𝕜 Y).toLinearMap :
          Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) =
          (NormedSpace.inclusionInDoubleDual 𝕜 Y) '' (Z : Set Y) := by
      ext η
      simp
    rw [← hset]
    exact ((birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 (biadjoint T Λ)
      (Z.map (NormedSpace.inclusionInDoubleDual 𝕜 Y).toLinearMap)).mp hΛ_JY_orth).symm
  obtain ⟨y₀, hy₀⟩ :=
    biadjoint_mem_range_inclusionInDoubleDual_of_isCompactOperator 𝕜 (T := T) hT_comp Λ
  have hy₀_orth : BirkhoffJamesOrthogonalSubspace 𝕜 y₀ Z := by
    rw [birkhoffJamesOrthogonalSubspace_def]
    intro z hz
    have hmem : NormedSpace.inclusionInDoubleDual 𝕜 Y z ∈ bidualAnnihilator 𝕜 Z :=
      inclusionInDoubleDual_mem_bidualAnnihilator_of_mem 𝕜 hz
    calc
      ‖y₀‖ = ‖NormedSpace.inclusionInDoubleDual 𝕜 Y y₀‖ :=
        ((NormedSpace.inclusionInDoubleDualLi 𝕜 (E := Y)).norm_map y₀).symm
      _ = ‖biadjoint T Λ‖ := by rw [hy₀]
      _ ≤ ‖biadjoint T Λ + NormedSpace.inclusionInDoubleDual 𝕜 Y z‖ :=
        (birkhoffJamesOrthogonalSubspace_def 𝕜 _ _).mp hΛ_orth _ hmem
      _ = ‖NormedSpace.inclusionInDoubleDual 𝕜 Y (y₀ + z)‖ := by
        rw [← hy₀, map_add]
      _ = ‖y₀ + z‖ := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := Y)).norm_map (y₀ + z)
  have hy₀_dist : ‖biadjoint T Λ‖ = Metric.infDist y₀ (Z : Set Y) := by
    have hnorm_y₀ : ‖NormedSpace.inclusionInDoubleDual 𝕜 Y y₀‖ = ‖y₀‖ :=
      (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := Y)).norm_map y₀
    rw [← hy₀, hnorm_y₀]
    exact ((birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 y₀ Z).mp hy₀_orth).symm
  exact ⟨hbi_comp_orth, hT_comp_orth, hT_comp_dist, hΛ_JY_orth, hΛ_JY_dist, y₀, hy₀, hy₀_orth,
    hy₀_dist⟩

/-- **Remark 2 (compact-operator distance identities)** (`arXiv:2212.05109`, `main.tex:136–140`):
under the hypotheses of Proposition 1, the distance identities hold with bounded operators
replaced by compact operators: `‖T‖ = ‖T**‖ = d(T, 𝒦(X, Z)) = d(T**, 𝒦(X**, Z⊥⊥))`. -/
theorem remark_2_compact_distance
    (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y)
    {Λ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΛ_ball : Λ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
    (hΛ_norm : ‖biadjoint T‖ = ‖biadjoint T Λ‖)
    (hΛ_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z)) :
    ‖T‖ = ‖biadjoint T‖ ∧
      ‖biadjoint T‖ =
        Metric.infDist T (compactRangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) ∧
      Metric.infDist T (compactRangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) =
        Metric.infDist (biadjoint T)
          (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X))
            (bidualAnnihilator 𝕜 Z) :
            Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) := by
  obtain ⟨hbi_orth, hT_orth⟩ :=
    proposition_1_orthogonality T Z hΛ_ball hΛ_norm hΛ_orth
  have hbi_comp_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T)
      (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) :=
    birkhoffJamesOrthogonalSubspace_mono 𝕜
      (fun _ hR ↦ (mem_rangeSubmodule_iff 𝕜).mpr ((mem_compactRangeSubmodule_iff 𝕜).mp hR).1)
      hbi_orth
  have hT_comp_orth : BirkhoffJamesOrthogonalSubspace 𝕜 T (compactRangeSubmodule 𝕜 (X := X) Z) :=
    birkhoffJamesOrthogonalSubspace_mono 𝕜
      (fun _ hR ↦ (mem_rangeSubmodule_iff 𝕜).mpr ((mem_compactRangeSubmodule_iff 𝕜).mp hR).1)
      hT_orth
  have h1 : ‖T‖ = ‖biadjoint T‖ := (opNorm_biadjoint T).symm
  have h2 : Metric.infDist T (compactRangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) = ‖T‖ :=
    (birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 T
      (compactRangeSubmodule 𝕜 (X := X) Z)).mp hT_comp_orth
  have h3 : Metric.infDist (biadjoint T)
      (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
        Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) =
      ‖biadjoint T‖ :=
    (birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 (biadjoint T)
      (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X))
        (bidualAnnihilator 𝕜 Z))).mp hbi_comp_orth
  exact ⟨h1, h1.symm.trans h2.symm, h2.trans (h1.trans h3.symm)⟩

/-- **Remark 2 (compact-operator minimax identity)** (`arXiv:2212.05109`, `main.tex:136–140`):
under the hypotheses of Proposition 1, the minimax equality of Proposition 1(3) holds with
bounded operators replaced by compact operators:
`d(T**, 𝒦(X**, Z⊥⊥)) = sup_{τ ∈ X**_1} d(T**(τ), Z⊥⊥) = d(T**(Λ), Z⊥⊥)`. -/
theorem remark_2_compact_minimax
    (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y)
    {Λ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΛ_ball : Λ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
    (hΛ_norm : ‖biadjoint T‖ = ‖biadjoint T Λ‖)
    (hΛ_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z)) :
    Metric.infDist (biadjoint T)
        (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X))
          (bidualAnnihilator 𝕜 Z) :
          Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) =
      sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
          Metric.infDist (biadjoint T τ)
            (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
          Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) ∧
      sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
          Metric.infDist (biadjoint T τ)
            (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
          Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) =
        Metric.infDist (biadjoint T Λ)
          (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) := by
  obtain ⟨_, h2, h3⟩ := proposition_1_distance T Z hΛ_ball hΛ_norm hΛ_orth
  obtain ⟨_, hc2, hc3⟩ := remark_2_compact_distance T Z hΛ_ball hΛ_norm hΛ_orth
  obtain ⟨hm1, hm2⟩ := proposition_1_minimax T Z hΛ_ball hΛ_norm hΛ_orth
  exact ⟨(hc3.symm.trans (hc2.symm.trans (h2.trans h3))).trans hm1, hm2⟩

end Remark2

section Remark3

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Remark 3** (`arXiv:2212.05109`, `main.tex:141–146`): for `T : X →L[𝕜] Y` and a closed
subspace `Z ⊆ Y`, if `d(T, ℒ(X, Z)) = sup_{x ∈ X_1} d(T x, Z)`, then
`d(T**, ℒ(X**, Z⊥⊥)) = sup_{τ ∈ X**_1} d(T**(τ), Z⊥⊥)`. -/
theorem remark_3_minimax_of_primal_sup (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y)
    [IsClosed (Z : Set Y)]
    (hprimal : Metric.infDist T (rangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) =
      sSup ((fun x : X ↦ Metric.infDist (T x) (Z : Set Y)) '' Metric.closedBall (0 : X) 1)) :
    Metric.infDist (biadjoint T)
        (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
          Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) =
      sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
          Metric.infDist (biadjoint T τ)
            (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
          Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) := by
  let bidualRange :=
    rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)
  have hbnd : BddAbove ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
      Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
      Metric.closedBall 0 1) := by
    refine ⟨Metric.infDist (biadjoint T) (bidualRange : Set _), ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact infDist_biadjoint_apply_le_infDist_bidualRangeSubmodule T Z hτ
  have hprimal_le_bidual :
      sSup ((fun x : X ↦ Metric.infDist (T x) (Z : Set Y)) '' Metric.closedBall (0 : X) 1) ≤
        sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
          Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
          Metric.closedBall 0 1) := by
    have hne : ((fun x : X ↦ Metric.infDist (T x) (Z : Set Y)) ''
        Metric.closedBall (0 : X) 1).Nonempty :=
      ⟨_, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hnx : ‖NormedSpace.inclusionInDoubleDual 𝕜 X x‖ = ‖x‖ :=
      (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map x
    have hx_bidual : NormedSpace.inclusionInDoubleDual 𝕜 X x ∈
        Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at *
      rw [hnx]
      exact hx
    calc
      Metric.infDist (T x) (Z : Set Y) =
          Metric.infDist (NormedSpace.inclusionInDoubleDual 𝕜 Y (T x))
            (bidualAnnihilator 𝕜 Z : Set _) :=
        (infDist_inclusionInDoubleDual_bidualAnnihilator 𝕜 Z (T x)).symm
      _ = Metric.infDist (biadjoint T (NormedSpace.inclusionInDoubleDual 𝕜 X x))
            (bidualAnnihilator 𝕜 Z : Set _) := by
        rw [biadjoint_inclusionInDoubleDual]
      _ ≤ sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
            Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
            Metric.closedBall 0 1) :=
        le_csSup hbnd (mem_image_of_mem _ hx_bidual)
  exact le_antisymm
    ((infDist_biadjoint_bidualRangeSubmodule_le T Z).trans (hprimal.le.trans hprimal_le_bidual))
    (sSup_infDist_bidualAnnihilator_le T Z)

end Remark3

end Papers.arxiv_2212_05109
