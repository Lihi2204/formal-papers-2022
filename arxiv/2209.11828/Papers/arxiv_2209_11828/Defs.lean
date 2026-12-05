module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Netillard, "Almost bi-Lipschitz
   embeddings and proper subsets of a Banach space -- An extension of a theorem by M.I.
   Ostrovskii", arXiv:2209.11828, https://arxiv.org/abs/2209.11828. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.CrudeRepresentability
public import PaperLib.Topology.MetricSpace.AlmostBiLipschitz
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Definitions for Almost Bi-Lipschitz Embeddings of Proper Subsets

This module records the definitions from Sections 1--3 of François Netillard, *Almost bi-Lipschitz
embeddings and proper subsets of a Banach space -- An extension of a theorem by M.I.
Ostrovskii* (`arXiv:2209.11828`):

* `IsCrudeFinitelyRepresentableWith` and `IsCrudeFinitelyRepresentable` (Definition 1.1,
  `main.tex:221-225`);
* `IsFinitelyRepresentable` (Definition 1.2, `main.tex:228-230`);
* `IsCrudeFinitelyRepresentableInCof` (Definition 1.3, `main.tex:234-237`);
* `IsAlmostBiLipschitzGauge` and `AlmostBiLipschitzEmbeds` (Definition 1.7, `main.tex:285-290`);
* `ContainsUniformlyLpWith` and `ContainsUniformlyLp` (Definitions 2.1--2.2, `main.tex:325-334`);
* `IsLocallyMinimal` (Definition 3.5, `main.tex:526-528`).

## Main declarations

* `Papers.arxiv_2209_11828.IsCrudeFinitelyRepresentableWith`,
  `Papers.arxiv_2209_11828.IsCrudeFinitelyRepresentable`,
  `Papers.arxiv_2209_11828.IsFinitelyRepresentable`,
  `Papers.arxiv_2209_11828.IsCrudeFinitelyRepresentableInCof`
* `Papers.arxiv_2209_11828.IsAlmostBiLipschitzGauge`,
  `Papers.arxiv_2209_11828.AlmostBiLipschitzEmbeds`
* `Papers.arxiv_2209_11828.ContainsUniformlyLpWith`,
  `Papers.arxiv_2209_11828.ContainsUniformlyLp`
* `Papers.arxiv_2209_11828.IsLocallyMinimal`

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:221-225` (Definition 1.1): `IsCrudeFinitelyRepresentableWith`,
  `IsCrudeFinitelyRepresentable`.
* `main.tex:228-230` (Definition 1.2): `IsFinitelyRepresentable`.
* `main.tex:234-237` (Definition 1.3): `IsCrudeFinitelyRepresentableInCof`.
* `main.tex:285-290` (Definition 1.7): `IsAlmostBiLipschitzGauge`, `AlmostBiLipschitzEmbeds`.
* `main.tex:325-334` (Definitions 2.1--2.2): `ContainsUniformlyLpWith`, `ContainsUniformlyLp`.
* `main.tex:526-528` (Definition 3.5): `IsLocallyMinimal`.

## Formalization Notes

None.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2209_11828

section BanachRepresentabilityDefs

/-- Definition 1.1 (`main.tex:221-225`): `X` is `C`-crudely finitely representable in `Y` if
every finite-dimensional subspace `E ≤ X` is linearly isomorphic to a subspace `F ≤ Y` with
`‖T‖ * ‖T⁻¹‖ < C`. -/
abbrev IsCrudeFinitelyRepresentableWith (𝕜 : Type*) [NontriviallyNormedField 𝕜] (C : ℝ)
    (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  NormedSpace.IsFinitelyCrudelyRepresentableWith 𝕜 C X Y

/-- Definition 1.1 (`main.tex:224`): `X` is crudely finitely representable in `Y` if there
exists `C > 1` such that `X` is `C`-crudely finitely representable in `Y`. -/
abbrev IsCrudeFinitelyRepresentable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  NormedSpace.IsFinitelyCrudelyRepresentable 𝕜 X Y

/-- Definition 1.2 (`main.tex:228-230`): `X` is finitely representable in `Y` if for every
`ε > 0`, `X` is `(1 + ε)`-crudely finitely representable in `Y`. -/
abbrev IsFinitelyRepresentable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  TauCeti.FinitelyRepresentable 𝕜 X Y

/-- Definition 1.3 (`main.tex:234-237`): `X` is crudely finitely representable in the
finite-codimensional subspaces of `Y` if there exists a uniform constant `C > 1` such that `X` is
`C`-crudely finitely representable in every closed finite-codimensional subspace `Z ≤ Y`. -/
abbrev IsCrudeFinitelyRepresentableInCof (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  NormedSpace.IsFinitelyCrudelyRepresentableInCof 𝕜 X Y

end BanachRepresentabilityDefs

section RepresentabilityLemmas

/-- Characterization of `IsCrudeFinitelyRepresentableWith`. -/
theorem isCrudeFinitelyRepresentableWith_iff {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {C : ℝ} :
    IsCrudeFinitelyRepresentableWith 𝕜 C X Y ↔
      ∀ E : Submodule 𝕜 X, FiniteDimensional 𝕜 E →
        ∃ F : Submodule 𝕜 Y, ∃ T : E ≃L[𝕜] F,
          ‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖ < C :=
  Iff.rfl

/-- Characterization of `IsCrudeFinitelyRepresentable`. -/
theorem isCrudeFinitelyRepresentable_iff {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsCrudeFinitelyRepresentable 𝕜 X Y ↔
      ∃ C : ℝ, 1 < C ∧ IsCrudeFinitelyRepresentableWith 𝕜 C X Y :=
  Iff.rfl

/-- Equivalence between finite representability and `(1 + ε)`-crude finite representability over
densely normed fields (`ℝ`, `ℂ`, `ℚ`), matching Definition 1.2 (`main.tex:228-230`). -/
theorem isFinitelyRepresentable_iff_forall_cfr {𝕜 X Y : Type*} [DenselyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsFinitelyRepresentable 𝕜 X Y ↔
      ∀ ε : ℝ, 0 < ε → IsCrudeFinitelyRepresentableWith 𝕜 (1 + ε) X Y := by
  dsimp only [IsFinitelyRepresentable]
  rw [NormedSpace.finitelyRepresentable_iff_forall_fcr]
  exact ⟨fun h ε hε ↦ h (1 + ε) (by linarith), fun h C hC ↦ by
    simpa [add_sub_cancel] using h (C - 1) (sub_pos.mpr hC)⟩

/-- Characterization of `IsCrudeFinitelyRepresentableInCof`. -/
theorem isCrudeFinitelyRepresentableInCof_iff {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsCrudeFinitelyRepresentableInCof 𝕜 X Y ↔
      ∃ C : ℝ, 1 < C ∧ ∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → Z.CoFG →
        IsCrudeFinitelyRepresentableWith 𝕜 C X Z :=
  Iff.rfl

end RepresentabilityLemmas

section AlmostBiLipschitzDefs

/-- Continuous gauge function `φ : [0, ∞) → [0, 1)` with `φ 0 = 0` and `φ t > 0` for `t > 0`,
matching Definition 1.7 (`main.tex:287`). -/
abbrev IsAlmostBiLipschitzGauge (φ : ℝ → ℝ) : Prop :=
  Metric.IsAlmostBiLipschitzGauge φ

/-- Definition 1.7 (`main.tex:285-290`): a metric space `M` almost bi-Lipschitz embeds into `N` if
for every `A > 0`, there exist `r > 0` and `D ≥ 1` such that for every continuous gauge `φ`, there
exists `f : M → N` satisfying
`φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ≤ D * r * dist x y + A` for all `x, y : M`. -/
abbrev AlmostBiLipschitzEmbeds (M N : Type*) [PseudoMetricSpace M] [PseudoMetricSpace N] : Prop :=
  Metric.AlmostBiLipschitzEmbedsAdd M N

/-- Distance-inequality characterization of `AlmostBiLipschitzEmbeds`. -/
theorem almostBiLipschitzEmbeds_iff {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] :
    AlmostBiLipschitzEmbeds M N ↔
      ∀ A : ℝ, 0 < A → ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 1 ≤ D ∧
        ∀ φ : ℝ → ℝ, IsAlmostBiLipschitzGauge φ →
          ∃ f : M → N, ∀ x y : M,
            φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ∧
              dist (f x) (f y) ≤ D * r * dist x y + A :=
  Iff.rfl

/-- Exact almost bi-Lipschitz embeddability implies `AlmostBiLipschitzEmbeds`. -/
theorem almostBiLipschitzEmbeds_of_exact {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] (h : Metric.AlmostBiLipschitzEmbeds M N) :
    AlmostBiLipschitzEmbeds M N :=
  h.almostBiLipschitzEmbedsAdd

end AlmostBiLipschitzDefs

section UniformLpDefs

/-- Definition 2.1 (`main.tex:325-330`): `X` contains `λ`-uniformly the `ℓ_p^n`'s (`λ ≥ 1`,
`p ∈ [1, ∞]`) if there exists a sequence `(E_n)_{n ≥ 1}` of subspaces of `X` linearly isomorphic
to `ℓ_p^n` with Banach--Mazur distance `d_BM(E_n, ℓ_p^n) ≤ λ`. -/
def ContainsUniformlyLpWith (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ E : ℕ → Submodule 𝕜 X, ∀ n : ℕ,
    Nonempty ((E n) ≃L[𝕜] PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)) ∧
      TauCeti.banachMazurDist 𝕜 (E n) (PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)) ≤ lam

/-- Characterization of `ContainsUniformlyLpWith`. -/
theorem containsUniformlyLpWith_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {lam : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ContainsUniformlyLpWith 𝕜 lam p X ↔
      ∃ E : ℕ → Submodule 𝕜 X, ∀ n : ℕ,
        Nonempty ((E n) ≃L[𝕜] PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)) ∧
          TauCeti.banachMazurDist 𝕜 (E n) (PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)) ≤ lam :=
  Iff.rfl

/-- Definition 2.2 (`main.tex:332-334`): `X` contains the `ℓ_p^n`'s uniformly if it contains
`λ`-uniformly the `ℓ_p^n`'s for some `λ ∈ [1, ∞)`. -/
def ContainsUniformlyLp (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ lam : ℝ, 1 ≤ lam ∧ ContainsUniformlyLpWith 𝕜 lam p X

/-- Characterization of `ContainsUniformlyLp`. -/
theorem containsUniformlyLp_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ContainsUniformlyLp 𝕜 p X ↔
      ∃ lam : ℝ, 1 ≤ lam ∧ ContainsUniformlyLpWith 𝕜 lam p X :=
  Iff.rfl

end UniformLpDefs

section LocallyMinimalDefs

/-- Definition 3.5 (`main.tex:526-528`): a Banach space `X` is locally minimal if there exists
`K > 1` such that `X` is `K`-crudely finitely representable in every closed infinite-dimensional
subspace `Z ≤ X`. -/
abbrev IsLocallyMinimal (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  NormedSpace.IsLocallyMinimal 𝕜 X

/-- Characterization of `IsLocallyMinimal`. -/
theorem isLocallyMinimal_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsLocallyMinimal 𝕜 X ↔
      ∃ K : ℝ, 1 < K ∧ ∀ Z : Submodule 𝕜 X, IsClosed (Z : Set X) → ¬ FiniteDimensional 𝕜 Z →
        IsCrudeFinitelyRepresentableWith 𝕜 K X Z :=
  Iff.rfl

/-- Characterization of `IsLocallyMinimal` across all (not necessarily closed)
infinite-dimensional subspaces, matching Definition 3.5 (`main.tex:526-528`). -/
theorem isLocallyMinimal_iff_all_infiniteDimensional {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsLocallyMinimal 𝕜 X ↔
      ∃ K : ℝ, 1 < K ∧ ∀ Z : Submodule 𝕜 X, ¬ FiniteDimensional 𝕜 Z →
        IsCrudeFinitelyRepresentableWith 𝕜 K X Z :=
  NormedSpace.isLocallyMinimal_iff_all_infiniteDimensional

end LocallyMinimalDefs

end Papers.arxiv_2209_11828

end
