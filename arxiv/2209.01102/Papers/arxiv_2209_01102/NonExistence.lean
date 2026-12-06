module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gherici Beldjilali, "On the existence of
   para-Kenmotsu manifolds", arXiv:2209.01102 (v1), https://arxiv.org/abs/2209.01102. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01102.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.TensorMaximum
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Non-Existence of Para-Kenmotsu Manifolds in Dimension `≥ 2`

Formalizes Section 3 (`Existence of para-Kenmotsu manifolds`, `main.tex:129-200`) of Gherici
Beldjilali, *On the existence of para-Kenmotsu manifolds* (`arXiv:2209.01102v1`), proving that
Sinha and Sai Prasad's (1995) para-Kenmotsu axioms `(2.6)`–`(2.7)` cannot be satisfied on any
Riemannian manifold of dimension `n ≥ 2` (`rank φ = n - 1 ≥ 1`).

## Main declarations

- **First problem (`main.tex:133-155`)**:
  - `Papers.arxiv_2209_01102.covDerivEta_smul_left`: `(∇_{f Y} η) Z = f (∇_Y η) Z`.
  - `Papers.arxiv_2209_01102.secondCovDerivEta_smul_mid`:
    `(∇_X ∇_{f Y} η) Z = X(f) (∇_Y η) Z + f (∇_X ∇_Y η) Z`.
  - `Papers.arxiv_2209_01102.secondCovDerivEta_smul_mid_of_eq_paraKenmotsuRhs`:
    `(∇_X ∇_{f Y} η) Z = f T(X, Y) Z + X(f) (∇_Y η) Z`.
  - `Papers.arxiv_2209_01102.IsParaKenmotsu.mvfderiv_mul_covDerivEta_eq_zero`:
    `X(f) (∇_Y η) Z = 0`.
  - `Papers.arxiv_2209_01102.not_isParaKenmotsu_first_problem`: failure of `C^∞(M)`-tensoriality
    in `Y` rules out `IsParaKenmotsu` whenever `ker η ≠ {0}`.
- **Second problem (`main.tex:156-173`)**:
  - `Papers.arxiv_2209_01102.secondCovDerivEta_sub_swap_of_twoDEta_eq_zero`:
    `(∇_X ∇_Y η) Z - (∇_X ∇_Z η) Y = (∇_Z η)(∇_X Y) - (∇_Y η)(∇_X Z)` when `2 dη = 0`.
  - `Papers.arxiv_2209_01102.IsParaKenmotsu.covDerivEta_covDeriv_symm`:
    `(∇_Z η)(∇_X Y) = (∇_Y η)(∇_X Z)`.
  - `Papers.arxiv_2209_01102.not_isParaKenmotsu_second_problem`: failure of `(Y, Z)`-symmetry
    of `(∇_X ∇_Y η) Z` rules out `IsParaKenmotsu` whenever `ker η ≠ {0}`.
- **Third problem (`main.tex:174-200`) — Main Non-Existence Theorem**:
  - `Papers.arxiv_2209_01102.twoDEta_eq_zero_iff_covDerivEta_symm` and
    `Papers.arxiv_2209_01102.twoDEta_eq_zero_iff_inner_covDeriv_ξ_symm`:
    `2 dη(X, Y) = 0 ↔ (∇_X η) Y = (∇_Y η) X ↔ g(∇_X ξ, Y) = g(∇_Y ξ, X)`.
  - `Papers.arxiv_2209_01102.covDeriv_ξ_self_eq_zero_of_twoDEta_eq_zero`: `∇_ξ ξ = 0` (`(3.1)`).
  - `Papers.arxiv_2209_01102.secondCovDerivEta_ξ_mid`: `(∇_X ∇_ξ η) Z = 0` (`(3.3)`).
  - `Papers.arxiv_2209_01102.IsParaKenmotsu.inner_eq_η_mul_η`: `g(u, v) = η(u) η(v)`.
  - `Papers.arxiv_2209_01102.not_isParaKenmotsu_of_exists_ker_η_ne_zero` and
    `Papers.arxiv_2209_01102.isEmpty_isParaKenmotsu`: non-existence on any Riemannian manifold
    with `2 ≤ finrank ℝ E` (`dim M ≥ 2`).
- **One-dimensional boundary witness (`dim M = 1`) and `3`-dimensional non-vacuity witness**:
  - `Papers.arxiv_2209_01102.stdParaKenmotsuR1`,
    `Papers.arxiv_2209_01102.isParaKenmotsu_stdParaKenmotsuR1`, and
    `Papers.arxiv_2209_01102.not_forall_not_isParaKenmotsu_R1`: on `ℝ`
    (`dim M = 1`, `rank φ = 0`), `g(u, v) = η(u) η(v)` holds identically and `(2.6)`–`(2.7)` are
    satisfied.
  - `Papers.arxiv_2209_01102.not_isParaKenmotsu_flatAlmostParacontactR3`: joint-hypothesis
    non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`dim M = 3`).

## Source correspondence

- `main.tex`:
  - First problem (`main.tex:133-155`): `covDerivEta_smul_left`, `secondCovDerivEta_smul_mid`,
    `secondCovDerivEta_smul_mid_of_eq_paraKenmotsuRhs`,
    `IsParaKenmotsu.mvfderiv_mul_covDerivEta_eq_zero`, `not_isParaKenmotsu_first_problem`.
  - Second problem (`main.tex:156-173`): `covDerivEta_symm_of_twoDEta_eq_zero`,
    `secondCovDerivEta_sub_swap_of_twoDEta_eq_zero`, `IsParaKenmotsu.covDerivEta_covDeriv_symm`,
    `not_isParaKenmotsu_second_problem`.
  - Third problem (`main.tex:174-200`, `(3.1)`, `(3.2)`, `(3.3)`):
    `twoDEta_eq_zero_iff_covDerivEta_symm`, `twoDEta_eq_zero_iff_inner_covDeriv_ξ_symm`,
    `covDeriv_ξ_self_eq_zero_of_twoDEta_eq_zero`, `secondCovDerivEta_ξ_mid`,
    `IsParaKenmotsu.inner_eq_η_mul_η`, `not_isParaKenmotsu_of_exists_ker_η_ne_zero`,
    `isEmpty_isParaKenmotsu`.

## Formalization notes

- In `main.tex:72, 127, 196–199` (`arXiv:2209.01102v1`), the paper states without dimension
  restriction that para-Kenmotsu manifolds do not exist under `(2.6)`–`(2.7)`. When
  `dim M = 1` (`rank φ = n - 1 = 0`), `g(u, v) = η(u) η(v)` holds identically and
  `stdParaKenmotsuR1` satisfies all axioms `(2.1)`–`(2.7)`. See
  `Papers/arxiv_2209_01102/README.md` (`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative Real TauCeti.Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2209_01102

section FirstProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- `C^∞(M)`-linearity of `(∇_Y η) Z` in the first slot `Y`: `(∇_{f Y} η) Z = f(x) (∇_Y η) Z`. -/
theorem covDerivEta_smul_left (S : AlmostParacontactMetricStructure I M)
    (f : M → ℝ) (Y Z : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivEta (f • Y) Z x = f x * S.covDerivEta Y Z x := by
  simp only [S.covDerivEta_def, Pi.smul_apply', map_smul, smul_eq_mul]
  ring

/-- Leibniz rule for `(∇_X ∇_Y η) Z` under scalar multiplication of `Y` by `f : C^∞(M)`:
`(∇_X ∇_{f Y} η) Z = X(f) (∇_Y η) Z + f (∇_X ∇_Y η) Z` (`main.tex:140-142`). -/
theorem secondCovDerivEta_smul_mid (S : AlmostParacontactMetricStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {X Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    secondCovDerivEta S X (f • Y) Z x =
      mvfderiv I f x (X x) * S.covDerivEta Y Z x + f x * secondCovDerivEta S X Y Z x := by
  have hfun : (fun y ↦ S.covDerivEta (f • Y) Z y) = f * fun y ↦ S.covDerivEta Y Z y :=
    funext fun y ↦ covDerivEta_smul_left S f Y Z y
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S.covDerivEta Y Z y) x :=
    (contMDiff_covDerivEta S hY hZ).contMDiffAt.mdifferentiableAt (by simp)
  rw [secondCovDerivEta_def, secondCovDerivEta_def, hfun, mvfderiv_mul hfd hcd,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, covDerivEta_smul_left]
  ring

/-- Display identity (`main.tex:151`): when `(∇_X ∇_Y η) Z = T(X, Y) Z`, scaling `Y` by `f`
produces `(∇_X ∇_{f Y} η) Z = f T(X, Y) Z + X(f) (∇_Y η) Z`. -/
theorem secondCovDerivEta_smul_mid_of_eq_paraKenmotsuRhs
    {S : AlmostParacontactMetricStructure I M} (hpk : IsParaKenmotsu S)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    secondCovDerivEta S X (f • Y) Z x =
      f x * paraKenmotsuRhs S X Y Z x + mvfderiv I f x (X x) * S.covDerivEta Y Z x := by
  rw [secondCovDerivEta_smul_mid S hf hY hZ x, hpk.secondCovDerivEta_eq hX hY hZ x]
  ring

/-- **First obstruction (`main.tex:133-155`)**: under `IsParaKenmotsu S`, `X(f) (∇_Y η) Z = 0`
for every smooth scalar function `f` and all smooth vector fields `X, Y, Z`. -/
theorem IsParaKenmotsu.mvfderiv_mul_covDerivEta_eq_zero
    {S : AlmostParacontactMetricStructure I M} (hpk : IsParaKenmotsu S)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mvfderiv I f x (X x) * S.covDerivEta Y Z x = 0 := by
  have h1 := secondCovDerivEta_smul_mid_of_eq_paraKenmotsuRhs hpk hf hX hY hZ x
  have h2 := hpk.secondCovDerivEta_eq hX (hf.smul_section hY) hZ x
  rw [paraKenmotsuRhs_smul_mid] at h2
  linarith

/-- Non-existence from the **First problem (`main.tex:133-155`)**: if `ker (η_x)` contains a
nonzero tangent vector `v`, then `IsParaKenmotsu S` is false. -/
theorem not_isParaKenmotsu_first_problem [T2Space M]
    (S : AlmostParacontactMetricStructure I M)
    (hex : ∃ x : M, ∃ v : TangentSpace I x, S.η x v = 0 ∧ v ≠ 0) :
    ¬ IsParaKenmotsu S := by
  intro hpk
  obtain ⟨x, v, hvη, hv0⟩ := hex
  obtain ⟨X, hX, hXx, hcovX⟩ := exists_contMDiff_section_eq_and_leviCivita_eq_zero (I := I) x v
  let f : M → ℝ := fun y ↦ S.η y (X y)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := S.contMDiff_η_apply hX
  have hcov_XX : S.covDerivEta X X x = inner ℝ v v := by
    rw [S.covDerivEta_eq_inner_covDeriv_ξ X hX x, hpk.covDeriv_ξ hX x, hXx, hvη, zero_smul,
      sub_zero]
  have hXf : mvfderiv I f x (X x) = inner ℝ v v := by
    have hdef := S.covDerivEta_def X X x
    rw [hcovX, zero_apply, map_zero, sub_zero] at hdef
    change S.covDerivEta X X x = mvfderiv I f x (X x) at hdef
    rw [← hdef, hcov_XX]
  have hprod := hpk.mvfderiv_mul_covDerivEta_eq_zero hf hX hX hX x
  rw [hXf, hcov_XX] at hprod
  have hpos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv0
  nlinarith

end FirstProblem

section SecondProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Symmetry of `(∇_Y η) Z` in `(Y, Z)` when `2 dη(Y, Z) = 0` (`main.tex:159`). -/
theorem covDerivEta_symm_of_twoDEta_eq_zero (S : AlmostParacontactMetricStructure I M)
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M)
    (hd : S.twoDEta Y Z x = 0) :
    S.covDerivEta Y Z x = S.covDerivEta Z Y x := by
  rw [S.twoDEta_eq_covDerivEta hY hZ x] at hd
  linarith

/-- Commutator identity for the second covariant derivative when `2 dη = 0` (`main.tex:162-166`):
`(∇_X ∇_Y η) Z - (∇_X ∇_Z η) Y = (∇_Z η)(∇_X Y) - (∇_Y η)(∇_X Z)`. -/
theorem secondCovDerivEta_sub_swap_of_twoDEta_eq_zero (S : AlmostParacontactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hd : ∀ y : M, S.twoDEta Y Z y = 0) (x : M) :
    secondCovDerivEta S X Y Z x - secondCovDerivEta S X Z Y x =
      S.covDerivEta Z (fun y ↦ leviCivitaConnection I M Y y (X y)) x -
        S.covDerivEta Y (fun y ↦ leviCivitaConnection I M Z y (X y)) x := by
  have hfun : (fun y ↦ S.covDerivEta Y Z y) = fun y ↦ S.covDerivEta Z Y y :=
    funext fun y ↦ covDerivEta_symm_of_twoDEta_eq_zero S hY hZ y (hd y)
  rw [secondCovDerivEta_def, secondCovDerivEta_def, hfun]
  ring

/-- **Second obstruction (`main.tex:156-173`)**: under `IsParaKenmotsu S`, symmetry of
`T(X, Y) Z = T(X, Z) Y` forces `(∇_Z η)(∇_X Y) = (∇_Y η)(∇_X Z)`. -/
theorem IsParaKenmotsu.covDerivEta_covDeriv_symm
    {S : AlmostParacontactMetricStructure I M} (hpk : IsParaKenmotsu S)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.covDerivEta Z (fun y ↦ leviCivitaConnection I M Y y (X y)) x =
      S.covDerivEta Y (fun y ↦ leviCivitaConnection I M Z y (X y)) x := by
  have hsub := secondCovDerivEta_sub_swap_of_twoDEta_eq_zero S X hY hZ
    (hpk.twoDEta_eq_zero hY hZ) x
  rw [hpk.secondCovDerivEta_eq hX hY hZ x, hpk.secondCovDerivEta_eq hX hZ hY x,
    paraKenmotsuRhs_comm_mid_right, sub_self] at hsub
  linarith

/-- Non-existence from the **Second problem (`main.tex:156-173`)**: if `ker (η_x)` contains a
nonzero tangent vector `v`, then `IsParaKenmotsu S` is false. -/
theorem not_isParaKenmotsu_second_problem [T2Space M]
    (S : AlmostParacontactMetricStructure I M)
    (hex : ∃ x : M, ∃ v : TangentSpace I x, S.η x v = 0 ∧ v ≠ 0) :
    ¬ IsParaKenmotsu S := by
  intro hpk
  obtain ⟨x, v, hvη, hv0⟩ := hex
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hsymm : S.covDerivEta S.ξ (fun y ↦ leviCivitaConnection I M X y (X y)) x =
      S.covDerivEta X (fun y ↦ leviCivitaConnection I M S.ξ y (X y)) x :=
    hpk.covDerivEta_covDeriv_symm hX hX hξ x
  have hcov_XX : CMDiff ∞ (T% fun y ↦ leviCivitaConnection I M X y (X y)) :=
    (leviCivitaConnection I M).contMDiff_apply hX hX
  have hcov_ξX : CMDiff ∞ (T% fun y ↦ leviCivitaConnection I M S.ξ y (X y)) :=
    (leviCivitaConnection I M).contMDiff_apply hX hξ
  have hlhs :
      S.covDerivEta S.ξ (fun y ↦ leviCivitaConnection I M X y (X y)) x = 0 := by
    rw [S.covDerivEta_eq_inner_covDeriv_ξ S.ξ hcov_XX x, hpk.covDeriv_ξ hξ x,
      S.η_ξ, one_smul, sub_self, inner_zero_left]
  have hrhs :
      S.covDerivEta X (fun y ↦ leviCivitaConnection I M S.ξ y (X y)) x = inner ℝ v v := by
    rw [S.covDerivEta_eq_inner_covDeriv_ξ X hcov_ξX x, hpk.covDeriv_ξ hX x,
      hXx, hvη, zero_smul, sub_zero]
  rw [hlhs, hrhs] at hsymm
  have hpos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv0
  linarith

end SecondProblem

section ThirdProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Equivalence (`main.tex:178`): `2 dη(X, Y) = 0 ↔ (∇_X η) Y = (∇_Y η) X`. -/
theorem twoDEta_eq_zero_iff_covDerivEta_symm (S : AlmostParacontactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.twoDEta X Y x = 0 ↔ S.covDerivEta X Y x = S.covDerivEta Y X x := by
  rw [S.twoDEta_eq_covDerivEta hX hY x, sub_eq_zero]

/-- Equivalence (`main.tex:179`): `2 dη(X, Y) = 0 ↔ g(∇_X ξ, Y) = g(∇_Y ξ, X)`. -/
theorem twoDEta_eq_zero_iff_inner_covDeriv_ξ_symm (S : AlmostParacontactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.twoDEta X Y x = 0 ↔
      inner ℝ (leviCivitaConnection I M S.ξ x (X x)) (Y x) =
        inner ℝ (leviCivitaConnection I M S.ξ x (Y x)) (X x) := by
  rw [twoDEta_eq_zero_iff_covDerivEta_symm S hX hY x,
    S.covDerivEta_eq_inner_covDeriv_ξ X hY x, S.covDerivEta_eq_inner_covDeriv_ξ Y hX x]

/-- Equation `(3.1)` (`main.tex:181-184`): if `2 dη = 0`, then `∇_ξ ξ = 0`. -/
theorem covDeriv_ξ_self_eq_zero_of_twoDEta_eq_zero [T2Space M]
    (S : AlmostParacontactMetricStructure I M) (x : M)
    (hd : ∀ ⦃X Y : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → S.twoDEta X Y x = 0) :
    leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
  refine ext_inner_right ℝ fun u ↦ ?_
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hsymm := (twoDEta_eq_zero_iff_inner_covDeriv_ξ_symm S hX S.contMDiff_ξ x).mp
    (hd hX S.contMDiff_ξ)
  change inner ℝ (leviCivitaConnection I M S.ξ x (X x)) (S.ξ x) =
    inner ℝ (leviCivitaConnection I M S.ξ x (S.ξ x)) (X x) at hsymm
  rw [hXu] at hsymm
  rw [← hsymm, inner_zero_left, S.inner_ξ_right, S.η_covDeriv_ξ]

/-- Equation `(3.3)` (`main.tex:191-195`): when `2 dη = 0`, `(∇_X ∇_ξ η) Z = 0`. -/
theorem secondCovDerivEta_ξ_mid [T2Space M]
    (S : AlmostParacontactMetricStructure I M)
    (hd : ∀ ⦃X Y : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ y : M, S.twoDEta X Y y = 0)
    {X Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    secondCovDerivEta S X S.ξ Z x = 0 := by
  have hξ_zero : ∀ y : M, leviCivitaConnection I M S.ξ y (S.ξ y) = 0 :=
    fun y ↦ covDeriv_ξ_self_eq_zero_of_twoDEta_eq_zero S y fun _ _ hU hV ↦ hd hU hV y
  have hfun : (fun y ↦ S.covDerivEta S.ξ Z y) = fun _ ↦ (0 : ℝ) := by
    ext y
    rw [S.covDerivEta_eq_inner_covDeriv_ξ S.ξ hZ y, hξ_zero y, inner_zero_left]
  have hcov_ZX : CMDiff ∞ (T% fun y ↦ leviCivitaConnection I M Z y (X y)) :=
    (leviCivitaConnection I M).contMDiff_apply hX hZ
  have hterm2 : S.covDerivEta S.ξ (fun y ↦ leviCivitaConnection I M Z y (X y)) x = 0 := by
    rw [S.covDerivEta_eq_inner_covDeriv_ξ S.ξ hcov_ZX x, hξ_zero x, inner_zero_left]
  rw [secondCovDerivEta_def, hfun, mvfderiv_const, zero_apply, hterm2, sub_zero]

/-- **Third problem key identity (`main.tex:188-196`)**: under `IsParaKenmotsu S`, equating
`(3.2)` and `(3.3)` forces `g(u, v) = η(u) η(v)` at every point
`x : M`. -/
theorem IsParaKenmotsu.inner_eq_η_mul_η [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (hpk : IsParaKenmotsu S)
    (x : M) (u v : TangentSpace I x) :
    inner ℝ u v = S.η x u * S.η x v := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, hZv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have heq : secondCovDerivEta S X S.ξ Z x = paraKenmotsuRhs S X S.ξ Z x :=
    hpk.secondCovDerivEta_eq hX S.contMDiff_ξ hZ x
  rw [secondCovDerivEta_ξ_mid S hpk.twoDEta_eq_zero hX hZ x, paraKenmotsuRhs_ξ_mid, hXu, hZv] at heq
  linarith

/-- Non-existence from the **Third problem (`main.tex:174-200`)**: whenever `ker (η_x)` contains a
nonzero vector `v`, `S` cannot be para-Kenmotsu (`0 < g(v, v) = η(v)² = 0`). -/
theorem not_isParaKenmotsu_of_exists_ker_η_ne_zero [T2Space M]
    (S : AlmostParacontactMetricStructure I M)
    (hex : ∃ x : M, ∃ v : TangentSpace I x, S.η x v = 0 ∧ v ≠ 0) :
    ¬ IsParaKenmotsu S := by
  intro hpk
  obtain ⟨x, v, hvη, hv0⟩ := hex
  have hinner := hpk.inner_eq_η_mul_η x v v
  rw [hvη, mul_zero] at hinner
  have hpos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv0
  linarith

/-- **Main Non-Existence Theorem (`main.tex:72, 127, 196-199`)**: on any nonempty Riemannian
manifold `M` of dimension `n ≥ 2` (equivalently `rank φ = n - 1 ≥ 1`), no smooth almost
para-contact Riemannian structure satisfies Sinha and Sai Prasad's para-Kenmotsu axioms
`(2.6)`–`(2.7)`. -/
theorem isEmpty_isParaKenmotsu [T2Space M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E) (S : AlmostParacontactMetricStructure I M) :
    IsEmpty (IsParaKenmotsu S) := by
  refine ⟨fun hpk ↦ not_isParaKenmotsu_of_exists_ker_η_ne_zero S ?_ hpk⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hker_dim : 1 ≤ Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    have hr := rank_φ_add_one S x
    rw [S.φ_def x, (S.toParacontact x).range_φ, ← S.η_def x] at hr
    omega
  have : Nontrivial (LinearMap.ker (S.η x)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  exact ⟨x, v, LinearMap.mem_ker.mp hv, fun h ↦ hv0 (Subtype.ext h)⟩

end ThirdProblem

section OneDimBoundaryWitness

/-- Canonical `1`-dimensional smooth Riemannian almost para-contact structure on the real line `ℝ`
with `φ = 0` (`rank φ = 0`), `ξ = 1`, and `η(v) = v`. -/
@[nolint defsWithUnderscore]
def stdParaKenmotsuR1 : AlmostParacontactMetricStructure 𝓘(ℝ, ℝ) ℝ where
  toParacontact x :=
    { φ := 0
      ξ := (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (1 : ℝ)
      η := (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).toLinearMap
      η_ξ := by simp
      φ_apply_φ v := by
        apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
        change (0 : ℝ) =
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) x) v -
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x) v) *
              (tangentSpaceCastModel 𝓘(ℝ, ℝ) x) ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (1 : ℝ))
        rw [ContinuousLinearEquiv.apply_symm_apply, mul_one, sub_self] }
  contMDiff_ξ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 (contDiff_const (c := (1 : ℝ)))
  contMDiff_φ_apply _ _ :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 (contDiff_const (c := (0 : ℝ)))
  inner_φ_φ x u v := by
    let u' : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) x u
    let v' : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) x v
    have h0 : inner ℝ (0 : ℝ) (0 : ℝ) = 0 := inner_zero_left _
    have huv : inner ℝ u v = u' * v' := mul_comm v' u'
    change inner ℝ (0 : ℝ) (0 : ℝ) = inner ℝ u v - u' * v'
    rw [h0, huv, sub_self]

/-- Unfolding lemma for `stdParaKenmotsuR1.φ`. -/
theorem stdParaKenmotsuR1_φ_apply (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    stdParaKenmotsuR1.φ x v = 0 := by
  simp [AlmostParacontactMetricStructure.φ_def, stdParaKenmotsuR1]

/-- Unfolding lemma for `stdParaKenmotsuR1.ξ`. -/
theorem stdParaKenmotsuR1_ξ_eq (x : ℝ) :
    stdParaKenmotsuR1.ξ x = (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (1 : ℝ) := by
  simp [AlmostParacontactMetricStructure.ξ_def, stdParaKenmotsuR1]

/-- Unfolding lemma for `stdParaKenmotsuR1.η`. -/
theorem stdParaKenmotsuR1_η_apply (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    stdParaKenmotsuR1.η x v = tangentSpaceCastModel 𝓘(ℝ, ℝ) x v := by
  simp [AlmostParacontactMetricStructure.η_def, stdParaKenmotsuR1]

private lemma leviCivita_stdParaKenmotsuR1_ξ (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x) :
    leviCivitaConnection 𝓘(ℝ, ℝ) ℝ stdParaKenmotsuR1.ξ x u = 0 := by
  have hξ : (stdParaKenmotsuR1.ξ : ∀ y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y) = fun _ : ℝ ↦ (1 : ℝ) :=
    funext fun y ↦ stdParaKenmotsuR1_ξ_eq y
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
  have hcast := leviCivitaConnection_eq_fderiv_model_space
    (V := stdParaKenmotsuR1.ξ) (x := x)
    (hV := by rw [hξ]; exact differentiableAt_const (1 : ℝ))
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) x u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hcast
  rw [hcast, hξ, fderiv_const_apply, zero_apply, map_zero]

private lemma covDerivEta_stdParaKenmotsuR1_eq_zero
    (U : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y)
    {V : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y} (hV : CMDiff ∞ (T% V)) (y : ℝ) :
    stdParaKenmotsuR1.covDerivEta U V y = 0 := by
  rw [stdParaKenmotsuR1.covDerivEta_eq_inner_covDeriv_ξ U hV y,
    leviCivita_stdParaKenmotsuR1_ξ y (U y), inner_zero_left]

private lemma inner_stdParaKenmotsuR1_eq_η_mul_η (x : ℝ)
    (a b : TangentSpace 𝓘(ℝ, ℝ) x) :
    inner ℝ a b = stdParaKenmotsuR1.η x a * stdParaKenmotsuR1.η x b := by
  rw [stdParaKenmotsuR1_η_apply, stdParaKenmotsuR1_η_apply]
  let a' : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) x a
  let b' : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) x b
  exact mul_comm b' a'

/-- **One-dimensional boundary witness**: in dimension `n = 1` (`rank φ = 0`), `stdParaKenmotsuR1`
satisfies all of Sinha and Sai Prasad's para-Kenmotsu axioms `(2.1)`–`(2.7)`, showing that the
non-existence theorem requires `dim M ≥ 2` (`rank φ = n - 1 ≥ 1`). -/
theorem isParaKenmotsu_stdParaKenmotsuR1 : IsParaKenmotsu stdParaKenmotsuR1 where
  twoDEta_eq_zero X Y hX hY x := by
    rw [stdParaKenmotsuR1.twoDEta_eq_covDerivEta hX hY x,
      covDerivEta_stdParaKenmotsuR1_eq_zero X hY x,
      covDerivEta_stdParaKenmotsuR1_eq_zero Y hX x, sub_zero]
  covDeriv_ξ X _ x := by
    rw [leviCivita_stdParaKenmotsuR1_ξ x (X x), stdParaKenmotsuR1_η_apply, stdParaKenmotsuR1_ξ_eq]
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
    simp only [map_zero, map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one, sub_self]
  secondCovDerivEta_eq X Y Z hX _ hZ x := by
    have hfun : (fun y ↦ stdParaKenmotsuR1.covDerivEta Y Z y) = fun _ ↦ (0 : ℝ) :=
      funext (covDerivEta_stdParaKenmotsuR1_eq_zero Y hZ)
    have hcov_ZX : CMDiff ∞ (T% fun y ↦ leviCivitaConnection 𝓘(ℝ, ℝ) ℝ Z y (X y)) :=
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).contMDiff_apply hX hZ
    rw [secondCovDerivEta_def, hfun, mvfderiv_const, zero_apply,
      covDerivEta_stdParaKenmotsuR1_eq_zero Y hcov_ZX x, sub_zero,
      paraKenmotsuRhs_def, inner_stdParaKenmotsuR1_eq_η_mul_η x (X x) (Z x),
      inner_stdParaKenmotsuR1_eq_η_mul_η x (X x) (Y x)]
    ring

/-- Explicit counterexample statement showing that the dimension hypothesis `dim M ≥ 2`
(`rank φ ≥ 1`) cannot be omitted from `isEmpty_isParaKenmotsu`: on `ℝ` (`dim M = 1`),
it is false that every almost para-contact metric structure fails `IsParaKenmotsu`. -/
theorem not_forall_not_isParaKenmotsu_R1 :
    ¬ ∀ S : AlmostParacontactMetricStructure 𝓘(ℝ, ℝ) ℝ, ¬ IsParaKenmotsu S :=
  fun h ↦ h stdParaKenmotsuR1 isParaKenmotsu_stdParaKenmotsuR1

/-- Joint-hypothesis non-vacuity witness for `isEmpty_isParaKenmotsu`: on
`EuclideanSpace ℝ (Fin 3)` (`dim M = 3 ≥ 2`), the canonical smooth Riemannian almost
para-contact structure `flatAlmostParacontactR3` satisfies all standing manifold and
metric hypotheses and is not para-Kenmotsu. -/
theorem not_isParaKenmotsu_flatAlmostParacontactR3 :
    ¬ IsParaKenmotsu flatAlmostParacontactR3 :=
  (isEmpty_isParaKenmotsu (by simp) flatAlmostParacontactR3).false

end OneDimBoundaryWitness

end Papers.arxiv_2209_01102
