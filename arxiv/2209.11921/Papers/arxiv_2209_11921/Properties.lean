module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiming Huang, Weijun Lu, Fuhong Su, "The
   extended quasi-Einstein manifolds with generalised Ricci solitons", arXiv:2209.11921,
   https://arxiv.org/abs/2209.11921. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11921.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Schur

import Mathlib.Tactic.LinearCombination
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature Properties of Extended Quasi-Einstein Manifolds

This module formalizes Sections 1 and 2 of Zhiming Huang, Weijun Lu, and Fuhong Su, *"The
extended quasi-Einstein manifolds with generalised Ricci solitons"* (`arXiv:2209.11921`):

1. **Section 1 (Schur's theorem and 3-dimensional Einstein manifolds)**:
   - `schur_theorem` (F. Schur's theorem) and
     `einstein_finrank_eq_three_hasConstantSectionalCurvature` (every connected $3$-dimensional
     Einstein manifold has constant sectional curvature).
2. **Section 2.1 (Four-point curvature relation — existence repair)**:
   - `ricci_eq_of_four_point_curvature_relation`: proves the non-orthogonal rank-3 Ricci
     decomposition $\mathrm{Ric} = a g + b \omega \otimes \omega + c (\omega_1 \otimes \omega_2 +
     \omega_2 \otimes \omega_1)$ from the paper's four-point relation (2.4). As documented in
     `README.md#formalization-notes` and disproved on hyperbolic $3$-space in
     `Counterexamples.lean`, $\omega_1$ and
     $\omega_2$ need not be unit or orthogonal to $\omega$, so (2.4) fails to give
     $E^n_{\mathrm{EQ}}$.
3. **Section 2.2 (Hilbert–Schmidt norm of Ricci and bound on $c$)**:
   - `ExtendedQuasiEinsteinForm.ricciLengthSq_eq`:
     $l^2 = (n - 1) a^2 + (a + b)^2 + 2 c^2$.
   - `ExtendedQuasiEinsteinForm.abs_c_lt_sqrt_ricciLengthSq_div_sqrt_two` and
     `ExtendedQuasiEinsteinForm.c_lt_sqrt_ricciLengthSq_div_sqrt_two`: if $a(x) \ne 0$, then
     $|c(x)| < l(x) / \sqrt{2}$ (hence $c(x) < l(x) / \sqrt{2}$).
4. **Section 2.3 (Killing generators)**:
   - `ExtendedQuasiEinsteinForm.derivRicciTensor_eq_of_const_scalars` (equation (2.17)) and
     `ExtendedQuasiEinsteinForm.hasCyclicParallelRicci_of_isKillingField` (cyclic parallel Ricci
     when the generators $U, V, T$ are Killing and the associated scalars $a, b, c$ are constant).
5. **Section 2.4–2.6 (Parallel and concurrent generators — discrepancy repairs and vacuity)**:
   - `ExtendedQuasiEinstein.not_isParallelField_V`, `ExtendedQuasiEinstein.not_isParallelField_T`,
     and `ExtendedQuasiEinsteinForm.ricciTensor_eq_zero_of_isParallelField`: parallel $V$ or $T$
     forces $c = 0$, and parallel $U, V, T$ force $\mathrm{Ric} \equiv 0$; plus
     `isRicciRecurrent_of_smul_parallel_form` capturing the underlying differential mechanism.
   - `not_isConcurrentField_of_norm_eq_one`, `ExtendedQuasiEinstein.not_isConcurrentField_U`,
     `ricci_eq_mixedGeneralized_of_concurrent_decomposition` (repaired denominator $b \alpha^2$),
     and `covariantDerivative_dual_antisymm_eq_zero_of_isConcurrentField` (closedness of the dual
     $1$-form for any concurrent field, without Codazzi or constant-scalar assumptions).
6. **Section 2.7 (Ricci-semisymmetric extended quasi-Einstein manifolds)**:
   - `ExtendedQuasiEinstein.riemannCurvatureTensor_V_T_eq_zero_of_isRicciSemiSymmetric`:
     $R \cdot \mathrm{Ric} = 0$ implies $\mathrm{Rm}(X, Y, V, T) = 0$.

## Main declarations

- `schur_theorem`, `einstein_finrank_eq_three_hasConstantSectionalCurvature`:
  Section 1 Schur theorem and 3D Einstein corollary.
- `ricci_eq_of_four_point_curvature_relation`: repaired Section 2.1 four-point Ricci
  decomposition.
- `ExtendedQuasiEinsteinForm.ricciLengthSq_eq`,
  `ExtendedQuasiEinsteinForm.abs_c_lt_sqrt_ricciLengthSq_div_sqrt_two`,
  `ExtendedQuasiEinsteinForm.c_lt_sqrt_ricciLengthSq_div_sqrt_two`:
  Section 2.2 Ricci length identity and bound on $c$.
- `ExtendedQuasiEinsteinForm.hasCyclicParallelRicci_of_isKillingField`:
  Section 2.3 cyclic parallel Ricci theorem for Killing generators with constant scalars.
- `ExtendedQuasiEinstein.not_isParallelField_V`, `not_isConcurrentField_of_norm_eq_one`,
  `ricci_eq_mixedGeneralized_of_concurrent_decomposition`,
  `covariantDerivative_dual_antisymm_eq_zero_of_isConcurrentField`:
  Section 2.4–2.6 vacuity proofs and repaired theorems.
- `ExtendedQuasiEinstein.riemannCurvatureTensor_V_T_eq_zero_of_isRicciSemiSymmetric`:
  Section 2.7 Ricci-semisymmetric identity.

## Source correspondence

- `main.tex`:
  - Section 1, Theorem (F. Schur) and Corollary: `schur_theorem`,
    `einstein_finrank_eq_three_hasConstantSectionalCurvature`.
  - Section 2.1, equations (2.4)–(2.6): `ricci_eq_of_four_point_curvature_relation`.
  - Section 2.2, Proposition and equations (2.15)–(2.16): `ricciLengthSq_eq`,
    `abs_c_lt_sqrt_ricciLengthSq_div_sqrt_two`, `c_lt_sqrt_ricciLengthSq_div_sqrt_two`.
  - Section 2.3, equation (2.17) and Theorem: `derivRicciTensor_eq_of_const_scalars`,
    `hasCyclicParallelRicci_of_isKillingField`.
  - Section 2.4, Theorem: `not_isParallelField_V`, `not_isParallelField_T`,
    `ricciTensor_eq_zero_of_isParallelField`, `isRicciRecurrent_of_smul_parallel_form`.
  - Section 2.5, Theorem and equations (2.40)–(2.43): `not_isConcurrentField_of_norm_eq_one`,
    `not_isConcurrentField_U`, `ricci_eq_mixedGeneralized_of_concurrent_decomposition`.
  - Section 2.6, Proposition: `covariantDerivative_dual_antisymm_eq_zero_of_isConcurrentField`.
  - Section 2.7, Proposition and equations (2.35)–(2.36):
    `riemannCurvatureTensor_V_T_eq_zero_of_isRicciSemiSymmetric`.
- `README.md#formalization-notes`: documents the discrepancies repaired in Sections 2.1, 2.4,
  2.5, and 2.6.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold Module TauCeti.Manifold
  VectorField
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2209_11921

section Section1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **F. Schur's theorem** (Section 1): if $(M^n, g)$ is a preconnected Riemannian manifold of
dimension $n \ge 3$ whose sectional curvature at each point $x \in M$ is independent of the
$2$-plane (equal to $\kappa(x)$), then $(M, g)$ has constant sectional curvature $\kappa(x_0)$ for
any $x_0 \in M$. -/
theorem schur_theorem [PreconnectedSpace M] (hdim : 3 ≤ Module.finrank ℝ E)
    {κ : M → ℝ}
    (hκ : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x (κ x))
    (x₀ : M) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (κ x₀) :=
  (leviCivitaConnection I M).hasConstantSectionalCurvature_of_forall_hasSectionalCurvatureAt
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
    hdim hκ x₀

/-- **Corollary** (Section 1): a preconnected $3$-dimensional Einstein manifold $(M^3, g)$ has
constant sectional curvature equal to $r(x_0) / 6$ for any $x_0 \in M$. -/
theorem einstein_finrank_eq_three_hasConstantSectionalCurvature [PreconnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) (hE : IsEinsteinManifold I M) (x₀ : M) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I)
      ((leviCivitaConnection I M).scalarCurvature x₀ / 6) := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : cov.torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  refine schur_theorem (by omega) (κ := fun x ↦ cov.scalarCurvature x / 6) (fun x ↦ ?_) x₀
  rw [cov.hasSectionalCurvatureAt_iff_curvatureTensor_eq_smul_inner_sub hcov ht x]
  have hn : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  intro w u v
  refine ext_inner_right ℝ fun z ↦ ?_
  have hRm :=
    IsMetricCompatible.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three
      cov hcov x hn w u v z
  have hRic := (isEinsteinManifold_def I M).mp hE x
  rw [TauCeti.finrank_tangentSpace, hdim] at hRic
  have hP : ∀ a b : TangentSpace I x,
      cov.schoutenTensor x a b = (cov.scalarCurvature x / 12) * inner ℝ a b := fun a b ↦ by
    rw [CovariantDerivative.schoutenTensor_apply, hn, hRic a b]
    norm_num
    ring
  rw [← cov.riemannCurvatureTensor_apply, hRm, kulkarniNomizu_apply, hP, hP, hP, hP]
  simp only [innerₗ_apply_apply, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  ring

end Section1

section Section2_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Repaired Section 2.1 theorem** (equations (2.4)–(2.6)): if a Riemannian manifold satisfies the
four-point curvature relation
$\mathrm{Ric}(X, W) g(Y, Z) + \mathrm{Ric}(Y, Z) g(X, W) = a_1 [g(X, W) g(Y, Z) + g(Y, W) g(X, Z)] +
a_2 [\mathrm{Ric}(X, Z) \mathrm{Ric}^2(Y, W) + \mathrm{Ric}(Y, W) \mathrm{Ric}^2(X, Z)]$
and $U$ is any non-null vector field ($g(U, U) \ne 0$), then setting
$a = a_1 - \mathrm{Ric}(U, U) / g(U, U)$, $b = a_1 / g(U, U)$, $c = a_2 / g(U, U)$,
$\omega(Y) = g(Y, U)$, $\omega_1(Y) = \mathrm{Ric}(Y, U)$, and $\omega_2(Y) = \mathrm{Ric}^2(Y, U)$
yields the rank-$3$ decomposition
$\mathrm{Ric}(Y, Z) = a g(Y, Z) + b \omega(Y)\omega(Z) +
c (\omega_1(Y)\omega_2(Z) + \omega_2(Y)\omega_1(Z))$. -/
theorem ricci_eq_of_four_point_curvature_relation
    {a₁ a₂ : M → ℝ}
    (hrel : ∀ (x : M) (X Y Z W : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x X W * inner ℝ Y Z +
        (leviCivitaConnection I M).ricciTensor x Y Z * inner ℝ X W =
        a₁ x * (inner ℝ X W * inner ℝ Y Z + inner ℝ Y W * inner ℝ X Z) +
        a₂ x * ((leviCivitaConnection I M).ricciTensor x X Z * ricciSqTensor I M x Y W +
          (leviCivitaConnection I M).ricciTensor x Y W * ricciSqTensor I M x X Z))
    {U : Π x : M, TangentSpace I x} (hU : ∀ x : M, inner ℝ (U x) (U x) ≠ 0)
    (x : M) (Y Z : TangentSpace I x) :
    let cov := leviCivitaConnection I M
    let nrmU := inner ℝ (U x) (U x)
    let a := a₁ x - cov.ricciTensor x (U x) (U x) / nrmU
    let b := a₁ x / nrmU
    let c := a₂ x / nrmU
    let ω₀ : TangentSpace I x → ℝ := fun u ↦ inner ℝ u (U x)
    let ω₁ : TangentSpace I x → ℝ := fun u ↦ cov.ricciTensor x u (U x)
    let ω₂ : TangentSpace I x → ℝ := fun u ↦ ricciSqTensor I M x u (U x)
    cov.ricciTensor x Y Z =
      a * inner ℝ Y Z + b * (ω₀ Y * ω₀ Z) + c * (ω₁ Y * ω₂ Z + ω₂ Y * ω₁ Z) := by
  have hspec := hrel x (U x) Y Z (U x)
  have hcommU : (leviCivitaConnection I M).ricciTensor x (U x) Z =
      (leviCivitaConnection I M).ricciTensor x Z (U x) :=
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x (U x) Z
  have hsqComm : ricciSqTensor I M x (U x) Z = ricciSqTensor I M x Z (U x) := by
    rw [ricciSqTensor_eq_inner, ricciSqTensor_eq_inner, real_inner_comm]
  have hUZ : inner ℝ (U x) Z = inner ℝ Z (U x) := real_inner_comm _ _
  have hnrm : inner ℝ (U x) (U x) ≠ 0 := hU x
  dsimp only
  rw [hcommU, hsqComm, hUZ] at hspec
  field_simp [hnrm]
  linarith

end Section2_1

namespace ExtendedQuasiEinsteinForm

section InnerSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem sum_inner_mul_inner_tangentSpace (x : M) (u v : TangentSpace I x) :
    ∑ i, inner ℝ (stdOrthonormalBasis ℝ (TangentSpace I x) i) u *
        inner ℝ (stdOrthonormalBasis ℝ (TangentSpace I x) i) v =
      inner ℝ u v := by
  simpa only [real_inner_comm (stdOrthonormalBasis ℝ (TangentSpace I x) _)] using
    (stdOrthonormalBasis ℝ (TangentSpace I x)).sum_inner_mul_inner u v

end InnerSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (h : ExtendedQuasiEinsteinForm I M)

/-- **Squared length of the Ricci tensor** (Section 2.2): in an extended quasi-Einstein
decomposition of dimension $n$, $l^2 = (n - 1) a^2 + (a + b)^2 + 2 c^2$. -/
theorem ricciLengthSq_eq (x : M) :
    ricciLengthSq I M x =
      ((Module.finrank ℝ E : ℝ) - 1) * h.a x ^ 2 + (h.a x + h.b x) ^ 2 + 2 * h.c x ^ 2 := by
  let bOnb := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [ricciLengthSq_def, hilbertSchmidtNormSq_eq_sum _ bOnb]
  have hterm (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (leviCivitaConnection I M).ricciTensor x (bOnb i) (bOnb j) ^ 2 =
        h.a x ^ 2 * inner ℝ (bOnb i) (bOnb j) ^ 2 +
        h.b x ^ 2 * (inner ℝ (bOnb i) (h.U x) ^ 2 * inner ℝ (bOnb j) (h.U x) ^ 2) +
        h.c x ^ 2 * (inner ℝ (bOnb i) (h.V x) ^ 2 * inner ℝ (bOnb j) (h.T x) ^ 2) +
        h.c x ^ 2 * (inner ℝ (bOnb i) (h.T x) ^ 2 * inner ℝ (bOnb j) (h.V x) ^ 2) +
        h.c x ^ 2 * (2 * (inner ℝ (bOnb i) (h.V x) * inner ℝ (bOnb i) (h.T x)) *
          (inner ℝ (bOnb j) (h.V x) * inner ℝ (bOnb j) (h.T x))) +
        2 * h.a x * h.b x *
          (inner ℝ (bOnb i) (bOnb j) * (inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb j) (h.U x))) +
        2 * h.a x * h.c x *
          (inner ℝ (bOnb i) (bOnb j) *
            (inner ℝ (bOnb i) (h.V x) * inner ℝ (bOnb j) (h.T x) +
             inner ℝ (bOnb i) (h.T x) * inner ℝ (bOnb j) (h.V x))) +
        2 * h.b x * h.c x *
          ((inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb i) (h.V x)) *
           (inner ℝ (bOnb j) (h.U x) * inner ℝ (bOnb j) (h.T x)) +
           (inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb i) (h.T x)) *
           (inner ℝ (bOnb j) (h.U x) * inner ℝ (bOnb j) (h.V x))) := by
    rw [h.ricci_eq]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hI {u v : TangentSpace I x} :
      ∑ i, inner ℝ (bOnb i) u * inner ℝ (bOnb i) v = inner ℝ u v :=
    sum_inner_mul_inner_tangentSpace x u v
  have hSq {u : TangentSpace I x} :
      ∑ i, inner ℝ (bOnb i) u ^ 2 = inner ℝ u u := by
    simpa only [sq] using hI (u := u) (v := u)
  have hGG : ∑ i, ∑ j, inner ℝ (bOnb i) (bOnb j) ^ 2 = (Module.finrank ℝ E : ℝ) := by
    have h1 : ∀ i, ∑ j, inner ℝ (bOnb i) (bOnb j) ^ 2 = (1 : ℝ) := fun i ↦ by
      calc
        ∑ j, inner ℝ (bOnb i) (bOnb j) ^ 2
            = ∑ j, inner ℝ (bOnb j) (bOnb i) ^ 2 :=
                Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
        _ = inner ℝ (bOnb i) (bOnb i) := hSq
        _ = 1 := bOnb.inner_eq_one i
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      TauCeti.finrank_tangentSpace]
  have hUU : ∑ i, inner ℝ (bOnb i) (h.U x) ^ 2 * ∑ j, inner ℝ (bOnb j) (h.U x) ^ 2 = 1 := by
    rw [hSq, h.inner_U_U]
    simp_rw [mul_one]
    rw [hSq, h.inner_U_U]
  have hVT : ∑ i, inner ℝ (bOnb i) (h.V x) ^ 2 * ∑ j, inner ℝ (bOnb j) (h.T x) ^ 2 = 1 := by
    rw [hSq, h.inner_T_T]
    simp_rw [mul_one]
    rw [hSq, h.inner_V_V]
  have hTV : ∑ i, inner ℝ (bOnb i) (h.T x) ^ 2 * ∑ j, inner ℝ (bOnb j) (h.V x) ^ 2 = 1 := by
    rw [hSq, h.inner_V_V]
    simp_rw [mul_one]
    rw [hSq, h.inner_T_T]
  have hVT2 : ∑ i, 2 * (inner ℝ (bOnb i) (h.V x) * inner ℝ (bOnb i) (h.T x)) *
      ∑ j, (inner ℝ (bOnb j) (h.V x) * inner ℝ (bOnb j) (h.T x)) = 0 := by
    rw [hI, h.inner_V_T]
    simp only [mul_zero, Finset.sum_const_zero]
  have hGU : ∑ i, ∑ j,
      inner ℝ (bOnb i) (bOnb j) * (inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb j) (h.U x)) = 1 := by
    have hinner (i) : ∑ j, inner ℝ (bOnb i) (bOnb j) *
        (inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb j) (h.U x)) =
        inner ℝ (bOnb i) (h.U x) * ∑ j, inner ℝ (bOnb j) (bOnb i) * inner ℝ (bOnb j) (h.U x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (bOnb j) (bOnb i)]
      ring
    simp_rw [hinner, hI]
    exact h.inner_U_U x
  have hGVT : ∑ i, ∑ j, inner ℝ (bOnb i) (bOnb j) *
      (inner ℝ (bOnb i) (h.V x) * inner ℝ (bOnb j) (h.T x) +
       inner ℝ (bOnb i) (h.T x) * inner ℝ (bOnb j) (h.V x)) = 0 := by
    have hinner (i) : ∑ j, inner ℝ (bOnb i) (bOnb j) *
        (inner ℝ (bOnb i) (h.V x) * inner ℝ (bOnb j) (h.T x) +
         inner ℝ (bOnb i) (h.T x) * inner ℝ (bOnb j) (h.V x)) =
        inner ℝ (bOnb i) (h.V x) * ∑ j, inner ℝ (bOnb j) (bOnb i) * inner ℝ (bOnb j) (h.T x) +
        inner ℝ (bOnb i) (h.T x) * ∑ j, inner ℝ (bOnb j) (bOnb i) * inner ℝ (bOnb j) (h.V x) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (bOnb j) (bOnb i)]
      ring
    simp_rw [hinner, hI]
    rw [Finset.sum_add_distrib, hI, hI, real_inner_comm (h.V x) (h.T x), h.inner_V_T, add_zero]
  have hUVT : ∑ i, ∑ j,
      ((inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb i) (h.V x)) *
       (inner ℝ (bOnb j) (h.U x) * inner ℝ (bOnb j) (h.T x)) +
       (inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb i) (h.T x)) *
       (inner ℝ (bOnb j) (h.U x) * inner ℝ (bOnb j) (h.V x))) = 0 := by
    have hinner (i) : ∑ j,
        ((inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb i) (h.V x)) *
         (inner ℝ (bOnb j) (h.U x) * inner ℝ (bOnb j) (h.T x)) +
         (inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb i) (h.T x)) *
         (inner ℝ (bOnb j) (h.U x) * inner ℝ (bOnb j) (h.V x))) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hI, hI, h.inner_U_T,
        h.inner_U_V, mul_zero, mul_zero, add_zero]
    simp only [hinner, Finset.sum_const_zero]
  rw [hGG, hUU, hVT, hTV, hVT2, hGU, hGVT, hUVT]
  ring

/-- Inequality $2 c^2 < l^2$ when $a(x) \ne 0$ (Section 2.2 Proposition). -/
theorem two_mul_c_sq_lt_ricciLengthSq (x : M) (ha : h.a x ≠ 0) :
    2 * h.c x ^ 2 < ricciLengthSq I M x := by
  have hdim : (3 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast h.three_le_finrank x |>.trans_eq (TauCeti.finrank_tangentSpace (I := I) x)
  rw [h.ricciLengthSq_eq x]
  have h1 : 0 < ((Module.finrank ℝ E : ℝ) - 1) * h.a x ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero ha)
  have h2 : 0 ≤ (h.a x + h.b x) ^ 2 := sq_nonneg _
  linarith

/-- **Section 2.2 Proposition** (sharpened absolute-value form): if $a(x) \ne 0$ in an extended
quasi-Einstein manifold, then $|c(x)| < l(x) / \sqrt{2}$ where $l(x) = \sqrt{l^2(x)}$. -/
theorem abs_c_lt_sqrt_ricciLengthSq_div_sqrt_two (x : M) (ha : h.a x ≠ 0) :
    |h.c x| < √(ricciLengthSq I M x) / √2 := by
  have hl := h.two_mul_c_sq_lt_ricciLengthSq x ha
  have hsqrt : √(2 * h.c x ^ 2) < √(ricciLengthSq I M x) :=
    Real.sqrt_lt_sqrt (by positivity) hl
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs] at hsqrt
  exact (lt_div_iff₀' (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt

/-- **Section 2.2 Proposition**: if $a(x) \ne 0$ in an extended quasi-Einstein manifold, then
$c(x) < \frac{1}{\sqrt{2}} l(x)$. -/
theorem c_lt_sqrt_ricciLengthSq_div_sqrt_two (x : M) (ha : h.a x ≠ 0) :
    h.c x < 1 / √2 * √(ricciLengthSq I M x) := by
  have hlt := (le_abs_self (h.c x)).trans_lt (h.abs_c_lt_sqrt_ricciLengthSq_div_sqrt_two x ha)
  linarith [one_div_mul_eq_div (√2) (√(ricciLengthSq I M x))]

end ExtendedQuasiEinsteinForm

section Section2_3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem covariantDerivative_dual_add_comm_eq_zero_of_isKillingField
    {ξ : Π x : M, TangentSpace I x} (hK : IsKillingField I ξ)
    (x : M) (u v : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M) ξ x u) v +
      inner ℝ ((leviCivitaConnection I M) ξ x v) u = 0 := by
  have hL := (isKillingField_iff_lieDerivMetric_eq_zero.mp hK).2 x
  have huv := congrArg (fun B ↦ B u v) hL
  simp only [lieDerivMetric_apply, _root_.zero_apply] at huv
  rw [real_inner_comm _ u] at huv
  exact huv

/-- **Equation (2.17)**: when the associated scalars $a, b, c$ are constant on $M$, the covariant
derivative of the Ricci tensor is given by differentiating the $1$-forms $A, B, D$:
$(\nabla_w \mathrm{Ric})(u, v) = b [\langle \nabla_w U, u \rangle A(v) + A(u) \langle \nabla_w U, v
\rangle] + c [\langle \nabla_w V, u \rangle D(v) + B(u) \langle \nabla_w T, v \rangle +
\langle \nabla_w T, u \rangle B(v) + D(u) \langle \nabla_w V, v \rangle]$. -/
theorem ExtendedQuasiEinsteinForm.derivRicciTensor_eq_of_const_scalars
    (h : ExtendedQuasiEinsteinForm I M) {a₀ b₀ c₀ : ℝ}
    (ha : ∀ x : M, h.a x = a₀) (hb : ∀ x : M, h.b x = b₀) (hc : ∀ x : M, h.c x = c₀)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x u v w =
      b₀ * (inner ℝ ((leviCivitaConnection I M) h.U x w) u * h.A x v +
        h.A x u * inner ℝ ((leviCivitaConnection I M) h.U x w) v) +
      c₀ * (inner ℝ ((leviCivitaConnection I M) h.V x w) u * h.D x v +
        h.B x u * inner ℝ ((leviCivitaConnection I M) h.T x w) v +
        inner ℝ ((leviCivitaConnection I M) h.T x w) u * h.B x v +
        h.D x u * inner ℝ ((leviCivitaConnection I M) h.V x w) v) := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  have hUd : MDiffAt (T% h.U) x := (h.smooth_U x).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% h.V) x := (h.smooth_V x).mdifferentiableAt (by simp)
  have hTd : MDiffAt (T% h.T) x := (h.smooth_T x).mdifferentiableAt (by simp)
  have hRicFun : (fun y ↦ cov.ricciTensor y (Y y) (Z y)) =
      ((fun _ : M ↦ a₀) * fun y ↦ inner ℝ (Y y) (Z y)) +
      ((fun _ : M ↦ b₀) * ((fun y ↦ inner ℝ (Y y) (h.U y)) * fun y ↦ inner ℝ (Z y) (h.U y))) +
      ((fun _ : M ↦ c₀) *
        (((fun y ↦ inner ℝ (Y y) (h.V y)) * fun y ↦ inner ℝ (Z y) (h.T y)) +
          ((fun y ↦ inner ℝ (Y y) (h.T y)) * fun y ↦ inner ℝ (Z y) (h.V y)))) := by
    ext y
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [h.ricci_eq, ha y, hb y, hc y]
  have md {α β : Π y : M, TangentSpace I y} (hα : MDiffAt (T% α) x) (hβ : MDiffAt (T% β) x) :
      MDiffAt (fun y ↦ inner ℝ (α y) (β y)) x :=
    MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (b := id) hα hβ
  have h1 := (mdifferentiableAt_const (c := a₀)).mul (md hYd hZd)
  have h2 := (mdifferentiableAt_const (c := b₀)).mul ((md hYd hUd).mul (md hZd hUd))
  have h3 := (mdifferentiableAt_const (c := c₀)).mul
    (((md hYd hVd).mul (md hZd hTd)).add ((md hYd hTd).mul (md hZd hVd)))
  have din {α β : Π y : M, TangentSpace I y} (hα : MDiffAt (T% α) x) (hβ : MDiffAt (T% β) x) :
      mvfderiv I (fun y ↦ inner ℝ (α y) (β y)) x w =
        inner ℝ (cov α x w) (β x) + inner ℝ (α x) (cov β x w) := by
    simpa only [FiberBundle.extend_apply_self] using
      hcov.mvfderiv_inner_eq (FiberBundle.extend E w) hα hβ
  have hdrv := cov.derivRicciTensor_apply hYd hZd w
  rw [hRicFun, mvfderiv_add (h1.add h2) h3, mvfderiv_add h1 h2,
    mvfderiv_mul mdifferentiableAt_const (md hYd hZd),
    mvfderiv_mul mdifferentiableAt_const ((md hYd hUd).mul (md hZd hUd)),
    mvfderiv_mul mdifferentiableAt_const
      (((md hYd hVd).mul (md hZd hTd)).add ((md hYd hTd).mul (md hZd hVd))),
    mvfderiv_mul (md hYd hUd) (md hZd hUd),
    mvfderiv_add ((md hYd hVd).mul (md hZd hTd)) ((md hYd hTd).mul (md hZd hVd)),
    mvfderiv_mul (md hYd hVd) (md hZd hTd),
    mvfderiv_mul (md hYd hTd) (md hZd hVd)] at hdrv
  simp only [_root_.add_apply, mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul,
    din hYd hZd, din hYd hUd, din hZd hUd, din hYd hVd, din hZd hTd, din hYd hTd, din hZd hVd,
    hYx, hZx] at hdrv
  rw [hdrv, h.ricci_eq, h.ricci_eq, ha x, hb x, hc x]
  simp only [ExtendedQuasiEinsteinForm.A_apply, ExtendedQuasiEinsteinForm.B_apply,
    ExtendedQuasiEinsteinForm.D_apply, real_inner_comm (cov h.U x w),
    real_inner_comm (cov h.V x w), real_inner_comm (cov h.T x w)]
  ring

/-- **Section 2.3 Theorem**: if the generators $U, V, T$ of an extended quasi-Einstein structure
are Killing vector fields and the associated scalars $a, b, c$ are constant, then $(M, g)$ has
cyclic parallel Ricci tensor (`HasCyclicParallelRicci`). -/
theorem ExtendedQuasiEinsteinForm.hasCyclicParallelRicci_of_isKillingField
    (h : ExtendedQuasiEinsteinForm I M) {a₀ b₀ c₀ : ℝ}
    (ha : ∀ x : M, h.a x = a₀) (hb : ∀ x : M, h.b x = b₀) (hc : ∀ x : M, h.c x = c₀)
    (hKU : IsKillingField I h.U) (hKV : IsKillingField I h.V) (hKT : IsKillingField I h.T) :
    HasCyclicParallelRicci I M := by
  intro x u v w
  rw [h.derivRicciTensor_eq_of_const_scalars ha hb hc x v w u,
    h.derivRicciTensor_eq_of_const_scalars ha hb hc x w u v,
    h.derivRicciTensor_eq_of_const_scalars ha hb hc x u v w]
  have hUuv := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKU x u v
  have hUvw := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKU x v w
  have hUwu := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKU x w u
  have hVuv := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKV x u v
  have hVvw := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKV x v w
  have hVwu := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKV x w u
  have hTuv := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKT x u v
  have hTvw := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKT x v w
  have hTwu := covariantDerivative_dual_add_comm_eq_zero_of_isKillingField hKT x w u
  linear_combination
    b₀ * (h.A x w * hUuv + h.A x u * hUvw + h.A x v * hUwu) +
    c₀ * (h.D x w * hVuv + h.D x u * hVvw + h.D x v * hVwu +
      h.B x w * hTuv + h.B x u * hTvw + h.B x v * hTwu)

end Section2_3

section Section2_4_to_2_7

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth parallel vector field $\xi$ ($\nabla \xi = 0$) satisfies
$\mathrm{Ric}(u, \xi(x)) = 0$ at every $x \in M$. -/
theorem ricci_apply_eq_zero_of_isParallelField {ξ : Π x : M, TangentSpace I x}
    (hξ_smooth : CMDiff ∞ (T% ξ)) (hpar : IsParallelField I M ξ)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (ξ x) = 0 := by
  set cov := leviCivitaConnection I M
  have hcurv : ∀ w : TangentSpace I x, cov.curvatureTensor x w u (ξ x) = 0 := fun w ↦ by
    obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    rw [cov.curvatureTensor_apply x hW hU hξ_smooth, cov.curvatureOperator_apply]
    have h1 : cov (fun y ↦ cov ξ y (U y)) x (W x) = 0 := by
      have heq : (fun y ↦ cov ξ y (U y)) = (0 : Π y : M, TangentSpace I y) :=
        funext fun y ↦ hpar y (U y)
      rw [heq, cov.zero, Pi.zero_apply, _root_.zero_apply]
    have h2 : cov (fun y ↦ cov ξ y (W y)) x (U x) = 0 := by
      have heq : (fun y ↦ cov ξ y (W y)) = (0 : Π y : M, TangentSpace I y) :=
        funext fun y ↦ hpar y (W y)
      rw [heq, cov.zero, Pi.zero_apply, _root_.zero_apply]
    rw [h1, h2, hpar x (mlieBracket I W U x), sub_zero, sub_zero]
  rw [cov.ricciTensor_eq_sum x (stdOrthonormalBasis ℝ (TangentSpace I x)).toBasis]
  simp only [hcurv, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero]

/-- **Section 2.4 Discrepancy Corollary (vacuity)**: on a nonempty extended quasi-Einstein manifold
($c \ne 0$), the generator $V$ cannot be parallel, because parallel $V$ implies
$c(x) = \mathrm{Ric}_x(T_x, V_x) = 0$. -/
theorem ExtendedQuasiEinstein.not_isParallelField_V [Nonempty M]
    (h : ExtendedQuasiEinstein I M) :
    ¬ IsParallelField I M h.V := by
  intro hpar
  obtain ⟨x⟩ := ‹Nonempty M›
  have hzero := ricci_apply_eq_zero_of_isParallelField h.smooth_V hpar x (h.T x)
  rw [h.toExtendedQuasiEinsteinForm.ricci_T_V x] at hzero
  exact h.c_ne_zero x hzero

/-- **Section 2.4 Discrepancy Corollary (vacuity)**: on a nonempty extended quasi-Einstein manifold
($c \ne 0$), the generator $T$ cannot be parallel. -/
theorem ExtendedQuasiEinstein.not_isParallelField_T [Nonempty M]
    (h : ExtendedQuasiEinstein I M) :
    ¬ IsParallelField I M h.T := by
  intro hpar
  obtain ⟨x⟩ := ‹Nonempty M›
  have hzero := ricci_apply_eq_zero_of_isParallelField h.smooth_T hpar x (h.V x)
  rw [h.toExtendedQuasiEinsteinForm.ricci_V_T x] at hzero
  exact h.c_ne_zero x hzero

/-- **Section 2.4 Discrepancy Theorem**: if all three generators $U, V, T$ of an
`ExtendedQuasiEinsteinForm` are parallel, then $a = b = c = 0$ and hence $\mathrm{Ric} \equiv 0$
(contradicting both $c \ne 0$ in Definition 2.1 and $\mathrm{Ric} \not\equiv 0$ in the definition of
Ricci-recurrence). -/
theorem ExtendedQuasiEinsteinForm.ricciTensor_eq_zero_of_isParallelField
    (h : ExtendedQuasiEinsteinForm I M)
    (hU : IsParallelField I M h.U) (hV : IsParallelField I M h.V) (hT : IsParallelField I M h.T)
    (x : M) :
    (leviCivitaConnection I M).ricciTensor x = 0 := by
  have hUU := ricci_apply_eq_zero_of_isParallelField h.smooth_U hU x (h.U x)
  have hVV := ricci_apply_eq_zero_of_isParallelField h.smooth_V hV x (h.V x)
  have hVT := ricci_apply_eq_zero_of_isParallelField h.smooth_T hT x (h.V x)
  rw [h.ricci_U_U x] at hUU
  rw [h.ricci_V_V x] at hVV
  rw [h.ricci_V_T x] at hVT
  ext u v
  simp only [LinearMap.zero_apply, h.ricci_eq, hVV, zero_mul, zero_add, hVT]
  have hb : h.b x = 0 := by linarith
  simp [hb]

/-- **Repaired Section 2.4 differential mechanism**: if $\mathrm{Ric}_x = c(x) T_0(x)$ where $T_0$
is parallel ($\nabla T_0 = 0$), $c$ is smooth and nowhere zero, $d c \not\equiv 0$, and
$T_0 \not\equiv 0$, then $(M, g)$ is Ricci-recurrent with $1$-form $\alpha = d c / c$. -/
theorem isRicciRecurrent_of_smul_parallel_form
    {c : M → ℝ} (hc_smooth : ContMDiff I 𝓘(ℝ) ∞ c) (hc_ne : ∀ x : M, c x ≠ 0)
    (hdc : ∃ x : M, mvfderiv I c x ≠ 0)
    {T₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT₀_ne : ∃ x : M, T₀ x ≠ 0)
    (hT₀_diff : ∀ (x : M) ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ T₀ y (σ y) (τ y)) x)
    (hT₀_par : ∀ x : M, (leviCivitaConnection I M).derivBilinearTensor T₀ x = 0)
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v = c x * T₀ x u v) :
    IsRicciRecurrent I M := by
  set cov := leviCivitaConnection I M
  refine ⟨?_, fun x ↦ (c x)⁻¹ • mvfderiv I c x, ?_, fun x u v w ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hT₀_ne
    refine ⟨x, fun h0 ↦ hx ?_⟩
    ext u v
    have huv := congrArg (fun B : BilinForm ℝ (TangentSpace I x) ↦ B u v) h0
    simp only [LinearMap.zero_apply, hRic x u v, mul_eq_zero] at huv
    exact huv.resolve_left (hc_ne x)
  · obtain ⟨x, hx⟩ := hdc
    refine ⟨x, smul_ne_zero (inv_ne_zero (hc_ne x)) hx⟩
  · obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨τ, hτ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hσd : MDiffAt (T% σ) x := hσ.mdifferentiableAt (by simp)
    have hτd : MDiffAt (T% τ) x := hτ.mdifferentiableAt (by simp)
    have hT₀d : MDiffAt (fun y ↦ T₀ y (σ y) (τ y)) x := hT₀_diff x hσd hτd
    have hcd : MDiffAt c x := (hc_smooth x).mdifferentiableAt (by simp)
    have hfun : (fun y ↦ cov.ricciTensor y (σ y) (τ y)) = fun y ↦ c y * T₀ y (σ y) (τ y) :=
      funext fun y ↦ hRic y (σ y) (τ y)
    have hdrv := cov.derivRicciTensor_apply hσd hτd w
    have hpar_w := congrArg (fun L ↦ L w) (congrArg (fun B ↦ B (σ x) (τ x)) (hT₀_par x))
    rw [cov.derivBilinearTensor_apply (hT₀_diff x) hσd hτd w] at hpar_w
    simp only [_root_.zero_apply] at hpar_w
    rw [hfun, mvfderiv_fun_mul hcd hT₀d, hRic x (cov σ x w) (τ x),
      hRic x (σ x) (cov τ x w)] at hdrv
    simp only [_root_.add_apply, smul_apply, smul_eq_mul] at hdrv ⊢
    have hT₀_val : mvfderiv I (fun y ↦ T₀ y (σ y) (τ y)) x w =
        T₀ x (cov σ x w) (τ x) + T₀ x (σ x) (cov τ x w) := by linarith
    rw [hdrv, hT₀_val, hRic x (σ x) (τ x)]
    have hc0 : c x ≠ 0 := hc_ne x
    field_simp [hc0]
    ring

omit [T2Space M] in
/-- **Section 2.5–2.6 Discrepancy Lemma (vacuity)**: on a nonempty Riemannian manifold, no unit
vector field ($g(\xi, \xi) = 1$) can be concurrent (`IsConcurrentField`). Differentiating
$g(\xi, \xi) = 1$ gives $0 = 2 g(\nabla_\xi \xi, \xi) = 2 \alpha g(\xi, \xi) = 2 \alpha$, forcing
$\alpha = 0$. -/
theorem not_isConcurrentField_of_norm_eq_one [Nonempty M]
    {ξ : Π x : M, TangentSpace I x} (hξ_smooth : CMDiff ∞ (T% ξ))
    (hnorm : ∀ x : M, inner ℝ (ξ x) (ξ x) = 1) :
    ¬ IsConcurrentField I M ξ := by
  rintro ⟨α, hα, hconc⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hξd : MDiffAt (T% ξ) x := (hξ_smooth x).mdifferentiableAt (by simp)
  have hconst : (fun y ↦ inner ℝ (ξ y) (ξ y)) = fun _ ↦ (1 : ℝ) := funext hnorm
  have hd := hcov.mvfderiv_inner_eq ξ hξd hξd (x := x)
  dsimp only at hd
  rw [hconst, mvfderiv_const, _root_.zero_apply, hconc x (ξ x),
    real_inner_smul_left, real_inner_smul_right, hnorm x] at hd
  exact hα (by linarith)

/-- On a nonempty extended quasi-Einstein manifold, none of the unit generators $U, V, T$ can be
concurrent. -/
theorem ExtendedQuasiEinstein.not_isConcurrentField_U [Nonempty M]
    (h : ExtendedQuasiEinstein I M) :
    ¬ IsConcurrentField I M h.U :=
  not_isConcurrentField_of_norm_eq_one h.smooth_U h.inner_U_U

/-- **Repaired Section 2.5 theorem** (equation (2.43)): dropping the impossible unitness
requirement on $U, V, T$, if $U, V, T$ are concurrent with constants $\alpha, \beta, \gamma \ne 0$,
$\mathrm{Ric} = a g + b A \otimes A + c (B \otimes D + D \otimes B)$ with constant scalars $a, b, c$
($b \ne 0$), and scalar curvature $r$ is constant, then $\mathrm{Ric}$ reduces to the mixed
generalized quasi-Einstein form with corrected coefficients
$a_1 = a$, $a_2 = (c \gamma)^2 / (b \alpha^2)$, $a_3 = (c \beta)^2 / (b \alpha^2)$, and
$a_4 = c + c^2 \beta \gamma / (b \alpha^2)$ (correcting the missing factor of $b$ in the paper's
denominator $(b \alpha)^2$). -/
theorem ricci_eq_mixedGeneralized_of_concurrent_decomposition
    {U V T : Π x : M, TangentSpace I x}
    (hU_sm : CMDiff ∞ (T% U)) (hV_sm : CMDiff ∞ (T% V)) (hT_sm : CMDiff ∞ (T% T))
    {α β γ a₀ b₀ c₀ : ℝ}
    (hU : IsConcurrentFieldWith I M U α) (hV : IsConcurrentFieldWith I M V β)
    (hT : IsConcurrentFieldWith I M T γ) (hb₀ : b₀ ≠ 0)
    (hr : ∀ x : M, mvfderiv I (leviCivitaConnection I M).scalarCurvature x = 0)
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        a₀ * inner ℝ u v + b₀ * (inner ℝ u (U x) * inner ℝ v (U x)) +
          c₀ * (inner ℝ u (V x) * inner ℝ v (T x) + inner ℝ u (T x) * inner ℝ v (V x)))
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      a₀ * inner ℝ u v +
      ((c₀ * γ) ^ 2 / (b₀ * α ^ 2)) * (inner ℝ u (V x) * inner ℝ v (V x)) +
      ((c₀ * β) ^ 2 / (b₀ * α ^ 2)) * (inner ℝ u (T x) * inner ℝ v (T x)) +
      (c₀ + c₀ ^ 2 * β * γ / (b₀ * α ^ 2)) *
        (inner ℝ u (V x) * inner ℝ v (T x) + inner ℝ u (T x) * inner ℝ v (V x)) := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hU_eq : ∀ w : TangentSpace I x,
      b₀ * α * inner ℝ w (U x) + c₀ * (β * inner ℝ w (T x) + γ * inner ℝ w (V x)) = 0 := by
    intro w
    let bOnb := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hsum : ∑ i, cov.derivRicciTensor x (bOnb i) (bOnb i) w = 0 := by
      have hB := hcov.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x bOnb w
      rw [hr x, _root_.zero_apply] at hB
      exact hB
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        cov.derivRicciTensor x (bOnb i) (bOnb i) w =
          b₀ * (2 * α * inner ℝ w (bOnb i) * inner ℝ (bOnb i) (U x)) +
          c₀ * (2 * β * inner ℝ w (bOnb i) * inner ℝ (bOnb i) (T x) +
                2 * γ * inner ℝ w (bOnb i) * inner ℝ (bOnb i) (V x)) := by
      obtain ⟨S, hS, hSx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (bOnb i)
      have hSd : MDiffAt (T% S) x := hS.mdifferentiableAt (by simp)
      have hUd : MDiffAt (T% U) x := (hU_sm x).mdifferentiableAt (by simp)
      have hVd : MDiffAt (T% V) x := (hV_sm x).mdifferentiableAt (by simp)
      have hTd : MDiffAt (T% T) x := (hT_sm x).mdifferentiableAt (by simp)
      have md {P Q : Π y : M, TangentSpace I y} (hP : MDiffAt (T% P) x) (hQ : MDiffAt (T% Q) x) :
          MDiffAt (fun y ↦ inner ℝ (P y) (Q y)) x :=
        MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (b := id) hP hQ
      have din {P Q : Π y : M, TangentSpace I y} (hP : MDiffAt (T% P) x) (hQ : MDiffAt (T% Q) x) :
          mvfderiv I (fun y ↦ inner ℝ (P y) (Q y)) x w =
            inner ℝ (cov P x w) (Q x) + inner ℝ (P x) (cov Q x w) := by
        simpa only [FiberBundle.extend_apply_self] using
          hcov.mvfderiv_inner_eq (FiberBundle.extend E w) hP hQ
      have hfun : (fun y ↦ cov.ricciTensor y (S y) (S y)) =
          ((fun _ : M ↦ a₀) * fun y ↦ inner ℝ (S y) (S y)) +
          ((fun _ : M ↦ b₀) * ((fun y ↦ inner ℝ (S y) (U y)) * fun y ↦ inner ℝ (S y) (U y))) +
          ((fun _ : M ↦ c₀) * ((fun _ : M ↦ (2 : ℝ)) *
            ((fun y ↦ inner ℝ (S y) (V y)) * fun y ↦ inner ℝ (S y) (T y)))) := by
        ext y
        simp only [Pi.add_apply, Pi.mul_apply]
        rw [hRic y (S y) (S y)]
        ring
      have hdrv := cov.derivRicciTensor_apply hSd hSd w
      have h1 := (mdifferentiableAt_const (c := a₀)).mul (md hSd hSd)
      have h2 := (mdifferentiableAt_const (c := b₀)).mul ((md hSd hUd).mul (md hSd hUd))
      have h3 := (mdifferentiableAt_const (c := c₀)).mul
        ((mdifferentiableAt_const (c := (2 : ℝ))).mul ((md hSd hVd).mul (md hSd hTd)))
      rw [hfun, mvfderiv_add (h1.add h2) h3, mvfderiv_add h1 h2,
        mvfderiv_mul mdifferentiableAt_const (md hSd hSd),
        mvfderiv_mul mdifferentiableAt_const ((md hSd hUd).mul (md hSd hUd)),
        mvfderiv_mul mdifferentiableAt_const
          ((mdifferentiableAt_const (c := (2 : ℝ))).mul ((md hSd hVd).mul (md hSd hTd))),
        mvfderiv_mul mdifferentiableAt_const ((md hSd hVd).mul (md hSd hTd))] at hdrv
      simp only [cov, _root_.add_apply, mvfderiv_const, smul_zero, add_zero,
        smul_apply, smul_eq_mul, mvfderiv_mul (md hSd hUd) (md hSd hUd),
        mvfderiv_mul (md hSd hVd) (md hSd hTd), din hSd hSd, din hSd hUd, din hSd hVd,
        din hSd hTd, hU.2 x w, hV.2 x w, hT.2 x w, real_inner_smul_right,
        hRic x ((leviCivitaConnection I M) S x w) (S x),
        hRic x (S x) ((leviCivitaConnection I M) S x w)] at hdrv
      rw [← hSx, hdrv, real_inner_comm (S x) w]
      ring
    simp_rw [hterm, Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hsum
    have hI {z : TangentSpace I x} :
        ∑ i, inner ℝ w (bOnb i) * inner ℝ (bOnb i) z = inner ℝ w z := by
      dsimp only [bOnb]
      simpa only [real_inner_comm w (stdOrthonormalBasis ℝ (TangentSpace I x) _)] using
        ExtendedQuasiEinsteinForm.sum_inner_mul_inner_tangentSpace x w z
    have hIT : ∑ x_1, ⟪w, bOnb x_1⟫ * ⟪bOnb x_1, T x⟫ = ⟪w, T x⟫ := hI
    have hIV : ∑ x_1, ⟪w, bOnb x_1⟫ * ⟪bOnb x_1, V x⟫ = ⟪w, V x⟫ := hI
    have hIU : ∑ x_1, ⟪w, bOnb x_1⟫ * ⟪bOnb x_1, U x⟫ = ⟪w, U x⟫ := hI
    rw [hIU, hIT, hIV] at hsum
    linarith
  have ha0 : α ≠ 0 := hU.1
  have hba : b₀ * α ≠ 0 := mul_ne_zero hb₀ ha0
  have hAu : inner ℝ u (U x) = -(c₀ * β) / (b₀ * α) * inner ℝ u (T x) -
      (c₀ * γ) / (b₀ * α) * inner ℝ u (V x) := by
    have hmul : (b₀ * α) * (inner ℝ u (U x) - (-(c₀ * β) / (b₀ * α) * inner ℝ u (T x) -
        (c₀ * γ) / (b₀ * α) * inner ℝ u (V x))) = 0 := by
      calc
        _ = b₀ * α * inner ℝ u (U x) + c₀ * (β * inner ℝ u (T x) + γ * inner ℝ u (V x)) := by
              field_simp [hb₀, ha0]
              ring
        _ = 0 := hU_eq u
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hba)
  have hAv : inner ℝ v (U x) = -(c₀ * β) / (b₀ * α) * inner ℝ v (T x) -
      (c₀ * γ) / (b₀ * α) * inner ℝ v (V x) := by
    have hmul : (b₀ * α) * (inner ℝ v (U x) - (-(c₀ * β) / (b₀ * α) * inner ℝ v (T x) -
        (c₀ * γ) / (b₀ * α) * inner ℝ v (V x))) = 0 := by
      calc
        _ = b₀ * α * inner ℝ v (U x) + c₀ * (β * inner ℝ v (T x) + γ * inner ℝ v (V x)) := by
              field_simp [hb₀, ha0]
              ring
        _ = 0 := hU_eq v
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hba)
  rw [hRic x u v, hAu, hAv]
  field_simp [hb₀, ha0]
  ring

omit [T2Space M] in
/-- **Repaired Section 2.6 Proposition**: any concurrent vector field $\xi$
($\nabla_X \xi = \alpha X$) has symmetric covariant derivative of its metric dual $1$-form
$\Xi(Y) = g(Y, \xi)$, i.e., $(\nabla_u \Xi)(v) - (\nabla_v \Xi)(u) = 0$ (closedness of $\Xi$).
This holds unconditionally without unitness, Codazzi Ricci, constant scalars, or $b \ne 0$. -/
theorem covariantDerivative_dual_antisymm_eq_zero_of_isConcurrentField
    {ξ : Π x : M, TangentSpace I x} (hconc : IsConcurrentField I M ξ)
    (x : M) (u v : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M) ξ x u) v -
      inner ℝ ((leviCivitaConnection I M) ξ x v) u = 0 := by
  obtain ⟨α, _, hα⟩ := hconc
  rw [hα x u, hα x v, real_inner_smul_left, real_inner_smul_left, real_inner_comm u v, sub_self]

/-- **Section 2.7 Proposition**: if an extended quasi-Einstein manifold is Ricci-semisymmetric
($R \cdot \mathrm{Ric} = 0$), then $\mathrm{Rm}(u, v, V, T) = 0$ everywhere on $M$. -/
theorem ExtendedQuasiEinstein.riemannCurvatureTensor_V_T_eq_zero_of_isRicciSemiSymmetric
    (h : ExtendedQuasiEinstein I M) (hsemi : IsRicciSemiSymmetric I M)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v (h.V x) (h.T x) = 0 := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hsym := hsemi x u v (h.V x) (h.V x)
  have hskew : inner ℝ (cov.curvatureTensor x u v (h.V x)) (h.V x) = 0 := by
    have hs := hcov.inner_curvatureTensor_eq_neg x u v (h.V x) (h.V x)
    have hcomm : inner ℝ (cov.curvatureTensor x u v (h.V x)) (h.V x) =
        inner ℝ (h.V x) (cov.curvatureTensor x u v (h.V x)) := real_inner_comm _ _
    linarith
  have hRic : cov.ricciTensor x (cov.curvatureTensor x u v (h.V x)) (h.V x) =
      h.c x * cov.riemannCurvatureTensor x u v (h.V x) (h.T x) := by
    rw [h.toExtendedQuasiEinsteinForm.ricci_apply_V, ExtendedQuasiEinsteinForm.B_apply,
      ExtendedQuasiEinsteinForm.D_apply, hskew, mul_zero, zero_add,
      cov.riemannCurvatureTensor_apply]
  have hcomm : cov.ricciTensor x (h.V x) (cov.curvatureTensor x u v (h.V x)) =
      cov.ricciTensor x (cov.curvatureTensor x u v (h.V x)) (h.V x) :=
    IsMetricCompatible.ricciTensor_comm cov hcov (torsion_leviCivitaConnection_eq_zero I)
      x (h.V x) (cov.curvatureTensor x u v (h.V x))
  rw [hcomm, hRic] at hsym
  have hprod : 2 * h.c x * cov.riemannCurvatureTensor x u v (h.V x) (h.T x) = 0 := by linarith
  have hc0 : 2 * h.c x ≠ 0 := mul_ne_zero two_ne_zero (h.c_ne_zero x)
  exact (mul_eq_zero.mp hprod).resolve_left hc0

end Section2_4_to_2_7

end Papers.arxiv_2209_11921
