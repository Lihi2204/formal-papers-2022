module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BivariateShift.Basic
public import Papers.arxiv_2206_11660.Similarity

/-!
# Bilateral Operator Iterations, Basic Tuples, and Similarity Rigidity

Formalizes the multi-generator bilateral basic tuples of Section 3 (Definition 3.5, bilateral
Proposition 3.6, and bilateral Theorem 3.7) of Aguilera, Cabrelli, Carbajal, and Paternostro,
*Frames by orbits of two operators that commute* (`arXiv:2206.11660`), under standard Lean axioms.

All objects are formulated on canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib`: `UnitAddTorus.torusShift`, `UnitAddTorus.torusShiftPow`,
`UnitAddTorus.torusLpHilbertBasis`, `Submodule.IsReducing`, `InnerProductSpace.IsHilbertFrame`,
and `InnerProductSpace.IsParsevalFrame`.

## Main declarations

* `Papers.arxiv_2206_11660.L2TorusSeq`, `Papers.arxiv_2206_11660.torusHilbertBasis`:
  the ambient space $L^2(\mathbb{T}^2, \ell^2(I))$ and its shift-orbit Hilbert basis
  $\{U_1^k U_2^j \varepsilon_i\}_{k,j \in \mathbb{Z}, i \in I}$.
* `Papers.arxiv_2206_11660.IsBilateralBasicSubspace`,
  `Papers.arxiv_2206_11660.bilateralBasicShift₀`,
  `Papers.arxiv_2206_11660.bilateralBasicShift₁`,
  `Papers.arxiv_2206_11660.bilateralBasicGen`: bilateral basic tuples
  $(\mathcal{N}, U_1|_{\mathcal{N}}, U_2|_{\mathcal{N}}, \{P_{\mathcal{N}}\varepsilon_i\})$
  (Definition 3.5).
* `Papers.arxiv_2206_11660.IsBilateralBasicSubspace.isBilateralParseval`,
  `Papers.arxiv_2206_11660.eq_of_isBilateralBasicSubspace_areSimilar`: every bilateral basic
  tuple is a Parseval-tuple (Proposition 3.6), and similar bilateral basic tuples are equal
  (Theorem 3.7).

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * Definition 3.5:
    `Papers.arxiv_2206_11660.L2TorusSeq`, `Papers.arxiv_2206_11660.torusHilbertBasis`,
    `Papers.arxiv_2206_11660.IsBilateralBasicSubspace`,
    `Papers.arxiv_2206_11660.bilateralBasicShift₀`,
    `Papers.arxiv_2206_11660.bilateralBasicShift₁`,
    `Papers.arxiv_2206_11660.bilateralBasicGen`.
  * Proposition 3.6 (bilateral case):
    `Papers.arxiv_2206_11660.IsBilateralBasicSubspace.isBilateralParseval`.
  * Theorem 3.7 (bilateral case):
    `Papers.arxiv_2206_11660.eq_of_isBilateralBasicSubspace_areSimilar`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace UnitAddTorus
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Bilateral Basic Subspaces and Shift-Orbit Basis on `L²(𝕋², ℓ²(I))` -/

section BilateralBasicTuples

/-- Ambient Hilbert space $L^2(\mathbb{T}^2, \ell^2(I))$ for bilateral basic tuples. -/
abbrev L2TorusSeq (I : Type*) : Type _ :=
  Lp (lp (fun _ : I ↦ ℂ) 2) 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- Reindexing equivalence between `(Fin 2 → ℤ) × I` and `ℤ × ℤ × I`. -/
def finTwoHilbertBasisEquiv (I : Type*) : ((Fin 2 → ℤ) × I) ≃ (ℤ × ℤ × I) where
  toFun p := (p.1 0, p.1 1, p.2)
  invFun q := (![q.1, q.2.1], q.2.2)
  left_inv p := by
    rcases p with ⟨f, i⟩
    refine Prod.ext (funext fun k ↦ ?_) rfl
    fin_cases k <;> rfl
  right_inv q := by
    rcases q with ⟨k, j, i⟩
    rfl

theorem finTwoHilbertBasisEquiv_def (I : Type*) :
    finTwoHilbertBasisEquiv I =
      { toFun := fun p ↦ (p.1 0, p.1 1, p.2)
        invFun := fun q ↦ (![q.1, q.2.1], q.2.2)
        left_inv := fun p ↦ by
          rcases p with ⟨f, i⟩
          refine Prod.ext (funext fun k ↦ ?_) rfl
          fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl } := by
  rfl

@[simp, grind =]
theorem finTwoHilbertBasisEquiv_apply (I : Type*) (f : Fin 2 → ℤ) (i : I) :
    finTwoHilbertBasisEquiv I (f, i) = (f 0, f 1, i) := by
  rfl

@[simp, grind =]
theorem finTwoHilbertBasisEquiv_symm_apply (I : Type*) (k j : ℤ) (i : I) :
    (finTwoHilbertBasisEquiv I).symm (k, j, i) = (![k, j], i) := by
  rfl

/-- Integer powers `zpowCLM` of `UnitAddTorus.torusShift i` coincide with
`UnitAddTorus.torusShiftPow i`. -/
theorem zpowCLM_torusShift_eq_torusShiftPow {d K : Type*} [Fintype d]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (i : d) (k : ℤ) :
    zpowCLM (torusShift (d := d) (K := K) i) (isUnit_torusShift i) k =
      torusShiftPow (d := d) (K := K) i k := by
  rw [zpowCLM_def, zpow_isUnit_torusShift]

/-- Expressing the 2-torus Fourier-shift basis vector `(![k, j], i)` as the bilateral orbit
$U_1^k U_2^j \varepsilon_i$ (Section 3.1). -/
theorem torusShiftPow_finTwo_eq {I : Type*} (k j : ℤ) (i : I) :
    torusLpHilbertBasis (d := Fin 2) (seqBasis I) ((finTwoHilbertBasisEquiv I).symm (k, j, i)) =
      bilateralOrbit (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0)
        (isUnit_torusShift 0) (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
        (isUnit_torusShift 1) (fun r ↦ constTorusLp (seqBasis I r)) (k, j, i) := by
  rw [finTwoHilbertBasisEquiv_symm_apply, torusLpHilbertBasis_finTwo_apply, bilateralOrbit_apply,
    zpowCLM_torusShift_eq_torusShiftPow, zpowCLM_torusShift_eq_torusShiftPow,
    ContinuousLinearMap.comp_apply]

/-- Canonical shift-orbit Hilbert basis
$\{U_1^k U_2^j \varepsilon_i\}_{k,j \in \mathbb{Z}, i \in I}$ of
$L^2(\mathbb{T}^2, \ell^2(I))$ (Section 3.1). -/
def torusHilbertBasis (I : Type*) : HilbertBasis (ℤ × ℤ × I) ℂ (L2TorusSeq I) :=
  HilbertBasis.mk
    ((torusLpHilbertBasis (d := Fin 2) (seqBasis I)).orthonormal.comp _
      (finTwoHilbertBasisEquiv I).symm.injective)
    (by
      rw [((finTwoHilbertBasisEquiv I).symm.surjective).range_comp]
      exact (torusLpHilbertBasis (d := Fin 2) (seqBasis I)).dense_span.ge)

theorem torusHilbertBasis_def (I : Type*) :
    torusHilbertBasis I =
      HilbertBasis.mk
        ((torusLpHilbertBasis (d := Fin 2) (seqBasis I)).orthonormal.comp _
          (finTwoHilbertBasisEquiv I).symm.injective)
        (by
          rw [((finTwoHilbertBasisEquiv I).symm.surjective).range_comp]
          exact (torusLpHilbertBasis (d := Fin 2) (seqBasis I)).dense_span.ge) := by
  rfl

@[simp, grind =]
theorem torusHilbertBasis_apply (I : Type*) (k j : ℤ) (i : I) :
    torusHilbertBasis I (k, j, i) =
      torusShiftPow (d := Fin 2) 0 k
        (torusShiftPow (d := Fin 2) 1 j (constTorusLp (seqBasis I i))) := by
  rw [torusHilbertBasis_def]
  change HilbertBasis.mk _ _ (k, j, i) = _
  rw [HilbertBasis.coe_mk, Function.comp_apply, finTwoHilbertBasisEquiv_symm_apply,
    torusLpHilbertBasis_finTwo_apply, ContinuousLinearMap.comp_apply]

/-- `torusHilbertBasis I` equals the bilateral orbit of $\{\varepsilon_i\}_{i \in I}$ under
`torusShift 0` and `torusShift 1`. -/
theorem torusHilbertBasis_eq_bilateralOrbit (I : Type*) (p : ℤ × ℤ × I) :
    torusHilbertBasis I p =
      bilateralOrbit (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0)
        (isUnit_torusShift 0) (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
        (isUnit_torusShift 1) (fun r ↦ constTorusLp (seqBasis I r)) p := by
  rcases p with ⟨k, j, i⟩
  rw [torusHilbertBasis_apply, bilateralOrbit_apply, zpowCLM_torusShift_eq_torusShiftPow,
    zpowCLM_torusShift_eq_torusShiftPow]

/-- A closed subspace $\mathcal{N} \subseteq L^2(\mathbb{T}^2, \ell^2(I))$ defines a *bilateral
basic tuple* (Definition 3.5) iff it is reducing for both coordinate bilateral shifts $U_1$ and
$U_2$. -/
def IsBilateralBasicSubspace {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I)) : Prop :=
  N.toSubmodule.IsReducing
      (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 : Module.End ℂ _) ∧
    N.toSubmodule.IsReducing
      (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 : Module.End ℂ _)

theorem isBilateralBasicSubspace_def {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I)) :
    IsBilateralBasicSubspace N =
      (N.toSubmodule.IsReducing
          (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 : Module.End ℂ _) ∧
        N.toSubmodule.IsReducing
          (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 : Module.End ℂ _)) := by
  rfl

@[simp, grind =]
theorem isBilateralBasicSubspace_iff {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I)) :
    IsBilateralBasicSubspace N ↔
      N.toSubmodule.IsReducing
          (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 : Module.End ℂ _) ∧
        N.toSubmodule.IsReducing
          (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 : Module.End ℂ _) :=
  Iff.rfl

/-- A bilateral basic subspace reduces the first coordinate bilateral shift $U_1$. -/
theorem IsBilateralBasicSubspace.isReducing₀ {I : Type*}
    {N : ClosedSubmodule ℂ (L2TorusSeq I)} (hN : IsBilateralBasicSubspace N) :
    N.toSubmodule.IsReducing
      (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 : Module.End ℂ _) :=
  hN.1

/-- A bilateral basic subspace reduces the second coordinate bilateral shift $U_2$. -/
theorem IsBilateralBasicSubspace.isReducing₁ {I : Type*}
    {N : ClosedSubmodule ℂ (L2TorusSeq I)} (hN : IsBilateralBasicSubspace N) :
    N.toSubmodule.IsReducing
      (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 : Module.End ℂ _) :=
  hN.2

/-- Restriction $U_1|_{\mathcal{N}} : \mathcal{N} \to \mathcal{N}$ of the first bilateral shift
to a bilateral basic subspace. -/
def bilateralBasicShift₀ {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) : N →L[ℂ] N :=
  restrictClosed N (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0)
    fun _ hx ↦ (isBilateralBasicSubspace_iff N).mp hN |>.1.mem_invtSubmodule hx

theorem bilateralBasicShift₀_def {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) :
    bilateralBasicShift₀ N hN =
      restrictClosed N (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0)
        fun _ hx ↦ hN.isReducing₀.mem_invtSubmodule hx := by
  rfl

@[simp, grind =]
theorem coe_bilateralBasicShift₀_apply {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) (x : N) :
    (bilateralBasicShift₀ N hN x : L2TorusSeq I) =
      torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 (x : L2TorusSeq I) := by
  rw [bilateralBasicShift₀_def, coe_restrictClosed_apply]

/-- Restriction $U_2|_{\mathcal{N}} : \mathcal{N} \to \mathcal{N}$ of the second bilateral shift
to a bilateral basic subspace. -/
def bilateralBasicShift₁ {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) : N →L[ℂ] N :=
  restrictClosed N (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
    fun _ hx ↦ (isBilateralBasicSubspace_iff N).mp hN |>.2.mem_invtSubmodule hx

theorem bilateralBasicShift₁_def {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) :
    bilateralBasicShift₁ N hN =
      restrictClosed N (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
        fun _ hx ↦ hN.isReducing₁.mem_invtSubmodule hx := by
  rfl

@[simp, grind =]
theorem coe_bilateralBasicShift₁_apply {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) (x : N) :
    (bilateralBasicShift₁ N hN x : L2TorusSeq I) =
      torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 (x : L2TorusSeq I) := by
  rw [bilateralBasicShift₁_def, coe_restrictClosed_apply]

/-- The restriction $U_1|_{\mathcal{N}}$ to a bilateral basic subspace is boundedly invertible. -/
theorem isUnit_bilateralBasicShift₀ {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) : IsUnit (bilateralBasicShift₀ N hN) :=
  isUnit_restrictClosed_of_isReducing_unitary hN.isReducing₀
    (torusShift_comp_adjoint 0) (adjoint_comp_torusShift 0)

/-- The restriction $U_2|_{\mathcal{N}}$ to a bilateral basic subspace is boundedly invertible. -/
theorem isUnit_bilateralBasicShift₁ {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) : IsUnit (bilateralBasicShift₁ N hN) :=
  isUnit_restrictClosed_of_isReducing_unitary hN.isReducing₁
    (torusShift_comp_adjoint 1) (adjoint_comp_torusShift 1)

/-- The shift restrictions $U_1|_{\mathcal{N}}$ and $U_2|_{\mathcal{N}}$ commute. -/
theorem commute_bilateralBasicShift {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I))
    (hN : IsBilateralBasicSubspace N) :
    Commute (bilateralBasicShift₀ N hN) (bilateralBasicShift₁ N hN) := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  change (bilateralBasicShift₀ N hN (bilateralBasicShift₁ N hN x) : L2TorusSeq I) =
    (bilateralBasicShift₁ N hN (bilateralBasicShift₀ N hN x) : L2TorusSeq I)
  rw [coe_bilateralBasicShift₀_apply, coe_bilateralBasicShift₁_apply,
    coe_bilateralBasicShift₁_apply, coe_bilateralBasicShift₀_apply]
  exact congrArg (fun T : L2TorusSeq I →L[ℂ] L2TorusSeq I ↦ T (x : L2TorusSeq I))
    (commute_torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 1).eq

/-- Projected generator family $\varphi_i := P_{\mathcal{N}} \varepsilon_i$ of a bilateral basic
tuple (Definition 3.5). -/
def bilateralBasicGen {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I)) (i : I) : N :=
  N.toSubmodule.orthogonalProjectionOnto (constTorusLp (seqBasis I i))

theorem bilateralBasicGen_def {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I)) :
    bilateralBasicGen N = fun i ↦
      N.toSubmodule.orthogonalProjectionOnto (constTorusLp (seqBasis I i)) := by
  rfl

@[simp, grind =]
theorem bilateralBasicGen_apply {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I)) (i : I) :
    bilateralBasicGen N i =
      N.toSubmodule.orthogonalProjectionOnto (constTorusLp (seqBasis I i)) := by
  rfl

/-- Coercion of `bilateralBasicGen N i` into `L2TorusSeq I` as `starProjection`. -/
theorem coe_bilateralBasicGen_apply {I : Type*} (N : ClosedSubmodule ℂ (L2TorusSeq I)) (i : I) :
    (bilateralBasicGen N i : L2TorusSeq I) =
      N.toSubmodule.starProjection (constTorusLp (seqBasis I i)) := by
  rfl

end BilateralBasicTuples

/-! ### 2. Basic Tuples as Parseval-Tuples and Similarity Rigidity -/

section BasicTupleRigidity

/-- Projection identity $P_{\mathcal{N}}(U_1^k U_2^j \varepsilon_i) =
U_1|_{\mathcal{N}}^k U_2|_{\mathcal{N}}^j \varphi_i$ for a bilateral basic subspace
(Proposition 3.6). -/
theorem orthogonalProjectionOnto_torusHilbertBasis {I : Type*}
    {N : ClosedSubmodule ℂ (L2TorusSeq I)} (hN : IsBilateralBasicSubspace N)
    (p : ℤ × ℤ × I) :
    N.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I p) =
      bilateralOrbit (bilateralBasicShift₀ N hN) (isUnit_bilateralBasicShift₀ N hN)
        (bilateralBasicShift₁ N hN) (isUnit_bilateralBasicShift₁ N hN)
        (bilateralBasicGen N) p := by
  rcases p with ⟨k, j, i⟩
  rw [torusHilbertBasis_eq_bilateralOrbit, bilateralOrbit_apply, bilateralOrbit_apply,
    bilateralBasicGen_apply]
  have h1 :
      zpowCLM (bilateralBasicShift₁ N hN) (isUnit_bilateralBasicShift₁ N hN) j
          (N.toSubmodule.orthogonalProjectionOnto (constTorusLp (seqBasis I i))) =
        N.toSubmodule.orthogonalProjectionOnto
          (zpowCLM (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
            (isUnit_torusShift 1) j (constTorusLp (seqBasis I i))) :=
    zpowCLM_restrictClosed_orthogonalProjectionOnto
      (isUnit_torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1) hN.isReducing₁
      (isUnit_bilateralBasicShift₁ N hN) j (constTorusLp (seqBasis I i))
  have h0 :
      zpowCLM (bilateralBasicShift₀ N hN) (isUnit_bilateralBasicShift₀ N hN) k
          (N.toSubmodule.orthogonalProjectionOnto
            (zpowCLM (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
              (isUnit_torusShift 1) j (constTorusLp (seqBasis I i)))) =
        N.toSubmodule.orthogonalProjectionOnto
          (zpowCLM (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0)
            (isUnit_torusShift 0) k
            (zpowCLM (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
              (isUnit_torusShift 1) j (constTorusLp (seqBasis I i)))) :=
    zpowCLM_restrictClosed_orthogonalProjectionOnto
      (isUnit_torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0) hN.isReducing₀
      (isUnit_bilateralBasicShift₀ N hN) k
      (zpowCLM (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
        (isUnit_torusShift 1) j (constTorusLp (seqBasis I i)))
  rw [← h0, ← h1]

/-- **Proposition 3.6 (bilateral case)**: every bilateral basic tuple is a bilateral
Parseval-tuple. -/
theorem IsBilateralBasicSubspace.isBilateralParseval {I : Type*}
    {N : ClosedSubmodule ℂ (L2TorusSeq I)} (hN : IsBilateralBasicSubspace N) :
    IsBilateralParseval (bilateralBasicShift₀ N hN) (isUnit_bilateralBasicShift₀ N hN)
      (bilateralBasicShift₁ N hN) (isUnit_bilateralBasicShift₁ N hN) (bilateralBasicGen N) := by
  rw [isBilateralParseval_iff]
  have hP := isParsevalFrame_orthogonalProjectionOnto_hilbertBasis N (torusHilbertBasis I)
  have heq : (fun p : ℤ × ℤ × I ↦
      N.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I p)) =
      bilateralOrbit (bilateralBasicShift₀ N hN) (isUnit_bilateralBasicShift₀ N hN)
        (bilateralBasicShift₁ N hN) (isUnit_bilateralBasicShift₁ N hN)
        (bilateralBasicGen N) :=
    funext (orthogonalProjectionOnto_torusHilbertBasis hN)
  rwa [← heq]

/-- Every bilateral basic tuple is a bilateral frame-tuple. -/
theorem IsBilateralBasicSubspace.isBilateralFrame {I : Type*}
    {N : ClosedSubmodule ℂ (L2TorusSeq I)} (hN : IsBilateralBasicSubspace N) :
    IsBilateralFrame (bilateralBasicShift₀ N hN) (isUnit_bilateralBasicShift₀ N hN)
      (bilateralBasicShift₁ N hN) (isUnit_bilateralBasicShift₁ N hN) (bilateralBasicGen N) := by
  rw [isBilateralFrame_iff]
  exact ⟨1, 1, isParsevalFrame_iff.mp (isBilateralParseval_iff.mp hN.isBilateralParseval)⟩

/-- **Theorem 3.7 (bilateral case)**: if two bilateral basic tuples on
$L^2(\mathbb{T}^2, \ell^2(I))$ are similar, then their underlying subspaces are equal. -/
theorem eq_of_isBilateralBasicSubspace_areSimilar {I : Type*}
    {N₁ N₂ : ClosedSubmodule ℂ (L2TorusSeq I)}
    (hN₁ : IsBilateralBasicSubspace N₁) (hN₂ : IsBilateralBasicSubspace N₂)
    (hSim : AreSimilar (bilateralBasicShift₀ N₁ hN₁) (bilateralBasicShift₁ N₁ hN₁)
      (bilateralBasicGen N₁) (bilateralBasicShift₀ N₂ hN₂) (bilateralBasicShift₁ N₂ hN₂)
      (bilateralBasicGen N₂)) :
    N₁ = N₂ := by
  have hUnit := hSim.areUnitarilyEquivalent_of_isBilateralParseval
    hN₁.isBilateralParseval hN₂.isBilateralParseval
  rcases areUnitarilyEquivalent_iff.mp hUnit with ⟨U, hgen, hS0, hS1⟩
  have hU_orb : ∀ p : ℤ × ℤ × I,
      U (N₁.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I p)) =
        N₂.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I p) := fun p ↦ by
    rw [orthogonalProjectionOnto_torusHilbertBasis hN₁,
      orthogonalProjectionOnto_torusHilbertBasis hN₂]
    exact map_bilateralOrbit (isUnit_bilateralBasicShift₀ N₁ hN₁)
      (isUnit_bilateralBasicShift₁ N₁ hN₁) (isUnit_bilateralBasicShift₀ N₂ hN₂)
      (isUnit_bilateralBasicShift₁ N₂ hN₂) U.toContinuousLinearEquiv.toContinuousLinearMap
      hgen hS0 hS1 p
  have hP_basis : ∀ p : ℤ × ℤ × I,
      N₁.toSubmodule.starProjection (torusHilbertBasis I p) =
        N₂.toSubmodule.starProjection (torusHilbertBasis I p) := fun p ↦ by
    apply (torusHilbertBasis I).repr.injective
    apply lp.ext
    funext q
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    have h1 : ⟪torusHilbertBasis I q, N₁.toSubmodule.starProjection (torusHilbertBasis I p)⟫_ℂ =
        ⟪N₁.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I q),
          N₁.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I p)⟫_ℂ := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_inner]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
        (N₁.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I p))
        (torusHilbertBasis I q)).symm
    have h2 : ⟪torusHilbertBasis I q, N₂.toSubmodule.starProjection (torusHilbertBasis I p)⟫_ℂ =
        ⟪N₂.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I q),
          N₂.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I p)⟫_ℂ := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_inner]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
        (N₂.toSubmodule.orthogonalProjectionOnto (torusHilbertBasis I p))
        (torusHilbertBasis I q)).symm
    rw [h1, h2, ← hU_orb q, ← hU_orb p, U.inner_map_map]
  have hP_eq : N₁.toSubmodule.starProjection = N₂.toSubmodule.starProjection := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (torusHilbertBasis I).dense_span) ?_
    rintro _ ⟨p, rfl⟩
    exact hP_basis p
  apply ClosedSubmodule.toSubmodule_injective
  ext x
  rw [← Submodule.starProjection_eq_self_iff (K := N₁.toSubmodule),
    ← Submodule.starProjection_eq_self_iff (K := N₂.toSubmodule), hP_eq]

end BasicTupleRigidity

end Papers.arxiv_2206_11660
