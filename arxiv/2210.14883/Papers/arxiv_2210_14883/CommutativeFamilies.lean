module

/- Source paper attribution (adapted work):
   Adapted from: Slava Naprienko, "Integrability of the Six-Vertex Model and the Yang-Baxter
   Groupoid", arXiv:2210.14883 (v1), https://arxiv.org/abs/2210.14883.
   Copyright (c) 2022 Slava Naprienko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import «Papers».arxiv_2210_14883.SixVertexYBE
import Mathlib.Tactic.LinearCombination

/-!
# Commutative Solutions and Parametrized Yang-Baxter Families

This module formalizes the characterization of commutative Yang-Baxter solutions and the
explicit non-commutative and maximal commutative parametrizations of the six-vertex Yang-Baxter
equation (`arXiv:2210.14883v1`, Sections 1, 2, and 3) in Lean with standard axioms:
1. Algebraic criterion for commutative solutions $[[u, w, v]] = 0$ and $[[v, w, u]] = 0$ on $S$
   (`SixVertex.isCommutativeSolution_sixVertexS_iff`) and dichotomy on $S^\times$ into commutative
   free-fermionic and commutative constant-field families
   (`SixVertex.isCommutativeSolution_sixVertexSTimes_iff`).
2. Quadric factorizations for commutative free-fermionic and constant-field weights
   (`SixVertex.freeFermionic_quadric_factorization`,
   `SixVertex.constantField_quadric_factorization`).
3. Non-commutative $\mathrm{GL}_2(K) \times K^\times$ parametrization `SixVertex.tauMat` and its
   parametrized Yang-Baxter equation (`SixVertex.isParametrizedSolution_tauMat`).
4. Maximal commutative $(K^\times)^3$ parametrizations `SixVertex.rMatCF` and `SixVertex.rMatFF`,
   their spectral-statistic invariants, and their parametrized Yang-Baxter equations
   (`SixVertex.isParametrizedSolution_rMatCF`, `SixVertex.isParametrizedSolution_rMatFF`).

## Main declarations

* `SixVertex.isCommutativeSolution_sixVertexS_iff`,
  `SixVertex.isCommutativeSolution_sixVertexSTimes_iff`,
  `SixVertex.counterexample_prop28_literal_ne`, `SixVertex.counterexample_prop28_fiveVertex_ne`.
* `SixVertex.freeFermionic_quadric_factorization`, `SixVertex.freeFermionic_quadric_expanded`,
  `SixVertex.constantField_quadric_factorization`, `SixVertex.constantField_quadric_expanded`,
  `SixVertex.counterexample_quadric_literal_ne`.
* `SixVertex.tauMat`, `SixVertex.tauMat_mem_sixVertexS_iff`,
  `SixVertex.not_isUnit_tauMat_offDiag`, `SixVertex.tauMat_one_mem_sixVertexS`,
  `SixVertex.isParametrizedSolution_tauMat`.
* `SixVertex.rMatCF`, `SixVertex.rMatFF`, `SixVertex.isConstantField_rMatCF`,
  `SixVertex.isFreeFermionic_rMatFF`, `SixVertex.deltaFF_rMatFF`, `SixVertex.deltaCF_rMatCF`,
  `SixVertex.rMatCF_mem_sixVertexS`, `SixVertex.rMatFF_mem_sixVertexS`,
  `SixVertex.isParametrizedSolution_rMatCF`, `SixVertex.isParametrizedSolution_rMatFF`,
  `SixVertex.isCommutativeSolution_rMatCF`, `SixVertex.isCommutativeSolution_rMatFF`,
  `SixVertex.rMatCF_witness_mem_sixVertexSTimes`, `SixVertex.rMatFF_witness_mem_sixVertexSTimes`.

## Source correspondence

* Section 2, Proposition 2.8 (`\label{lem:commutativity}`, lines 264–282):
  `SixVertex.isCommutativeSolution_sixVertexS_iff`, `SixVertex.counterexample_prop28_literal_ne`,
  `SixVertex.counterexample_prop28_fiveVertex_ne`.
* Section 2, Corollary 2.9 (lines 288–304):
  `SixVertex.isCommutativeSolution_sixVertexSTimes_iff`.
* Section 2, quadrics and parametrizations (`\label{eq:ffparametrization}`,
  `\label{eq:cfparametrization}`, lines 323–375):
  `SixVertex.freeFermionic_quadric_factorization`, `SixVertex.freeFermionic_quadric_expanded`,
  `SixVertex.constantField_quadric_factorization`, `SixVertex.constantField_quadric_expanded`,
  `SixVertex.counterexample_quadric_literal_ne`.
* Section 3, Theorem 3.1 (`\label{eq:tau}`, lines 385–407):
  `SixVertex.tauMat`, `SixVertex.tauMat_mem_sixVertexS_iff`,
  `SixVertex.not_isUnit_tauMat_offDiag`, `SixVertex.tauMat_one_mem_sixVertexS`,
  `SixVertex.isParametrizedSolution_tauMat`.
* Section 1 unnumbered Theorem (lines 50–57) and Section 3, Proposition 3.2
  (`\label{eq:rmatrices}`, lines 409–440):
  `SixVertex.rMatCF`, `SixVertex.rMatFF`, `SixVertex.deltaFF_rMatFF`, `SixVertex.deltaCF_rMatCF`,
  `SixVertex.rMatCF_mem_sixVertexS`, `SixVertex.rMatFF_mem_sixVertexS`,
  `SixVertex.isParametrizedSolution_rMatCF`, `SixVertex.isParametrizedSolution_rMatFF`,
  `SixVertex.isCommutativeSolution_rMatCF`, `SixVertex.isCommutativeSolution_rMatFF`,
  `SixVertex.rMatCF_witness_mem_sixVertexSTimes`, `SixVertex.rMatFF_witness_mem_sixVertexSTimes`.

## Formalization notes

* Section 2, Proposition 2.8 (lines 264–271) and Corollary 2.9 (lines 288–294)
  (`arXiv:2210.14883v1`): the right-hand sides omit the Yang-Baxter condition $[[u, w, v]] = 0$,
  leaving $w$ unconstrained; refuted over $\mathbb{C}$ by
  `SixVertex.counterexample_prop28_literal_ne`. Furthermore, on $S \setminus S^\times$,
  Proposition 2.8 omits the Yang-Baxter composability condition for $(v, u)$, refuted over
  $\mathbb{C}$ by `SixVertex.counterexample_prop28_fiveVertex_ne` even when $[[u, w, v]] = 0$ holds.
* Section 2, lines 330 and 356 (`arXiv:2210.14883v1`): the second factor of the quadric
  factorization prints $(a_1 - q_2 b_2)$ instead of $(a_1 - q_2 b_1)$ (expanding
  $(a_1 - q_1 b_1)(a_1 - q_2 b_1) = a_1^2 - (q_1 + q_2) a_1 b_1 + q_1 q_2 b_1^2$), refuted over
  $\mathbb{C}$ by `SixVertex.counterexample_quadric_literal_ne`.
* Section 2, line 363 (`\label{eq:cfparametrization}`, `arXiv:2210.14883v1`): prints
  $a_2(v) = q_1 z_2 - q_2 z_1$ copied from `\label{eq:ffparametrization}` instead of
  $a_2(v) = q_1 z_1 - q_2 z_2$ as in Section 3, line 419 (`SixVertex.rMatCF`).
* Section 3, line 385 (`\label{eq:tau}`, `arXiv:2210.14883v1`): states
  $\tau : \mathrm{GL}_2(\mathbb{C}) \times \mathrm{GL}_1(\mathbb{C}) \to S$ without the
  open condition $a_1, a_2 \neq 0$; `tauMat g` defines a unit in $S(K)$ iff $a_1, a_2 \neq 0$
  (`SixVertex.tauMat_mem_sixVertexS_iff`), refuted when $a_1 = a_2 = 0$ by
  `SixVertex.not_isUnit_tauMat_offDiag`.
-/

open scoped MatrixGroups TensorProduct

@[expose] public section

namespace Papers.arxiv_2210_14883.SixVertex

open Papers.arxiv_2210_14883.YangBaxter

/-! ### 1. Commutative Yang-Baxter Solutions on $S$ and $S^\times$ -/

section CommutativeSolutions

variable {K : Type*} [Field K]

/-- Weight-level symmetry criterion for `ybComposeMat u v = ybComposeMat v u` when both
`(u, v)` and `(v, u)` are Yang-Baxter composable. -/
theorem ybComposeMat_comm_iff {u v : Matrix (Fin 4) (Fin 4) K}
    (huv : IsYBComposableWeights u v) (hvu : IsYBComposableWeights v u) :
    ybComposeMat u v = ybComposeMat v u ↔
      wB1 u * wB2 v = wB1 v * wB2 u ∧
      (wA1 u - wA1 (dualMat u)) * wB1 v = (wA1 v - wA1 (dualMat v)) * wB1 u ∧
      (wA2 u - wA2 (dualMat u)) * wB2 v = (wA2 v - wA2 (dualMat v)) * wB2 u := by
  constructor
  · intro heq
    have ha1 := congrArg wA1 heq
    have hb1 := congrArg wB1 heq
    have hb2 := congrArg wB2 heq
    simp only [wA1_ybComposeMat, wB1_ybComposeMat, wB2_ybComposeMat] at ha1 hb1 hb2
    refine ⟨by linear_combination ha1, by linear_combination -hb1,
      by linear_combination -hb2 + huv.2 - hvu.2⟩
  · rintro ⟨hb, ha1, ha2⟩
    apply (isSixVertexMat_ybComposeMat u v).ext (isSixVertexMat_ybComposeMat v u)
    · simp only [wA1_ybComposeMat]; linear_combination hb
    · simp only [wA2_ybComposeMat]; linear_combination -hb
    · simp only [wB1_ybComposeMat]; linear_combination -ha1
    · simp only [wB2_ybComposeMat]; linear_combination -ha2 + huv.2 - hvu.2
    · simp only [wC1_ybComposeMat]; ring
    · simp only [wC2_ybComposeMat]; ring

/-- Proposition 2.8: six-vertex matrices $u, w, v \in S$ form a commutative solution of the
Yang-Baxter equation ($[[u, w, v]] = 0$ and $[[v, w, u]] = 0$) if and only if $[[u, w, v]] = 0$,
$(v, u)$ is Yang-Baxter composable, and the three commutativity weight equations hold. -/
theorem isCommutativeSolution_sixVertexS_iff {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hw : w ∈ SixVertexS K) (hv : v ∈ SixVertexS K) :
    IsCommutativeSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ∧
      IsYBComposableWeights v.1 u.1 ∧
      wB1 u.1 * wB2 v.1 = wB1 v.1 * wB2 u.1 ∧
      (wA1 u.1 - wA1 (dualMat u.1)) * wB1 v.1 = (wA1 v.1 - wA1 (dualMat v.1)) * wB1 u.1 ∧
      (wA2 u.1 - wA2 (dualMat u.1)) * wB2 v.1 = (wA2 v.1 - wA2 (dualMat v.1)) * wB2 u.1 := by
  rw [isCommutativeSolution_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨huv, c₁, hc₁⟩ := (isSolution_sixVertexS_iff_compose hu hw hv).mp h1
    obtain ⟨hvu, c₂, hc₂⟩ := (isSolution_sixVertexS_iff_compose hv hw hu).mp h2
    have hcomp_eq : ybComposeMat u.1 v.1 = ybComposeMat v.1 u.1 := by
      have hc12 : c₁.1 * (wC1 u.1 * wC1 v.1) = c₂.1 * (wC1 v.1 * wC1 u.1) := by
        have := congrArg wC1 (hc₁.symm.trans hc₂); simpa [smul_eq_mul] using this
      have hc_eq : c₁ = c₂ := Units.ext (mul_right_cancel₀ (mul_ne_zero hu.2.1 hv.2.1)
        (by linear_combination hc12))
      subst hc_eq
      ext i j
      have := congrFun (congrFun (hc₁.symm.trans hc₂) i) j
      simpa [smul_eq_mul, mul_right_inj' c₁.ne_zero] using this
    exact ⟨h1, hvu, (ybComposeMat_comm_iff huv hvu).mp hcomp_eq⟩
  · rintro ⟨h1, hvu, hb, ha1, ha2⟩
    obtain ⟨huv, c, hc⟩ := (isSolution_sixVertexS_iff_compose hu hw hv).mp h1
    have hcomp_eq : ybComposeMat u.1 v.1 = ybComposeMat v.1 u.1 :=
      (ybComposeMat_comm_iff huv hvu).mpr ⟨hb, ha1, ha2⟩
    exact ⟨h1, (isSolution_sixVertexS_iff_compose hv hw hu).mpr ⟨hvu, c, hcomp_eq ▸ hc⟩⟩

/-- Proposition 2.8 on $S^\times$: when $u, w, v \in S^\times$, $b_1, b_2 \neq 0$ implies $(v, u)$
is automatically Yang-Baxter composable whenever $(u, v)$ is composable and $b_1(u) b_2(v) =
b_1(v) b_2(u)$. -/
theorem isCommutativeSolution_sixVertexSTimes_weight_iff {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexSTimes K) (hw : w ∈ SixVertexSTimes K) (hv : v ∈ SixVertexSTimes K) :
    IsCommutativeSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ∧
      wB1 u.1 * wB2 v.1 = wB1 v.1 * wB2 u.1 ∧
      (wA1 u.1 - wA1 (dualMat u.1)) * wB1 v.1 = (wA1 v.1 - wA1 (dualMat v.1)) * wB1 u.1 ∧
      (wA2 u.1 - wA2 (dualMat u.1)) * wB2 v.1 = (wA2 v.1 - wA2 (dualMat v.1)) * wB2 u.1 := by
  rw [isCommutativeSolution_sixVertexS_iff hu.1 hw.1 hv.1]
  refine and_congr_right fun hsol ↦ ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hb, ha1, ha2⟩ ↦ ?_⟩
  obtain ⟨huv, _, _⟩ := (isSolution_sixVertexS_iff_compose hu.1 hw.1 hv.1).mp hsol
  refine ⟨⟨?_, ?_⟩, hb, ha1, ha2⟩
  · apply mul_right_cancel₀ hu.2.2
    calc (wA1 (dualMat v.1) - wA2 v.1) * wB1 u.1 * wB2 u.1
        = (wA1 (dualMat v.1) - wA2 v.1) * wB2 u.1 * wB1 u.1 := by ring
      _ = (wA2 (dualMat u.1) - wA1 u.1) * wB2 v.1 * wB1 u.1 := by rw [huv.2]
      _ = (wA2 (dualMat u.1) - wA1 u.1) * (wB1 u.1 * wB2 v.1) := by ring
      _ = (wA2 (dualMat u.1) - wA1 u.1) * (wB1 v.1 * wB2 u.1) := by rw [hb]
      _ = (wA2 (dualMat u.1) - wA1 u.1) * wB1 v.1 * wB2 u.1 := by ring
  · apply mul_right_cancel₀ hu.2.1
    calc (wA1 (dualMat u.1) - wA2 u.1) * wB2 v.1 * wB1 u.1
        = (wA1 (dualMat u.1) - wA2 u.1) * (wB1 u.1 * wB2 v.1) := by ring
      _ = (wA1 (dualMat u.1) - wA2 u.1) * (wB1 v.1 * wB2 u.1) := by rw [hb]
      _ = (wA1 (dualMat u.1) - wA2 u.1) * wB1 v.1 * wB2 u.1 := by ring
      _ = (wA2 (dualMat v.1) - wA1 v.1) * wB1 u.1 * wB2 u.1 := by rw [huv.1]
      _ = (wA2 (dualMat v.1) - wA1 v.1) * wB2 u.1 * wB1 u.1 := by ring

/-- Corollary 2.9: on $S^\times$, $u, w, v$ form a commutative Yang-Baxter solution if and only if
$[[u, w, v]] = 0$ and $(u, v)$ belong either to the same commutative free-fermionic family or to
the same commutative constant-field family. -/
theorem isCommutativeSolution_sixVertexSTimes_iff [NeZero (2 : K)] {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexSTimes K) (hw : w ∈ SixVertexSTimes K) (hv : v ∈ SixVertexSTimes K) :
    IsCommutativeSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ∧
      ((IsFreeFermionic u.1 ∧ IsFreeFermionic v.1 ∧
          (∃ t : Kˣ, wB2 u.1 = t.1 * wB1 u.1 ∧ wB2 v.1 = t.1 * wB1 v.1) ∧
          deltaFF u.1 = deltaFF v.1) ∨
       (IsConstantField u.1 ∧ IsConstantField v.1 ∧
          (∃ t : Kˣ, wB2 u.1 = t.1 * wB1 u.1 ∧ wB2 v.1 = t.1 * wB1 v.1) ∧
          deltaCF u.1 = deltaCF v.1)) := by
  have h2 := NeZero.ne (2 : K)
  have ha1u := wA1_ne_zero_of_mem_sixVertexS hu.1
  have ha2u := wA2_ne_zero_of_mem_sixVertexS hu.1
  have ha1v := wA1_ne_zero_of_mem_sixVertexS hv.1
  have ha2v := wA2_ne_zero_of_mem_sixVertexS hv.1
  rw [isCommutativeSolution_sixVertexSTimes_weight_iff hu hw hv]
  refine and_congr_right fun hsol ↦ ?_
  have hcomp := (isSolution_sixVertexS_iff_compose hu.1 hw.1 hv.1).mp hsol |>.1
  constructor
  · rintro ⟨hb, ha1, ha2⟩
    let t : Kˣ := Units.mk0 (wB2 u.1 / wB1 u.1) (div_ne_zero hu.2.2 hu.2.1)
    have ht_u : wB2 u.1 = t.1 * wB1 u.1 := (div_mul_cancel₀ _ hu.2.1).symm
    have ht_v : wB2 v.1 = t.1 * wB1 v.1 := by
      apply mul_right_cancel₀ hu.2.1
      calc wB2 v.1 * wB1 u.1 = wB1 v.1 * wB2 u.1 := by linear_combination hb
        _ = t.1 * wB1 v.1 * wB1 u.1 := by rw [ht_u]; ring
    by_cases hff_u : IsFreeFermionic u.1
    · left
      have hff_v : IsFreeFermionic v.1 := by
        rcases hcomp with ⟨hc1, hc2⟩
        rw [isFreeFermionic_iff] at hff_u ⊢
        refine ⟨?_, ?_⟩
        · have h1 : (wA1 (dualMat v.1) - wA2 v.1) * wB2 u.1 = 0 := by
            rw [hc2, hff_u.2, sub_self, zero_mul]
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hu.2.2)
        · have h2' : (wA2 (dualMat v.1) - wA1 v.1) * wB1 u.1 = 0 := by
            rw [← hc1, hff_u.1, sub_self, zero_mul]
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right hu.2.1)
      have hdff : deltaFF u.1 = deltaFF v.1 := by
        rw [deltaFF_def, deltaFF_def]
        field_simp [h2, hu.2.1, hv.2.1]
        have hff_u1 : wA1 (dualMat u.1) = wA2 u.1 := hff_u.1
        have hff_v1 : wA1 (dualMat v.1) = wA2 v.1 := hff_v.1
        linear_combination ha1 + wB1 v.1 * hff_u1 - wB1 u.1 * hff_v1
      exact ⟨hff_u, hff_v, ⟨t, ht_u, ht_v⟩, hdff⟩
    · right
      have hnff_u1 : wA1 (dualMat u.1) ≠ wA2 u.1 := by
        intro h1; apply hff_u; rw [isFreeFermionic_iff]
        refine ⟨h1, ?_⟩
        rw [wA1_dualMat, div_eq_iff ha1u] at h1
        rw [wA2_dualMat, div_eq_iff ha2u]; linear_combination h1
      have hdu_cross : wA1 u.1 * wA1 (dualMat u.1) = wA2 u.1 * wA2 (dualMat u.1) :=
        (mul_wA1_dualMat ha1u).trans (mul_wA2_dualMat ha2u).symm
      have hdv_cross : wA1 v.1 * wA1 (dualMat v.1) = wA2 v.1 * wA2 (dualMat v.1) :=
        (mul_wA1_dualMat ha1v).trans (mul_wA2_dualMat ha2v).symm
      rcases hcomp with ⟨hc1, hc2⟩
      have hc2'' : (wA1 (dualMat v.1) - wA2 v.1) * wB1 u.1 =
          (wA2 (dualMat u.1) - wA1 u.1) * wB1 v.1 := by
        apply mul_left_cancel₀ t.ne_zero
        calc t.1 * ((wA1 (dualMat v.1) - wA2 v.1) * wB1 u.1)
            = (wA1 (dualMat v.1) - wA2 v.1) * (t.1 * wB1 u.1) := by ring
          _ = (wA1 (dualMat v.1) - wA2 v.1) * wB2 u.1 := by rw [← ht_u]
          _ = (wA2 (dualMat u.1) - wA1 u.1) * wB2 v.1 := hc2
          _ = (wA2 (dualMat u.1) - wA1 u.1) * (t.1 * wB1 v.1) := by rw [ht_v]
          _ = t.1 * ((wA2 (dualMat u.1) - wA1 u.1) * wB1 v.1) := by ring
      have ha2'' : (wA2 u.1 - wA2 (dualMat u.1)) * wB1 v.1 =
          (wA2 v.1 - wA2 (dualMat v.1)) * wB1 u.1 := by
        apply mul_left_cancel₀ t.ne_zero
        calc t.1 * ((wA2 u.1 - wA2 (dualMat u.1)) * wB1 v.1)
            = (wA2 u.1 - wA2 (dualMat u.1)) * (t.1 * wB1 v.1) := by ring
          _ = (wA2 u.1 - wA2 (dualMat u.1)) * wB2 v.1 := by rw [← ht_v]
          _ = (wA2 v.1 - wA2 (dualMat v.1)) * wB2 u.1 := ha2
          _ = (wA2 v.1 - wA2 (dualMat v.1)) * (t.1 * wB1 u.1) := by rw [ht_u]
          _ = t.1 * ((wA2 v.1 - wA2 (dualMat v.1)) * wB1 u.1) := by ring
      have hcf_u : IsConstantField u.1 := by
        have hratio_v : wA2 v.1 * (wA1 (dualMat u.1) - wA2 u.1) =
            wA1 v.1 * (wA2 (dualMat u.1) - wA1 u.1) := by
          apply mul_right_cancel₀ hv.2.1
          linear_combination wA2 v.1 * hc1 + wA1 v.1 * hc2'' - wB1 u.1 * hdv_cross
        have hfac : (wA1 u.1 * wA1 v.1 - wA2 u.1 * wA2 v.1) *
            (wA2 (dualMat u.1) - wA1 u.1) = 0 := by
          linear_combination -wA1 u.1 * hratio_v + wA2 v.1 * hdu_cross
        have hnff_u2 : wA2 (dualMat u.1) - wA1 u.1 ≠ 0 := by
          intro h0; apply hnff_u1
          rw [wA1_dualMat, div_eq_iff ha1u]
          rw [wA2_dualMat, sub_eq_zero, div_eq_iff ha2u] at h0; linear_combination h0
        have hprod : wA1 u.1 * wA1 v.1 - wA2 u.1 * wA2 v.1 = 0 :=
          (mul_eq_zero.mp hfac).resolve_right hnff_u2
        have hlin : (wA1 u.1 - wA2 u.1) *
            (wA1 (dualMat u.1) * wB1 v.1 + wA1 v.1 * wB1 u.1) = 0 := by
          linear_combination wB1 v.1 * hdu_cross - wA2 u.1 * ha2'' - wA2 u.1 * hc1 +
            wB1 u.1 * hprod
        have hb1w : wA1 (dualMat u.1) * wB1 v.1 + wA1 v.1 * wB1 u.1 ≠ 0 := by
          obtain ⟨_, c, hc⟩ := (isSolution_sixVertexS_iff_compose hu.1 hw.1 hv.1).mp hsol
          have h := congrArg wB1 hc
          rw [wB1_smul, smul_eq_mul, wB1_ybComposeMat] at h
          exact right_ne_zero_of_mul (h ▸ hw.2.1)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hb1w)
      have hcf_v : IsConstantField v.1 := by
        have hdu_eq : wA1 (dualMat u.1) = wA2 (dualMat u.1) := by
          rw [wA1_dualMat, wA2_dualMat, hcf_u]
        have hcf_u' : wA1 u.1 = wA2 u.1 := hcf_u
        have hdiff1 : (wA2 (dualMat v.1) - wA1 v.1) - (wA1 (dualMat v.1) - wA2 v.1) = 0 := by
          apply mul_right_cancel₀ hu.2.1
          linear_combination -hc1 - hc2'' + wB1 v.1 * hcf_u' + wB1 v.1 * hdu_eq
        have hdiff2 : (wA2 v.1 - wA2 (dualMat v.1)) - (wA1 v.1 - wA1 (dualMat v.1)) = 0 := by
          apply mul_right_cancel₀ hu.2.1
          linear_combination ha1 - ha2'' - wB1 v.1 * hcf_u' + wB1 v.1 * hdu_eq
        have hdv_eq : wA2 (dualMat v.1) = wA1 (dualMat v.1) := by
          have h2dv : 2 * (wA2 (dualMat v.1) - wA1 (dualMat v.1)) = 0 := by
            linear_combination hdiff1 - hdiff2
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2dv).resolve_left h2)
        change wA1 v.1 = wA2 v.1
        linear_combination -hdiff2 - hdv_eq
      have hdcf : deltaCF u.1 = deltaCF v.1 := by
        rw [deltaCF_def, deltaCF_def]
        field_simp [h2, hu.2.1, hv.2.1]; linear_combination ha1
      exact ⟨hcf_u, hcf_v, ⟨t, ht_u, ht_v⟩, hdcf⟩
  · rintro (⟨hff_u, hff_v, ⟨t, ht_u, ht_v⟩, hdff⟩ | ⟨hcf_u, hcf_v, ⟨t, ht_u, ht_v⟩, hdcf⟩)
    · have hb : wB1 u.1 * wB2 v.1 = wB1 v.1 * wB2 u.1 := by rw [ht_u, ht_v]; ring
      have ha1 : (wA1 u.1 - wA1 (dualMat u.1)) * wB1 v.1 =
          (wA1 v.1 - wA1 (dualMat v.1)) * wB1 u.1 := by
        rw [deltaFF_def, deltaFF_def] at hdff
        field_simp [h2, hu.2.1, hv.2.1] at hdff
        rw [hff_u.1, hff_v.1]; linear_combination hdff
      have ha2 : (wA2 u.1 - wA2 (dualMat u.1)) * wB2 v.1 =
          (wA2 v.1 - wA2 (dualMat v.1)) * wB2 u.1 := by
        rw [hff_u.1, hff_v.1] at ha1
        rw [ht_u, ht_v, hff_u.2, hff_v.2]; linear_combination -t.1 * ha1
      exact ⟨hb, ha1, ha2⟩
    · have hb : wB1 u.1 * wB2 v.1 = wB1 v.1 * wB2 u.1 := by rw [ht_u, ht_v]; ring
      have ha1 : (wA1 u.1 - wA1 (dualMat u.1)) * wB1 v.1 =
          (wA1 v.1 - wA1 (dualMat v.1)) * wB1 u.1 := by
        rw [deltaCF_def, deltaCF_def] at hdcf
        field_simp [h2, hu.2.1, hv.2.1] at hdcf; linear_combination hdcf
      have hdu_eq : wA1 (dualMat u.1) = wA2 (dualMat u.1) := by
        rw [wA1_dualMat, wA2_dualMat, hcf_u]
      have hdv_eq : wA1 (dualMat v.1) = wA2 (dualMat v.1) := by
        rw [wA1_dualMat, wA2_dualMat, hcf_v]
      have ha2 : (wA2 u.1 - wA2 (dualMat u.1)) * wB2 v.1 =
          (wA2 v.1 - wA2 (dualMat v.1)) * wB2 u.1 := by
        rw [ht_u, ht_v, ← hcf_u, ← hcf_v, ← hdu_eq, ← hdv_eq]; linear_combination t.1 * ha1
      exact ⟨hb, ha1, ha2⟩

/-- Over $\mathbb{C}$, `u = glOfWeights 1 1 1 1 2 2` and `w = glOfWeights 5 1 1 1 2 2` belong to
$S^\times(\mathbb{C})$ and satisfy all three weight equations of Proposition 2.8 (`ybgroupoid.tex`,
lines 267–269) as well as all constant-field conditions of Corollary 2.9(2) (`ybgroupoid.tex`,
line 292) for $(u, u)$, while
`¬ IsCommutativeSolution (matToEnd ℂ u.1) (matToEnd ℂ w.1) (matToEnd ℂ u.1)`, refuting the
literal printed equivalences of Proposition 2.8 and Corollary 2.9 when $[[u, w, v]] = 0$ is
omitted from the right-hand side. -/
theorem counterexample_prop28_literal_ne :
    let u : GL (Fin 4) ℂ :=
      glOfWeights 1 1 1 1 2 2 (by norm_num) (by norm_num) (by norm_num)
    let w : GL (Fin 4) ℂ :=
      glOfWeights 5 1 1 1 2 2 (by norm_num) (by norm_num) (by norm_num)
    u ∈ SixVertexSTimes ℂ ∧
      w ∈ SixVertexSTimes ℂ ∧
      (wB1 u.1 * wB2 u.1 = wB1 u.1 * wB2 u.1 ∧
        (wA1 u.1 - wA1 (dualMat u.1)) * wB1 u.1 =
          (wA1 u.1 - wA1 (dualMat u.1)) * wB1 u.1 ∧
        (wA2 u.1 - wA2 (dualMat u.1)) * wB2 u.1 =
          (wA2 u.1 - wA2 (dualMat u.1)) * wB2 u.1) ∧
      (IsConstantField u.1 ∧ (∃ t : ℂˣ, wB2 u.1 = t.1 * wB1 u.1) ∧
        deltaCF u.1 = deltaCF u.1) ∧
      ¬ IsCommutativeSolution (matToEnd ℂ u.1) (matToEnd ℂ w.1) (matToEnd ℂ u.1) := by
  dsimp only
  set u : GL (Fin 4) ℂ :=
    glOfWeights 1 1 1 1 2 2 (by norm_num) (by norm_num) (by norm_num)
  set w : GL (Fin 4) ℂ :=
    glOfWeights 5 1 1 1 2 2 (by norm_num) (by norm_num) (by norm_num)
  have hu : u ∈ SixVertexSTimes ℂ := by
    refine ⟨⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩, ?_, ?_⟩ <;> simp [u]
  have hw : w ∈ SixVertexSTimes ℂ := by
    refine ⟨⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩, ?_, ?_⟩ <;> simp [w]
  refine ⟨hu, hw, ⟨rfl, rfl, rfl⟩, ⟨?_, ⟨1, ?_⟩, rfl⟩, ?_⟩
  · simp [IsConstantField, u]
  · simp [u]
  · intro hcomm
    obtain ⟨_, c, hc⟩ := (isSolution_sixVertexS_iff_compose hu.1 hw.1 hu.1).mp hcomm.1
    have ha1 := congrArg wA1 hc
    simp only [u, w, coe_glOfWeights, wA1_smul, wA1_ybComposeMat, wA1_ofWeights,
      wB1_ofWeights, wB2_ofWeights, smul_eq_mul] at ha1
    norm_num at ha1

/-- Over $\mathbb{C}$, `u = glOfWeights 1 2 0 1 2 3`, `v = glOfWeights (12 / 5) 3 0 1 3 4`, and
`w = glOfWeights (12 / 5) 6 0 6 6 12` belong to $S(\mathbb{C}) \setminus S^\times(\mathbb{C})$,
satisfy $[[u, w, v]] = 0$ (`IsSolution`) and all three weight equations of Proposition 2.8
(`ybgroupoid.tex`, lines 267–269), yet `¬ IsCommutativeSolution` because
`IsYBComposableWeights v.1 u.1` fails on $S \setminus S^\times$. -/
theorem counterexample_prop28_fiveVertex_ne :
    let u : GL (Fin 4) ℂ :=
      glOfWeights 1 2 0 1 2 3 (by norm_num) (by norm_num) (by norm_num)
    let v : GL (Fin 4) ℂ :=
      glOfWeights (12 / 5) 3 0 1 3 4 (by norm_num) (by norm_num) (by norm_num)
    let w : GL (Fin 4) ℂ :=
      glOfWeights (12 / 5) 6 0 6 6 12 (by norm_num) (by norm_num) (by norm_num)
    u ∈ SixVertexS ℂ ∧
      v ∈ SixVertexS ℂ ∧
      w ∈ SixVertexS ℂ ∧
      IsSolution (matToEnd ℂ u.1) (matToEnd ℂ w.1) (matToEnd ℂ v.1) ∧
      (wB1 u.1 * wB2 v.1 = wB1 v.1 * wB2 u.1 ∧
        (wA1 u.1 - wA1 (dualMat u.1)) * wB1 v.1 =
          (wA1 v.1 - wA1 (dualMat v.1)) * wB1 u.1 ∧
        (wA2 u.1 - wA2 (dualMat u.1)) * wB2 v.1 =
          (wA2 v.1 - wA2 (dualMat v.1)) * wB2 u.1) ∧
      ¬ IsCommutativeSolution (matToEnd ℂ u.1) (matToEnd ℂ w.1) (matToEnd ℂ v.1) := by
  dsimp only
  set u : GL (Fin 4) ℂ :=
    glOfWeights 1 2 0 1 2 3 (by norm_num) (by norm_num) (by norm_num)
  set v : GL (Fin 4) ℂ :=
    glOfWeights (12 / 5) 3 0 1 3 4 (by norm_num) (by norm_num) (by norm_num)
  set w : GL (Fin 4) ℂ :=
    glOfWeights (12 / 5) 6 0 6 6 12 (by norm_num) (by norm_num) (by norm_num)
  have hu : u ∈ SixVertexS ℂ := by
    refine ⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩ <;> simp [u]
  have hv : v ∈ SixVertexS ℂ := by
    refine ⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩ <;> simp [v]
  have hw : w ∈ SixVertexS ℂ := by
    refine ⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩ <;> simp [w]
  refine ⟨hu, hv, hw, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [isSolution_sixVertexS_iff_compose hu hw hv]
    refine ⟨⟨by simp [u, v], ?_⟩, 1, ?_⟩
    · simp only [u, v, coe_glOfWeights, dualMat_def, wA1_ofWeights, wA2_ofWeights,
        wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]
      norm_num
    · apply hw.1.ext ((isSixVertexMat_ybComposeMat u.1 v.1).smul (1 : ℂˣ).1) <;>
        simp [u, v, w, ybComposeMat_def, dualMat_def] <;> norm_num
  · simp [u, v]
  · simp [u, v]
  · simp only [u, v, coe_glOfWeights, dualMat_def, wA1_ofWeights, wA2_ofWeights,
      wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]
    norm_num
  · intro hcomm
    have hvu := ((isCommutativeSolution_sixVertexS_iff hu hw hv).mp hcomm).2.1.2
    simp only [u, v, coe_glOfWeights, dualMat_def, wA1_ofWeights, wA2_ofWeights,
      wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights] at hvu
    norm_num at hvu

end CommutativeSolutions

/-! ### 2. Quadric Factorizations and Maximal Commutative /
$\mathrm{GL}_2 \times \mathrm{GL}_1$ Families -/

section Parametrizations

variable {K : Type*} [Field K]

/-- Free-fermionic quadric factorization (Section 2, lines 325–331):
when $b_2 = q_1 q_2 b_1$ and $(a_1 - a_2) = (q_1 + q_2) b_1$, we have
$a_1 a_2 + b_1 b_2 = (a_1 - q_1 b_1)(a_1 - q_2 b_1)$. -/
theorem freeFermionic_quadric_factorization {a₁ a₂ b₁ b₂ q₁ q₂ : K}
    (hb : b₂ = q₁ * q₂ * b₁) (hdiff : a₁ - a₂ = (q₁ + q₂) * b₁) :
    a₁ * a₂ + b₁ * b₂ = (a₁ - q₁ * b₁) * (a₁ - q₂ * b₁) := by
  linear_combination -a₁ * hdiff + b₁ * hb

/-- Expanded free-fermionic quadric identity (Section 2, line 329):
when $a_1 a_2 + b_1 b_2 = c_1 c_2$, $b_2 = t b_1$, and $a_1 - a_2 = 2 \Delta^{\mathrm{ff}} b_1$,
we have $a_1^2 - 2 \Delta^{\mathrm{ff}} a_1 b_1 + t b_1^2 = c_1 c_2$. -/
theorem freeFermionic_quadric_expanded {a₁ a₂ b₁ b₂ c₁ c₂ dff t : K}
    (hquad : a₁ * a₂ + b₁ * b₂ = c₁ * c₂)
    (hb : b₂ = t * b₁) (hdiff : a₁ - a₂ = 2 * dff * b₁) :
    a₁ ^ 2 - 2 * dff * a₁ * b₁ + t * b₁ ^ 2 = c₁ * c₂ := by
  linear_combination hquad + a₁ * hdiff - b₁ * hb

/-- Constant-field quadric factorization (Section 2, lines 351–357):
when $b_2 = q_1 q_2 b_1$ and $(a_1 - a_1^*) = (q_1 + q_2) b_1$, we have
$a_1 a_1^* + b_1 b_2 = (a_1 - q_1 b_1)(a_1 - q_2 b_1)$. -/
theorem constantField_quadric_factorization {a₁ a₁s b₁ b₂ q₁ q₂ : K}
    (hb : b₂ = q₁ * q₂ * b₁) (hdiff : a₁ - a₁s = (q₁ + q₂) * b₁) :
    a₁ * a₁s + b₁ * b₂ = (a₁ - q₁ * b₁) * (a₁ - q₂ * b₁) := by
  linear_combination -a₁ * hdiff + b₁ * hb

/-- Expanded constant-field quadric identity (Section 2, line 355):
when $a_1 a_1^* + b_1 b_2 = c_1 c_2$, $b_2 = t b_1$, and $a_1 - a_1^* = 2 \Delta^{\mathrm{cf}} b_1$,
we have $a_1^2 - 2 \Delta^{\mathrm{cf}} a_1 b_1 + t b_1^2 = c_1 c_2$. -/
theorem constantField_quadric_expanded {a₁ a₁s b₁ b₂ c₁ c₂ dcf t : K}
    (hquad : a₁ * a₁s + b₁ * b₂ = c₁ * c₂)
    (hb : b₂ = t * b₁) (hdiff : a₁ - a₁s = 2 * dcf * b₁) :
    a₁ ^ 2 - 2 * dcf * a₁ * b₁ + t * b₁ ^ 2 = c₁ * c₂ := by
  linear_combination hquad + a₁ * hdiff - b₁ * hb

/-- Over $\mathbb{C}$, $(a_1, a_2, b_1, b_2, c_1, c_2, q_1, q_2) = (4, 1, 1, 2, 2, 3, 1, 2)$
satisfies $b_2 = q_1 q_2 b_1$, $a_1 - a_2 = (q_1 + q_2) b_1$, and $a_1 a_2 + b_1 b_2 = c_1 c_2$,
while $(a_1 - q_1 b_1)(a_1 - q_2 b_2) = 0 \neq 6 = c_1 c_2$, refuting the literal printed typo
$(a_1 - q_1 b_1)(a_1 - q_2 b_2) = c_1 c_2$ in Section 2 (`ybgroupoid.tex`, lines 330 and 356;
taking $a_1^* = 1$ also refutes the constant-field typo on line 356). -/
theorem counterexample_quadric_literal_ne :
    let a₁ : ℂ := 4
    let a₂ : ℂ := 1
    let b₁ : ℂ := 1
    let b₂ : ℂ := 2
    let c₁ : ℂ := 2
    let c₂ : ℂ := 3
    let q₁ : ℂ := 1
    let q₂ : ℂ := 2
    b₂ = q₁ * q₂ * b₁ ∧
      a₁ - a₂ = (q₁ + q₂) * b₁ ∧
      a₁ * a₂ + b₁ * b₂ = c₁ * c₂ ∧
      (a₁ - q₁ * b₁) * (a₁ - q₂ * b₂) ≠ c₁ * c₂ := by
  dsimp only; norm_num

/-- Non-commutative parametrization $\tau : \mathrm{GL}_2(K) \times K^\times \to \mathrm{Mat}_4(K)$
from Section 3 (`\label{eq:tau}`), mapping
$\left(\begin{pmatrix} a_1 & b_2 \\ -b_1 & a_2 \end{pmatrix}, c_1\right)$ to the free-fermionic
six-vertex matrix with $c_2 = (a_1 a_2 + b_1 b_2)/c_1$. -/
def tauMat (g : GL (Fin 2) K × Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  let a₁ := g.1.1 0 0
  let b₂ := g.1.1 0 1
  let b₁ := -g.1.1 1 0
  let a₂ := g.1.1 1 1
  let c₁ := g.2.1
  ofWeights a₁ a₂ b₁ b₂ c₁ ((a₁ * a₂ + b₁ * b₂) / c₁)

theorem tauMat_def (g : GL (Fin 2) K × Kˣ) :
    tauMat g =
      ofWeights (g.1.1 0 0) (g.1.1 1 1) (-g.1.1 1 0) (g.1.1 0 1) g.2.1
        ((g.1.1 0 0 * g.1.1 1 1 + (-g.1.1 1 0) * g.1.1 0 1) / g.2.1) := rfl

@[simp] theorem isSixVertexMat_tauMat (g : GL (Fin 2) K × Kˣ) :
    IsSixVertexMat (tauMat g) := isSixVertexMat_ofWeights ..
@[simp, grind =] theorem wA1_tauMat (g : GL (Fin 2) K × Kˣ) : wA1 (tauMat g) = g.1.1 0 0 := rfl
@[simp, grind =] theorem wA2_tauMat (g : GL (Fin 2) K × Kˣ) : wA2 (tauMat g) = g.1.1 1 1 := rfl
@[simp, grind =] theorem wB1_tauMat (g : GL (Fin 2) K × Kˣ) : wB1 (tauMat g) = -g.1.1 1 0 := rfl
@[simp, grind =] theorem wB2_tauMat (g : GL (Fin 2) K × Kˣ) : wB2 (tauMat g) = g.1.1 0 1 := rfl
@[simp, grind =] theorem wC1_tauMat (g : GL (Fin 2) K × Kˣ) : wC1 (tauMat g) = g.2.1 := rfl
@[simp, grind =] theorem wC2_tauMat (g : GL (Fin 2) K × Kˣ) :
    wC2 (tauMat g) = (g.1.1 0 0 * g.1.1 1 1 + (-g.1.1 1 0) * g.1.1 0 1) / g.2.1 := rfl

/-- For every $g \in \mathrm{GL}_2(K) \times K^\times$ with $a_1, a_2 \neq 0$, `tauMat g` is an
invertible free-fermionic six-vertex matrix in $S(K)$. -/
theorem tauMat_isUnit_and_freeFermionic {g : GL (Fin 2) K × Kˣ}
    (ha1 : g.1.1 0 0 ≠ 0) (ha2 : g.1.1 1 1 ≠ 0) :
    IsUnit (tauMat g) ∧ IsFreeFermionic (tauMat g) := by
  have hdet2 : g.1.1 0 0 * g.1.1 1 1 + (-g.1.1 1 0) * g.1.1 0 1 ≠ 0 := by
    have hd := Matrix.GeneralLinearGroup.det_ne_zero g.1
    rw [Matrix.det_fin_two] at hd
    convert hd using 1; ring
  have hquad : wC1 (tauMat g) * wC2 (tauMat g) - wB1 (tauMat g) * wB2 (tauMat g) =
      g.1.1 0 0 * g.1.1 1 1 := by
    simp only [wC1_tauMat, wC2_tauMat, wB1_tauMat, wB2_tauMat]
    field_simp [g.2.ne_zero]; ring
  refine ⟨?_, ?_⟩
  · rw [tauMat_def, isUnit_ofWeights_iff]
    refine ⟨ha1.isUnit, ha2.isUnit, ?_⟩
    have hq : g.2.1 * ((g.1.1 0 0 * g.1.1 1 1 + -g.1.1 1 0 * g.1.1 0 1) / g.2.1) -
        -g.1.1 1 0 * g.1.1 0 1 = g.1.1 0 0 * g.1.1 1 1 := hquad
    rw [hq]; exact (mul_ne_zero ha1 ha2).isUnit
  · rw [isFreeFermionic_iff_quadric (show wA1 (tauMat g) ≠ 0 from ha1)
      (show wA2 (tauMat g) ≠ 0 from ha2)]
    simp only [wA1_tauMat, wA2_tauMat]
    linear_combination -hquad

/-- Exact Zariski-open conditions ($a_1 \neq 0$ and $a_2 \neq 0$) under which `tauMat g` defines
a unit in $S(K)$; `ybgroupoid.tex` line 385 requires $a_1, a_2 \neq 0$ for $\tau(g) \in S$. -/
theorem tauMat_mem_sixVertexS_iff {g : GL (Fin 2) K × Kˣ} :
    (∃ u ∈ SixVertexS K, u.1 = tauMat g) ↔ g.1.1 0 0 ≠ 0 ∧ g.1.1 1 1 ≠ 0 := by
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    have ha1 := wA1_ne_zero_of_mem_sixVertexS hu
    have ha2 := wA2_ne_zero_of_mem_sixVertexS hu
    rw [hu_eq, wA1_tauMat] at ha1
    rw [hu_eq, wA2_tauMat] at ha2
    exact ⟨ha1, ha2⟩
  · rintro ⟨ha1, ha2⟩
    obtain ⟨u, hu_eq⟩ := (tauMat_isUnit_and_freeFermionic ha1 ha2).1
    have hdet2 : g.1.1 0 0 * g.1.1 1 1 + (-g.1.1 1 0) * g.1.1 0 1 ≠ 0 := by
      have hd := Matrix.GeneralLinearGroup.det_ne_zero g.1
      rw [Matrix.det_fin_two] at hd
      convert hd using 1; ring
    refine ⟨u, ⟨?_, ?_, ?_⟩, hu_eq⟩
    · change IsSixVertexMat u.1
      rw [hu_eq]
      exact isSixVertexMat_tauMat g
    · rw [hu_eq, wC1_tauMat]
      exact g.2.ne_zero
    · rw [hu_eq, wC2_tauMat]
      exact div_ne_zero hdet2 g.2.ne_zero

/-- Over $\mathbb{C}$, $g = \left(\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, 1\right) \in
\mathrm{GL}_2(\mathbb{C}) \times \mathbb{C}^\times$ satisfies `¬ IsUnit (tauMat g)` (showing that
`ybgroupoid.tex` line 385 requires $a_1, a_2 \neq 0$ for $\tau(g) \in S$). -/
theorem not_isUnit_tauMat_offDiag :
    ∃ g : GL (Fin 2) ℂ × ℂˣ,
      g.1.1 = !![0, 1; -1, 0] ∧ g.2 = 1 ∧ ¬ IsUnit (tauMat g) := by
  let g₀ : GL (Fin 2) ℂ :=
    { val := !![0, 1; -1, 0]
      inv := !![0, -1; 1, 0]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp }
  refine ⟨(g₀, 1), rfl, rfl, ?_⟩
  rw [tauMat_def, isUnit_ofWeights_iff]
  simp [g₀]

/-- Theorem 3.1: `tauMat` gives a parametrized Yang-Baxter solution on the non-commutative group
$\mathrm{GL}_2(K) \times K^\times$. -/
theorem isParametrizedSolution_tauMat :
    IsParametrizedSolution (fun g : GL (Fin 2) K × Kˣ ↦ matToEnd K (tauMat g)) := by
  intro g h
  dsimp only
  rw [tauMat_def, tauMat_def, tauMat_def, isSolution_ofWeights_iff]
  simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hc1 : g.2.1 ≠ 0 := g.2.ne_zero
  have hc2 : h.2.1 ≠ 0 := h.2.ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (field_simp [hc1, hc2]; ring)

/-- Maximal commutative constant-field parametrization $R^{\mathrm{cf}}_{q_1, q_2; \beta}$ on
$(K^\times)^3$ (Section 3, `\label{eq:rmatrices}`). -/
def rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  let z₁ := g.1.1
  let z₂ := g.2.1.1
  let w := g.2.2
  ofWeights
    (q₁ * z₁ - q₂ * z₂)
    (q₁ * z₁ - q₂ * z₂)
    (q₁ * (z₁ - z₂) * β.1)
    (q₂ * (z₁ - z₂) * (β⁻¹).1)
    (z₁ * (q₁ - q₂) * w.1)
    (z₂ * (q₁ - q₂) * (w⁻¹).1)

/-- Maximal commutative free-fermionic parametrization $R^{\mathrm{ff}}_{q_1, q_2; \beta}$ on
$(K^\times)^3$ (Section 3, `\label{eq:rmatrices}`). -/
def rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  let z₁ := g.1.1
  let z₂ := g.2.1.1
  let w := g.2.2
  ofWeights
    (q₁ * z₁ - q₂ * z₂)
    (q₁ * z₂ - q₂ * z₁)
    (q₁ * (z₁ - z₂) * β.1)
    (q₂ * (z₁ - z₂) * (β⁻¹).1)
    (z₁ * (q₁ - q₂) * w.1)
    (z₂ * (q₁ - q₂) * (w⁻¹).1)

theorem rMatCF_def (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    rMatCF q₁ q₂ β g = ofWeights (q₁ * g.1.1 - q₂ * g.2.1.1) (q₁ * g.1.1 - q₂ * g.2.1.1)
      (q₁ * (g.1.1 - g.2.1.1) * β.1) (q₂ * (g.1.1 - g.2.1.1) * (β⁻¹).1)
      (g.1.1 * (q₁ - q₂) * g.2.2.1) (g.2.1.1 * (q₁ - q₂) * (g.2.2⁻¹).1) := rfl

theorem rMatFF_def (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    rMatFF q₁ q₂ β g = ofWeights (q₁ * g.1.1 - q₂ * g.2.1.1) (q₁ * g.2.1.1 - q₂ * g.1.1)
      (q₁ * (g.1.1 - g.2.1.1) * β.1) (q₂ * (g.1.1 - g.2.1.1) * (β⁻¹).1)
      (g.1.1 * (q₁ - q₂) * g.2.2.1) (g.2.1.1 * (q₁ - q₂) * (g.2.2⁻¹).1) := rfl

@[simp] theorem isSixVertexMat_rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    IsSixVertexMat (rMatCF q₁ q₂ β g) := isSixVertexMat_ofWeights ..
@[simp] theorem isSixVertexMat_rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    IsSixVertexMat (rMatFF q₁ q₂ β g) := isSixVertexMat_ofWeights ..
@[simp, grind =] theorem wA1_rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wA1 (rMatCF q₁ q₂ β g) = q₁ * g.1.1 - q₂ * g.2.1.1 := rfl
@[simp, grind =] theorem wA2_rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wA2 (rMatCF q₁ q₂ β g) = q₁ * g.1.1 - q₂ * g.2.1.1 := rfl
@[simp, grind =] theorem wB1_rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wB1 (rMatCF q₁ q₂ β g) = q₁ * (g.1.1 - g.2.1.1) * β.1 := rfl
@[simp, grind =] theorem wB2_rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wB2 (rMatCF q₁ q₂ β g) = q₂ * (g.1.1 - g.2.1.1) * (β⁻¹).1 := rfl
@[simp, grind =] theorem wC1_rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wC1 (rMatCF q₁ q₂ β g) = g.1.1 * (q₁ - q₂) * g.2.2.1 := rfl
@[simp, grind =] theorem wC2_rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wC2 (rMatCF q₁ q₂ β g) = g.2.1.1 * (q₁ - q₂) * (g.2.2⁻¹).1 := rfl

@[simp, grind =] theorem wA1_rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wA1 (rMatFF q₁ q₂ β g) = q₁ * g.1.1 - q₂ * g.2.1.1 := rfl
@[simp, grind =] theorem wA2_rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wA2 (rMatFF q₁ q₂ β g) = q₁ * g.2.1.1 - q₂ * g.1.1 := rfl
@[simp, grind =] theorem wB1_rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wB1 (rMatFF q₁ q₂ β g) = q₁ * (g.1.1 - g.2.1.1) * β.1 := rfl
@[simp, grind =] theorem wB2_rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wB2 (rMatFF q₁ q₂ β g) = q₂ * (g.1.1 - g.2.1.1) * (β⁻¹).1 := rfl
@[simp, grind =] theorem wC1_rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wC1 (rMatFF q₁ q₂ β g) = g.1.1 * (q₁ - q₂) * g.2.2.1 := rfl
@[simp, grind =] theorem wC2_rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    wC2 (rMatFF q₁ q₂ β g) = g.2.1.1 * (q₁ - q₂) * (g.2.2⁻¹).1 := rfl

/-- Every matrix `rMatCF q₁ q₂ β g` belongs to the constant-field class. -/
theorem isConstantField_rMatCF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    IsConstantField (rMatCF q₁ q₂ β g) := rfl

/-- Every matrix `rMatFF q₁ q₂ β g` with $a_1, a_2 \neq 0$ belongs to the free-fermionic class. -/
theorem isFreeFermionic_rMatFF (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ)
    (ha1 : q₁ * g.1.1 - q₂ * g.2.1.1 ≠ 0) (ha2 : q₁ * g.2.1.1 - q₂ * g.1.1 ≠ 0) :
    IsFreeFermionic (rMatFF q₁ q₂ β g) := by
  rw [isFreeFermionic_iff_quadric (show wA1 (rMatFF q₁ q₂ β g) ≠ 0 from ha1)
    (show wA2 (rMatFF q₁ q₂ β g) ≠ 0 from ha2)]
  simp only [wA1_rMatFF, wA2_rMatFF, wB1_rMatFF, wB2_rMatFF, wC1_rMatFF, wC2_rMatFF]
  calc (q₁ * g.1.1 - q₂ * g.2.1.1) * (q₁ * g.2.1.1 - q₂ * g.1.1) +
        q₁ * (g.1.1 - g.2.1.1) * β.1 * (q₂ * (g.1.1 - g.2.1.1) * (β⁻¹).1)
      = (q₁ * g.1.1 - q₂ * g.2.1.1) * (q₁ * g.2.1.1 - q₂ * g.1.1) +
        q₁ * q₂ * (g.1.1 - g.2.1.1) ^ 2 * (β.1 * (β⁻¹).1) := by ring
    _ = g.1.1 * g.2.1.1 * (q₁ - q₂) ^ 2 * (g.2.2.1 * (g.2.2⁻¹).1) := by
        rw [Units.mul_inv, Units.mul_inv]; ring
    _ = g.1.1 * (q₁ - q₂) * g.2.2.1 * (g.2.1.1 * (q₁ - q₂) * (g.2.2⁻¹).1) := by ring

/-- When $\mathrm{char}(K) \neq 2$, $q_1 \neq 0$, $z_1 \neq z_2$, and $\beta = 1$, `rMatFF`
realizes the invariant $\Delta^{\mathrm{ff}} = (q_1 + q_2) / (2 q_1)$. -/
theorem deltaFF_rMatFF [NeZero (2 : K)] {q₁ q₂ : K} (hq1 : q₁ ≠ 0) {g : Kˣ × Kˣ × Kˣ}
    (hz : g.1.1 ≠ g.2.1.1) :
    deltaFF (rMatFF q₁ q₂ 1 g) = (q₁ + q₂) / (2 * q₁) := by
  rw [deltaFF_def, wA1_rMatFF, wA2_rMatFF, wB1_rMatFF]
  simp only [Units.val_one, mul_one]
  have hdiff : g.1.1 - g.2.1.1 ≠ 0 := sub_ne_zero.mpr hz
  field_simp [NeZero.ne (2 : K), hq1, hdiff]
  ring

private lemma rMat_det_factor (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    g.1.1 * (q₁ - q₂) * g.2.2.1 * (g.2.1.1 * (q₁ - q₂) * (g.2.2⁻¹).1) -
      q₁ * (g.1.1 - g.2.1.1) * β.1 * (q₂ * (g.1.1 - g.2.1.1) * (β⁻¹).1) =
      (q₁ * g.1.1 - q₂ * g.2.1.1) * (q₁ * g.2.1.1 - q₂ * g.1.1) := by
  calc g.1.1 * (q₁ - q₂) * g.2.2.1 * (g.2.1.1 * (q₁ - q₂) * (g.2.2⁻¹).1) -
        q₁ * (g.1.1 - g.2.1.1) * β.1 * (q₂ * (g.1.1 - g.2.1.1) * (β⁻¹).1)
      = g.1.1 * g.2.1.1 * (q₁ - q₂) ^ 2 * (g.2.2.1 * (g.2.2⁻¹).1) -
        q₁ * q₂ * (g.1.1 - g.2.1.1) ^ 2 * (β.1 * (β⁻¹).1) := by ring
    _ = (q₁ * g.1.1 - q₂ * g.2.1.1) * (q₁ * g.2.1.1 - q₂ * g.1.1) := by
        rw [Units.mul_inv, Units.mul_inv]; ring

/-- When $\mathrm{char}(K) \neq 2$, $q_1 \neq 0$, $q_1 z_1 - q_2 z_2 \neq 0$, $z_1 \neq z_2$, and
$\beta = 1$, `rMatCF` realizes the invariant $\Delta^{\mathrm{cf}} = (q_1 + q_2) / (2 q_1)$. -/
theorem deltaCF_rMatCF [NeZero (2 : K)] {q₁ q₂ : K} (hq1 : q₁ ≠ 0) {g : Kˣ × Kˣ × Kˣ}
    (ha1 : q₁ * g.1.1 - q₂ * g.2.1.1 ≠ 0) (hz : g.1.1 ≠ g.2.1.1) :
    deltaCF (rMatCF q₁ q₂ 1 g) = (q₁ + q₂) / (2 * q₁) := by
  rw [deltaCF_def, wA1_dualMat, wA1_rMatCF, wB1_rMatCF, wB2_rMatCF, wC1_rMatCF, wC2_rMatCF,
    rMat_det_factor q₁ q₂ 1 g, mul_div_cancel_left₀ _ ha1]
  simp only [Units.val_one, mul_one]
  have hdiff : g.1.1 - g.2.1.1 ≠ 0 := sub_ne_zero.mpr hz
  field_simp [NeZero.ne (2 : K), hq1, hdiff]
  ring

/-- Exact Zariski-open conditions ($q_1 \neq q_2$, $q_1 z_1 - q_2 z_2 \neq 0$, and
$q_1 z_2 - q_2 z_1 \neq 0$) under which `rMatCF q₁ q₂ β g` defines a unit in $S(K)$
(Section 3, line 411). -/
theorem rMatCF_mem_sixVertexS (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    (∃ u ∈ SixVertexS K, u.1 = rMatCF q₁ q₂ β g) ↔
      q₁ ≠ q₂ ∧ q₁ * g.1.1 - q₂ * g.2.1.1 ≠ 0 ∧ q₁ * g.2.1.1 - q₂ * g.1.1 ≠ 0 := by
  have hunit : IsUnit (rMatCF q₁ q₂ β g) ↔
      q₁ * g.1.1 - q₂ * g.2.1.1 ≠ 0 ∧ q₁ * g.2.1.1 - q₂ * g.1.1 ≠ 0 := by
    rw [rMatCF_def, isUnit_ofWeights_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
      rMat_det_factor, mul_ne_zero_iff]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1, h1, h2⟩⟩
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    have hc1 := hu.2.1
    rw [hu_eq, wC1_rMatCF] at hc1
    have hq : q₁ ≠ q₂ := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hc1))
    exact ⟨hq, hunit.mp (hu_eq ▸ u.isUnit)⟩
  · rintro ⟨hq, ha1, ha2⟩
    obtain ⟨u, hu_eq⟩ := hunit.mpr ⟨ha1, ha2⟩
    refine ⟨u, ⟨?_, ?_, ?_⟩, hu_eq⟩
    · change IsSixVertexMat u.1
      rw [hu_eq]
      exact isSixVertexMat_rMatCF q₁ q₂ β g
    · rw [hu_eq, wC1_rMatCF]
      exact mul_ne_zero (mul_ne_zero g.1.ne_zero (sub_ne_zero.mpr hq)) g.2.2.ne_zero
    · rw [hu_eq, wC2_rMatCF]
      exact mul_ne_zero (mul_ne_zero g.2.1.ne_zero (sub_ne_zero.mpr hq)) g.2.2⁻¹.ne_zero

/-- Exact Zariski-open conditions ($q_1 \neq q_2$, $q_1 z_1 - q_2 z_2 \neq 0$, and
$q_1 z_2 - q_2 z_1 \neq 0$) under which `rMatFF q₁ q₂ β g` defines a unit in $S(K)$
(Section 3, line 411). -/
theorem rMatFF_mem_sixVertexS (q₁ q₂ : K) (β : Kˣ) (g : Kˣ × Kˣ × Kˣ) :
    (∃ u ∈ SixVertexS K, u.1 = rMatFF q₁ q₂ β g) ↔
      q₁ ≠ q₂ ∧ q₁ * g.1.1 - q₂ * g.2.1.1 ≠ 0 ∧ q₁ * g.2.1.1 - q₂ * g.1.1 ≠ 0 := by
  have hunit : IsUnit (rMatFF q₁ q₂ β g) ↔
      q₁ * g.1.1 - q₂ * g.2.1.1 ≠ 0 ∧ q₁ * g.2.1.1 - q₂ * g.1.1 ≠ 0 := by
    rw [rMatFF_def, isUnit_ofWeights_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
      isUnit_iff_ne_zero, rMat_det_factor, mul_ne_zero_iff]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1, h2⟩⟩
  constructor
  · rintro ⟨u, hu, hu_eq⟩
    have hc1 := hu.2.1
    rw [hu_eq, wC1_rMatFF] at hc1
    have hq : q₁ ≠ q₂ := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hc1))
    exact ⟨hq, hunit.mp (hu_eq ▸ u.isUnit)⟩
  · rintro ⟨hq, ha1, ha2⟩
    obtain ⟨u, hu_eq⟩ := hunit.mpr ⟨ha1, ha2⟩
    refine ⟨u, ⟨?_, ?_, ?_⟩, hu_eq⟩
    · change IsSixVertexMat u.1
      rw [hu_eq]
      exact isSixVertexMat_rMatFF q₁ q₂ β g
    · rw [hu_eq, wC1_rMatFF]
      exact mul_ne_zero (mul_ne_zero g.1.ne_zero (sub_ne_zero.mpr hq)) g.2.2.ne_zero
    · rw [hu_eq, wC2_rMatFF]
      exact mul_ne_zero (mul_ne_zero g.2.1.ne_zero (sub_ne_zero.mpr hq)) g.2.2⁻¹.ne_zero

/-- Proposition 3.2 (constant-field family): `rMatCF q₁ q₂ β` is a parametrized Yang-Baxter
solution on $(K^\times)^3$ for all $q_1, q_2 \in K$ and $\beta \in K^\times$. -/
theorem isParametrizedSolution_rMatCF (q₁ q₂ : K) (β : Kˣ) :
    IsParametrizedSolution (fun g : Kˣ × Kˣ × Kˣ ↦ matToEnd K (rMatCF q₁ q₂ β g)) := by
  intro g h
  dsimp only
  rw [rMatCF_def, rMatCF_def, rMatCF_def, isSolution_ofWeights_iff]
  simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_inv]
  have hβ' : (β⁻¹).1 = β.1⁻¹ := (inv_eq_of_mul_eq_one_right β.mul_inv).symm
  have hw1' : (g.2.2⁻¹).1 = g.2.2.1⁻¹ := (inv_eq_of_mul_eq_one_right g.2.2.mul_inv).symm
  have hw2' : (h.2.2⁻¹).1 = h.2.2.1⁻¹ := (inv_eq_of_mul_eq_one_right h.2.2.mul_inv).symm
  simp only [hβ', hw1', hw2']
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (field_simp [β.ne_zero, g.2.2.ne_zero, h.2.2.ne_zero]; ring)

/-- Proposition 3.2 (free-fermionic family): `rMatFF q₁ q₂ β` is a parametrized Yang-Baxter
solution on $(K^\times)^3$ for all $q_1, q_2 \in K$ and $\beta \in K^\times$. -/
theorem isParametrizedSolution_rMatFF (q₁ q₂ : K) (β : Kˣ) :
    IsParametrizedSolution (fun g : Kˣ × Kˣ × Kˣ ↦ matToEnd K (rMatFF q₁ q₂ β g)) := by
  intro g h
  dsimp only
  rw [rMatFF_def, rMatFF_def, rMatFF_def, isSolution_ofWeights_iff]
  simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_inv]
  have hβ' : (β⁻¹).1 = β.1⁻¹ := (inv_eq_of_mul_eq_one_right β.mul_inv).symm
  have hw1' : (g.2.2⁻¹).1 = g.2.2.1⁻¹ := (inv_eq_of_mul_eq_one_right g.2.2.mul_inv).symm
  have hw2' : (h.2.2⁻¹).1 = h.2.2.1⁻¹ := (inv_eq_of_mul_eq_one_right h.2.2.mul_inv).symm
  simp only [hβ', hw1', hw2']
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (field_simp [β.ne_zero, g.2.2.ne_zero, h.2.2.ne_zero]; ring)

/-- Proposition 3.2 (constant-field commutativity): because $(K^\times)^3$ is commutative,
`rMatCF q₁ q₂ β` yields a commutative Yang-Baxter solution for all $g, h \in (K^\times)^3$. -/
theorem isCommutativeSolution_rMatCF (q₁ q₂ : K) (β : Kˣ) (g h : Kˣ × Kˣ × Kˣ) :
    IsCommutativeSolution (matToEnd K (rMatCF q₁ q₂ β g))
      (matToEnd K (rMatCF q₁ q₂ β (g * h))) (matToEnd K (rMatCF q₁ q₂ β h)) :=
  ⟨isParametrizedSolution_rMatCF q₁ q₂ β g h,
    by rw [mul_comm g h]; exact isParametrizedSolution_rMatCF q₁ q₂ β h g⟩

/-- Proposition 3.2 (free-fermionic commutativity): because $(K^\times)^3$ is commutative,
`rMatFF q₁ q₂ β` yields a commutative Yang-Baxter solution for all $g, h \in (K^\times)^3$. -/
theorem isCommutativeSolution_rMatFF (q₁ q₂ : K) (β : Kˣ) (g h : Kˣ × Kˣ × Kˣ) :
    IsCommutativeSolution (matToEnd K (rMatFF q₁ q₂ β g))
      (matToEnd K (rMatFF q₁ q₂ β (g * h))) (matToEnd K (rMatFF q₁ q₂ β h)) :=
  ⟨isParametrizedSolution_rMatFF q₁ q₂ β g h,
    by rw [mul_comm g h]; exact isParametrizedSolution_rMatFF q₁ q₂ β h g⟩

/-- Non-vacuity witness over $\mathbb{C}$: `tauMat (1, 1)` yields a unit in $S(\mathbb{C})$. -/
theorem tauMat_one_mem_sixVertexS :
    ∃ u ∈ SixVertexS ℂ, u.1 = tauMat ((1, 1) : GL (Fin 2) ℂ × ℂˣ) :=
  tauMat_mem_sixVertexS_iff.mpr ⟨by simp, by simp⟩

/-- Non-vacuity witness over $\mathbb{C}$: `rMatCF 2 1 1 (2, 3, 1)` yields a unit in
$S^\times(\mathbb{C})$. -/
theorem rMatCF_witness_mem_sixVertexSTimes :
    ∃ g : ℂˣ × ℂˣ × ℂˣ, g.1.1 = 2 ∧ g.2.1.1 = 3 ∧ g.2.2 = 1 ∧
      ∃ u ∈ SixVertexSTimes ℂ, u.1 = rMatCF (2 : ℂ) 1 1 g := by
  let g : ℂˣ × ℂˣ × ℂˣ := (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), 1)
  obtain ⟨u, hu, hu_eq⟩ := (rMatCF_mem_sixVertexS (2 : ℂ) 1 1 g).mpr
    ⟨by norm_num, by simp [g]; norm_num, by simp [g]; norm_num⟩
  refine ⟨g, rfl, rfl, rfl, u, ⟨hu, ?_, ?_⟩, hu_eq⟩ <;>
    · rw [hu_eq]; simp [g]; norm_num

/-- Non-vacuity witness over $\mathbb{C}$: `rMatFF 2 1 1 (2, 3, 1)` yields a unit in
$S^\times(\mathbb{C})$. -/
theorem rMatFF_witness_mem_sixVertexSTimes :
    ∃ g : ℂˣ × ℂˣ × ℂˣ, g.1.1 = 2 ∧ g.2.1.1 = 3 ∧ g.2.2 = 1 ∧
      ∃ u ∈ SixVertexSTimes ℂ, u.1 = rMatFF (2 : ℂ) 1 1 g := by
  let g : ℂˣ × ℂˣ × ℂˣ := (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), 1)
  obtain ⟨u, hu, hu_eq⟩ := (rMatFF_mem_sixVertexS (2 : ℂ) 1 1 g).mpr
    ⟨by norm_num, by simp [g]; norm_num, by simp [g]; norm_num⟩
  refine ⟨g, rfl, rfl, rfl, u, ⟨hu, ?_, ?_⟩, hu_eq⟩ <;>
    · rw [hu_eq]; simp [g]; norm_num

end Parametrizations

end Papers.arxiv_2210_14883.SixVertex
