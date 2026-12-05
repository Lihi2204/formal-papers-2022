module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iliyas Noman, Yuan Yao, "Spectral
   conditions for spherical 2-distance sets", arXiv:2211.12582,
   https://arxiv.org/abs/2211.12582, DOI: https://doi.org/10.1016/j.disc.2025.114795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12582.Defs
public import Papers.arxiv_2211_12582.Representability
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Second Eigenvalue Characterization and Spectral Conditions

Formalizes Section 4 (`secondeigen`) of Noman and Yao, *Spectral Conditions for Spherical
Two-Distance Sets* (`arXiv:2211.12582`): Proposition 4.1 rewriting spherical representability
conditions `(1)`–`(4)` in terms of `Cond1Bar`–`Cond4Bar` on $\overline{B_G}(k)$, Courant–Fischer
and Perron–Frobenius bounds for $\lambda_2(G)$, Lemma 4.2 identifying
$\frac{1}{k^2 - 1} = \lambda_2$ under `Cond1Bar` + `Cond2Bar` + `Cond3Bar`, an explicit
counterexample on $K_4 \sqcup K_3 \sqcup K_2 \sqcup K_2$ showing `Cond1Bar` cannot be dropped
from Lemma 4.2, Corollary 4.3 showing $k = \sqrt{1/\lambda_2(G) + 1}$ and $\lambda_2(G) > 0$,
Lemma 4.4 (existence of a $\lambda_2$-eigenvector in $\mathbf{1}^\perp$), Corollary 4.5
(orthogonal eigenspace structure and excluded multiplicity), Lemma 4.6 (`Cond1Bar` implies
`Cond2Bar`, `Cond3Bar`, and under $\lambda_2 > 0$ condition `(3')`, plus a `cycleGraph 4`
counterexample showing `(3')` requires $\lambda_2 > 0$), and the $k$-free Section 4 summary
characterization.

## Main declarations

* `Papers.«arxiv-2211.12582».secondEigenvalue_le_of_cond1Bar`: Courant–Fischer upper bound
  $\lambda_2(G) \le m$ from `Cond1Bar (m • I - A_G)`.
* `Papers.«arxiv-2211.12582».exists_nonneg_unit_eigenvector_firstEigenvalue`: Perron–Frobenius
  unit nonnegative eigenvector for $\lambda_1(G)$.
* `Papers.«arxiv-2211.12582».isSphericallyRepresentableWithRatio_iff_condBar`: Proposition 4.1
  (`\label{prop:newconds}`) characterizing spherical representability with ratio `k` via
  `Cond1Bar`–`Cond4Bar` on $\overline{B_G}(k)$.
* `Papers.«arxiv-2211.12582»`
  `.shiftedMatrixBBar_eq_spectralMatrixBBar_of_cond1Bar_cond2Bar_cond3Bar`: Lemma 4.2
  (`\label{lbd2}`).
* `Papers.«arxiv-2211.12582».exists_cond2Bar_cond3Bar_not_distMatrixB_eq`: explicit counterexample
  showing Lemma 4.2 fails without `Cond1Bar`.
* `Papers.«arxiv-2211.12582».distanceRatio_eq_of_isSphericallyRepresentableWithRatio`,
  `Papers.«arxiv-2211.12582».distanceRatio_eq_of_isSphericallyRepresentable`: Corollary 4.3
  showing $\lambda_2(G) > 0$ and $k = \sqrt{1/\lambda_2(G) + 1}$.
* `Papers.«arxiv-2211.12582».exists_eigenvector_secondEigenvalue_mem_onesOrth`,
  `Papers.«arxiv-2211.12582».exists_eigenvector_secondEigenvalue_mem_onesOrth_of_shifted`:
  Lemma 4.4 (`\label{v2}`).
* `Papers.«arxiv-2211.12582».mem_onesOrthSubmodule_of_eigenvector_secondEigenvalue`,
  `Papers.«arxiv-2211.12582».exists_orthonormalBasis_eigenspace_secondEigenvalue`,
  `Papers.«arxiv-2211.12582».finrank_eigenspace_secondEigenvalue_inter_onesOrth`:
  Corollary 4.5 (`\label{cor2}`).
* `Papers.«arxiv-2211.12582».cond2Bar_and_cond3Bar_of_cond1Bar`,
  `Papers.«arxiv-2211.12582».cond3Prime_of_cond1Bar`,
  `Papers.«arxiv-2211.12582».exists_cond1Bar_not_cond3Prime`: Lemma 4.6 (`\label{1l}`) and
  counterexample showing `(3')` fails without `0 < λ₂(G)`.
* `Papers.«arxiv-2211.12582».isSphericallyRepresentable_iff_cond1Bar_cond4Bar`: Section 4
  $k$-free summary characterization via `0 < λ₂(G)`, `Cond1Bar`, and `Cond4Bar` on
  `spectralMatrixBBar G`.

## Source correspondence

* `paper.tex`, Section `secondeigen` (L162–245): Proposition 4.1 (`\label{prop:newconds}`),
  Lemma 4.2 (`\label{lbd2}`), Corollary 4.3, $k$-free reduction (L207), Lemma 4.4
  (`\label{v2}`), Corollary 4.5 (`\label{cor2}`), and Lemma 4.6 (`\label{1l}`).

-/

namespace Papers.arxiv_2211_12582

open Matrix SimpleGraph
open scoped BigOperators

public section

/-! ### Section 1: Courant–Fischer and Perron–Frobenius Helpers for `λ₁` and `λ₂` -/

section Helpers

private lemma finrank_onesOrthSubmodule (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℝ (onesOrthSubmodule V) = Fintype.card V - 1 := by
  classical
  let f : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ v : V, w v
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [Finset.mul_sum] }
  have hker : LinearMap.ker f = onesOrthSubmodule V := by
    ext w
    rw [LinearMap.mem_ker, mem_onesOrthSubmodule_iff]
    rfl
  have hsurj : Function.Surjective f := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro r
    refine ⟨Pi.single v₀ r, ?_⟩
    simp [f]
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_pi, hker] at hdim
  omega

private lemma dotProduct_self_pos {V : Type*} [Fintype V] {x : V → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx

private lemma toEuclideanLin_adjEigenvec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    let hT := isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
    G.adjMatrix ℝ *ᵥ ((hT.eigenvectorBasis finrank_euclideanSpace i).ofLp) =
      G.adjEigenvalues i • ((hT.eigenvectorBasis finrank_euclideanSpace i).ofLp) := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hbi := hT.apply_eigenvectorBasis finrank_euclideanSpace i
  have hlam : hT.eigenvalues finrank_euclideanSpace i = G.adjEigenvalues i := by
    rw [G.adjEigenvalues_def]
    rfl
  rw [hlam] at hbi
  change WithLp.toLp 2 (G.adjMatrix ℝ *ᵥ (hT.eigenvectorBasis finrank_euclideanSpace i).ofLp) =
      G.adjEigenvalues i • hT.eigenvectorBasis finrank_euclideanSpace i at hbi
  ext v
  exact congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp v) hbi

private lemma dotProduct_self_adjEigenvec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    let hT := isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
    ((hT.eigenvectorBasis finrank_euclideanSpace i).ofLp) ⬝ᵥ
      ((hT.eigenvectorBasis finrank_euclideanSpace i).ofLp) = 1 := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hn := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 i
  rw [EuclideanSpace.norm_eq] at hn
  have hsq := congrArg (· ^ 2) hn
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
  simpa [dotProduct, sq] using hsq

/-- Courant–Fischer upper bound: if `m • I - A_G` satisfies `Cond1Bar`, then `λ₂(G) ≤ m`. -/
theorem secondEigenvalue_le_of_cond1Bar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) {m : ℝ}
    (h1 : Cond1Bar (m • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)) :
    secondEigenvalue G hV ≤ m := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let hA := G.isHermitian_adjMatrix_real
  let j : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  have hj_rev : j.rev = ⟨1, hV⟩ := by
    ext
    simp [j]
    omega
  have hlam : secondEigenvalue G hV = hA.eigenvaluesInc j := by
    rw [secondEigenvalue_def, G.adjEigenvalues_def, IsHermitian.eigenvaluesInc_def, hj_rev]
  have hcf := hA.eigenvaluesInc_eq_minMaxFunctional j
  have hdim : Module.finrank ℝ (onesOrthSubmodule V) = j.1 + 1 := by
    rw [finrank_onesOrthSubmodule]
    simp only [j]
    omega
  have hray_bdd : BddBelow {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = j.1 + 1 ∧
        subspaceSupNonZero (rayleighQuotient (G.adjMatrix ℝ)) F = r} := by
    obtain ⟨c, hc⟩ := hA.bddBelow_rayleighQuotient ⊤
    refine ⟨c, fun _ ⟨F, hF, hr⟩ ↦ hr ▸ ?_⟩
    have hne : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF; omega
    obtain ⟨x, hxF, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hle : c ≤ rayleighQuotient (G.adjMatrix ℝ) x := hc ⟨x, trivial, hx0, rfl⟩
    have hbdd : BddAbove {r : ℝ | ∃ y ∈ F, y ≠ 0 ∧ rayleighQuotient (G.adjMatrix ℝ) y = r} :=
      hA.bddAbove_rayleighQuotient F
    exact hle.trans (le_csSup hbdd ⟨x, hxF, hx0, rfl⟩)
  have hsup_le : subspaceSupNonZero (rayleighQuotient (G.adjMatrix ℝ))
      (onesOrthSubmodule V) ≤ m := by
    have hne : onesOrthSubmodule V ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim
      omega
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [subspaceSupNonZero_def]
    refine csSup_le ⟨_, x₀, hx₀, hx₀_ne, rfl⟩ fun _ ⟨x, hx, hx0, hr⟩ ↦ ?_
    rw [← hr]
    refine rayleighQuotient_le_of_le_smul hx0 ?_
    have h1x := (cond1Bar_def _).mp h1 x hx
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, sub_nonneg] at h1x
    exact h1x
  rw [hlam, hcf, minMaxFunctional_def]
  exact (csInf_le hray_bdd ⟨onesOrthSubmodule V, hdim, rfl⟩).trans hsup_le

/-- Perron–Frobenius existence of a nonnegative unit eigenvector for `λ₁(G)`. -/
theorem exists_nonneg_unit_eigenvector_firstEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 1 ≤ Fintype.card V) :
    ∃ v₁ : V → ℝ, (∀ i, 0 ≤ v₁ i) ∧ v₁ ⬝ᵥ v₁ = 1 ∧
      G.adjMatrix ℝ *ᵥ v₁ = firstEigenvalue G hV • v₁ := by
  have : Nonempty V := Fintype.card_pos_iff.mp hV
  obtain ⟨v₁, hv₁_nn, hv₁_unit, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, ← firstEigenvalue_def G hV] at heig
  exact ⟨v₁, hv₁_nn, hv₁_unit, heig⟩

/-- Any vector achieving `x ⬝ᵥ (A_G *ᵥ x) = λ₁(G) * (x ⬝ᵥ x)` is a `λ₁(G)`-eigenvector. -/
theorem mulVec_eq_firstEigenvalue_smul_of_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 1 ≤ Fintype.card V) {x : V → ℝ}
    (hx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = firstEigenvalue G hV * (x ⬝ᵥ x)) :
    G.adjMatrix ℝ *ᵥ x = firstEigenvalue G hV • x := by
  have : Nonempty V := Fintype.card_pos_iff.mp hV
  have hsymm := G.isSymm_adjMatrix (α := ℝ)
  have hmax : hsymm.maxEigenvalue = firstEigenvalue G hV := by
    rw [hsymm.maxEigenvalue_eq_eigenvalues₀_zero, firstEigenvalue_def, G.adjEigenvalues_def]
  rw [← hmax] at hx ⊢
  exact hsymm.mulVec_eq_maxEigenvalue_smul_of_dotProduct hx

/-- When `λ₂(G) < λ₁(G)`, the `λ₁(G)`-eigenspace of `A_G` has dimension `1`. -/
theorem finrank_eigenspace_firstEigenvalue_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (hlt : secondEigenvalue G hV < firstEigenvalue G (by omega)) :
    Module.finrank ℝ
        (Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (firstEigenvalue G (by omega))) =
      1 := by
  rw [← eigenvalueMultiplicity_eq_finrank_eigenspace G.isHermitian_adjMatrix_real,
    eigenvalueMultiplicity_def, ← G.adjEigenvalues_def]
  have hcard : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.adjEigenvalues i = firstEigenvalue G (by omega)) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      have hi1 : (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ i := by
        rw [Fin.le_def]
        have h0 : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        change 1 ≤ i.1
        omega
      have hle : G.adjEigenvalues i ≤ secondEigenvalue G hV := by
        rw [secondEigenvalue_def]
        exact G.adjEigenvalues_antitone hi1
      linarith
    · intro hi
      subst hi
      exact (firstEigenvalue_def G (by omega)).symm
  rw [hcard, Finset.card_singleton]

/-- When `λ₂(G) < λ₁(G)`, any `λ₁(G)`-eigenvector `x` is a scalar multiple of any nonzero
`λ₁(G)`-eigenvector `v₁`. -/
theorem exists_smul_eq_of_mulVec_eq_firstEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (hlt : secondEigenvalue G hV < firstEigenvalue G (by omega))
    {v₁ x : V → ℝ} (hv₁_ne : v₁ ≠ 0)
    (hv₁ : G.adjMatrix ℝ *ᵥ v₁ = firstEigenvalue G (by omega) • v₁)
    (hx : G.adjMatrix ℝ *ᵥ x = firstEigenvalue G (by omega) • x) :
    ∃ c : ℝ, x = c • v₁ := by
  let E₁ := Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (firstEigenvalue G (by omega))
  have hdim : Module.finrank ℝ E₁ = 1 :=
    finrank_eigenspace_firstEigenvalue_eq_one G hV hlt
  let ev₁ : E₁ := ⟨WithLp.toLp 2 v₁, by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    exact congrFun hv₁ i⟩
  let ex : E₁ := ⟨WithLp.toLp 2 x, by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    exact congrFun hx i⟩
  have hev₁_ne : ev₁ ≠ 0 := by
    intro h0
    apply hv₁_ne
    ext i
    have := congrArg (fun z : E₁ ↦ z.1.ofLp i) h0
    simpa [ev₁] using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ev₁ hev₁_ne).mp hdim ex
  refine ⟨c, ?_⟩
  ext i
  have := congrArg (fun z : E₁ ↦ z.1.ofLp i) hc
  simpa [ev₁, ex] using this.symm

/-- When `λ₂(G) < λ₁(G)`, every nonzero `x ∈ 1⊥` satisfies
`x ⬝ᵥ (A_G *ᵥ x) < λ₁(G) * (x ⬝ᵥ x)`. -/
theorem dotProduct_adjMatrix_mulVec_lt_firstEigenvalue_of_mem_onesOrth
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hlt : secondEigenvalue G hV < firstEigenvalue G (by omega))
    {x : V → ℝ} (hx_mem : x ∈ onesOrthSubmodule V) (hx0 : x ≠ 0) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) < firstEigenvalue G (by omega) * (x ⬝ᵥ x) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ firstEigenvalue G (by omega) * (x ⬝ᵥ x) := by
    rw [firstEigenvalue_def, ← G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G.adjSpectralRadius_dotProduct_mulVec_le x
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmul := mulVec_eq_firstEigenvalue_smul_of_dotProduct G (by omega) heq
  obtain ⟨v₁, hv₁_nn, hv₁_unit, hv₁_eig⟩ :=
    exists_nonneg_unit_eigenvector_firstEigenvalue G (by omega)
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by simp [h0] at hv₁_unit
  obtain ⟨c, rfl⟩ :=
    exists_smul_eq_of_mulVec_eq_firstEigenvalue G hV hlt hv₁_ne hv₁_eig hmul
  have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
  have hsum0 : ∑ i : V, (c • v₁) i = 0 := (mem_onesOrthSubmodule_iff _).mp hx_mem
  have hv₁_sum0 : ∑ i : V, v₁ i = 0 := by
    have hmul_sum : c * ∑ i : V, v₁ i = 0 := by
      simpa [Finset.mul_sum] using hsum0
    exact (mul_eq_zero.mp hmul_sum).resolve_left hc0
  have hv₁_zero : ∀ i ∈ (Finset.univ : Finset V), v₁ i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hv₁_nn i).mp hv₁_sum0
  have hv₁_all0 : v₁ = 0 := funext fun i ↦ hv₁_zero i (Finset.mem_univ i)
  exact hv₁_ne hv₁_all0

end Helpers

/-! ### Section 2: Lemma 4.2 (Repaired) and Counterexample without `Cond1Bar` -/

section Lemma42

/-- Shifted-matrix spectral identification: if `k > 1` and `shiftedMatrixBBar G k` satisfies
`Cond1Bar`, `Cond2Bar`, and `Cond3Bar`, then `1 / (k^2 - 1) = λ₂(G) > 0`,
`shiftedMatrixBBar G k = spectralMatrixBBar G`, and `B_G(k) = I - (1 / λ₂(G)) • A_G - J`. -/
theorem shiftedMatrixBBar_eq_spectralMatrixBBar_of_cond1Bar_cond2Bar_cond3Bar
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) {k : ℝ} (hk : 1 < k)
    (h1 : Cond1Bar (shiftedMatrixBBar G k)) (h2 : Cond2Bar (shiftedMatrixBBar G k))
    (h3 : Cond3Bar (shiftedMatrixBBar G k)) :
    1 / (k ^ 2 - 1) = secondEigenvalue G hV ∧ 0 < secondEigenvalue G hV ∧
      shiftedMatrixBBar G k = spectralMatrixBBar G hV ∧
      distMatrixB G k =
        (1 : Matrix V V ℝ) - (1 / secondEigenvalue G hV) • G.adjMatrix ℝ - allOnesMatrix V := by
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  have hk_ne : k ^ 2 - 1 ≠ 0 := hk2.ne'
  have hshift := shiftedMatrixBBar_eq_sub_adjMatrix G hk_ne
  let m : ℝ := 1 / (k ^ 2 - 1)
  have hm_pos : 0 < m := div_pos zero_lt_one hk2
  have h1' : Cond1Bar (m • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) := by rwa [← hshift]
  have hlam2_le : secondEigenvalue G hV ≤ m := secondEigenvalue_le_of_cond1Bar G hV h1'
  have hdet0 : (m • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det = 0 := by
    rw [← hshift]
    exact (cond3Bar_def _).mp h3
  have hchar : ((G.adjMatrix ℝ).charpoly).eval m = 0 := by
    have hscal : Matrix.scalar V m = m • (1 : Matrix V V ℝ) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [Matrix.eval_charpoly, hscal]
    exact hdet0
  rw [G.charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod] at hchar
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hchar
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  have hm_le_lam2 : m ≤ secondEigenvalue G hV := by
    rcases eq_or_lt_of_le (secondEigenvalue_le_firstEigenvalue G hV) with heq | hlt
    · have hi0 : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ i := Fin.zero_le i
      have hle1 : m ≤ firstEigenvalue G (by omega) := by
        rw [hi, firstEigenvalue_def]
        exact G.adjEigenvalues_antitone hi0
      linarith
    · rcases (cond2Bar_def _).mp h2 with ⟨x₁, hx₁_mem, hx₁_ne, γ, hmul⟩
      rw [hshift] at hmul
      have hdot0 : x₁ ⬝ᵥ ((m • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x₁) = 0 := by
        rw [hmul, dotProduct_smul, dotProduct_onesVec_of_mem_onesOrthSubmodule hx₁_mem, smul_zero]
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, sub_eq_zero, dotProduct_smul,
        smul_eq_mul] at hdot0
      have hlt1 :=
        dotProduct_adjMatrix_mulVec_lt_firstEigenvalue_of_mem_onesOrth G hV hlt hx₁_mem hx₁_ne
      have hx₁_pos : 0 < x₁ ⬝ᵥ x₁ := dotProduct_self_pos hx₁_ne
      have hm_lt1 : m < firstEigenvalue G (by omega) := by nlinarith
      have hi_ne0 : i ≠ ⟨0, by omega⟩ := by
        intro hi0
        rw [hi0, ← firstEigenvalue_def] at hi
        linarith
      have hi1 : (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ i := by
        rw [Fin.le_def]
        have h0 : i.1 ≠ 0 := fun h0 ↦ hi_ne0 (Fin.ext h0)
        change 1 ≤ i.1
        omega
      rw [hi, secondEigenvalue_def]
      exact G.adjEigenvalues_antitone hi1
  have hm_eq : m = secondEigenvalue G hV := le_antisymm hm_le_lam2 hlam2_le
  have hpos : 0 < secondEigenvalue G hV := hm_eq ▸ hm_pos
  have hbar : shiftedMatrixBBar G k = spectralMatrixBBar G hV := by
    rw [hshift, spectralMatrixBBar_def]
    change m • (1 : Matrix V V ℝ) - G.adjMatrix ℝ =
      secondEigenvalue G hV • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
    rw [hm_eq]
  have hk_eq : k ^ 2 - 1 = 1 / secondEigenvalue G hV := by
    have : 1 / m = k ^ 2 - 1 := one_div_one_div (k ^ 2 - 1)
    rw [hm_eq] at this
    exact this.symm
  have hdist : distMatrixB G k =
      (1 : Matrix V V ℝ) - (1 / secondEigenvalue G hV) • G.adjMatrix ℝ - allOnesMatrix V := by
    rw [distMatrixB_eq, hk_eq, sub_right_comm]
  exact ⟨hm_eq, hpos, hbar, hdist⟩

private def ceBlock (i : Fin 11) : Fin 4 :=
  if i.1 < 4 then 0 else if i.1 < 7 then 1 else if i.1 < 9 then 2 else 3

private def ceGraph : SimpleGraph (Fin 11) where
  Adj i j := i ≠ j ∧ ceBlock i = ceBlock j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel ceGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ ceBlock i = ceBlock j))

private def ceWInt : Fin 11 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1]

private def ceAdjInt (i j : Fin 11) : ℤ := if ceGraph.Adj i j then 1 else 0

private lemma ceW_sum_zero : ∑ i : Fin 11, (ceWInt i : ℝ) = 0 := by
  have hz : ∑ i : Fin 11, ceWInt i = 0 := by decide
  exact_mod_cast hz

private lemma ceGraph_mulVec_ceW :
    ceGraph.adjMatrix ℝ *ᵥ (fun i ↦ (ceWInt i : ℝ)) = fun i ↦ (ceWInt i : ℝ) := by
  have hz : ∀ i : Fin 11, ∑ j : Fin 11, ceAdjInt i j * ceWInt j = ceWInt i := by decide
  ext i
  have hiz := congrArg (Int.cast (R := ℝ)) (hz i)
  push_cast [ceAdjInt] at hiz
  simpa [Matrix.mulVec, dotProduct, adjMatrix_apply] using hiz

private lemma ceSpan_rayleigh_ge_two {x : Fin 11 → ℝ}
    (hx_mem : x ∈ Submodule.span ℝ
      ({fun i : Fin 11 ↦ if i.1 < 4 then (1 : ℝ) else 0,
        fun i : Fin 11 ↦ if 4 ≤ i.1 ∧ i.1 < 7 then (1 : ℝ) else 0} : Set (Fin 11 → ℝ))) :
    2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (ceGraph.adjMatrix ℝ *ᵥ x) := by
  let u₁ : Fin 11 → ℝ := fun i ↦ if i.1 < 4 then 1 else 0
  let u₂ : Fin 11 → ℝ := fun i ↦ if 4 ≤ i.1 ∧ i.1 < 7 then 1 else 0
  have hx' : x ∈ Submodule.span ℝ ({u₁, u₂} : Set (Fin 11 → ℝ)) := hx_mem
  rw [Submodule.mem_span_pair] at hx'
  rcases hx' with ⟨a, b, rfl⟩
  have hu₁_eig : ceGraph.adjMatrix ℝ *ᵥ u₁ = (3 : ℝ) • u₁ := by
    have hz : ∀ i : Fin 11,
        ∑ j : Fin 11, ceAdjInt i j * (if j.1 < 4 then (1 : ℤ) else 0) =
          3 * (if i.1 < 4 then (1 : ℤ) else 0) := by decide
    ext i
    have hiz := congrArg (Int.cast (R := ℝ)) (hz i)
    push_cast [ceAdjInt] at hiz
    simpa [Matrix.mulVec, dotProduct, adjMatrix_apply, u₁] using hiz
  have hu₂_eig : ceGraph.adjMatrix ℝ *ᵥ u₂ = (2 : ℝ) • u₂ := by
    have hz : ∀ i : Fin 11,
        ∑ j : Fin 11, ceAdjInt i j * (if 4 ≤ j.1 ∧ j.1 < 7 then (1 : ℤ) else 0) =
          2 * (if 4 ≤ i.1 ∧ i.1 < 7 then (1 : ℤ) else 0) := by decide
    ext i
    have hiz := congrArg (Int.cast (R := ℝ)) (hz i)
    push_cast [ceAdjInt] at hiz
    simpa [Matrix.mulVec, dotProduct, adjMatrix_apply, u₂] using hiz
  have hu₁_norm : u₁ ⬝ᵥ u₁ = 4 := by
    have hz : ∑ i : Fin 11, (if i.1 < 4 then (1 : ℤ) else 0) *
        (if i.1 < 4 then (1 : ℤ) else 0) = 4 := by decide
    have hiz := congrArg (Int.cast (R := ℝ)) hz
    push_cast at hiz
    simpa [dotProduct, u₁] using hiz
  have hu₂_norm : u₂ ⬝ᵥ u₂ = 3 := by
    have hz : ∑ i : Fin 11, (if 4 ≤ i.1 ∧ i.1 < 7 then (1 : ℤ) else 0) *
        (if 4 ≤ i.1 ∧ i.1 < 7 then (1 : ℤ) else 0) = 3 := by decide
    have hiz := congrArg (Int.cast (R := ℝ)) hz
    push_cast at hiz
    simpa [dotProduct, u₂] using hiz
  have hu₁₂_orth : u₁ ⬝ᵥ u₂ = 0 := by
    have hz : ∑ i : Fin 11, (if i.1 < 4 then (1 : ℤ) else 0) *
        (if 4 ≤ i.1 ∧ i.1 < 7 then (1 : ℤ) else 0) = 0 := by decide
    have hiz := congrArg (Int.cast (R := ℝ)) hz
    push_cast at hiz
    simpa [dotProduct, u₁, u₂] using hiz
  have hu₂₁_orth : u₂ ⬝ᵥ u₁ = 0 := by rw [dotProduct_comm, hu₁₂_orth]
  have hquad_lhs : (a • u₁ + b • u₂) ⬝ᵥ (a • u₁ + b • u₂) = 4 * a ^ 2 + 3 * b ^ 2 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu₁_norm, hu₂_norm, hu₁₂_orth, hu₂₁_orth]
    ring
  have hquad_rhs : (a • u₁ + b • u₂) ⬝ᵥ (ceGraph.adjMatrix ℝ *ᵥ (a • u₁ + b • u₂)) =
      12 * a ^ 2 + 6 * b ^ 2 := by
    simp only [mulVec_add, mulVec_smul, hu₁_eig, hu₂_eig, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hu₁_norm, hu₂_norm, hu₁₂_orth, hu₂₁_orth]
    ring
  rw [hquad_lhs, hquad_rhs]
  nlinarith [sq_nonneg a]

/-- Counterexample on `Fin 11` with $G = K_4 \sqcup K_3 \sqcup K_2 \sqcup K_2$ and $k = \sqrt{2}$:
`Cond2Bar` and `Cond3Bar` hold for $\overline{B_G}(k) = I - A_G$, yet $\lambda_2(G) \ge 2 \ne 1$, so
$B_G(k) \ne I - \frac{1}{\lambda_2(G)} A_G - J$. -/
theorem exists_cond2Bar_cond3Bar_not_distMatrixB_eq :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (hV : 2 ≤ Fintype.card V) (k : ℝ),
      1 < k ∧ Cond2Bar (shiftedMatrixBBar G k) ∧ Cond3Bar (shiftedMatrixBBar G k) ∧
      distMatrixB G k ≠
        (1 : Matrix V V ℝ) - (1 / secondEigenvalue G hV) • G.adjMatrix ℝ - allOnesMatrix V := by
  have hV : 2 ≤ Fintype.card (Fin 11) := by simp
  let k : ℝ := Real.sqrt 2
  have hk : 1 < k := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hk2 : k ^ 2 - 1 = 1 := by
    have hsq : k ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith
  have hk_ne : k ^ 2 - 1 ≠ 0 := by rw [hk2]; exact one_ne_zero
  have hshift : shiftedMatrixBBar ceGraph k = (1 : Matrix (Fin 11) (Fin 11) ℝ) -
      ceGraph.adjMatrix ℝ := by
    rw [shiftedMatrixBBar_eq_sub_adjMatrix ceGraph hk_ne, hk2, div_one, one_smul]
  let w : Fin 11 → ℝ := fun i ↦ (ceWInt i : ℝ)
  have hw_mem : w ∈ onesOrthSubmodule (Fin 11) :=
    (mem_onesOrthSubmodule_iff w).mpr ceW_sum_zero
  have hw_ne : w ≠ 0 := by
    intro h0
    have h7 := congrFun h0 7
    simp [w, ceWInt] at h7
  have hw_ker : shiftedMatrixBBar ceGraph k *ᵥ w = 0 := by
    rw [hshift, sub_mulVec, one_mulVec, ceGraph_mulVec_ceW, sub_self]
  have h2 : Cond2Bar (shiftedMatrixBBar ceGraph k) :=
    (cond2Bar_def _).mpr ⟨w, hw_mem, hw_ne, 0, by rw [hw_ker, zero_smul]⟩
  have h3 : Cond3Bar (shiftedMatrixBBar ceGraph k) :=
    (cond3Bar_def _).mpr (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_ker⟩)
  let u₁ : Fin 11 → ℝ := fun i ↦ if i.1 < 4 then 1 else 0
  let u₂ : Fin 11 → ℝ := fun i ↦ if 4 ≤ i.1 ∧ i.1 < 7 then 1 else 0
  let F : Submodule ℝ (Fin 11 → ℝ) := Submodule.span ℝ ({u₁, u₂} : Set (Fin 11 → ℝ))
  have hli : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h4 := congrFun hg 4
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u₁, u₂] at h0 h4
    fin_cases i <;> norm_num at h0 h4 ⊢ <;> linarith
  have hF_dim : Module.finrank ℝ F = 2 := by
    have hrange : Set.range ![u₁, u₂] = {u₁, u₂} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    change Module.finrank ℝ (Submodule.span ℝ ({u₁, u₂} : Set (Fin 11 → ℝ))) = 2
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  let hA := ceGraph.isHermitian_adjMatrix_real
  let j : Fin (Fintype.card (Fin 11)) := ⟨9, by simp⟩
  have hj_rev : j.rev = ⟨1, hV⟩ := by
    ext
    simp [j]
  have hlam2_eq : secondEigenvalue ceGraph hV = hA.eigenvaluesInc j := by
    rw [secondEigenvalue_def, ceGraph.adjEigenvalues_def, IsHermitian.eigenvaluesInc_def, hj_rev]
  have hcf := hA.eigenvaluesInc_eq_maxMinFunctional j
  have hcard_j : Fintype.card (Fin 11) - j.1 = 2 := by simp [j]
  have hF_inf : (2 : ℝ) ≤ subspaceInfNonZero (rayleighQuotient (ceGraph.adjMatrix ℝ)) F := by
    have hne : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF_dim; omega
    obtain ⟨x₀, hx₀F, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [subspaceInfNonZero_def]
    refine le_csInf ⟨_, x₀, hx₀F, hx₀_ne, rfl⟩ fun _ ⟨x, hxF, hx0, hr⟩ ↦ ?_
    rw [← hr, le_rayleighQuotient_iff hx0]
    exact ceSpan_rayleigh_ge_two hxF
  have hcf_bdd : BddAbove {r : ℝ | ∃ F' : Submodule ℝ (Fin 11 → ℝ),
      Module.finrank ℝ F' = 2 ∧
        subspaceInfNonZero (rayleighQuotient (ceGraph.adjMatrix ℝ)) F' = r} := by
    obtain ⟨M, hM⟩ := hA.bddAbove_rayleighQuotient ⊤
    refine ⟨M, fun _ ⟨F', hF', hr⟩ ↦ hr ▸ ?_⟩
    have hne : F' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF'; omega
    obtain ⟨x, hxF', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact (csInf_le (hA.bddBelow_rayleighQuotient F') ⟨x, hxF', hx0, rfl⟩).trans
      (hM ⟨x, trivial, hx0, rfl⟩)
  have h2_le_lam2 : (2 : ℝ) ≤ secondEigenvalue ceGraph hV := by
    rw [hlam2_eq, hcf, maxMinFunctional_def, hcard_j]
    exact hF_inf.trans (le_csSup hcf_bdd ⟨F, hF_dim, rfl⟩)
  refine ⟨Fin 11, inferInstance, inferInstance, ceGraph, inferInstance, hV, k, hk, h2, h3, ?_⟩
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  have hadj01 : ceGraph.Adj 0 1 := ⟨by decide, by decide⟩
  simp only [distMatrixB_apply, show (0 : Fin 11) ≠ 1 by decide, ↓reduceIte, hadj01,
    Matrix.sub_apply, Matrix.one_apply_ne (show (0 : Fin 11) ≠ 1 by decide), Matrix.smul_apply,
    adjMatrix_apply, smul_eq_mul, mul_one, allOnesMatrix_apply, zero_sub] at h01
  have hk_sq : k ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hk_sq] at h01
  have hinv : 1 / secondEigenvalue ceGraph hV = 1 := by linarith
  have hmul_eq : secondEigenvalue ceGraph hV * (1 / secondEigenvalue ceGraph hV) =
      secondEigenvalue ceGraph hV * 1 := congrArg (secondEigenvalue ceGraph hV * ·) hinv
  rw [mul_one_div_cancel (by linarith), mul_one] at hmul_eq
  linarith

end Lemma42

/-! ### Section 3: Lemma 4.4, Corollary 4.5, and Lemma 4.6 -/

section SecondEigenvalueSubspace

/-- When `λ₂(G) < λ₁(G)` and `Cond1Bar` holds for `λ₂(G) I - A_G`, every eigenvector of
`A_G` with eigenvalue `λ₂(G)` belongs to `1⊥`. -/
theorem mem_onesOrthSubmodule_of_eigenvector_secondEigenvalue
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (h1 : Cond1Bar (spectralMatrixBBar G hV))
    (hlt : secondEigenvalue G hV < firstEigenvalue G (by omega)) {v : V → ℝ}
    (hv : G.adjMatrix ℝ *ᵥ v = secondEigenvalue G hV • v) :
    v ∈ onesOrthSubmodule V := by
  by_contra hv_mem
  have hsum_v : ∑ i : V, v i ≠ 0 := fun h ↦ hv_mem ((mem_onesOrthSubmodule_iff v).mpr h)
  let hT := isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let u₁ : V → ℝ := (b ⟨0, by omega⟩).ofLp
  have hu₁_norm : u₁ ⬝ᵥ u₁ = 1 := dotProduct_self_adjEigenvec G ⟨0, by omega⟩
  have hu₁_eig : G.adjMatrix ℝ *ᵥ u₁ = firstEigenvalue G (by omega) • u₁ := by
    rw [firstEigenvalue_def]
    exact toEuclideanLin_adjEigenvec_eq G ⟨0, by omega⟩
  have hsymm := G.isSymm_adjMatrix (α := ℝ)
  have hu₁v : u₁ ⬝ᵥ v = 0 := by
    have h1d : firstEigenvalue G (by omega) * (u₁ ⬝ᵥ v) =
        secondEigenvalue G hV * (u₁ ⬝ᵥ v) := by
      calc firstEigenvalue G (by omega) * (u₁ ⬝ᵥ v)
          = (firstEigenvalue G (by omega) • u₁) ⬝ᵥ v := by rw [smul_dotProduct, smul_eq_mul]
        _ = (G.adjMatrix ℝ *ᵥ u₁) ⬝ᵥ v := by rw [hu₁_eig]
        _ = u₁ ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
            rw [dotProduct_comm, hsymm.dotProduct_mulVec_comm, dotProduct_comm]
        _ = u₁ ⬝ᵥ (secondEigenvalue G hV • v) := by rw [hv]
        _ = secondEigenvalue G hV * (u₁ ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]
    have hdiff : (firstEigenvalue G (by omega) - secondEigenvalue G hV) * (u₁ ⬝ᵥ v) = 0 := by
      linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlt.ne')
  have hvu₁ : v ⬝ᵥ u₁ = 0 := by rw [dotProduct_comm, hu₁v]
  let α : ℝ := ∑ i : V, v i
  let β : ℝ := -(∑ i : V, u₁ i)
  let w : V → ℝ := α • u₁ + β • v
  have hw_mem : w ∈ onesOrthSubmodule V := by
    rw [mem_onesOrthSubmodule_iff]
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, α, β]
    ring
  have hBu₁ : spectralMatrixBBar G hV *ᵥ u₁ =
      (secondEigenvalue G hV - firstEigenvalue G (by omega)) • u₁ := by
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, hu₁_eig, sub_smul]
  have hBv : spectralMatrixBBar G hV *ᵥ v = 0 := by
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
  have hBw : spectralMatrixBBar G hV *ᵥ w =
      (α * (secondEigenvalue G hV - firstEigenvalue G (by omega))) • u₁ := by
    simp only [w, mulVec_add, mulVec_smul, hBu₁, hBv, smul_zero, add_zero, smul_smul]
  have hquad := (cond1Bar_def _).mp h1 w hw_mem
  have hw_dot : w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) =
      α ^ 2 * (secondEigenvalue G hV - firstEigenvalue G (by omega)) := by
    rw [hBw]
    change (α • u₁ + β • v) ⬝ᵥ
        ((α * (secondEigenvalue G hV - firstEigenvalue G (by omega))) • u₁) =
      α ^ 2 * (secondEigenvalue G hV - firstEigenvalue G (by omega))
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      hu₁_norm, hvu₁, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hw_dot] at hquad
  have hneg : α ^ 2 * (secondEigenvalue G hV - firstEigenvalue G (by omega)) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hsum_v) (sub_neg.mpr hlt)
  linarith

/-- If `Cond1Bar (spectralMatrixBBar G hV)` holds, there exists a nonzero eigenvector `v₂ ∈ 1⊥`
of `A_G` with eigenvalue `λ₂(G)`. -/
theorem exists_eigenvector_secondEigenvalue_mem_onesOrth
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (h1 : Cond1Bar (spectralMatrixBBar G hV)) :
    ∃ v₂ : V → ℝ, v₂ ≠ 0 ∧ v₂ ∈ onesOrthSubmodule V ∧
      G.adjMatrix ℝ *ᵥ v₂ = secondEigenvalue G hV • v₂ := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let u₂ : V → ℝ := (b ⟨1, hV⟩).ofLp
  have hu₂_norm : u₂ ⬝ᵥ u₂ = 1 := dotProduct_self_adjEigenvec G ⟨1, hV⟩
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by simp [h0] at hu₂_norm
  have hu₂_eig : G.adjMatrix ℝ *ᵥ u₂ = secondEigenvalue G hV • u₂ := by
    rw [secondEigenvalue_def]
    exact toEuclideanLin_adjEigenvec_eq G ⟨1, hV⟩
  rcases eq_or_lt_of_le (secondEigenvalue_le_firstEigenvalue G hV) with heq | hlt
  · by_cases hs₂ : ∑ i : V, u₂ i = 0
    · exact ⟨u₂, hu₂_ne, (mem_onesOrthSubmodule_iff u₂).mpr hs₂, hu₂_eig⟩
    · let u₁ : V → ℝ := (b ⟨0, by omega⟩).ofLp
      have hu₁_norm : u₁ ⬝ᵥ u₁ = 1 := dotProduct_self_adjEigenvec G ⟨0, by omega⟩
      have hu₁₂ : u₁ ⬝ᵥ u₂ = 0 := by
        have horth : inner ℝ (b ⟨0, by omega⟩) (b ⟨1, hV⟩) = 0 :=
          b.orthonormal.2 (show (⟨0, by omega⟩ : Fin (Fintype.card V)) ≠ ⟨1, hV⟩ by
            simp [Fin.ext_iff])
        rw [PiLp.inner_apply] at horth
        simpa [dotProduct, u₁, u₂, mul_comm] using horth
      have hu₁_eig : G.adjMatrix ℝ *ᵥ u₁ = secondEigenvalue G hV • u₁ := by
        have heig := toEuclideanLin_adjEigenvec_eq G ⟨0, by omega⟩
        rw [← firstEigenvalue_def G (by omega), ← heq] at heig
        exact heig
      let s₁ : ℝ := ∑ i : V, u₁ i
      let s₂ : ℝ := ∑ i : V, u₂ i
      let v₂ : V → ℝ := s₂ • u₁ - s₁ • u₂
      have hv₂_ne : v₂ ≠ 0 := by
        intro h0
        have hdot : v₂ ⬝ᵥ u₁ = 0 := by rw [h0, zero_dotProduct]
        have hexp : v₂ ⬝ᵥ u₁ = s₂ := by
          change (s₂ • u₁ - s₁ • u₂) ⬝ᵥ u₁ = s₂
          rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, hu₁_norm, dotProduct_comm u₂ u₁,
            hu₁₂, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_zero]
        rw [hexp] at hdot
        exact hs₂ hdot
      have hv₂_mem : v₂ ∈ onesOrthSubmodule V := by
        rw [mem_onesOrthSubmodule_iff]
        simp only [v₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, s₁, s₂]
        ring
      have hv₂_eig : G.adjMatrix ℝ *ᵥ v₂ = secondEigenvalue G hV • v₂ := by
        change G.adjMatrix ℝ *ᵥ (s₂ • u₁ - s₁ • u₂) = secondEigenvalue G hV • (s₂ • u₁ - s₁ • u₂)
        rw [mulVec_sub, mulVec_smul, mulVec_smul, hu₁_eig, hu₂_eig, smul_sub,
          smul_comm s₂ (secondEigenvalue G hV), smul_comm s₁ (secondEigenvalue G hV)]
      exact ⟨v₂, hv₂_ne, hv₂_mem, hv₂_eig⟩
  · exact ⟨u₂, hu₂_ne,
      mem_onesOrthSubmodule_of_eigenvector_secondEigenvalue G hV h1 hlt hu₂_eig, hu₂_eig⟩

/-- Shifted-matrix eigenvector existence: under `hk : 1 < k` and `Cond1Bar`/`Cond2Bar`/
`Cond3Bar` for `shiftedMatrixBBar G k`, there exists a nonzero eigenvector `v₂ ∈ 1⊥` of `A_G` for
`λ₂(G)`. -/
theorem exists_eigenvector_secondEigenvalue_mem_onesOrth_of_shifted
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) {k : ℝ} (hk : 1 < k)
    (h1 : Cond1Bar (shiftedMatrixBBar G k)) (h2 : Cond2Bar (shiftedMatrixBBar G k))
    (h3 : Cond3Bar (shiftedMatrixBBar G k)) :
    ∃ v₂ : V → ℝ, v₂ ≠ 0 ∧ v₂ ∈ onesOrthSubmodule V ∧
      G.adjMatrix ℝ *ᵥ v₂ = secondEigenvalue G hV • v₂ := by
  have hbar := (shiftedMatrixBBar_eq_spectralMatrixBBar_of_cond1Bar_cond2Bar_cond3Bar
    G hV hk h1 h2 h3).2.2.1
  rw [hbar] at h1
  exact exists_eigenvector_secondEigenvalue_mem_onesOrth G hV h1

private noncomputable def onesSumFunctional
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV) →ₗ[ℝ] ℝ where
  toFun v := v.1.ofLp ⬝ᵥ onesVec V
  map_add' u v := by simp [add_dotProduct]
  map_smul' c v := by simp [smul_dotProduct]

private lemma onesSumFunctional_surjective_of_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (heq : firstEigenvalue G (by omega) = secondEigenvalue G hV) :
    Function.Surjective (onesSumFunctional G hV) := by
  obtain ⟨v₁, hv₁_nn, hv₁_unit, hv₁_eig⟩ :=
    exists_nonneg_unit_eigenvector_firstEigenvalue G (by omega)
  let ev₁ : Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV) :=
    ⟨WithLp.toLp 2 v₁, by
      rw [Module.End.mem_eigenspace_iff, ← heq]
      ext i
      exact congrFun hv₁_eig i⟩
  have hne : onesSumFunctional G hV ev₁ ≠ 0 := by
    intro h0
    have hsum0 : ∑ i : V, v₁ i = 0 := by
      simpa [onesSumFunctional, ev₁, dotProduct] using h0
    have hv₁_zero : ∀ i ∈ (Finset.univ : Finset V), v₁ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hv₁_nn i).mp hsum0
    have hv₁_all0 : v₁ = 0 := funext fun i ↦ hv₁_zero i (Finset.mem_univ i)
    simp [hv₁_all0] at hv₁_unit
  intro r
  refine ⟨(r / onesSumFunctional G hV ev₁) • ev₁, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]

/-- When `λ₁(G) = λ₂(G)`, the $\lambda_2$-eigenspace admits an orthonormal basis all but at
most one vector of which lies in `1⊥`. -/
theorem exists_orthonormalBasis_eigenspace_secondEigenvalue
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (heq : firstEigenvalue G (by omega) = secondEigenvalue G hV) :
    ∃ (b : OrthonormalBasis
          (Fin (Module.finrank ℝ
            (Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV))))
          ℝ
          (Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV)))
      (i₀ : Fin (Module.finrank ℝ
        (Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV)))),
      ∀ i, i ≠ i₀ → (b i : EuclideanSpace ℝ V).ofLp ∈ onesOrthSubmodule V := by
  let E₂ := Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV)
  let n : ℕ := Module.finrank ℝ E₂
  let φ := onesSumFunctional G hV
  let K : Submodule ℝ E₂ := LinearMap.ker φ
  have hsurj : Function.Surjective φ := onesSumFunctional_surjective_of_eq G hV heq
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hdim_sum
  have hn_pos : 1 ≤ n := by
    have h1 : 1 ≤ 1 + Module.finrank ℝ K := Nat.le_add_right 1 _
    change 1 + Module.finrank ℝ K = n at hdim_sum
    omega
  have hK_dim : Module.finrank ℝ K = n - 1 := by
    change 1 + Module.finrank ℝ K = n at hdim_sum
    omega
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let v : Fin n → E₂ := fun i ↦
    if h : i.1 < Module.finrank ℝ K then (bK ⟨i.1, h⟩ : E₂) else 0
  let s : Set (Fin n) := {i : Fin n | i ≠ i₀}
  have hv_apply : ∀ (i : Fin n) (hi : i.1 < Module.finrank ℝ K),
      v i = (bK ⟨i.1, hi⟩ : E₂) := fun i hi ↦ by
    change (if h : i.1 < Module.finrank ℝ K then (bK ⟨i.1, h⟩ : E₂) else 0) = (bK ⟨i.1, hi⟩ : E₂)
    split_ifs
    rfl
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi_lt : i.1.1 < Module.finrank ℝ K := by
        have hne : i.1 ≠ i₀ := i.2
        have hlt := i.1.2
        have : i.1.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        omega
      change ‖v i.1‖ = 1
      rw [hv_apply i.1 hi_lt, Submodule.norm_coe]
      exact bK.orthonormal.1 ⟨i.1.1, hi_lt⟩
    · have hi_lt : i.1.1 < Module.finrank ℝ K := by
        have hne : i.1 ≠ i₀ := i.2
        have hlt := i.1.2
        have : i.1.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        omega
      have hj_lt : j.1.1 < Module.finrank ℝ K := by
        have hne : j.1 ≠ i₀ := j.2
        have hlt := j.1.2
        have : j.1.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        omega
      change inner ℝ (v i.1) (v j.1) = 0
      rw [hv_apply i.1 hi_lt, hv_apply j.1 hj_lt, Submodule.coe_inner]
      have hidx_ne : (⟨i.1.1, hi_lt⟩ : Fin (Module.finrank ℝ K)) ≠ ⟨j.1.1, hj_lt⟩ := by
        intro h
        apply hij
        apply Subtype.ext
        apply Fin.ext
        exact congrArg (fun x : Fin (Module.finrank ℝ K) ↦ x.1) h
      exact bK.orthonormal.2 hidx_ne
  obtain ⟨b, hb⟩ :=
    hv_orth.exists_orthonormalBasis_extension_of_card_eq (by simp [n])
  refine ⟨b, i₀, fun i hi ↦ ?_⟩
  have hi_lt : i.1 < Module.finrank ℝ K := by
    have hlt : i.1 < n := i.2
    have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
    rw [hK_dim]
    omega
  have hbi : b i = (bK ⟨i.1, hi_lt⟩ : E₂) := by
    have := hb i hi
    rwa [hv_apply i hi_lt] at this
  have hmemK : b i ∈ K := by
    rw [hbi]
    exact (bK ⟨i.1, hi_lt⟩).2
  rw [LinearMap.mem_ker] at hmemK
  rw [mem_onesOrthSubmodule_iff]
  simpa [φ, onesSumFunctional, dotProduct] using hmemK

/-- Multiplicity bridge: when `Cond1Bar` holds for `λ₂(G) I - A_G`, the dimension of the
intersection of the `λ₂(G)`-eigenspace with `1⊥` equals `secondEigenvalueMultExclFirst G hV`. -/
theorem finrank_eigenspace_secondEigenvalue_inter_onesOrth
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (h1 : Cond1Bar (spectralMatrixBBar G hV)) :
    Module.finrank ℝ
        (Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV) ⊓
          (onesOrthSubmodule V).map (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap :
            Submodule ℝ (EuclideanSpace ℝ V)) =
      secondEigenvalueMultExclFirst G hV := by
  let E₂ : Submodule ℝ (EuclideanSpace ℝ V) :=
    Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV)
  let H : Submodule ℝ (EuclideanSpace ℝ V) :=
    (onesOrthSubmodule V).map (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap
  let φ := onesSumFunctional G hV
  have hmap_eq : (LinearMap.ker φ).map E₂.subtype = E₂ ⊓ H := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      H, LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_symm_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.2, v.1.ofLp, ?_, rfl⟩
      rw [mem_onesOrthSubmodule_iff]
      simpa [φ, onesSumFunctional, dotProduct] using hv
    · rintro ⟨hxE₂, w, hw, hwx⟩
      have hwx' : x.ofLp = w := by
        have := congrArg WithLp.ofLp hwx
        simpa using this.symm
      refine ⟨⟨x, hxE₂⟩, ?_, rfl⟩
      have hsum : ∑ i : V, x.ofLp i = 0 := hwx' ▸ (mem_onesOrthSubmodule_iff w).mp hw
      simpa [φ, onesSumFunctional, dotProduct] using hsum
  have hfin_eq : Module.finrank ℝ ↥(E₂ ⊓ H) = Module.finrank ℝ (LinearMap.ker φ) := by
    rw [← hmap_eq, Submodule.finrank_map_subtype_eq]
  change Module.finrank ℝ ↥(E₂ ⊓ H) = secondEigenvalueMultExclFirst G hV
  rw [hfin_eq, secondEigenvalueMultExclFirst_eq_ite,
    eigenvalueMultiplicity_eq_finrank_eigenspace G.isHermitian_adjMatrix_real]
  change _ = if firstEigenvalue G (by omega) = secondEigenvalue G hV then
    Module.finrank ℝ E₂ - 1 else Module.finrank ℝ E₂
  split_ifs with heq
  · have hsurj := onesSumFunctional_surjective_of_eq G hV heq
    have hdim := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hdim
    change 1 + Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ E₂ at hdim
    omega
  · have hlt : secondEigenvalue G hV < firstEigenvalue G (by omega) :=
      lt_of_le_of_ne (secondEigenvalue_le_firstEigenvalue G hV) (Ne.symm heq)
    have hker_top : LinearMap.ker φ = ⊤ := by
      rw [LinearMap.ker_eq_top]
      ext v
      have hv_eig : G.adjMatrix ℝ *ᵥ v.1.ofLp = secondEigenvalue G hV • v.1.ofLp := by
        have hv2 := Module.End.mem_eigenspace_iff.mp v.2
        change WithLp.toLp 2 (G.adjMatrix ℝ *ᵥ v.1.ofLp) = secondEigenvalue G hV • v.1 at hv2
        ext i
        exact congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp i) hv2
      have hv_mem := mem_onesOrthSubmodule_of_eigenvector_secondEigenvalue G hV h1 hlt hv_eig
      have hsum := (mem_onesOrthSubmodule_iff _).mp hv_mem
      simpa [φ, onesSumFunctional, dotProduct] using hsum
    rw [hker_top, finrank_top]

/-- `Cond1Bar (spectralMatrixBBar G hV)` implies both `Cond2Bar (spectralMatrixBBar G hV)` and
`Cond3Bar (spectralMatrixBBar G hV)`. -/
theorem cond2Bar_and_cond3Bar_of_cond1Bar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (h1 : Cond1Bar (spectralMatrixBBar G hV)) :
    Cond2Bar (spectralMatrixBBar G hV) ∧ Cond3Bar (spectralMatrixBBar G hV) := by
  obtain ⟨v₂, hv₂_ne, hv₂_mem, hv₂_eig⟩ :=
    exists_eigenvector_secondEigenvalue_mem_onesOrth G hV h1
  have hmul : spectralMatrixBBar G hV *ᵥ v₂ = 0 := by
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, hv₂_eig, sub_self]
  exact ⟨(cond2Bar_def _).mpr ⟨v₂, hv₂_mem, hv₂_ne, 0, by rw [hmul, zero_smul]⟩,
    (cond3Bar_def _).mpr (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₂, hv₂_ne, hmul⟩)⟩

/-- If `0 < λ₂(G)` and `Cond1Bar (spectralMatrixBBar G hV)` holds, then
`Cond3Prime G (Real.sqrt (1 / λ₂(G) + 1))` holds. -/
theorem cond3Prime_of_cond1Bar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (h1 : Cond1Bar (spectralMatrixBBar G hV)) (hpos : 0 < secondEigenvalue G hV) :
    Cond3Prime G (Real.sqrt (1 / secondEigenvalue G hV + 1)) := by
  obtain ⟨v₂, hv₂_ne, hv₂_mem, hv₂_eig⟩ :=
    exists_eigenvector_secondEigenvalue_mem_onesOrth G hV h1
  let k : ℝ := Real.sqrt (1 / secondEigenvalue G hV + 1)
  have hk_nonneg : 0 ≤ 1 / secondEigenvalue G hV + 1 := by positivity
  have hk_sq : k ^ 2 - 1 = 1 / secondEigenvalue G hV := by
    have h := Real.sq_sqrt hk_nonneg
    linarith
  have hmul_BBar : spectralMatrixBBar G hV *ᵥ v₂ = 0 := by
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, hv₂_eig, sub_self]
  have hmul_J : allOnesMatrix V *ᵥ v₂ = 0 :=
    allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hv₂_mem
  have hmul_B : distMatrixB G k *ᵥ v₂ = 0 := by
    rw [distMatrixB_eq, hk_sq, sub_mulVec, sub_mulVec, one_mulVec, hmul_J, sub_zero, smul_mulVec]
    have hlam_ne : secondEigenvalue G hV ≠ 0 := hpos.ne'
    have hmul_eq : (1 / secondEigenvalue G hV) • (G.adjMatrix ℝ *ᵥ v₂) = v₂ := by
      rw [hv₂_eig, smul_smul, one_div_mul_cancel hlam_ne, one_smul]
    rw [hmul_eq, sub_self]
  exact (cond3Prime_def _ _).mpr (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₂, hv₂_ne, hmul_B⟩)

private lemma cycleGraph_four_charpoly_aux :
    ((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * Polynomial.X * Polynomial.X *
        (Polynomial.X - Polynomial.C (-2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  have hadj : ∀ i j : Fin 4,
      ((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charmatrix i j =
        if i = j then Polynomial.X
        else if (SimpleGraph.cycleGraph 4).Adj i j then -1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix]
    · by_cases ha : (SimpleGraph.cycleGraph 4).Adj i j
      · simp [Matrix.charmatrix, hij, ha]
      · simp [Matrix.charmatrix, hij, ha]
  simp only [hadj]
  have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  have h02 : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2 := by decide
  have h03 : (SimpleGraph.cycleGraph 4).Adj 0 3 := by decide
  have h10 : (SimpleGraph.cycleGraph 4).Adj 1 0 := by decide
  have h12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by decide
  have h13 : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3 := by decide
  have h20 : ¬ (SimpleGraph.cycleGraph 4).Adj 2 0 := by decide
  have h21 : (SimpleGraph.cycleGraph 4).Adj 2 1 := by decide
  have h23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
  have h30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by decide
  have h31 : ¬ (SimpleGraph.cycleGraph 4).Adj 3 1 := by decide
  have h32 : (SimpleGraph.cycleGraph 4).Adj 3 2 := by decide
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h01, h02, h03, h10, h12, h13,
    h20, h21, h23, h30, h31, h32, map_ofNat, map_neg]
  ring

private lemma cycleGraph_four_secondEigenvalue_eq_zero :
    secondEigenvalue (SimpleGraph.cycleGraph 4) (by simp) = 0 := by
  let L₁ : List ℝ := List.ofFn (SimpleGraph.cycleGraph 4).adjEigenvalues
  let L₂ : List ℝ := [2, 0, 0, -2]
  have hp₁ : List.Pairwise (· ≥ ·) L₁ :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦
      (SimpleGraph.cycleGraph 4).adjEigenvalues_antitone hij.le
  have hp₂ : List.Pairwise (· ≥ ·) L₂ := by
    simp only [L₂, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have hroots : (((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly).roots =
      (L₂ : Multiset ℝ) := by
    rw [cycleGraph_four_charpoly_aux]
    have hp1 : (Polynomial.X - Polynomial.C (2 : ℝ)) * Polynomial.X * Polynomial.X ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) Polynomial.X_ne_zero)
        Polynomial.X_ne_zero
    have hp2 : (Polynomial.X - Polynomial.C (2 : ℝ)) * Polynomial.X ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) Polynomial.X_ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero hp1 (Polynomial.X_sub_C_ne_zero (-2))),
      Polynomial.roots_mul (mul_ne_zero hp2 Polynomial.X_ne_zero),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) Polynomial.X_ne_zero),
      Polynomial.roots_X_sub_C, Polynomial.roots_X, Polynomial.roots_X_sub_C]
    rfl
  have hperm : List.Perm L₁ L₂ := by
    rw [← Multiset.coe_eq_coe, ← hroots]
    have hs :=
      (SimpleGraph.cycleGraph 4).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
    simp only [RCLike.re_to_real, Multiset.map_id'] at hs
    have h1' := congrArg (fun l : List ℝ ↦ (l : Multiset ℝ)) hs
    rw [Multiset.sort_eq] at h1'
    simpa [L₁, SimpleGraph.adjEigenvalues_def] using h1'.symm
  have heq := hperm.eq_of_pairwise' hp₁ hp₂
  have hget : L₁[1]'(by simp [L₁]) = secondEigenvalue (SimpleGraph.cycleGraph 4) (by simp) := by
    simp only [L₁, List.getElem_ofFn, secondEigenvalue_def]
  have hi := congrArg (fun l : List ℝ ↦ l[1]?) heq
  rw [List.getElem?_eq_getElem (by simp [L₁]), hget,
    List.getElem?_eq_getElem (by simp [L₂]), Option.some.injEq] at hi
  simpa [L₂] using hi

/-- Counterexample on `Fin 4` with `G = cycleGraph 4` (`d = 2`) showing that without
`0 < λ₂(G)`, `Cond1Bar (spectralMatrixBBar G hV)` alone does not imply
`Cond3Prime G (Real.sqrt (1 / λ₂(G) + 1))` or `Cond3Prime G k` for any `k > 1`. -/
theorem exists_cond1Bar_not_cond3Prime :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (d : ℕ) (hcard : Fintype.card V = d + 2)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      1 ≤ d ∧
        Cond1Bar (spectralMatrixBBar G (by omega)) ∧
        ¬ Cond3Prime G (Real.sqrt (1 / secondEigenvalue G (by omega) + 1)) ∧
        ∀ k : ℝ, 1 < k → ¬ Cond3Prime G k := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
  have hV : 2 ≤ Fintype.card (Fin 4) := by simp
  have hcard : Fintype.card (Fin 4) = 2 + 2 := by simp
  have hlam2 : secondEigenvalue G hV = 0 := cycleGraph_four_secondEigenvalue_eq_zero
  have hadj : ∀ i j : Fin 4, G.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
        (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2)) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have h1 : Cond1Bar (spectralMatrixBBar G hV) := by
    rw [cond1Bar_def]
    intro w hw
    have hsum : w 0 + w 1 + w 2 + w 3 = 0 := by
      simpa [Fin.sum_univ_four] using (mem_onesOrthSubmodule_iff w).mp hw
    have hquad : w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) = 2 * (w 0 + w 2) ^ 2 := by
      rw [spectralMatrixBBar_def, hlam2, zero_smul, zero_sub, neg_mulVec, dotProduct_neg]
      simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, hadj, Fin.sum_univ_four,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, or_self, or_false, false_or, false_and,
        true_and, one_mul, zero_mul, add_zero, zero_add]
      have h13 : w 1 + w 3 = -(w 0 + w 2) := by linarith
      calc -(w 0 * (w 1 + w 3) + w 1 * (w 0 + w 2) + w 2 * (w 1 + w 3) + w 3 * (w 0 + w 2))
          = -(2 * (w 0 + w 2) * (w 1 + w 3)) := by ring
        _ = -(2 * (w 0 + w 2) * -(w 0 + w 2)) := by rw [h13]
        _ = 2 * (w 0 + w 2) ^ 2 := by ring
    rw [hquad]
    positivity
  have hnot3 : ∀ k : ℝ, 1 ≤ k → ¬ Cond3Prime G k := by
    intro k hk h3
    rw [cond3Prime_def, ← Matrix.exists_mulVec_eq_zero_iff] at h3
    rcases h3 with ⟨v, hv_ne, hv_mul⟩
    have hrow : ∀ i : Fin 4, (distMatrixB G k *ᵥ v) i = 0 := fun i ↦ congrFun hv_mul i
    have hr0 := hrow 0
    have hr1 := hrow 1
    have hr2 := hrow 2
    have hr3 := hrow 3
    simp only [Matrix.mulVec, dotProduct, distMatrixB_apply, hadj, Fin.sum_univ_four,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, or_self, or_false, false_or, false_and,
      true_and, zero_mul, zero_add, add_zero] at hr0 hr1 hr2 hr3
    have hv02 : v 0 = v 2 := by linarith
    have hv13 : v 1 = v 3 := by linarith
    have hv0_eq : v 0 = -(2 * k ^ 2 * v 1) := by
      linear_combination -hr2 + k ^ 2 * hv13
    have hpoly : (4 * k ^ 4 - 1) * v 1 = 0 := by
      linear_combination hr1 - hv13 - k ^ 2 * hv02 + 2 * k ^ 2 * hv0_eq
    have hcoeff : 4 * k ^ 4 - 1 ≠ 0 := by
      have hk4 : 1 ≤ k ^ 4 := one_le_pow₀ (by linarith)
      linarith
    have hv1_0 : v 1 = 0 := (mul_eq_zero.mp hpoly).resolve_left hcoeff
    have hv0_0 : v 0 = 0 := by rw [hv0_eq, hv1_0, mul_zero, neg_zero]
    have hv2_0 : v 2 = 0 := hv02.symm.trans hv0_0
    have hv3_0 : v 3 = 0 := hv13.symm.trans hv1_0
    apply hv_ne
    ext i
    fin_cases i <;> simp [hv0_0, hv1_0, hv2_0, hv3_0]
  have hsqrt_ge : 1 ≤ Real.sqrt (1 / secondEigenvalue G hV + 1) := by
    rw [hlam2, div_zero, zero_add, Real.sqrt_one]
  exact ⟨Fin 4, inferInstance, inferInstance, 2, hcard, G, inferInstance, by norm_num, h1,
    hnot3 _ hsqrt_ge, fun k hk ↦ hnot3 k hk.le⟩

end SecondEigenvalueSubspace

/-! ### Section 4: Proposition 4.1, Corollary 4.3, and the `k`-Free Reduction -/

section Prop41Cor43

private lemma shiftedMatrixBBar_pencil_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℝ} (hk : k ^ 2 - 1 ≠ 0) (x : ℝ) :
    x • allOnesMatrix V + shiftedMatrixBBar G k =
      (1 / (k ^ 2 - 1)) • ((x * (k ^ 2 - 1) + 1) • allOnesMatrix V + distMatrixB G k) := by
  rw [shiftedMatrixBBar_def, smul_add, smul_add, smul_smul]
  have hcoeff : (1 / (k ^ 2 - 1)) * (x * (k ^ 2 - 1) + 1) = x + 1 / (k ^ 2 - 1) := by
    field_simp
  rw [hcoeff, add_smul]
  abel

private lemma shiftedMatrixBBar_mulVec_of_mem_onesOrth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) {w : V → ℝ}
    (hw : w ∈ onesOrthSubmodule V) :
    shiftedMatrixBBar G k *ᵥ w = (1 / (k ^ 2 - 1)) • (distMatrixB G k *ᵥ w) := by
  rw [shiftedMatrixBBar_def, smul_mulVec, add_mulVec,
    allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hw, add_zero]

/-- Shifted-matrix characterization: a graph `G` on `d + 2` vertices is spherically representable
in `ℝ^d` with ratio `k` if and only if `1 < k` and `shiftedMatrixBBar G k` satisfies `Cond1Bar`,
`Cond2Bar`, `Cond3Bar`, and `Cond4Bar`. -/
theorem isSphericallyRepresentableWithRatio_iff_condBar {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) :
    IsSphericallyRepresentableWithRatio G d k ↔
      1 < k ∧ Cond1Bar (shiftedMatrixBBar G k) ∧ Cond2Bar (shiftedMatrixBBar G k) ∧
        Cond3Bar (shiftedMatrixBBar G k) ∧ Cond4Bar (shiftedMatrixBBar G k) := by
  by_cases hk : 1 < k
  · have hk2 : 0 < k ^ 2 - 1 := by nlinarith
    have hk_ne : k ^ 2 - 1 ≠ 0 := hk2.ne'
    have hm_pos : 0 < 1 / (k ^ 2 - 1) := div_pos zero_lt_one hk2
    have h1_iff : Cond1 G k ↔ Cond1Bar (shiftedMatrixBBar G k) := by
      rw [cond1_def, cond1Bar_def]
      refine forall₂_congr fun w hw ↦ ?_
      rw [shiftedMatrixBBar_mulVec_of_mem_onesOrth G k hw, dotProduct_smul, smul_eq_mul]
      exact (mul_nonneg_iff_of_pos_left hm_pos).symm
    have h2_iff : Cond2 G k ↔ Cond2Bar (shiftedMatrixBBar G k) := by
      rw [cond2_def, cond2Bar_def]
      refine exists_congr fun w ↦ and_congr_right fun hw ↦ and_congr_right fun _ ↦ ?_
      constructor
      · rintro ⟨γ, hγ⟩
        refine ⟨(1 / (k ^ 2 - 1)) * γ, ?_⟩
        rw [shiftedMatrixBBar_mulVec_of_mem_onesOrth G k hw, hγ, smul_smul]
      · rintro ⟨γ, hγ⟩
        refine ⟨(k ^ 2 - 1) * γ, ?_⟩
        have hscaled := congrArg ((k ^ 2 - 1) • ·) hγ
        rw [shiftedMatrixBBar_mulVec_of_mem_onesOrth G k hw, smul_smul,
          mul_one_div_cancel hk_ne, one_smul, smul_smul] at hscaled
        exact hscaled
    have h3_iff (h2 : Cond2 G k) : Cond3 G k ↔ Cond3Bar (shiftedMatrixBBar G k) := by
      have h2bar : Cond2Bar (shiftedMatrixBBar G k) := h2_iff.mp h2
      have hcard_ne : (1 / (k ^ 2 - 1)) ^ Fintype.card V ≠ 0 := pow_ne_zero _ hm_pos.ne'
      constructor
      · intro h3
        rw [cond3_def] at h3
        have hev1 : ((1 : ℝ) • allOnesMatrix V + distMatrixB G k).det = 0 := by
          rw [← eval_detPencilPoly, h3, Polynomial.eval_zero]
        have hmat : shiftedMatrixBBar G k =
            (1 / (k ^ 2 - 1)) • ((1 : ℝ) • allOnesMatrix V + distMatrixB G k) := by
          simpa using shiftedMatrixBBar_pencil_eq G hk_ne 0
        rw [cond3Bar_def, hmat, Matrix.det_smul, hev1, mul_zero]
      · intro h3bar
        rw [cond3Bar_def] at h3bar
        have hpoly : detPencilPoly (shiftedMatrixBBar G k) = 0 :=
          (detPencilPoly_eq_zero_iff_det_eq_zero_of_cond2Bar h2bar).mpr h3bar
        let negm : ℝ := -(1 / (k ^ 2 - 1))
        have hevm : (negm • allOnesMatrix V + shiftedMatrixBBar G k).det = 0 := by
          rw [← eval_detPencilPoly, hpoly, Polynomial.eval_zero]
        have hmat : negm • allOnesMatrix V + shiftedMatrixBBar G k =
            (1 / (k ^ 2 - 1)) • distMatrixB G k := by
          have h0 := shiftedMatrixBBar_pencil_eq G hk_ne negm
          have hcoeff : negm * (k ^ 2 - 1) + 1 = 0 := by
            dsimp [negm]
            field_simp
            ring
          simpa [hcoeff] using h0
        rw [hmat, Matrix.det_smul, mul_eq_zero] at hevm
        have hdet0 : (distMatrixB G k).det = 0 := hevm.resolve_left hcard_ne
        exact (cond3_iff_cond3Prime_of_cond2 G h2).mpr ((cond3Prime_def G k).mpr hdet0)
    have h4_iff : Cond4 G k ↔ Cond4Bar (shiftedMatrixBBar G k) := by
      rw [cond4_def, cond4Bar_def]
      constructor
      · rintro ⟨r₀, hr₀⟩
        refine ⟨(r₀ - 1) / (k ^ 2 - 1), fun r hr ↦ ?_⟩
        have hr' : r₀ ≤ r * (k ^ 2 - 1) + 1 := by
          have hmul := (div_le_iff₀ hk2).mp hr
          linarith
        rw [shiftedMatrixBBar_pencil_eq G hk_ne r]
        exact (hr₀ _ hr').smul hm_pos.le
      · rintro ⟨r₀, hr₀⟩
        refine ⟨r₀ * (k ^ 2 - 1) + 1, fun s hs ↦ ?_⟩
        let r : ℝ := (s - 1) / (k ^ 2 - 1)
        have hr : r₀ ≤ r := (le_div_iff₀ hk2).mpr (by linarith)
        have hs_eq : s • allOnesMatrix V + distMatrixB G k =
            (k ^ 2 - 1) • (r • allOnesMatrix V + shiftedMatrixBBar G k) := by
          rw [shiftedMatrixBBar_pencil_eq G hk_ne r, smul_smul,
            mul_one_div_cancel hk_ne, one_smul]
          have hr_eq : r * (k ^ 2 - 1) + 1 = s := by
            dsimp [r]
            field_simp
            ring
          rw [hr_eq]
        rw [hs_eq]
        exact (hr₀ r hr).smul hk2.le
    constructor
    · intro hsph
      have hrep := hsph.isRepresentableWithRatio
      obtain ⟨_, h1, h2⟩ := (isRepresentableWithRatio_iff_cond1_cond2 hcard G k).mp hrep
      obtain ⟨h3, h4⟩ :=
        (isSphericallyRepresentableWithRatio_iff_cond3_cond4 hcard G hrep).mp hsph
      exact ⟨hk, h1_iff.mp h1, h2_iff.mp h2, (h3_iff h2).mp h3, h4_iff.mp h4⟩
    · rintro ⟨_, h1bar, h2bar, h3bar, h4bar⟩
      have h1 : Cond1 G k := h1_iff.mpr h1bar
      have h2 : Cond2 G k := h2_iff.mpr h2bar
      have h3 : Cond3 G k := (h3_iff h2).mpr h3bar
      have h4 : Cond4 G k := h4_iff.mpr h4bar
      have hrep : IsRepresentableWithRatio G d k :=
        (isRepresentableWithRatio_iff_cond1_cond2 hcard G k).mpr ⟨hk, h1, h2⟩
      exact (isSphericallyRepresentableWithRatio_iff_cond3_cond4 hcard G hrep).mpr ⟨h3, h4⟩
  · constructor
    · intro hsph
      exact absurd ((isSphericallyRepresentableWithRatio_def G d k).mp hsph).1 hk
    · rintro ⟨hk', _⟩
      exact absurd hk' hk

/-- Ratio formula (ratio form): if `G` on `d + 2` vertices is spherically representable in
`ℝ^d` with ratio `k`, then `λ₂(G) > 0`, `k = √(1 / λ₂(G) + 1)`, and
`shiftedMatrixBBar G k = spectralMatrixBBar G`. -/
theorem distanceRatio_eq_of_isSphericallyRepresentableWithRatio {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℝ} (hsph : IsSphericallyRepresentableWithRatio G d k) :
    0 < secondEigenvalue G (by omega) ∧
      k = Real.sqrt (1 / secondEigenvalue G (by omega) + 1) ∧
      shiftedMatrixBBar G k = spectralMatrixBBar G (by omega) := by
  have hV : 2 ≤ Fintype.card V := by omega
  obtain ⟨hk, h1, h2, h3, _⟩ :=
    (isSphericallyRepresentableWithRatio_iff_condBar hcard G k).mp hsph
  obtain ⟨hm_eq, hpos, hbar, _⟩ :=
    shiftedMatrixBBar_eq_spectralMatrixBBar_of_cond1Bar_cond2Bar_cond3Bar G hV hk h1 h2 h3
  have hk_sq : 1 / secondEigenvalue G hV + 1 = k ^ 2 := by
    rw [← hm_eq, one_div_one_div]
    ring
  have hk_eq : k = Real.sqrt (1 / secondEigenvalue G hV + 1) := by
    rw [hk_sq, Real.sqrt_sq (by linarith)]
  exact ⟨hpos, hk_eq, hbar⟩

/-- Ratio formula (two-distance set form): if `S ⊆ ℝ^d` is a spherical two-distance set whose
associated graph is isomorphic to `G` on `d + 2` vertices, then `λ₂(G) > 0` and
`distanceRatio hS = √(1 / λ₂(G) + 1)`. -/
theorem distanceRatio_eq_of_isSphericallyRepresentable {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.IsTwoDistanceSet) (hsph : S.IsSpherical)
    (iso : G ≃g associatedGraph hS) :
    0 < secondEigenvalue G (by omega) ∧
      distanceRatio hS = Real.sqrt (1 / secondEigenvalue G (by omega) + 1) := by
  have hsph_rep : IsSphericallyRepresentableWithRatio G d (distanceRatio hS) :=
    (isSphericallyRepresentableWithRatio_def G d (distanceRatio hS)).mpr
      ⟨one_lt_distanceRatio hS, S, hS, hsph, rfl, ⟨iso⟩⟩
  obtain ⟨hpos, hk_eq, _⟩ :=
    distanceRatio_eq_of_isSphericallyRepresentableWithRatio hcard G hsph_rep
  exact ⟨hpos, hk_eq⟩

/-- Ratio-free summary characterization: a graph `G` on `d + 2` vertices is spherically
representable in `ℝ^d` if and only if `λ₂(G) > 0` and `λ₂(G) I - A_G` satisfies `Cond1Bar` and
`Cond4Bar`. -/
theorem isSphericallyRepresentable_iff_cond1Bar_cond4Bar {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSphericallyRepresentable G d ↔
      0 < secondEigenvalue G (by omega) ∧ Cond1Bar (spectralMatrixBBar G (by omega)) ∧
        Cond4Bar (spectralMatrixBBar G (by omega)) := by
  have hV : 2 ≤ Fintype.card V := by omega
  constructor
  · intro h
    obtain ⟨k, hsph⟩ := (exists_isSphericallyRepresentableWithRatio_iff G d).mpr h
    obtain ⟨hpos, _, hbar⟩ :=
      distanceRatio_eq_of_isSphericallyRepresentableWithRatio hcard G hsph
    obtain ⟨_, h1, _, _, h4⟩ :=
      (isSphericallyRepresentableWithRatio_iff_condBar hcard G k).mp hsph
    exact ⟨hpos, hbar ▸ h1, hbar ▸ h4⟩
  · rintro ⟨hpos, h1, h4⟩
    let k : ℝ := Real.sqrt (1 / secondEigenvalue G hV + 1)
    have hk : 1 < k := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [div_pos one_pos hpos])
    have hk_sq : k ^ 2 - 1 = 1 / secondEigenvalue G hV := by
      have hsq : k ^ 2 = 1 / secondEigenvalue G hV + 1 := Real.sq_sqrt (by positivity)
      linarith
    have hk_ne : k ^ 2 - 1 ≠ 0 := by
      rw [hk_sq]
      exact one_div_ne_zero hpos.ne'
    have hbar : shiftedMatrixBBar G k = spectralMatrixBBar G hV := by
      rw [shiftedMatrixBBar_eq_sub_adjMatrix G hk_ne, hk_sq, one_div_one_div,
        spectralMatrixBBar_def]
    obtain ⟨h2, h3⟩ := cond2Bar_and_cond3Bar_of_cond1Bar G hV h1
    have hsph : IsSphericallyRepresentableWithRatio G d k :=
      (isSphericallyRepresentableWithRatio_iff_condBar hcard G k).mpr
        ⟨hk, hbar ▸ h1, hbar ▸ h2, hbar ▸ h3, hbar ▸ h4⟩
    exact (exists_isSphericallyRepresentableWithRatio_iff G d).mp ⟨k, hsph⟩

end Prop41Cor43

end

end Papers.arxiv_2211_12582
