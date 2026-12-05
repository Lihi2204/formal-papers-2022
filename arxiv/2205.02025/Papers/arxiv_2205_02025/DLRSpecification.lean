module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2205_02025.GibbsMeasures
public import TauCeti.Probability.Kernel.PMF

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Transfer Matrices, Hard-Core Specification, and DLR Compatibility

This module develops the symmetric nearest-neighbor transfer matrices $Q_b$, the finite-volume
hard-core Markov (Gibbsian) specification $\gamma_\Lambda$, its exact factorization via products
of edge weights $Q_b$ over bonds $b$ incident to $\Lambda$, and finite-volume / single-site
Dobrushin–Lanford–Ruelle (DLR) Gibbs compatibility for the infinite-volume boundary-law measures
$\mu_l$ (`Section 2`, `(2.2)` and `lines 287–317` of R. M. Khakimov, M. T. Makhammadaliev, and
U. A. Rozikov, *Gibbs measures for HC-model with a countable set of spin values on a Cayley tree*,
`arXiv:2205.02025v1`), proved under standard Lean axioms.

## Main declarations

* `hcTransferMatrix`, `hcTransferMatrix_def`, `hcTransferMatrix_comm`, `hcTransferMatrix_nonneg`:
  symmetric nearest-neighbor transfer matrix $Q_b(i, j) = a^G_{ij}(\lambda_i\lambda_j)^{1/(k+1)}$
  (`(2.2)`).
* `incidentEdgeFinset`, `mem_incidentEdgeFinset_iff`, `hcSpecEdgeWeight`,
  `hcSpecEdgeWeight_mk_of_isRegularOfDegree`, `extendFinsetSpin`, `hcVolWeight`,
  `prod_hcSpecEdgeWeight_incidentEdgeFinset_eq`: edge transfer weight $Q_b(\sigma_b)$ on
  undirected edges $b \in L$ incident to $\Lambda$, and exact boundary-factor proportionality with
  `hcVolWeight`.
* `hcVolKernel`, `instIsMarkovKernelHcVolKernel`, `isBoundaryOnlyVolKernel_hcVolKernel`,
  `hcVolKernel_apply_restrict_eq_spec_ratio`: finite-volume hard-core Markov specification
  $\gamma_\Lambda(\cdot \mid \omega)$ (`lines 314–317`) and exact match with the transfer-matrix
  specification ratio.
* `isVolDLRCompatible_boundaryLawGibbsMeasure`, `isSiteDLRCompatible_boundaryLawGibbsMeasure`,
  `IsProperHCVolDLR`, `isProperHCVolDLR_iff`, `isProperHCVolDLR_boundaryLawGibbsMeasure`:
  finite-volume, single-site, and proper (a.s. summable partition function) DLR Gibbs
  compatibility of $\mu_l$.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * `Section 2`, `(2.2)` (`lines 287–292`): `hcTransferMatrix`, `hcSpecEdgeWeight`,
    `hcSpecEdgeWeight_mk_of_isRegularOfDegree`.
  * `Section 2` (`lines 314–317`): `incidentEdgeFinset`, `hcVolWeight`,
    `prod_hcSpecEdgeWeight_incidentEdgeFinset_eq`, `hcVolKernel`,
    `hcVolKernel_apply_restrict_eq_spec_ratio`, `isBoundaryOnlyVolKernel_hcVolKernel`,
    `isVolDLRCompatible_boundaryLawGibbsMeasure`, `isSiteDLRCompatible_boundaryLawGibbsMeasure`,
    `IsProperHCVolDLR`, `isProperHCVolDLR_boundaryLawGibbsMeasure`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_02025

/-! ### Transfer matrices `(2.2)` and DLR Markov specification (`lines 287–317`) -/

section TransferMatrixAndDLRSpecification

/-- Symmetric nearest-neighbor transfer matrix
$Q_b(i, j) = a^G_{ij} (\lambda_i \lambda_j)^{1/(k+1)}$ (`(2.2)`) of the
countable-spin hard-core model on a Cayley tree $\Gamma^k$. -/
noncomputable def hcTransferMatrix (lam : ℤ → ℝ) (k : ℕ) (i j : ℤ) : ℝ :=
  hcAdjMatrix i j * (lam i * lam j) ^ ((1 : ℝ) / ((k : ℝ) + 1))

theorem hcTransferMatrix_def (lam : ℤ → ℝ) (k : ℕ) (i j : ℤ) :
    hcTransferMatrix lam k i j =
      hcAdjMatrix i j * (lam i * lam j) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by rfl

theorem hcTransferMatrix_comm (lam : ℤ → ℝ) (k : ℕ) (i j : ℤ) :
    hcTransferMatrix lam k i j = hcTransferMatrix lam k j i := by
  simp only [hcTransferMatrix_def, hcAdjMatrix_apply, hcAdj_comm, mul_comm (lam i)]

theorem hcTransferMatrix_nonneg {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (k : ℕ)
    (i j : ℤ) : 0 ≤ hcTransferMatrix lam k i j := by
  rw [hcTransferMatrix_def]
  exact mul_nonneg (by rw [hcAdjMatrix_apply]; split_ifs <;> norm_num)
    (Real.rpow_nonneg (mul_pos (hlam i) (hlam j)).le _)

/-- Finite set of undirected edges of a locally finite graph `Γ` incident to a finite vertex set
`Λ` (`{b ∈ L | b ∩ Λ ≠ ∅}`). -/
def incidentEdgeFinset {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (Λ : Finset V) : Finset (Sym2 V) :=
  Λ.biUnion fun u ↦ (Γ.neighborFinset u).image fun v ↦ s(u, v)

theorem mem_incidentEdgeFinset_iff {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (Λ : Finset V) (e : Sym2 V) :
    e ∈ incidentEdgeFinset Γ Λ ↔ e ∈ Γ.edgeSet ∧ ∃ u ∈ Λ, u ∈ e := by
  simp only [incidentEdgeFinset, Finset.mem_biUnion, Finset.mem_image, mem_neighborFinset]
  refine ⟨fun ⟨u, hu, v, huv, h⟩ ↦ h ▸ ⟨huv, u, hu, Sym2.mem_mk_left u v⟩, ?_⟩
  rintro ⟨he, u, hu, hue⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : Γ.Adj a b := he
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact ⟨u, hu, b, hab, rfl⟩
    · exact ⟨u, hu, a, hab.symm, Sym2.eq_swap⟩

theorem incidentEdgeFinset_eq_filter_edgeFinset {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] [Fintype Γ.edgeSet] (Λ : Finset V) :
    incidentEdgeFinset Γ Λ =
      @Finset.filter (Sym2 V) (fun e ↦ ∃ u ∈ Λ, u ∈ e) (Classical.decPred _) Γ.edgeFinset := by
  ext e; simp [mem_incidentEdgeFinset_iff, SimpleGraph.mem_edgeFinset]

/-- Symmetric edge transfer weight
$Q_b(\sigma_b) = a^G_{\sigma(u)\sigma(v)} \lambda_{\sigma(u)}^{1/|\partial u|}
\lambda_{\sigma(v)}^{1/|\partial v|}$ (`(2.2)`) evaluated on an undirected edge
`e = s(u, v) : Sym2 V` of a locally finite graph `Γ`. -/
noncomputable def hcSpecEdgeWeight {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (lam : ℤ → ℝ) (σ : V → ℤ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ hcAdjMatrix (σ u) (σ v) *
      (lam (σ u)) ^ ((1 : ℝ) / (Γ.degree u : ℝ)) *
      (lam (σ v)) ^ ((1 : ℝ) / (Γ.degree v : ℝ)),
    fun u v ↦ by simp only [hcAdjMatrix_apply, hcAdj_comm]; ring⟩ e

theorem hcSpecEdgeWeight_mk {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (lam : ℤ → ℝ) (σ : V → ℤ) (u v : V) :
    hcSpecEdgeWeight Γ lam σ s(u, v) =
      hcAdjMatrix (σ u) (σ v) *
        (lam (σ u)) ^ ((1 : ℝ) / (Γ.degree u : ℝ)) *
        (lam (σ v)) ^ ((1 : ℝ) / (Γ.degree v : ℝ)) := by rfl

/-- On a `(k + 1)`-regular graph `Γ`, `hcSpecEdgeWeight Γ lam σ s(u, v)` coincides with the
nearest-neighbor transfer matrix `hcTransferMatrix lam k (σ u) (σ v)` (`(2.2)`). -/
theorem hcSpecEdgeWeight_mk_of_isRegularOfDegree {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hreg : Γ.IsRegularOfDegree (k + 1)) {lam : ℤ → ℝ}
    (hlam : IsPositiveActivity lam) (σ : V → ℤ) (u v : V) :
    hcSpecEdgeWeight Γ lam σ s(u, v) = hcTransferMatrix lam k (σ u) (σ v) := by
  simp only [hcSpecEdgeWeight_mk, hcTransferMatrix_def, hreg u, hreg v, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc, ← Real.mul_rpow (hlam (σ u)).le (hlam (σ v)).le]

/-- Zero-extension of a finite-volume spin configuration `η : Λ → ℤ` to `V → ℤ`. -/
noncomputable def extendFinsetSpin {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η : Λ → ℤ) : V → ℤ :=
  fun v ↦ if hv : v ∈ Λ then η ⟨v, hv⟩ else 0

private lemma extendFinsetSpin_of_mem {V : Type*} [DecidableEq V] {Λ : Finset V}
    (η : Λ → ℤ) {v : V} (hv : v ∈ Λ) :
    extendFinsetSpin Λ η v = η ⟨v, hv⟩ :=
  dite_eq_left hv

/-- Unnormalized finite-volume Boltzmann weight $W_\Lambda(\eta \mid \omega)$ of the hard-core
specification on a finite set $\Lambda \Subset V$ with boundary condition $\omega$. -/
noncomputable def hcVolWeight {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (lam : ℤ → ℝ) (Λ : Finset V) (ω : V → ℤ) (η : Λ → ℤ) : ℝ := by
  classical
  exact (if IsHCAdmissibleOn Γ (Λ : Set V)
      (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω) then (1 : ℝ) else 0) *
    (∏ u : Λ, lam (η u)) *
    (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ), hcAdjMatrix (η u) (ω w))

theorem hcVolWeight_def {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (lam : ℤ → ℝ) (Λ : Finset V) (ω : V → ℤ) (η : Λ → ℤ) :
    hcVolWeight Γ lam Λ ω η =
      (@ite _ (IsHCAdmissibleOn Γ (Λ : Set V)
        (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω))
        (Classical.propDecidable _) (1 : ℝ) 0) *
      (∏ u : Λ, lam (η u)) *
      (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ), hcAdjMatrix (η u) (ω w)) := by rfl

/-- Exact edge-product factorization of the specification (`(2.2)` and `lines 314–317`): on a
`(k + 1)`-regular locally finite graph `Γ`, the product of `hcSpecEdgeWeight` over all undirected
edges incident to a finite volume `Λ` equals `hcVolWeight Γ lam Λ ω η * C(ω)` for a positive
boundary factor `C(ω)` independent of `η`. -/
theorem prod_hcSpecEdgeWeight_incidentEdgeFinset_eq {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hreg : Γ.IsRegularOfDegree (k + 1))
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V) (ω : V → ℤ) :
    ∃ C > 0, ∀ η : Λ → ℤ,
      (∏ e ∈ incidentEdgeFinset Γ Λ,
          hcSpecEdgeWeight Γ lam
            (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω) e) =
        hcVolWeight Γ lam Λ ω η * C := by
  classical
  let C : ℝ := ∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
    (lam (ω w)) ^ ((1 : ℝ) / (Γ.degree w : ℝ))
  refine ⟨C, Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun w _ ↦
    Real.rpow_pos_of_pos (hlam (ω w)) _, fun η ↦ ?_⟩
  let σ := ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω
  have hσ_mem : ∀ u : Λ, σ u.1 = η u := fun u ↦ by
    dsimp only [σ]
    rw [ProbabilityTheory.spliceConfig_of_mem u.2, extendFinsetSpin_of_mem]
  have hσ_notMem : ∀ {w : V}, w ∉ Λ → σ w = ω w := fun hw ↦
    ProbabilityTheory.spliceConfig_of_notMem hw
  let a : V → ℝ := fun v ↦ (lam (σ v)) ^ ((1 : ℝ) / (Γ.degree v : ℝ))
  have ha_pos : ∀ v : V, 0 < a v := fun v ↦ Real.rpow_pos_of_pos (hlam (σ v)) _
  let adjF : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ hcAdjMatrix (σ u) (σ v),
    fun _ _ ↦ by simp only [hcAdjMatrix_apply, hcAdj_comm]⟩
  let lamF : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ a u * a v, fun _ _ ↦ mul_comm _ _⟩
  have hsplit : ∀ e : Sym2 V, hcSpecEdgeWeight Γ lam σ e = adjF e * lamF e := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v => simp only [hcSpecEdgeWeight_mk, adjF, lamF, Sym2.lift_mk, a]; ring
  let E := incidentEdgeFinset Γ Λ
  let E_int := E.filter fun e ↦ ∀ v ∈ e, v ∈ Λ
  let E_bd := E.filter fun e ↦ ¬ ∀ v ∈ e, v ∈ Λ
  let B_dir : Finset (Σ _ : Λ, V) :=
    (Finset.univ : Finset Λ).sigma fun u ↦ (Γ.neighborFinset u.1).filter (· ∉ Λ)
  have hbd_bij : ∀ (g : Sym2 V → ℝ), (∏ e ∈ E_bd, g e) =
      ∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ), g s(u.1, w) := fun g ↦ by
    have hsigma : (∏ p ∈ B_dir, g s(p.1.1, p.2)) =
        ∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ), g s(u.1, w) :=
      Finset.prod_sigma _ _ _
    rw [← hsigma]; symm
    refine Finset.prod_bij (fun p _ ↦ s(p.1.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨u, w⟩ hp
      simp only [B_dir, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        mem_neighborFinset, true_and] at hp
      exact Finset.mem_filter.mpr ⟨(mem_incidentEdgeFinset_iff Γ Λ _).mpr
        ⟨hp.1, u.1, u.2, Sym2.mem_mk_left _ _⟩, fun hall ↦ hp.2 (hall w (Sym2.mem_mk_right _ _))⟩
    · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
      simp only [B_dir, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        mem_neighborFinset, true_and] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨hu, hw⟩ | ⟨hu, _⟩
      · exact Sigma.ext (Subtype.ext hu) (heq_of_eq hw)
      · exact (hp₂.2 (by dsimp only at hu; rw [← hu]; exact u₁.2)).elim
    · intro e he
      obtain ⟨heE, hnot⟩ := Finset.mem_filter.mp he
      obtain ⟨heAdj, u, hu, hue⟩ := (mem_incidentEdgeFinset_iff Γ Λ e).mp heE
      push Not at hnot; obtain ⟨w, hwe, hw_not⟩ := hnot
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : Γ.Adj x y := heAdj
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact (hw_not hu).elim
        · exact ⟨⟨⟨u, hu⟩, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨(mem_neighborFinset Γ u w).mpr hxy, hw_not⟩⟩, rfl⟩
        · exact ⟨⟨⟨u, hu⟩, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨(mem_neighborFinset Γ u w).mpr hxy.symm, hw_not⟩⟩, Sym2.eq_swap⟩
        · exact (hw_not hu).elim
  have hadj_int : (∏ e ∈ E_int, adjF e) =
      if IsHCAdmissibleOn Γ (Λ : Set V) σ then (1 : ℝ) else 0 := by
    by_cases hadm : IsHCAdmissibleOn Γ (Λ : Set V) σ
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hadm).elim)]
      refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨heE, hall⟩ := Finset.mem_filter.mp he
      obtain ⟨heAdj, _⟩ := (mem_incidentEdgeFinset_iff Γ Λ e).mp heE
      induction e using Sym2.ind with
      | _ x y =>
        exact ite_eq_left_iff.mpr fun hn ↦ (hn (hadm x (hall x (Sym2.mem_mk_left x y)) y
          (hall y (Sym2.mem_mk_right x y)) heAdj)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hadm h).elim)]
      have hnot_adm : ¬ ∀ x ∈ (Λ : Set V), ∀ y ∈ (Λ : Set V), Γ.Adj x y → hcAdj (σ x) (σ y) := hadm
      push Not at hnot_adm
      obtain ⟨x, hx, y, hy, hxy, hnot⟩ := hnot_adm
      have hmem : s(x, y) ∈ E_int := Finset.mem_filter.mpr ⟨(mem_incidentEdgeFinset_iff Γ Λ _).mpr
        ⟨hxy, x, hx, Sym2.mem_mk_left x y⟩,
          fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
      exact Finset.prod_eq_zero hmem (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
  have hadj_bd : (∏ e ∈ E_bd, adjF e) =
      ∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ), hcAdjMatrix (η u) (ω w) := by
    rw [hbd_bij]
    exact Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun w hw ↦ by
      simp only [adjF, Sym2.lift_mk, hσ_mem u, hσ_notMem (Finset.mem_filter.mp hw).2]
  have hlam_bd : (∏ e ∈ E_bd, lamF e) =
      (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ), a u.1) * C := by
    rw [hbd_bij]; simp only [lamF, Sym2.lift_mk, Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ hw ↦ by
      simp only [a, hσ_notMem (Finset.mem_filter.mp hw).2]
  have hlam_int : (∏ e ∈ E_int, lamF e) =
      ∏ u : Λ, ∏ v ∈ (Γ.neighborFinset u.1).filter (· ∈ Λ), a u.1 := by
    let D_int : Finset (Σ _ : Λ, V) :=
      (Finset.univ : Finset Λ).sigma fun u ↦ (Γ.neighborFinset u.1).filter (· ∈ Λ)
    have hmaps : ∀ p ∈ D_int, s(p.1.1, p.2) ∈ E_int := fun ⟨u, v⟩ hp ↦ by
      simp only [D_int, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        mem_neighborFinset, true_and] at hp
      exact Finset.mem_filter.mpr ⟨(mem_incidentEdgeFinset_iff Γ Λ _).mpr
        ⟨hp.1, u.1, u.2, Sym2.mem_mk_left _ _⟩, fun w hw ↦ by
          rcases Sym2.mem_iff.mp hw with rfl | rfl; exacts [u.2, hp.2]⟩
    have hsq_lhs : (∏ p ∈ D_int, lamF s(p.1.1, p.2)) = (∏ e ∈ E_int, lamF e) ^ 2 := by
      rw [← Finset.prod_fiberwise_of_maps_to hmaps, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      obtain ⟨heE, hall⟩ := Finset.mem_filter.mp he
      obtain ⟨heAdj, _⟩ := (mem_incidentEdgeFinset_iff Γ Λ e).mp heE
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : Γ.Adj x y := heAdj
        have hx : x ∈ Λ := hall x (Sym2.mem_mk_left x y)
        have hy : y ∈ Λ := hall y (Sym2.mem_mk_right x y)
        have hfib : D_int.filter (fun p ↦ s(p.1.1, p.2) = s(x, y)) =
            {⟨⟨x, hx⟩, y⟩, ⟨⟨y, hy⟩, x⟩} := by
          ext ⟨u, v⟩
          simp only [D_int, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
            mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
            Sigma.mk.injEq, heq_eq_eq]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨Subtype.ext h1, h2⟩)
              (fun ⟨h1, h2⟩ ↦ Or.inr ⟨Subtype.ext h1, h2⟩),
            fun h ↦ h.elim
              (fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; exact ⟨⟨hxy, hy⟩, Or.inl ⟨rfl, rfl⟩⟩)
              (fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; exact ⟨⟨hxy.symm, hx⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩
        have hne : (⟨⟨x, hx⟩, y⟩ : Σ _ : Λ, V) ≠ ⟨⟨y, hy⟩, x⟩ := fun h ↦
          hxy.ne (congrArg (fun p : Σ _ : Λ, V ↦ p.1.1) h)
        rw [hfib, Finset.prod_pair hne]; simp only [lamF, Sym2.lift_mk]; ring
    have hsq_rhs : (∏ p ∈ D_int, lamF s(p.1.1, p.2)) =
        (∏ u : Λ, ∏ v ∈ (Γ.neighborFinset u.1).filter (· ∈ Λ), a u.1) ^ 2 := by
      have hswap : (∏ p ∈ D_int, a p.2) = ∏ p ∈ D_int, a p.1.1 := by
        refine Finset.prod_bij (fun p hp ↦ ⟨⟨p.2, (Finset.mem_filter.mp
            (Finset.mem_sigma.mp hp).2).2⟩, p.1.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro ⟨u, v⟩ hp
          simp only [D_int, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            mem_neighborFinset, true_and] at hp ⊢
          exact ⟨hp.1.symm, u.2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          exact Sigma.ext (Subtype.ext (congrArg Sigma.snd h))
            (heq_of_eq (congrArg (fun p : Σ _ : Λ, V ↦ p.1.1) h))
        · intro ⟨u, v⟩ hp
          simp only [D_int, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            mem_neighborFinset, true_and] at hp
          exact ⟨⟨⟨v, hp.2⟩, u.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨(mem_neighborFinset Γ v u.1).mpr hp.1.symm, u.2⟩⟩, rfl⟩
      have hprod_mul : (∏ p ∈ D_int, lamF s(p.1.1, p.2)) =
          (∏ p ∈ D_int, a p.1.1) * (∏ p ∈ D_int, a p.2) := by
        rw [← Finset.prod_mul_distrib]; rfl
      rw [hprod_mul, hswap, ← sq, Finset.prod_sigma]
    have hnn1 : 0 ≤ ∏ e ∈ E_int, lamF e := Finset.prod_nonneg fun e _ ↦ by
      induction e using Sym2.ind with | _ x y => exact mul_nonneg (ha_pos x).le (ha_pos y).le
    have hnn2 : 0 ≤ ∏ u : Λ, ∏ v ∈ (Γ.neighborFinset u.1).filter (· ∈ Λ), a u.1 :=
      Finset.prod_nonneg fun u _ ↦ Finset.prod_nonneg fun _ _ ↦ (ha_pos u.1).le
    exact (sq_eq_sq₀ hnn1 hnn2).mp (hsq_lhs.symm.trans hsq_rhs)
  have hlam_total : (∏ e ∈ E, lamF e) = (∏ u : Λ, lam (η u)) * C := by
    rw [← Finset.prod_filter_mul_prod_filter_not E (fun e ↦ ∀ v ∈ e, v ∈ Λ) lamF]
    change (∏ e ∈ E_int, lamF e) * (∏ e ∈ E_bd, lamF e) = _
    rw [hlam_int, hlam_bd, ← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_const,
      Γ.card_neighborFinset_eq_degree u.1]
    have hdeg_pos : (0 : ℝ) < (Γ.degree u.1 : ℝ) := by rw [hreg u.1]; positivity
    dsimp only [a]
    rw [hσ_mem u, ← Real.rpow_natCast, ← Real.rpow_mul (hlam (η u)).le,
      one_div_mul_cancel hdeg_pos.ne', Real.rpow_one]
  calc (∏ e ∈ E, hcSpecEdgeWeight Γ lam σ e)
    _ = (∏ e ∈ E, adjF e) * (∏ e ∈ E, lamF e) := by simp_rw [hsplit]; exact Finset.prod_mul_distrib
    _ = ((∏ e ∈ E_int, adjF e) * (∏ e ∈ E_bd, adjF e)) * ((∏ u : Λ, lam (η u)) * C) := by
        rw [← Finset.prod_filter_mul_prod_filter_not E (fun e ↦ ∀ v ∈ e, v ∈ Λ) adjF, hlam_total]
    _ = hcVolWeight Γ lam Λ ω η * C := by rw [hadj_int, hadj_bd, hcVolWeight_def]; ring

private lemma hcAdjMatrix_nonneg (i j : ℤ) : 0 ≤ hcAdjMatrix i j := by
  rw [hcAdjMatrix_apply]; split_ifs <;> norm_num

private lemma hcAdjMatrix_le_one (i j : ℤ) : hcAdjMatrix i j ≤ 1 := by
  rw [hcAdjMatrix_apply]; split_ifs <;> norm_num

private lemma hcVolWeight_nonneg {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V)
    (ω : V → ℤ) (η : Λ → ℤ) : 0 ≤ hcVolWeight Γ lam Λ ω η := by
  classical
  rw [hcVolWeight_def]
  exact mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
      (Finset.prod_nonneg fun u _ ↦ (hlam (η u)).le))
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hcAdjMatrix_nonneg _ _)

private lemma hcVolWeight_le_prod_lam {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V)
    (ω : V → ℤ) (η : Λ → ℤ) : hcVolWeight Γ lam Λ ω η ≤ ∏ u : Λ, lam (η u) := by
  classical
  rw [hcVolWeight_def]
  have hp_nn : 0 ≤ ∏ u : Λ, lam (η u) := Finset.prod_nonneg fun u _ ↦ (hlam (η u)).le
  have h1 : (if IsHCAdmissibleOn Γ (Λ : Set V)
      (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω) then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have h2 : (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
      hcAdjMatrix (η u) (ω w)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hcAdjMatrix_nonneg _ _)
      fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ hcAdjMatrix_nonneg _ _)
        fun _ _ ↦ hcAdjMatrix_le_one _ _
  have h2_nn : 0 ≤ ∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
      hcAdjMatrix (η u) (ω w) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hcAdjMatrix_nonneg _ _
  calc _ ≤ (1 * (∏ u : Λ, lam (η u))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 hp_nn) h2 h2_nn (mul_nonneg zero_le_one hp_nn)
    _ = ∏ u : Λ, lam (η u) := by ring

private lemma hcVolWeight_zero_pos {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V)
    (ω : V → ℤ) : 0 < hcVolWeight Γ lam Λ ω (fun _ ↦ 0) := by
  classical
  rw [hcVolWeight_def]
  have hadm : IsHCAdmissibleOn Γ (Λ : Set V)
      (ProbabilityTheory.spliceConfig (Ξ := fun _ : V ↦ ℤ) Λ
        (extendFinsetSpin Λ (fun _ : Λ ↦ (0 : ℤ))) ω) := fun u hu _ _ _ ↦ by
    rw [ProbabilityTheory.spliceConfig_of_mem (Ξ := fun _ : V ↦ ℤ) (i := u) hu]
    simp [extendFinsetSpin]
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hadm).elim), one_mul]
  exact mul_pos (Finset.prod_pos fun _ _ ↦ hlam 0)
    (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by simp)

private lemma summable_prod_fintype_int {ι : Type*} [Fintype ι] {f : ℤ → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : Summable f) :
    Summable (fun η : ι → ℤ ↦ ∏ u : ι, f (η u)) := by
  have hfin : ∀ (n : ℕ), Summable (fun η : Fin n → ℤ ↦ ∏ i : Fin n, f (η i)) := fun n ↦ by
    induction n with
    | zero =>
      exact (hasSum_single (fun _ ↦ 0) fun η hη ↦ absurd (Subsingleton.elim η _) hη).summable
    | succ n ih =>
      let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun η ↦ (η 0, Fin.tail η)
          left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
          right_inv := Fin.cons_self_tail }
      have hsplit : ∀ (a : ℤ) (η : Fin n → ℤ),
          (∏ i : Fin (n + 1), f (e (a, η) i)) = f a * ∏ i : Fin n, f (η i) := fun _ _ ↦ by
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← e.summable_iff]
      change Summable (fun p : ℤ × (Fin n → ℤ) ↦ ∏ i : Fin (n + 1), f (e p i))
      rw [summable_prod_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _)]
      exact ⟨fun a ↦ by simp_rw [hsplit]; exact ih.mul_left (f a),
        by simp_rw [hsplit, tsum_mul_left]; exact hf_sum.mul_right _⟩
  let eι := Equiv.piCongrLeft' (fun _ ↦ ℤ) (Fintype.equivFin ι).symm
  rw [← eι.summable_iff]
  exact (hfin (Fintype.card ι)).congr fun _ ↦
    Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ by simp [eι]

private lemma summable_hcVolWeight_of_summable {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (hsum : Summable lam)
    (Λ : Finset V) (ω : V → ℤ) : Summable (hcVolWeight Γ lam Λ ω) :=
  (summable_prod_fintype_int (fun i ↦ (hlam i).le) hsum).of_nonneg_of_le
    (hcVolWeight_nonneg Γ hlam Λ ω) (hcVolWeight_le_prod_lam Γ hlam Λ ω)

private lemma summable_if_hcVolWeight {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {Λ : Finset V}
    {ω : V → ℤ} (hsum : Summable (hcVolWeight Γ lam Λ ω)) (P : (Λ → ℤ) → Prop) [DecidablePred P] :
    Summable (fun η : Λ → ℤ ↦ if P η then hcVolWeight Γ lam Λ ω η else 0) :=
  hsum.of_nonneg_of_le
    (fun η ↦ by split_ifs; exacts [hcVolWeight_nonneg Γ hlam Λ ω η, le_rfl])
    (fun η ↦ by split_ifs; exacts [le_rfl, hcVolWeight_nonneg Γ hlam Λ ω η])

private lemma pos_tsum_hcVolWeight_of_summable {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {Λ : Finset V} {ω : V → ℤ} (hsum : Summable (hcVolWeight Γ lam Λ ω)) :
    0 < ∑' η : Λ → ℤ, hcVolWeight Γ lam Λ ω η :=
  lt_of_lt_of_le (hcVolWeight_zero_pos Γ hlam Λ ω)
    (hsum.le_tsum (fun _ ↦ 0) fun η _ ↦ hcVolWeight_nonneg Γ hlam Λ ω η)

private noncomputable def hcVolInnerPMF {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V)
    (ω : V → ℤ) : PMF (Λ → ℤ) := by
  classical
  exact if hsum : Summable (hcVolWeight Γ lam Λ ω) then
    ⟨fun η ↦ ENNReal.ofReal (hcVolWeight Γ lam Λ ω η / ∑' η', hcVolWeight Γ lam Λ ω η'), by
      have hpos := pos_tsum_hcVolWeight_of_summable Γ hlam hsum
      set Z := ∑' η', hcVolWeight Γ lam Λ ω η'
      have hnn : ∀ η, 0 ≤ hcVolWeight Γ lam Λ ω η / Z := fun η ↦
        div_nonneg (hcVolWeight_nonneg Γ hlam Λ ω η) hpos.le
      have htsum : (∑' η, ENNReal.ofReal (hcVolWeight Γ lam Λ ω η / Z)) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.div_const Z), tsum_div_const,
          div_self hpos.ne', ENNReal.ofReal_one]
      simpa [htsum] using CompleteLattice.summable.hasSum
        (f := fun η ↦ ENNReal.ofReal (hcVolWeight Γ lam Λ ω η / Z))⟩
  else PMF.pure (fun _ ↦ 0)

private lemma hcVolInnerPMF_apply_of_summable {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {Λ : Finset V}
    {ω : V → ℤ} (hsum : Summable (hcVolWeight Γ lam Λ ω)) (η : Λ → ℤ) :
    hcVolInnerPMF Γ hlam Λ ω η =
      ENNReal.ofReal (hcVolWeight Γ lam Λ ω η / ∑' η', hcVolWeight Γ lam Λ ω η') := by
  classical
  simp only [hcVolInnerPMF, hsum, ↓reduceDIte]
  rfl

private lemma hcVolInnerPMF_congr_weight {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V)
    {ω₁ ω₂ : V → ℤ} (hw : hcVolWeight Γ lam Λ ω₁ = hcVolWeight Γ lam Λ ω₂) :
    hcVolInnerPMF Γ hlam Λ ω₁ = hcVolInnerPMF Γ hlam Λ ω₂ := by
  classical
  ext η
  by_cases hsum : Summable (hcVolWeight Γ lam Λ ω₁)
  · rw [hcVolInnerPMF_apply_of_summable Γ hlam hsum,
      hcVolInnerPMF_apply_of_summable Γ hlam (hw ▸ hsum), hw]
  · simp [hcVolInnerPMF, hsum, hw ▸ hsum]

private noncomputable def bdFinset {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (Λ : Finset V) : Finset V :=
  Λ.biUnion fun u ↦ (Γ.neighborFinset u).filter (· ∉ Λ)

private lemma mem_bdFinset_of_mem_filter {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {Λ : Finset V} {u : Λ} {w : V}
    (hw : w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ)) :
    w ∈ bdFinset Γ Λ :=
  Finset.mem_biUnion.mpr ⟨u.1, u.2, hw⟩

private noncomputable def extendBdSpin {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (Λ : Finset V) (β : bdFinset Γ Λ → ℤ) : V → ℤ :=
  fun v ↦ if hv : v ∈ bdFinset Γ Λ then β ⟨v, hv⟩ else 0

private lemma extendBdSpin_of_mem {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {Λ : Finset V} (β : bdFinset Γ Λ → ℤ) {v : V} (hv : v ∈ bdFinset Γ Λ) :
    extendBdSpin Γ Λ β v = β ⟨v, hv⟩ :=
  dite_eq_left hv

private lemma hcVolWeight_eq_extendBdSpin {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (lam : ℤ → ℝ) (Λ : Finset V) (ω : V → ℤ) :
    hcVolWeight Γ lam Λ (extendBdSpin Γ Λ ((bdFinset Γ Λ).restrict ω)) =
      hcVolWeight Γ lam Λ ω := by
  ext η
  rw [hcVolWeight_def, hcVolWeight_def]
  have hadm : IsHCAdmissibleOn Γ (Λ : Set V)
      (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η)
        (extendBdSpin Γ Λ ((bdFinset Γ Λ).restrict ω))) ↔
      IsHCAdmissibleOn Γ (Λ : Set V)
        (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω) := by
    refine forall₄_congr fun x hx y hy ↦ ?_
    rw [ProbabilityTheory.spliceConfig_of_mem hx, ProbabilityTheory.spliceConfig_of_mem hy,
      ProbabilityTheory.spliceConfig_of_mem hx, ProbabilityTheory.spliceConfig_of_mem hy]
  have hadm_eq : IsHCAdmissibleOn Γ (Λ : Set V)
      (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η)
        (extendBdSpin Γ Λ ((bdFinset Γ Λ).restrict ω))) =
      IsHCAdmissibleOn Γ (Λ : Set V)
        (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω) := propext hadm
  rw [hadm_eq]
  congr 1
  refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun w hw ↦ ?_
  rw [extendBdSpin_of_mem _ (mem_bdFinset_of_mem_filter hw)]
  rfl

private noncomputable def hcVolInnerKernel {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V) :
    Kernel (bdFinset Γ Λ → ℤ) (Λ → ℤ) :=
  ProbabilityTheory.Kernel.ofPMF fun β ↦ hcVolInnerPMF Γ hlam Λ (extendBdSpin Γ Λ β)

private instance instIsMarkovKernelHcVolInnerKernel {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V) :
    IsMarkovKernel (hcVolInnerKernel Γ hlam Λ) := by
  unfold hcVolInnerKernel
  infer_instance

private lemma measurable_extendFinsetSpin {V : Type*} [DecidableEq V] (Λ : Finset V) :
    Measurable (extendFinsetSpin (V := V) Λ) := by
  rw [measurable_pi_iff]
  intro v
  by_cases hv : v ∈ Λ
  · have hfun : (fun η : Λ → ℤ ↦ extendFinsetSpin Λ η v) = fun η ↦ η ⟨v, hv⟩ :=
      funext fun η ↦ dite_eq_left hv
    rw [hfun]
    exact measurable_pi_apply (⟨v, hv⟩ : Λ)
  · have hfun : (fun η : Λ → ℤ ↦ extendFinsetSpin Λ η v) = fun _ ↦ (0 : ℤ) :=
      funext fun η ↦ dite_eq_right hv
    rw [hfun]
    exact measurable_const

private lemma measurable_spliceExtend {V : Type*} [DecidableEq V] (Λ : Finset V) :
    Measurable (fun p : (V → ℤ) × (Λ → ℤ) ↦
      ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ p.2) p.1) :=
  (ProbabilityTheory.measurable_uncurry_spliceConfig Λ).comp
    ((measurable_extendFinsetSpin Λ).comp measurable_snd |>.prodMk measurable_fst)

/-- Finite-volume Markov (Gibbsian) specification kernel $\gamma_\Lambda(\cdot \mid \omega)$
(`lines 314–317`) for the countable-spin hard-core model on a locally finite graph $\Gamma$. -/
noncomputable def hcVolKernel {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) [Γ.LocallyFinite]
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V) :
    Kernel (V → ℤ) (V → ℤ) :=
  ((ProbabilityTheory.Kernel.id : Kernel (V → ℤ) (V → ℤ)) ×ₖ
    ((hcVolInnerKernel Γ hlam Λ).comap (Finset.restrict (π := fun _ : V ↦ ℤ) (bdFinset Γ Λ))
      (Measurable.of_eval fun u ↦ measurable_pi_apply u.1))).map
    (fun p : (V → ℤ) × (Λ → ℤ) ↦
      ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ p.2) p.1)

instance instIsMarkovKernelHcVolKernel {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V) :
    IsMarkovKernel (hcVolKernel Γ hlam Λ) :=
  Kernel.IsMarkovKernel.map _ (measurable_spliceExtend Λ)

private lemma hcVolKernel_apply_set {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (Λ : Finset V) (ω : V → ℤ)
    {s : Set (V → ℤ)} (hs : MeasurableSet s) :
    hcVolKernel Γ hlam Λ ω s =
      (hcVolInnerPMF Γ hlam Λ ω).toMeasure
        {η : Λ → ℤ | ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω ∈ s} := by
  rw [hcVolKernel, Kernel.map_apply' _ (measurable_spliceExtend Λ) ω hs,
    Kernel.id_prod_apply' _ ω (hs.preimage (measurable_spliceExtend Λ)),
    Kernel.comap_apply, hcVolInnerKernel, ProbabilityTheory.Kernel.ofPMF_apply]
  have hpmf := hcVolInnerPMF_congr_weight Γ hlam Λ (hcVolWeight_eq_extendBdSpin Γ lam Λ ω)
  rw [← hpmf]
  rfl

/-- Exact specification formula (`(2.2)` and `lines 314–317`): whenever the finite-volume weight
is summable, $\gamma_\Lambda(\{\sigma \mid \sigma|_\Lambda = \eta\} \mid \omega)$ equals the
normalized ratio of $\prod_{b \cap \Lambda \neq \emptyset} Q_b(\mathrm{sp}_\Lambda(\eta, \omega))$.
-/
theorem hcVolKernel_apply_restrict_eq_spec_ratio {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hreg : Γ.IsRegularOfDegree (k + 1))
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {Λ : Finset V} {ω : V → ℤ}
    (hsum : Summable (hcVolWeight Γ lam Λ ω)) (η : Λ → ℤ) :
    hcVolKernel Γ hlam Λ ω {σ : V → ℤ | Λ.restrict σ = η} =
      ENNReal.ofReal
        ((∏ e ∈ incidentEdgeFinset Γ Λ,
            hcSpecEdgeWeight Γ lam
              (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω) e) /
          ∑' η' : Λ → ℤ, ∏ e ∈ incidentEdgeFinset Γ Λ,
            hcSpecEdgeWeight Γ lam
              (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η') ω) e) := by
  have hmeas_set : MeasurableSet {σ : V → ℤ | Λ.restrict σ = η} :=
    (measurableSet_singleton η).preimage
      (Measurable.of_eval fun u : Λ ↦ measurable_pi_apply u.1)
  have hpre : {η' : Λ → ℤ |
      ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η') ω ∈
        {σ : V → ℤ | Λ.restrict σ = η}} = {η} := by
    ext η'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ funext fun u ↦ by
      simpa [Finset.restrict, extendFinsetSpin_of_mem _ u.2] using congrFun h u,
      fun h ↦ by subst h; ext u; simp [Finset.restrict, extendFinsetSpin_of_mem _ u.2]⟩
  rw [hcVolKernel_apply_set Γ hlam Λ ω hmeas_set, hpre,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton η),
    hcVolInnerPMF_apply_of_summable Γ hlam hsum η]
  obtain ⟨C, hC_pos, hprod⟩ := prod_hcSpecEdgeWeight_incidentEdgeFinset_eq hreg hlam Λ ω
  simp_rw [hprod, tsum_mul_right, mul_div_mul_right _ _ hC_pos.ne']

/-- For every finite volume $\Lambda$, $\gamma_\Lambda(\cdot \mid \omega)$ depends only on the
boundary configuration $\omega|_{V \setminus \Lambda}$. -/
theorem isBoundaryOnlyVolKernel_hcVolKernel {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) :
    ProbabilityTheory.IsBoundaryOnlyVolKernel (hcVolKernel Γ hlam) := by
  intro Λ ω₁ ω₂ heq
  have hsplice_eq : ∀ η : Λ → ℤ,
      ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω₁ =
        ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ω₂ := fun η ↦ by
    ext v; by_cases hv : v ∈ Λ
    · simp [ProbabilityTheory.spliceConfig_of_mem hv]
    · simp [ProbabilityTheory.spliceConfig_of_notMem hv, heq v hv]
  have hw_eq : hcVolWeight Γ lam Λ ω₁ = hcVolWeight Γ lam Λ ω₂ := funext fun η ↦ by
    rw [hcVolWeight_def, hcVolWeight_def, hsplice_eq η]; congr 1
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun w hw ↦
      by rw [heq w (Finset.mem_filter.mp hw).2]
  have hpmf_eq := hcVolInnerPMF_congr_weight Γ hlam Λ hw_eq
  ext s hs
  rw [hcVolKernel_apply_set Γ hlam Λ ω₁ hs, hcVolKernel_apply_set Γ hlam Λ ω₂ hs, hpmf_eq]
  simp only [hsplice_eq]

private noncomputable def combineBallConfig {V : Type*} [DecidableEq V] (B Λ : Finset V)
    (η : Λ → ℤ) (β : (B \ Λ : Finset V) → ℤ) : B → ℤ :=
  fun u ↦ if hu : u.1 ∈ Λ then η ⟨u.1, hu⟩ else β ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩

private lemma combineBallConfig_of_mem {V : Type*} [DecidableEq V] {B Λ : Finset V}
    (η : Λ → ℤ) (β : (B \ Λ : Finset V) → ℤ) {u : V} (huB : u ∈ B) (huΛ : u ∈ Λ) :
    combineBallConfig B Λ η β ⟨u, huB⟩ = η ⟨u, huΛ⟩ :=
  dite_eq_left huΛ

private lemma combineBallConfig_of_notMem {V : Type*} [DecidableEq V] {B Λ : Finset V}
    (η : Λ → ℤ) (β : (B \ Λ : Finset V) → ℤ) {u : V} (huB : u ∈ B) (huΛ : u ∉ Λ) :
    combineBallConfig B Λ η β ⟨u, huB⟩ = β ⟨u, Finset.mem_sdiff.mpr ⟨huB, huΛ⟩⟩ :=
  dite_eq_right huΛ

private noncomputable def ballConfigEquiv {V : Type*} [DecidableEq V] {B Λ : Finset V}
    (hΛ : Λ ⊆ B) : (Λ → ℤ) × ((B \ Λ : Finset V) → ℤ) ≃ (B → ℤ) where
  toFun p := combineBallConfig B Λ p.1 p.2
  invFun ζ := (fun u ↦ ζ ⟨u.1, hΛ u.2⟩, fun v ↦ ζ ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
  left_inv := fun ⟨η, β⟩ ↦ Prod.ext
    (funext fun u ↦ combineBallConfig_of_mem η β (hΛ u.2) u.2)
    (funext fun v ↦ combineBallConfig_of_notMem η β
      (Finset.mem_sdiff.mp v.2).1 (Finset.mem_sdiff.mp v.2).2)
  right_inv ζ := funext fun ⟨_, _⟩ ↦ by dsimp only [combineBallConfig]; split_ifs <;> rfl

private noncomputable def extendOutsideConfig {V : Type*} [DecidableEq V] (B Λ : Finset V)
    (β : (B \ Λ : Finset V) → ℤ) : V → ℤ :=
  fun v ↦ if hv : v ∈ B \ Λ then β ⟨v, hv⟩ else 0

private lemma extendOutsideConfig_of_mem {V : Type*} [DecidableEq V] {B Λ : Finset V}
    (β : (B \ Λ : Finset V) → ℤ) {v : V} (hv : v ∈ B \ Λ) :
    extendOutsideConfig B Λ β v = β ⟨v, hv⟩ :=
  dite_eq_left hv

private noncomputable def ballOutsideWeight {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (lam : ℤ → ℝ) (l : V → V → ℤ → ℝ) (B Λ : Finset V)
    (β : (B \ Λ : Finset V) → ℤ) : ℝ :=
  @ite ℝ (∀ u v : (B \ Λ : Finset V), Γ.Adj u.1 v.1 → hcAdj (β u) (β v))
    (Classical.propDecidable _) 1 0 *
    (∏ v : (B \ Λ : Finset V), lam (β v)) *
    (∏ v : (B \ Λ : Finset V), ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ B),
      boundaryEdgeFactor l w v.1 (β v))

private lemma boundaryLawWeight_combineBallConfig {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} {l : V → V → ℤ → ℝ} {B Λ : Finset V} (hΛ : Λ ⊆ B)
    (hnb : ∀ u ∈ Λ, Γ.neighborFinset u ⊆ B) (η : Λ → ℤ) (β : (B \ Λ : Finset V) → ℤ) :
    boundaryLawWeight Γ lam l B (combineBallConfig B Λ η β) =
      hcVolWeight Γ lam Λ (extendOutsideConfig B Λ β) η * ballOutsideWeight Γ lam l B Λ β := by
  have hsplice_mem : ∀ (u : V) (hu : u ∈ Λ), ProbabilityTheory.spliceConfig (Ξ := fun _ : V ↦ ℤ) Λ
      (extendFinsetSpin Λ η) (extendOutsideConfig B Λ β) u = η ⟨u, hu⟩ := fun u hu ↦ by
    rw [ProbabilityTheory.spliceConfig_of_mem (Ξ := fun _ : V ↦ ℤ) (i := u) hu,
      extendFinsetSpin_of_mem]
  have hadm_iff :
      (∀ u v : B, Γ.Adj u.1 v.1 →
        hcAdj (combineBallConfig B Λ η β u) (combineBallConfig B Λ η β v)) ↔
      (IsHCAdmissibleOn Γ (Λ : Set V) (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η)
          (extendOutsideConfig B Λ β)) ∧
        (∀ u : Λ, ∀ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
          hcAdj (η u) (extendOutsideConfig B Λ β w)) ∧
        (∀ u v : (B \ Λ : Finset V), Γ.Adj u.1 v.1 → hcAdj (β u) (β v))) := by
    refine ⟨fun h ↦ ⟨fun u hu v hv huv ↦ ?_, fun u w hw ↦ ?_, fun u v huv ↦ ?_⟩,
      fun ⟨hadm_in, hadm_bd, hadm_out⟩ u v huv ↦ ?_⟩
    · rw [hsplice_mem u hu, hsplice_mem v hv]
      have h1 := h ⟨u, hΛ hu⟩ ⟨v, hΛ hv⟩ huv
      rwa [combineBallConfig_of_mem η β (hΛ hu) hu, combineBallConfig_of_mem η β (hΛ hv) hv] at h1
    · obtain ⟨hw_nb, hw_not⟩ := Finset.mem_filter.mp hw
      have hwB := hnb u.1 u.2 hw_nb
      have hw_sdiff : w ∈ B \ Λ := Finset.mem_sdiff.mpr ⟨hwB, hw_not⟩
      have h1 := h ⟨u.1, hΛ u.2⟩ ⟨w, hwB⟩ ((mem_neighborFinset Γ u.1 w).mp hw_nb)
      rwa [combineBallConfig_of_mem η β (hΛ u.2) u.2,
        combineBallConfig_of_notMem η β hwB hw_not, ← extendOutsideConfig_of_mem β hw_sdiff] at h1
    · obtain ⟨huB, hu_not⟩ := Finset.mem_sdiff.mp u.2
      obtain ⟨hvB, hv_not⟩ := Finset.mem_sdiff.mp v.2
      have h1 := h ⟨u.1, huB⟩ ⟨v.1, hvB⟩ huv
      rwa [combineBallConfig_of_notMem η β huB hu_not,
        combineBallConfig_of_notMem η β hvB hv_not] at h1
    · by_cases hu : u.1 ∈ Λ <;> by_cases hv : v.1 ∈ Λ
      · have h1 := hadm_in u.1 hu v.1 hv huv
        rw [hsplice_mem u.1 hu, hsplice_mem v.1 hv] at h1
        rwa [combineBallConfig_of_mem η β u.2 hu, combineBallConfig_of_mem η β v.2 hv]
      · have h1 := hadm_bd ⟨u.1, hu⟩ v.1
          (Finset.mem_filter.mpr ⟨(mem_neighborFinset Γ u.1 v.1).mpr huv, hv⟩)
        rw [extendOutsideConfig_of_mem β (Finset.mem_sdiff.mpr ⟨v.2, hv⟩)] at h1
        rwa [combineBallConfig_of_mem η β u.2 hu, combineBallConfig_of_notMem η β v.2 hv]
      · have h1 := hadm_bd ⟨v.1, hv⟩ u.1
          (Finset.mem_filter.mpr ⟨(mem_neighborFinset Γ v.1 u.1).mpr huv.symm, hu⟩)
        rw [extendOutsideConfig_of_mem β (Finset.mem_sdiff.mpr ⟨u.2, hu⟩), hcAdj_comm] at h1
        rwa [combineBallConfig_of_notMem η β u.2 hu, combineBallConfig_of_mem η β v.2 hv]
      · have h1 := hadm_out ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
          ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ huv
        rwa [combineBallConfig_of_notMem η β u.2 hu, combineBallConfig_of_notMem η β v.2 hv]
  let pB := ∀ u v : B, Γ.Adj u.1 v.1 →
    hcAdj (combineBallConfig B Λ η β u) (combineBallConfig B Λ η β v)
  let pΛ := IsHCAdmissibleOn Γ (Λ : Set V)
    (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) (extendOutsideConfig B Λ β))
  let pBd := ∀ u : Λ, ∀ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
    hcAdj (η u) (extendOutsideConfig B Λ β w)
  let pOut := ∀ u v : (B \ Λ : Finset V), Γ.Adj u.1 v.1 → hcAdj (β u) (β v)
  have hbd_prod : (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
        hcAdjMatrix (η u) (extendOutsideConfig B Λ β w)) =
      @ite ℝ pBd (Classical.propDecidable _) 1 0 := by
    by_cases h : pBd
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun u _ ↦ Finset.prod_eq_one fun w hw ↦
        ite_eq_left (h u w hw)
    · rw [ite_eq_right h]; dsimp only [pBd] at h; push Not at h
      obtain ⟨u₀, w₀, hw₀, hnot⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ u₀)
        (Finset.prod_eq_zero hw₀ (ite_eq_right hnot))
  have hite_prod :
      (@ite ℝ pB (Classical.propDecidable _) 1 0) =
      (@ite ℝ pΛ (Classical.propDecidable _) 1 0) *
        (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
          hcAdjMatrix (η u) (extendOutsideConfig B Λ β w)) *
        (@ite ℝ pOut (Classical.propDecidable _) 1 0) := by
    rw [hbd_prod]
    by_cases h1 : pΛ <;> by_cases h2 : pBd <;> by_cases h3 : pOut
    · rw [ite_eq_left (hadm_iff.mpr ⟨h1, h2, h3⟩), ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      ring
    · rw [ite_eq_right (fun h ↦ h3 (hadm_iff.mp h).2.2), ite_eq_right h3]; ring
    · rw [ite_eq_right (fun h ↦ h2 (hadm_iff.mp h).2.1), ite_eq_right h2]; ring
    · rw [ite_eq_right (fun h ↦ h2 (hadm_iff.mp h).2.1), ite_eq_right h2]; ring
    · rw [ite_eq_right (fun h ↦ h1 (hadm_iff.mp h).1), ite_eq_right h1]; ring
    · rw [ite_eq_right (fun h ↦ h1 (hadm_iff.mp h).1), ite_eq_right h1]; ring
    · rw [ite_eq_right (fun h ↦ h1 (hadm_iff.mp h).1), ite_eq_right h1]; ring
    · rw [ite_eq_right (fun h ↦ h1 (hadm_iff.mp h).1), ite_eq_right h1]; ring
  let eSum : Λ ⊕ (B \ Λ : Finset V) ≃ B :=
    { toFun := Sum.elim (fun u ↦ ⟨u.1, hΛ u.2⟩) (fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
      invFun := fun u ↦ if hu : u.1 ∈ Λ then Sum.inl ⟨u.1, hu⟩
        else Sum.inr ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
      left_inv := by rintro (u | v); exacts [by simp [u.2], by simp [(Finset.mem_sdiff.mp v.2).2]]
      right_inv := fun u ↦ by dsimp only; split_ifs <;> rfl }
  have hlam_split : (∏ u : B, lam (combineBallConfig B Λ η β u)) =
      (∏ u : Λ, lam (η u)) * (∏ v : (B \ Λ : Finset V), lam (β v)) := by
    rw [← Fintype.prod_equiv eSum (fun x ↦ lam (combineBallConfig B Λ η β (eSum x)))
        (fun u ↦ lam (combineBallConfig B Λ η β u)) (fun _ ↦ rfl), Fintype.prod_sum_type]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun u _ ↦ by
        change lam (combineBallConfig B Λ η β ⟨u.1, hΛ u.2⟩) = lam (η u)
        rw [combineBallConfig_of_mem η β (hΛ u.2) u.2])
      (Finset.prod_congr rfl fun v _ ↦ by
        change lam (combineBallConfig B Λ η β ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩) = lam (β v)
        rw [combineBallConfig_of_notMem η β (Finset.mem_sdiff.mp v.2).1
          (Finset.mem_sdiff.mp v.2).2])
  have hbd_split : (∏ u : B, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ B),
        boundaryEdgeFactor l w u.1 (combineBallConfig B Λ η β u)) =
      ∏ v : (B \ Λ : Finset V), ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ B),
        boundaryEdgeFactor l w v.1 (β v) := by
    rw [← Fintype.prod_equiv eSum (fun x ↦ ∏ w ∈ (Γ.neighborFinset (eSum x).1).filter (· ∉ B),
          boundaryEdgeFactor l w (eSum x).1 (combineBallConfig B Λ η β (eSum x)))
        (fun u ↦ ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ B),
          boundaryEdgeFactor l w u.1 (combineBallConfig B Λ η β u)) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    have h1 : (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset (eSum (Sum.inl u)).1).filter (· ∉ B),
        boundaryEdgeFactor l w (eSum (Sum.inl u)).1
          (combineBallConfig B Λ η β (eSum (Sum.inl u)))) = 1 :=
      Finset.prod_eq_one fun u _ ↦ by
        have hemp : (Γ.neighborFinset u.1).filter (· ∉ B) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
          exact fun hw ↦ hnb u.1 u.2 hw
        change ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ B), _ = 1
        rw [hemp, Finset.prod_empty]
    rw [h1, one_mul]
    exact Finset.prod_congr rfl fun v _ ↦ by
      change (∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ B),
          boundaryEdgeFactor l w v.1
            (combineBallConfig B Λ η β ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)) = _
      rw [combineBallConfig_of_notMem η β (Finset.mem_sdiff.mp v.2).1
        (Finset.mem_sdiff.mp v.2).2]
  rw [boundaryLawWeight_def, hite_prod, hlam_split, hbd_split, hcVolWeight_def, ballOutsideWeight]
  ring

private lemma isVolDLRCompatible_cylinder_of_ball {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (Λ J : Finset V) (S : Set (J → ℤ)) :
    let μ := boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm
    let γ := hcVolKernel Γ hlam
    μ (MeasureTheory.cylinder J S) =
      ((μ ⊗ₘ γ Λ).map
        (fun p : (V → ℤ) × (V → ℤ) ↦ ProbabilityTheory.spliceConfig Λ p.2 p.1))
        (MeasureTheory.cylinder J S) := by
  classical
  dsimp only
  let μ := boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm
  let γ := hcVolKernel Γ hlam
  let x₀ : V := Classical.arbitrary V
  let N : ℕ := (J ∪ Λ).sup (Γ.dist x₀) + 1
  let B : Finset V := cayleyBallFinset hΓ.isTree x₀ N
  have hJB : J ⊆ B := fun u hu ↦ (mem_cayleyBallFinset_iff hΓ.isTree x₀ u N).mpr
    (Nat.le_trans (Finset.le_sup (Finset.mem_union_left _ hu)) (Nat.le_succ _))
  have hΛB : Λ ⊆ B := fun u hu ↦ (mem_cayleyBallFinset_iff hΓ.isTree x₀ u N).mpr
    (Nat.le_trans (Finset.le_sup (Finset.mem_union_right _ hu)) (Nat.le_succ _))
  have hnbB : ∀ u ∈ Λ, Γ.neighborFinset u ⊆ B := fun u hu w hw ↦ by
    rw [mem_cayleyBallFinset_iff]
    have hadj : Γ.Adj u w := (mem_neighborFinset Γ u w).mp hw
    have htri : Γ.dist x₀ w ≤ Γ.dist x₀ u + 1 := calc Γ.dist x₀ w
      _ ≤ ((hΓ.isTree.uniquePath x₀ u).append (hΓ.isTree.uniquePath u w)).length :=
          SimpleGraph.dist_le _
      _ = Γ.dist x₀ u + Γ.dist u w := by
          rw [Walk.length_append, hΓ.isTree.uniquePath_length_eq_dist,
            hΓ.isTree.uniquePath_length_eq_dist]
      _ ≤ Γ.dist x₀ u + 1 := by
          have hd := SimpleGraph.dist_le (Walk.cons hadj Walk.nil); simp at hd; omega
    have hle : Γ.dist x₀ u ≤ (J ∪ Λ).sup (Γ.dist x₀) := Finset.le_sup (Finset.mem_union_right _ hu)
    omega
  have hsum_lam : Summable lam :=
    summable_int_activity_of_isNormalisableBoundaryLaw hnorm_bl hnorm
  have hsp_B := summable_and_pos_boundaryLawWeight_ball hk hΓ hlam hBL hnorm_bl hnorm x₀ N
  let ZB := ∑' ζ : B → ℤ, boundaryLawWeight Γ lam l B ζ
  let Φ : (V → ℤ) × (V → ℤ) → (V → ℤ) := fun p ↦ ProbabilityTheory.spliceConfig Λ p.2 p.1
  have hΦ_meas : Measurable Φ :=
    (ProbabilityTheory.measurable_uncurry_spliceConfig Λ).comp measurable_swap
  have hcyl_meas : MeasurableSet (MeasureTheory.cylinder (α := fun _ : V ↦ ℤ) J S) :=
    MeasurableSet.cylinder J (MeasurableSet.of_discrete (s := S))
  rw [Measure.map_apply hΦ_meas hcyl_meas, Measure.compProd_apply (hcyl_meas.preimage hΦ_meas)]
  let restB : (B → ℤ) → (B \ Λ : Finset V) → ℤ := fun ζ v ↦ ζ ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
  have hw_dep_B : ∀ (ξ : V → ℤ) (η : Λ → ℤ), hcVolWeight Γ lam Λ ξ η =
      hcVolWeight Γ lam Λ (extendOutsideConfig B Λ (restB (B.restrict ξ))) η := fun ξ η ↦ by
    rw [hcVolWeight_def, hcVolWeight_def]
    have hadm : IsHCAdmissibleOn Γ (Λ : Set V)
          (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η) ξ) ↔
        IsHCAdmissibleOn Γ (Λ : Set V) (ProbabilityTheory.spliceConfig Λ (extendFinsetSpin Λ η)
          (extendOutsideConfig B Λ (restB (B.restrict ξ)))) := by
      refine forall₄_congr fun u hu v hv ↦ ?_
      simp [ProbabilityTheory.spliceConfig_of_mem hu, ProbabilityTheory.spliceConfig_of_mem hv]
    simp only [hadm]; congr 1
    exact Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun w hw ↦ by
      obtain ⟨hw_nb, hw_not⟩ := Finset.mem_filter.mp hw
      have hw_sdiff : w ∈ B \ Λ := Finset.mem_sdiff.mpr ⟨hnbB u.1 u.2 hw_nb, hw_not⟩
      rw [extendOutsideConfig_of_mem _ hw_sdiff]
      rfl
  let gB : (B → ℤ) → ℝ≥0∞ := fun ζ ↦
    (hcVolInnerPMF Γ hlam Λ (extendOutsideConfig B Λ (restB ζ))).toMeasure
      {η : Λ → ℤ | (fun v : J ↦ combineBallConfig B Λ η (restB ζ) ⟨v.1, hJB v.2⟩) ∈ S}
  have hkern_eq : ∀ ξ : V → ℤ,
      γ Λ ξ (Prod.mk ξ ⁻¹' (Φ ⁻¹' MeasureTheory.cylinder (α := fun _ : V ↦ ℤ) J S)) =
        gB (B.restrict ξ) := fun ξ ↦ by
    have hpmf_eq := hcVolInnerPMF_congr_weight Γ hlam Λ (funext (hw_dep_B ξ))
    have hset_meas : MeasurableSet
        (Prod.mk ξ ⁻¹' (Φ ⁻¹' MeasureTheory.cylinder (α := fun _ : V ↦ ℤ) J S)) :=
      (hcyl_meas.preimage hΦ_meas).preimage measurable_prodMk_left
    rw [hcVolKernel_apply_set Γ hlam Λ ξ hset_meas, hpmf_eq]
    congr 1; ext η
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Φ, MeasureTheory.mem_cylinder]
    refine iff_of_eq (congrArg (· ∈ S) (funext fun v ↦ ?_))
    dsimp only [Finset.restrict]
    by_cases hv : v.1 ∈ Λ
    · rw [ProbabilityTheory.spliceConfig_of_mem hv, ProbabilityTheory.spliceConfig_of_mem hv,
        extendFinsetSpin_of_mem η hv,
        combineBallConfig_of_mem η (restB (B.restrict ξ)) (hJB v.2) hv]
    · rw [ProbabilityTheory.spliceConfig_of_notMem hv,
        combineBallConfig_of_notMem η (restB (B.restrict ξ)) (hJB v.2) hv]
      rfl
  rw [lintegral_congr hkern_eq]
  have hB_meas : Measurable (Finset.restrict (π := fun _ : V ↦ ℤ) B) :=
    Measurable.of_eval fun (u : B) ↦ measurable_pi_apply u.1
  have hprojB := isProjectiveLimit_boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ B
  have hfin_eq_ball : finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ B =
      ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ N := by
    have hle : B.sup (Γ.dist x₀) ≤ N :=
      Finset.sup_le fun u hu ↦ (mem_cayleyBallFinset_iff hΓ.isTree x₀ u N).mp hu
    rw [finsetBoundaryLawMeasure_def,
      ← map_ballBoundaryLawMeasure_of_le hk hΓ hlam hBL hnorm_bl hnorm x₀ hle,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_id
  have hlintegral_B : (∫⁻ ξ, gB (B.restrict ξ) ∂μ) =
      ∫⁻ ζ, gB ζ ∂(ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ N) := by
    rw [← hfin_eq_ball, ← hprojB, lintegral_map (Measurable.of_discrete) hB_meas]
  have hlhs_B : μ (MeasureTheory.cylinder (α := fun _ : V ↦ ℤ) J S) =
      (ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ N)
        {ζ : B → ℤ | (fun v : J ↦ ζ ⟨v.1, hJB v.2⟩) ∈ S} := by
    have hset : MeasureTheory.cylinder (α := fun _ : V ↦ ℤ) J S =
        B.restrict ⁻¹' {ζ : B → ℤ | (fun v : J ↦ ζ ⟨v.1, hJB v.2⟩) ∈ S} := rfl
    rw [hset, ← Measure.map_apply hB_meas (MeasurableSet.of_discrete), hprojB, hfin_eq_ball]
  rw [hlintegral_B, hlhs_B, ballBoundaryLawMeasure_def, MeasureTheory.lintegral_countable',
    ← Measure.tsum_indicator_apply_singleton _ _ (MeasurableSet.of_discrete)]
  simp only [Set.indicator_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ballBoundaryLawPMF_apply]
  let lhsTerm : (B → ℤ) → ℝ := fun ζ ↦
    (if (fun v : J ↦ ζ ⟨v.1, hJB v.2⟩) ∈ S then boundaryLawWeight Γ lam l B ζ else 0) / ZB
  let innerCond : ((B \ Λ : Finset V) → ℤ) → ℝ := fun β ↦
    (∑' η : Λ → ℤ, if (fun v : J ↦ combineBallConfig B Λ η β ⟨v.1, hJB v.2⟩) ∈ S then
        hcVolWeight Γ lam Λ (extendOutsideConfig B Λ β) η else 0) /
      (∑' η' : Λ → ℤ, hcVolWeight Γ lam Λ (extendOutsideConfig B Λ β) η')
  let rhsTerm : (B → ℤ) → ℝ := fun ζ ↦ (boundaryLawWeight Γ lam l B ζ / ZB) * innerCond (restB ζ)
  have hinnerCond_bounds : ∀ β : (B \ Λ : Finset V) → ℤ, 0 ≤ innerCond β ∧ innerCond β ≤ 1 := by
    intro β
    let ωβ := extendOutsideConfig B Λ β
    have hsum_ω := summable_hcVolWeight_of_summable Γ hlam hsum_lam Λ ωβ
    have hpos_ω := pos_tsum_hcVolWeight_of_summable Γ hlam hsum_ω
    have hnum_summ := summable_if_hcVolWeight Γ hlam hsum_ω
      (fun η ↦ (fun v : J ↦ combineBallConfig B Λ η β ⟨v.1, hJB v.2⟩) ∈ S)
    exact ⟨div_nonneg (tsum_nonneg fun η ↦ by
        split_ifs; exacts [hcVolWeight_nonneg Γ hlam Λ ωβ η, le_rfl]) hpos_ω.le,
      (div_le_one hpos_ω).mpr (hnum_summ.tsum_le_tsum (fun η ↦ by
        split_ifs; exacts [le_rfl, hcVolWeight_nonneg Γ hlam Λ ωβ η]) hsum_ω)⟩
  have hlhs_term_eq : ∀ ζ : B → ℤ,
      (if ζ ∈ {ζ : B → ℤ | (fun v : J ↦ ζ ⟨v.1, hJB v.2⟩) ∈ S} then
        ENNReal.ofReal (boundaryLawWeight Γ lam l B ζ / ∑' ζ', boundaryLawWeight Γ lam l B ζ')
      else 0) = ENNReal.ofReal (lhsTerm ζ) :=
        fun ζ ↦ by dsimp only [lhsTerm, ZB]; change (if (fun v : J ↦ ζ ⟨v.1,
          hJB v.2⟩) ∈ S then _ else _) = _; split_ifs <;> simp
  have hrhs_term_eq : ∀ ζ : B → ℤ, gB ζ * ENNReal.ofReal (boundaryLawWeight Γ lam l B ζ /
        ∑' ζ', boundaryLawWeight Γ lam l B ζ') = ENNReal.ofReal (rhsTerm ζ) := fun ζ ↦ by
    let ωζ := extendOutsideConfig B Λ (restB ζ)
    have hsum_ω := summable_hcVolWeight_of_summable Γ hlam hsum_lam Λ ωζ
    have hpos_ω := pos_tsum_hcVolWeight_of_summable Γ hlam hsum_ω
    let Zω := ∑' η' : Λ → ℤ, hcVolWeight Γ lam Λ ωζ η'
    have hgB_eq : gB ζ = ENNReal.ofReal (innerCond (restB ζ)) := by
      dsimp only [gB, innerCond, Zω]
      rw [← Measure.tsum_indicator_apply_singleton _ _ (MeasurableSet.of_discrete)]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      have hpmf_apply : ∀ η : Λ → ℤ,
          hcVolInnerPMF Γ hlam Λ ωζ η = ENNReal.ofReal (hcVolWeight Γ lam Λ ωζ η / Zω) :=
        hcVolInnerPMF_apply_of_summable Γ hlam hsum_ω
      have hterm_eq : ∀ η : Λ → ℤ,
          (if (fun v : J ↦ combineBallConfig B Λ η (restB ζ) ⟨v.1, hJB v.2⟩) ∈ S then
              hcVolInnerPMF Γ hlam Λ ωζ η else 0) =
            ENNReal.ofReal
              ((if (fun v : J ↦ combineBallConfig B Λ η (restB ζ) ⟨v.1, hJB v.2⟩) ∈ S
                then hcVolWeight Γ lam Λ ωζ η else 0) / Zω) := fun η ↦ by
        rw [hpmf_apply]; split_ifs <;> simp
      rw [tsum_congr hterm_eq]
      have hnn : ∀ η : Λ → ℤ, 0 ≤ (if (fun v : J ↦ combineBallConfig B Λ η (restB ζ)
          ⟨v.1, hJB v.2⟩) ∈ S then hcVolWeight Γ lam Λ ωζ η else 0) / Zω := fun η ↦
        div_nonneg (by split_ifs; exacts [hcVolWeight_nonneg Γ hlam Λ ωζ η, le_rfl]) hpos_ω.le
      have hsumm := summable_if_hcVolWeight Γ hlam hsum_ω
        (fun η ↦ (fun v : J ↦ combineBallConfig B Λ η (restB ζ) ⟨v.1, hJB v.2⟩) ∈ S)
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsumm.div_const Zω), tsum_div_const]
    rw [hgB_eq, ← ENNReal.ofReal_mul (hinnerCond_bounds (restB ζ)).1]
    dsimp only [rhsTerm, ZB]; ring_nf
  rw [tsum_congr hlhs_term_eq, tsum_congr hrhs_term_eq]
  have hlhs_nn : ∀ ζ : B → ℤ, 0 ≤ lhsTerm ζ := fun ζ ↦
    div_nonneg (by split_ifs; exacts [boundaryLawWeight_nonneg Γ hlam hBL.1 B ζ, le_rfl]) hsp_B.2.le
  have hrhs_nn : ∀ ζ : B → ℤ, 0 ≤ rhsTerm ζ := fun ζ ↦
    mul_nonneg (div_nonneg (boundaryLawWeight_nonneg Γ hlam hBL.1 B ζ) hsp_B.2.le)
      (hinnerCond_bounds (restB ζ)).1
  have hlhs_sum : Summable lhsTerm := (hsp_B.1.div_const ZB).of_nonneg_of_le hlhs_nn fun ζ ↦
    div_le_div_of_nonneg_right
      (by split_ifs; exacts [le_rfl, boundaryLawWeight_nonneg Γ hlam hBL.1 B ζ]) hsp_B.2.le
  have hrhs_sum : Summable rhsTerm := (hsp_B.1.div_const ZB).of_nonneg_of_le hrhs_nn fun ζ ↦
    mul_le_of_le_one_right (div_nonneg (boundaryLawWeight_nonneg Γ hlam hBL.1 B ζ) hsp_B.2.le)
      (hinnerCond_bounds (restB ζ)).2
  rw [← ENNReal.ofReal_tsum_of_nonneg hlhs_nn hlhs_sum,
    ← ENNReal.ofReal_tsum_of_nonneg hrhs_nn hrhs_sum]; congr 1
  let e := (Equiv.prodComm ((B \ Λ : Finset V) → ℤ) (Λ → ℤ)).trans (ballConfigEquiv hΛB)
  have hrest_combine : ∀ (β : (B \ Λ : Finset V) → ℤ) (η : Λ → ℤ),
      restB (combineBallConfig B Λ η β) = β := fun _ _ ↦ funext fun v ↦ by
    simp [restB, combineBallConfig, (Finset.mem_sdiff.mp v.2).2]
  have hlhs_prod : Summable (fun p : ((B \ Λ : Finset V) → ℤ) × (Λ → ℤ) ↦ lhsTerm (e p)) :=
    e.summable_iff.mpr hlhs_sum
  have hrhs_prod : Summable (fun p : ((B \ Λ : Finset V) → ℤ) × (Λ → ℤ) ↦ rhsTerm (e p)) :=
    e.summable_iff.mpr hrhs_sum
  rw [← e.tsum_eq, ← e.tsum_eq,
    hlhs_prod.tsum_prod' ((summable_prod_of_nonneg (fun p ↦ hlhs_nn (e p))).mp hlhs_prod).1,
    hrhs_prod.tsum_prod' ((summable_prod_of_nonneg (fun p ↦ hrhs_nn (e p))).mp hrhs_prod).1]
  refine tsum_congr fun β ↦ ?_
  let ωβ := extendOutsideConfig B Λ β
  have hpos_ω := pos_tsum_hcVolWeight_of_summable Γ hlam
    (summable_hcVolWeight_of_summable Γ hlam hsum_lam Λ ωβ)
  have hterm_r : ∀ η₀ : Λ → ℤ, rhsTerm (e (β, η₀)) =
      hcVolWeight Γ lam Λ ωβ η₀ * (ballOutsideWeight Γ lam l B Λ β / ZB * innerCond β) :=
        fun η₀ ↦ by
    dsimp only [rhsTerm, e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      ballConfigEquiv, Equiv.coe_fn_mk]
    rw [hrest_combine, boundaryLawWeight_combineBallConfig Γ hΛB hnbB]; dsimp only [ωβ]; ring
  have hterm_l : ∀ η₀ : Λ → ℤ, lhsTerm (e (β, η₀)) =
      (ballOutsideWeight Γ lam l B Λ β / ZB) *
        (if (fun v : J ↦ combineBallConfig B Λ η₀ β ⟨v.1, hJB v.2⟩) ∈ S then
          hcVolWeight Γ lam Λ ωβ η₀ else 0) := fun η₀ ↦ by
    dsimp only [lhsTerm, e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      ballConfigEquiv, Equiv.coe_fn_mk]
    rw [boundaryLawWeight_combineBallConfig Γ hΛB hnbB]; dsimp only [ωβ]; split_ifs <;> ring
  symm; simp_rw [hterm_r, hterm_l]; rw [tsum_mul_right, tsum_mul_left]
  dsimp only [innerCond, ωβ]
  have hne : (∑' η' : Λ → ℤ, hcVolWeight Γ lam Λ (extendOutsideConfig B Λ β) η') ≠ 0 := hpos_ω.ne'
  field_simp

/-- Finite-volume DLR Gibbs compatibility (`lines 314–317`): the boundary-law Gibbs measure $\mu_l$
is compatible with the hard-core finite-volume Markov specification $\gamma_\Lambda$. -/
theorem isVolDLRCompatible_boundaryLawGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l) :
    ProbabilityTheory.IsVolDLRCompatible (hcVolKernel Γ hlam)
      (boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm) := by
  let μ := boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm
  let γ := hcVolKernel Γ hlam
  rw [ProbabilityTheory.isVolDLRCompatible_iff]
  intro Λ g hg ⟨M, hM⟩
  let Φ : (V → ℤ) × (V → ℤ) → (V → ℤ) := fun p ↦ ProbabilityTheory.spliceConfig Λ p.2 p.1
  have hΦ : Measurable Φ :=
    (ProbabilityTheory.measurable_uncurry_spliceConfig Λ).comp measurable_swap
  have hmap : (μ ⊗ₘ γ Λ).map Φ = μ := by
    refine MeasureTheory.ext_of_generate_finite (MeasureTheory.measurableCylinders (fun _ : V ↦ ℤ))
      MeasureTheory.generateFrom_measurableCylinders.symm
      MeasureTheory.isPiSystem_measurableCylinders ?_ ?_
    · intro s hs
      obtain ⟨J, S, _, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).mp hs
      exact (isVolDLRCompatible_cylinder_of_ball hk hΓ hlam hBL hnorm_bl hnorm Λ J S).symm
    · rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
  have hint : Integrable (fun p ↦ g (Φ p)) (μ ⊗ₘ γ Λ) :=
    Integrable.of_bound (hg.comp hΦ).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hM (Φ p))
  calc ∫ ξ, g ξ ∂μ
    _ = ∫ ξ, g ξ ∂((μ ⊗ₘ γ Λ).map Φ) := by rw [hmap]
    _ = ∫ p, g (Φ p) ∂(μ ⊗ₘ γ Λ) := integral_map hΦ.aemeasurable hg.aestronglyMeasurable
    _ = ∫ ξ, ∫ ξ', g (ProbabilityTheory.spliceConfig Λ ξ' ξ) ∂(γ Λ ξ) ∂μ :=
      Measure.integral_compProd hint

/-- Single-site DLR Gibbs compatibility (`lines 314–317`): $\mu_l$ is compatible with the induced
single-site specification $\pi_x^\gamma = (\sigma_x)_* \gamma_{\{x\}}$. -/
theorem isSiteDLRCompatible_boundaryLawGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l) :
    ProbabilityTheory.IsSiteDLRCompatible
      (ProbabilityTheory.inducedSiteKernel (hcVolKernel Γ hlam))
      (boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm) :=
  (isVolDLRCompatible_boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl
    hnorm).isSiteDLRCompatible_inducedSiteKernel

/-- A measure $\mu$ on `V → ℤ` is a **proper finite-volume hard-core DLR Gibbs measure**
(`lines 314–317`) if it is compatible with the hard-core specification `hcVolKernel` and, for every
finite volume $\Lambda \Subset V$, the partition function $\sum_\eta W_\Lambda(\eta \mid \omega)$
is finite (`Summable (hcVolWeight Γ lam Λ ω)`) for $\mu$-almost every boundary condition $\omega$.
-/
def IsProperHCVolDLR {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) [Γ.LocallyFinite]
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (μ : Measure (V → ℤ)) : Prop :=
  ProbabilityTheory.IsVolDLRCompatible (hcVolKernel Γ hlam) μ ∧
    ∀ Λ : Finset V, ∀ᵐ ω ∂μ, Summable (hcVolWeight Γ lam Λ ω)

theorem isProperHCVolDLR_iff {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) [Γ.LocallyFinite]
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) (μ : Measure (V → ℤ)) :
    IsProperHCVolDLR Γ hlam μ ↔
      ProbabilityTheory.IsVolDLRCompatible (hcVolKernel Γ hlam) μ ∧
        ∀ Λ : Finset V, ∀ᵐ ω ∂μ, Summable (hcVolWeight Γ lam Λ ω) :=
  Iff.rfl

/-- Every infinite-volume boundary-law Gibbs measure $\mu_l$ is a proper finite-volume hard-core
DLR Gibbs measure: it satisfies `IsVolDLRCompatible` and has $\mu_l$-almost surely summable
finite-volume partition functions for every $\Lambda \Subset V$ (`lines 314–317`). -/
theorem isProperHCVolDLR_boundaryLawGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l) :
    IsProperHCVolDLR Γ hlam
      (boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm) := by
  refine ⟨isVolDLRCompatible_boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm, fun Λ ↦ ?_⟩
  have hsum_lam : Summable lam :=
    summable_int_activity_of_isNormalisableBoundaryLaw hnorm_bl hnorm
  exact Filter.Eventually.of_forall fun ω ↦ summable_hcVolWeight_of_summable Γ hlam hsum_lam Λ ω

end TransferMatrixAndDLRSpecification

end Papers.arxiv_2205_02025
