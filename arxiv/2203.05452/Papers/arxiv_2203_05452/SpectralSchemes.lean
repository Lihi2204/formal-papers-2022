module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Carlier, Florent Renac, "Invariant
   domain preserving high-order spectral discontinuous approximations of hyperbolic systems",
   arXiv:2203.05452, https://arxiv.org/abs/2203.05452. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05452.SpectralSchemesCore

/-!
# High-Order DGSEM Boundary-Multiplicity Quadrature, IDP CFL, and Witnesses

Complete, `sorry`-free formalization of the boundary-multiplicity trace quadrature, Erratum D
counterexample and low-dimensional equivalence, high-order curvilinear DGSEM IDP CFL theorem
(`\label{eq:CFL_DGSEM}`), end-to-end pseudo-equilibrium and quasiconcave limiter theorem, and
curvilinear free-stream preservation witnesses from Sections 4.2–4.3 of Valentin Carlier and
Florent Renac, *Invariant domain preserving high-order spectral discontinuous approximations of
hyperbolic systems* (`arXiv:2203.05452`).

## Main declarations

- **DGSEM boundary-multiplicity trace quadrature, Erratum D, and IDP CFL**:
  `dgsemBoundaryMultiplicity`, `card_filter_dgsemFacetNode_eq_multiplicity`,
  `dgsemInteriorWeight`, `dgsemTildeWeight`, `dgsem_volume_sum_eq_interior_add_tilde`,
  `dgsemCellAverage_eq_interior_add_tilde`, `dgsem_trace_quadrature_weights`,
  `dgsemPaperThreeBranchFactor`, `dgsemPaperThreeBranchFactor_eq_inv_of_le_three`,
  `dgsemTildeWeight_eq_threeBranch_of_le_three`, `not_dgsem_literal_three_branch_exact_dim4`,
  `dgsemFaceUpdate`, `dgsem_idp_of_cfl`, `dgsem_exists_pseudoEquilibrium_and_idp`.
- **Concrete `[Nontrivial]` witnesses**:
  `dgsem_shearMetric2D_curvilinear_witness`, `dgsemResidual_freeStream_ne_zero_badMetric1D`,
  `dgsemResidual_freeStream_ne_zero_dim1_deg2`.

## Source correspondence

- `main.tex`:
  - Section 4.2 (`\label{sec:DGSEM}`, `\label{eq:CFL_DGSEM}`, line 941):
    `dgsemBoundaryMultiplicity`, `card_filter_dgsemFacetNode_eq_multiplicity`,
    `dgsemInteriorWeight`, `dgsemTildeWeight`, `dgsem_volume_sum_eq_interior_add_tilde`,
    `dgsemCellAverage_eq_interior_add_tilde`, `dgsem_trace_quadrature_weights`,
    `dgsemPaperThreeBranchFactor`, `dgsemPaperThreeBranchFactor_eq_inv_of_le_three`,
    `dgsemTildeWeight_eq_threeBranch_of_le_three`, `not_dgsem_literal_three_branch_exact_dim4`,
    `dgsemFaceUpdate`, `dgsem_idp_of_cfl`, `dgsem_exists_pseudoEquilibrium_and_idp`.
  - Section 4.3 (curvilinear SBP/flux-differencing free-stream sharpness and witnesses):
    `dgsem_shearMetric2D_curvilinear_witness`, `dgsemResidual_freeStream_ne_zero_badMetric1D`,
    `dgsemResidual_freeStream_ne_zero_dim1_deg2`.

## Formalization notes

- **Benign notation omission in Eq. (4.6) (`\label{eq:CFL_DGSEM}`, line 951)**: the maximum
  wave-speed functional $|\lambda|(\mathbf{u}_h^-(\mathbf{x}_k^\kappa, t^{(n)}),
  \mathbf{u}_h^+(\mathbf{x}_k^\kappa, t^{(n)}))$ omits its third argument $\mathbf{n}_k^\kappa$
  (the unit outward normal from `\eqref{eqn:maxwavespeed}`).
- **Note D (Section 4.2 line 941)**:
  After formulating the hexahedral DGSEM in arbitrary dimension $d \ge 1$ on $I^d = [-1, 1]^d$
  (lines 844–939), line 941 defines the modified trace quadrature weights
  $\tilde{\omega}_i^f J_\kappa(\mathbf{x}_i^\kappa)$ by a three-branch rule:
  $\frac{1}{d}\omega_j^V J_\kappa(\mathbf{y}_j^\kappa)$ at vertices,
  $\frac{1}{d-1}\omega_j^V J_\kappa(\mathbf{y}_j^\kappa)$ on edges (1-faces), and
  $\omega_j^V J_\kappa(\mathbf{y}_j^\kappa)$ otherwise. For $d \in \{1, 2, 3\}$, every boundary
  Gauss–Lobatto node has boundary facet multiplicity $m(\mathbf{y}_j^\kappa) \in \{1, d - 1, d\}$,
  so the three-branch rule coincides identically with dividing by the exact facet multiplicity
  (`dgsemTildeWeight_eq_threeBranch_of_le_three`). For $d \ge 4$ and $p \ge 2$, however, boundary
  nodes in the relative interior of a codimension-$r$ face with $2 \le r \le d - 2$ (such as the
  2-ridge midpoint $\mathbf{i} = (0, 0, 1, 1)$ at $d = 4, p = 2$, shared by $m = 2 \notin
  \{4, 3, 1\}$ facets) fall into the "else" branch and receive weight $1$ on each incident facet
  instead of $1 / m$, strictly exceeding the element volume and violating `\eqref{eqn:surfquad}`
  and `\eqref{eqn:surfquadsum}` even on constant states
  (`not_dgsem_literal_three_branch_exact_dim4`). Dividing by the exact boundary facet multiplicity
  `dgsemBoundaryMultiplicity` (`dgsemTildeWeight`) restores `\eqref{eqn:surfquad}` and
  `\eqref{eqn:surfquadsum}` for all dimensions $d \ge 1$ and degrees $p \ge 1$
  (`dgsem_volume_sum_eq_interior_add_tilde`, `dgsem_trace_quadrature_weights`).
-/

@[expose] public section

open Set NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts
open scoped Polynomial

namespace Papers.arxiv_2203_05452

open _root_.NumericalAnalysis

namespace NumericalAnalysis

/-! ### 4. Boundary Facet Multiplicity, Erratum D, and High-Order DGSEM IDP Theorem -/

section DGSEMMultiplicityAndIDP

/-- Number of boundary facets of `[-1, 1]^d` incident to a GLL node `idx : Fin d → Fin (p + 1)`:
exact count of coordinates `α : Fin d` equal to `0` or `Fin.last p`. -/
def dgsemBoundaryMultiplicity {d p : ℕ} (idx : Fin d → Fin (p + 1)) : ℕ :=
  ∑ α : Fin d, ((if idx α = 0 then 1 else 0) + (if idx α = Fin.last p then 1 else 0))

theorem dgsemBoundaryMultiplicity_def {d p : ℕ} (idx : Fin d → Fin (p + 1)) :
    dgsemBoundaryMultiplicity idx =
      ∑ α : Fin d, ((if idx α = 0 then 1 else 0) + (if idx α = Fin.last p then 1 else 0)) := rfl

/-- For `1 ≤ p`, at every node `idx`, each axis contributes at most `1` to
`dgsemBoundaryMultiplicity idx`, so `dgsemBoundaryMultiplicity idx ≤ d`. -/
theorem dgsemBoundaryMultiplicity_le_dim {d p : ℕ} (hp : 1 ≤ p) (idx : Fin d → Fin (p + 1)) :
    dgsemBoundaryMultiplicity idx ≤ d := by
  have h0_ne_last : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hterm : ∀ α : Fin d,
      (if idx α = 0 then 1 else 0) + (if idx α = Fin.last p then 1 else 0) ≤ 1 := fun α ↦ by
    split_ifs with h0 hl
    · exact False.elim (h0_ne_last (h0.symm.trans hl))
    · norm_num
    · norm_num
    · norm_num
  calc
    dgsemBoundaryMultiplicity idx
        = ∑ α : Fin d, ((if idx α = 0 then 1 else 0) + (if idx α = Fin.last p then 1 else 0)) := rfl
    _ ≤ ∑ _α : Fin d, 1 := Finset.sum_le_sum fun α _ ↦ hterm α
    _ = d := by simp

/-- Exact combinatorial identity: the number of facets `k : DGSEMFacet d p` whose boundary node
equals `idx` is precisely `dgsemBoundaryMultiplicity idx`. -/
theorem card_filter_dgsemFacetNode_eq_multiplicity {d p : ℕ}
    (idx : Fin d → Fin (p + 1)) :
    (Finset.univ.filter (fun k : DGSEMFacet d p ↦ dgsemFacetNode k = idx)).card =
      dgsemBoundaryMultiplicity idx := by
  classical
  have hcard_map :
      (Finset.univ.filter (fun k : DGSEMFacet d p ↦ dgsemFacetNode k = idx)).card =
        (Finset.univ.filter (fun x : (α : Fin d) × Bool × ({β : Fin d // β ≠ α} → Fin (p + 1)) ↦
          dgsemFacetNode ((dgsemFacetEquiv d p).symm x) = idx)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact ((dgsemFacetEquiv d p).symm.sum_comp
      (fun k : DGSEMFacet d p ↦ if dgsemFacetNode k = idx then 1 else 0)).symm
  rw [hcard_map, Finset.card_filter, Fintype.sum_sigma, dgsemBoundaryMultiplicity_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hside : ∀ b : Bool,
      (∑ perp : ({β : Fin d // β ≠ α} → Fin (p + 1)),
        if dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩) = idx then 1 else 0) =
      if idx α = (if b then Fin.last p else 0) then 1 else 0 := fun b ↦ by
    let perp0 : {β : Fin d // β ≠ α} → Fin (p + 1) := fun β ↦ idx β.1
    by_cases hα : idx α = (if b then Fin.last p else 0)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h), Finset.sum_eq_single perp0]
      · have heq : dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, b, perp0⟩) = idx := by
          ext β
          by_cases hβα : β = α
          · subst hβα
            have hax : dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨β, b, perp0⟩) β =
                (if b then Fin.last p else 0) :=
              dgsemFacetNode_axis ((dgsemFacetEquiv d p).symm ⟨β, b, perp0⟩)
            exact congrArg Fin.val (hax.trans hα.symm)
          · exact congrArg Fin.val (dgsemFacetNode_equiv_symm_of_ne d p α b perp0 hβα)
        simp [heq]
      · intro perp _ hne
        have hne_node : dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩) ≠ idx := by
          intro h
          apply hne
          ext ⟨β, hβα⟩
          have hb := congrFun h β
          have hnodeβ : dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩) β =
              perp ⟨β, hβα⟩ :=
            dgsemFacetNode_equiv_symm_of_ne d p α b perp hβα
          have h0β : perp0 ⟨β, hβα⟩ = idx β := rfl
          rw [hnodeβ] at hb
          exact congrArg Fin.val (hb.trans h0β.symm)
        simp [hne_node]
      · intro hm; exact absurd (Finset.mem_univ perp0) hm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]
      refine Finset.sum_eq_zero fun perp _ ↦ ?_
      have hne_node : dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩) ≠ idx := by
        intro h
        apply hα
        have ha := congrFun h α
        have hax : dgsemFacetNode ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩) α =
            (if b then Fin.last p else 0) :=
          dgsemFacetNode_axis ((dgsemFacetEquiv d p).symm ⟨α, b, perp⟩)
        exact ha.symm.trans hax
      simp [hne_node]
  rw [hside true, hside false, add_comm]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- A node `idx : Fin d → Fin (p + 1)` lies on the element boundary iff
`0 < dgsemBoundaryMultiplicity idx`. -/
theorem zero_lt_dgsemBoundaryMultiplicity_iff_exists_facet {d p : ℕ}
    (idx : Fin d → Fin (p + 1)) :
    0 < dgsemBoundaryMultiplicity idx ↔ ∃ k : DGSEMFacet d p, dgsemFacetNode k = idx := by
  rw [← card_filter_dgsemFacetNode_eq_multiplicity idx, Finset.card_pos,
    Finset.Nonempty]
  simp

/-- Normalized interior-only DGSEM volume weight (`0` on boundary nodes, `dgsemNormVolWeight J idx`
at strictly interior GLL nodes). -/
noncomputable def dgsemInteriorWeight {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (idx : Fin d → Fin (p + 1)) : ℝ :=
  if dgsemBoundaryMultiplicity idx = 0 then dgsemNormVolWeight J idx else 0

theorem dgsemInteriorWeight_def {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (idx : Fin d → Fin (p + 1)) :
    dgsemInteriorWeight J idx =
      if dgsemBoundaryMultiplicity idx = 0 then dgsemNormVolWeight J idx else 0 := rfl

/-- Nonnegativity of `dgsemInteriorWeight J idx` when `1 ≤ p` and `J > 0`. -/
theorem dgsemInteriorWeight_nonneg {d p : ℕ} (hp : 1 ≤ p) {J : (Fin d → Fin (p + 1)) → ℝ}
    (hJ : ∀ idx, 0 < J idx) (idx : Fin d → Fin (p + 1)) :
    0 ≤ dgsemInteriorWeight J idx := by
  rw [dgsemInteriorWeight_def]
  split_ifs
  · exact (dgsemNormVolWeight_pos hp hJ idx).le
  · exact le_rfl

/-- **Multiplicity-Divided DGSEM Trace Weight**:
$\tilde{\varpi}_k^f = \frac{1}{m(\mathbf{x}_k)} \varpi_{\mathrm{node}(k)}^\kappa$, dividing the
normalized node volume weight by the exact boundary facet multiplicity
`dgsemBoundaryMultiplicity (dgsemFacetNode k)` (which is always at least `1`). -/
noncomputable def dgsemTildeWeight {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (k : DGSEMFacet d p) : ℝ :=
  dgsemNormVolWeight J (dgsemFacetNode k) / (dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ)

theorem dgsemTildeWeight_def {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) :
    dgsemTildeWeight J k =
      dgsemNormVolWeight J (dgsemFacetNode k) /
        (dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ) := rfl

/-- At every facet node `k : DGSEMFacet d p`, `1 ≤ dgsemBoundaryMultiplicity (dgsemFacetNode k)`. -/
theorem one_le_dgsemBoundaryMultiplicity_facetNode {d p : ℕ} (k : DGSEMFacet d p) :
    1 ≤ dgsemBoundaryMultiplicity (dgsemFacetNode k) :=
  (zero_lt_dgsemBoundaryMultiplicity_iff_exists_facet (dgsemFacetNode k)).mpr ⟨k, rfl⟩

/-- Strict positivity of `dgsemTildeWeight J k` whenever `1 ≤ p` and `J > 0`. -/
theorem dgsemTildeWeight_pos {d p : ℕ} (hp : 1 ≤ p) {J : (Fin d → Fin (p + 1)) → ℝ}
    (hJ : ∀ idx, 0 < J idx) (k : DGSEMFacet d p) :
    0 < dgsemTildeWeight J k := by
  rw [dgsemTildeWeight_def]
  have hm : (0 : ℝ) < (dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ) :=
    Nat.cast_pos.mpr (one_le_dgsemBoundaryMultiplicity_facetNode k)
  exact div_pos (dgsemNormVolWeight_pos hp hJ (dgsemFacetNode k)) hm

/-- **Exact DGSEM Boundary Partition-of-Unity Identity**: for any module-valued nodal field `G`,
summing `dgsemNormVolWeight J idx • G idx` over all `idx` decomposes identically into the interior
node sum over `dgsemInteriorWeight` plus the facet sum over `dgsemTildeWeight`. -/
theorem dgsem_volume_sum_eq_interior_add_tilde {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {d p : ℕ} (J : (Fin d → Fin (p + 1)) → ℝ)
    (G : (Fin d → Fin (p + 1)) → M) :
    ∑ idx : Fin d → Fin (p + 1), dgsemNormVolWeight J idx • G idx =
      (∑ idx : Fin d → Fin (p + 1), dgsemInteriorWeight J idx • G idx) +
        ∑ k : DGSEMFacet d p, dgsemTildeWeight J k • G (dgsemFacetNode k) := by
  have hfacet :
      ∑ k : DGSEMFacet d p, dgsemTildeWeight J k • G (dgsemFacetNode k) =
        ∑ idx : Fin d → Fin (p + 1),
          (if dgsemBoundaryMultiplicity idx = 0 then 0 else dgsemNormVolWeight J idx) • G idx := by
    have hfiber :
        ∑ k : DGSEMFacet d p, dgsemTildeWeight J k • G (dgsemFacetNode k) =
          ∑ idx : Fin d → Fin (p + 1),
            ∑ k ∈ Finset.univ.filter (fun k : DGSEMFacet d p ↦ dgsemFacetNode k = idx),
              dgsemTildeWeight J k • G (dgsemFacetNode k) := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (DGSEMFacet d p)) dgsemFacetNode]
    rw [hfiber]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hcongr :
        ∑ k ∈ Finset.univ.filter (fun k : DGSEMFacet d p ↦ dgsemFacetNode k = idx),
            dgsemTildeWeight J k • G (dgsemFacetNode k) =
          ∑ _k ∈ Finset.univ.filter (fun k : DGSEMFacet d p ↦ dgsemFacetNode k = idx),
            (dgsemNormVolWeight J idx / (dgsemBoundaryMultiplicity idx : ℝ)) • G idx := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have heq : dgsemFacetNode k = idx := (Finset.mem_filter.mp hk).2
      rw [dgsemTildeWeight_def, heq]
    rw [hcongr, Finset.sum_const, card_filter_dgsemFacetNode_eq_multiplicity idx,
      ← Nat.cast_smul_eq_nsmul ℝ (dgsemBoundaryMultiplicity idx), smul_smul]
    by_cases hm0 : dgsemBoundaryMultiplicity idx = 0
    · simp [hm0]
    · have hm_ne : (dgsemBoundaryMultiplicity idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), mul_div_cancel₀ _ hm_ne]
  rw [hfacet, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [dgsemInteriorWeight_def]
  split_ifs <;> simp

/-- **Exact DGSEM Cell-Average Trace Quadrature Decomposition**:
`dgsemCellAverage J u` equals `(∑ idx, dgsemInteriorWeight J idx • u idx) + ∑ k, dgsemTildeWeight J
k • u (dgsemFacetNode k)` for any nodal field `u`. -/
theorem dgsemCellAverage_eq_interior_add_tilde {d p m : ℕ}
    (J : (Fin d → Fin (p + 1)) → ℝ) (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ)) :
    dgsemCellAverage J u =
      (∑ idx : Fin d → Fin (p + 1), dgsemInteriorWeight J idx • u idx) +
        ∑ k : DGSEMFacet d p, dgsemTildeWeight J k • u (dgsemFacetNode k) := by
  rw [dgsemCellAverage_eq_sum_normVolWeight]
  exact dgsem_volume_sum_eq_interior_add_tilde J u

/-- Nonnegativity of `dgsemInteriorWeight`, strict positivity of `dgsemTildeWeight`, and unit-sum
identity `(∑ idx, dgsemInteriorWeight J idx) + ∑ k, dgsemTildeWeight J k = 1` for all `d : ℕ`,
`1 ≤ p`, and positive Jacobians `J > 0`. -/
theorem dgsem_trace_quadrature_weights {d p : ℕ} (hp : 1 ≤ p)
    {J : (Fin d → Fin (p + 1)) → ℝ} (hJ : ∀ idx, 0 < J idx) :
    (∀ idx : Fin d → Fin (p + 1), 0 ≤ dgsemInteriorWeight J idx) ∧
      (∀ k : DGSEMFacet d p, 0 < dgsemTildeWeight J k) ∧
      (∑ idx : Fin d → Fin (p + 1), dgsemInteriorWeight J idx) +
        ∑ k : DGSEMFacet d p, dgsemTildeWeight J k = 1 := by
  refine ⟨fun idx ↦ dgsemInteriorWeight_nonneg hp hJ idx,
    fun k ↦ dgsemTildeWeight_pos hp hJ k, ?_⟩
  have hsum := dgsem_volume_sum_eq_interior_add_tilde J (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hsum
  rw [← hsum, sum_dgsemNormVolWeight (dgsemCellVolume_pos hp hJ).ne']

/-- **Three-Branch Boundary Weight Factor**:
- `1 / d` at vertices (`m = d`),
- `1 / (d - 1)` on edges (`m = d - 1`),
- `1` otherwise. -/
noncomputable def dgsemPaperThreeBranchFactor (d : ℕ) (m : ℕ) : ℝ :=
  if m = d then 1 / (d : ℝ) else if m = d - 1 then 1 / ((d - 1 : ℕ) : ℝ) else 1

theorem dgsemPaperThreeBranchFactor_def (d m : ℕ) :
    dgsemPaperThreeBranchFactor d m =
      if m = d then 1 / (d : ℝ) else if m = d - 1 then 1 / ((d - 1 : ℕ) : ℝ) else 1 := rfl

/-- In physical dimensions `1 ≤ d ≤ 3`, every integer `1 ≤ m ≤ d` is covered by the three branches
`m = d`, `m = d - 1`, or `m = 1`, so `dgsemPaperThreeBranchFactor d m = 1 / m`. -/
theorem dgsemPaperThreeBranchFactor_eq_inv_of_le_three {d m : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    dgsemPaperThreeBranchFactor d m = 1 / (m : ℝ) := by
  rw [dgsemPaperThreeBranchFactor_def]
  interval_cases d <;> interval_cases m <;> norm_num

/-- **Low-Dimensional Soundness (`1 ≤ d ≤ 3`)**: for `1 ≤ d ≤ 3` and `1 ≤ p`, the
multiplicity-divided trace weight `dgsemTildeWeight J k` agrees identically with the three-branch
product `dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity (dgsemFacetNode k)) *
dgsemNormVolWeight J (dgsemFacetNode k)`. -/
theorem dgsemTildeWeight_eq_threeBranch_of_le_three {d p : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hp : 1 ≤ p) (J : (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) :
    dgsemTildeWeight J k =
      dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity (dgsemFacetNode k)) *
        dgsemNormVolWeight J (dgsemFacetNode k) := by
  have hm1 : 1 ≤ dgsemBoundaryMultiplicity (dgsemFacetNode k) :=
    one_le_dgsemBoundaryMultiplicity_facetNode k
  have hmd : dgsemBoundaryMultiplicity (dgsemFacetNode k) ≤ d :=
    dgsemBoundaryMultiplicity_le_dim hp (dgsemFacetNode k)
  rw [dgsemTildeWeight_def, dgsemPaperThreeBranchFactor_eq_inv_of_le_three hd1 hd3 hm1 hmd,
    one_div_mul_eq_div]

/-- **Counterexample to the Three-Branch Boundary Weight Factor in `d = 4, p = 2`**:
in `d = 4` dimensions with `p = 2` (`3⁴ = 81` GLL nodes) and unit Jacobian `J ≡ 1`, the 2-ridge
midpoint `idxMid = ![0, 0, 1, 1]` has boundary multiplicity `m = 2 ∉ {4, 3, 1}`. Consequently,
replacing `1 / m` by `dgsemPaperThreeBranchFactor 4 m` assigns `1` instead of `1 / 2` on both
incident facets, making `(∑ idx, dgsemInteriorWeight J idx) + ∑ k, dgsemPaperThreeBranchFactor 4
(m (node k)) * dgsemNormVolWeight J (node k)` strictly greater than `1`. -/
theorem not_dgsem_literal_three_branch_exact_dim4 :
    let d : ℕ := 4
    let p : ℕ := 2
    let J : (Fin d → Fin (p + 1)) → ℝ := fun _ ↦ 1
    let idxMid : Fin d → Fin (p + 1) := ![0, 0, 1, 1]
    let k0 : DGSEMFacet d p :=
      ⟨0, false, fun β ↦ if β.1 = 1 then 0 else 1⟩
    let k1 : DGSEMFacet d p :=
      ⟨1, false, fun β ↦ if β.1 = 0 then 0 else 1⟩
    dgsemFacetNode k0 = idxMid ∧
      dgsemFacetNode k1 = idxMid ∧
      k0 ≠ k1 ∧
      dgsemBoundaryMultiplicity idxMid = 2 ∧
      dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity idxMid) = 1 ∧
      dgsemTildeWeight J k0 = dgsemNormVolWeight J idxMid / 2 ∧
      1 < (∑ idx : Fin d → Fin (p + 1), dgsemInteriorWeight J idx) +
        ∑ k : DGSEMFacet d p,
          dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity (dgsemFacetNode k)) *
            dgsemNormVolWeight J (dgsemFacetNode k) := by
  intro d p J idxMid k0 k1
  have hp : 1 ≤ p := by decide
  have hk0 : dgsemFacetNode k0 = idxMid := by
    ext α
    fin_cases α <;> rfl
  have hk1 : dgsemFacetNode k1 = idxMid := by
    ext α
    fin_cases α <;> rfl
  have hk_ne : k0 ≠ k1 := by
    intro h
    have ha := congrArg DGSEMFacet.axis h
    simp [k0, k1] at ha
  have hm_eq : dgsemBoundaryMultiplicity idxMid = 2 := by
    rw [dgsemBoundaryMultiplicity_def, Fin.sum_univ_four]
    have h0 : idxMid 0 = 0 := rfl
    have h1 : idxMid 1 = 0 := rfl
    have h2 : idxMid 2 = 1 := rfl
    have h3 : idxMid 3 = 1 := rfl
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h0L : (0 : Fin 3) ≠ Fin.last p := by decide
    have h1L : (1 : Fin 3) ≠ Fin.last p := by decide
    simp [h0, h1, h2, h3, h10, h0L, h1L]
  have hfac : dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity idxMid) = 1 := by
    rw [hm_eq, dgsemPaperThreeBranchFactor_def]
    norm_num [d]
  have htilde : dgsemTildeWeight J k0 = dgsemNormVolWeight J idxMid / 2 := by
    rw [dgsemTildeWeight_def, hk0, hm_eq]
    norm_num
  have hJ : ∀ idx : Fin d → Fin (p + 1), 0 < J idx := fun _ ↦ zero_lt_one
  have hunit := (dgsem_trace_quadrature_weights (d := d) (p := p) hp hJ).2.2
  have hge : ∀ k : DGSEMFacet d p,
      1 / (dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ) ≤
        dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity (dgsemFacetNode k)) := by
    intro k
    have hm1 : 1 ≤ dgsemBoundaryMultiplicity (dgsemFacetNode k) :=
      one_le_dgsemBoundaryMultiplicity_facetNode k
    dsimp only [dgsemPaperThreeBranchFactor, d]
    split_ifs with h4 h3
    · rw [h4]
    · rw [h3]
    · have hm_ge : (1 : ℝ) ≤ (dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ) := by
        exact_mod_cast hm1
      exact div_le_one_of_le₀ hm_ge (by positivity)
  have hk0_lt :
      dgsemTildeWeight J k0 <
        dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity (dgsemFacetNode k0)) *
          dgsemNormVolWeight J (dgsemFacetNode k0) := by
    rw [hk0, htilde, hfac, one_mul]
    have hpos_w := dgsemNormVolWeight_pos hp hJ idxMid
    linarith
  have hle_all : ∀ k : DGSEMFacet d p,
      dgsemTildeWeight J k ≤
        dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity (dgsemFacetNode k)) *
          dgsemNormVolWeight J (dgsemFacetNode k) := fun k ↦ by
    rw [dgsemTildeWeight_def, div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_right (hge k) (dgsemNormVolWeight_pos hp hJ (dgsemFacetNode k)).le
  have hsum_lt :
      ∑ k : DGSEMFacet d p, dgsemTildeWeight J k <
        ∑ k : DGSEMFacet d p,
          dgsemPaperThreeBranchFactor d (dgsemBoundaryMultiplicity (dgsemFacetNode k)) *
            dgsemNormVolWeight J (dgsemFacetNode k) :=
    Finset.sum_lt_sum (fun k _ ↦ hle_all k) ⟨k0, Finset.mem_univ k0, hk0_lt⟩
  exact ⟨hk0, hk1, hk_ne, hm_eq, hfac, htilde, by linarith⟩

/-- Exact ratio between the volume-normalized DGSEM surface weight
`dgsemSurfaceWeight Ja k / dgsemCellVolume J` and the multiplicity-divided trace weight
`dgsemTildeWeight J k`: the tangential reference weight `dgsemFacetRefWeight k` and the cell volume
`dgsemCellVolume J` cancel identically, leaving
`(m_k / (gllRefWeights p k.sideIdx * J_k)) * ‖∑_l (J a^α_l)_k e_l‖`. -/
theorem dgsem_sVol_div_tildeWeight_eq {d p : ℕ} (hp : 1 ≤ p)
    {J : (Fin d → Fin (p + 1)) → ℝ} (hJ : ∀ idx, 0 < J idx)
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ) (k : DGSEMFacet d p) :
    (dgsemSurfaceWeight Ja k / dgsemCellVolume J) / dgsemTildeWeight J k =
      ((dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ) /
        (DiscontinuousGalerkin.gllRefWeights p k.sideIdx * J (dgsemFacetNode k))) *
        ‖∑ l : Fin d, Ja k.axis l (dgsemFacetNode k) • EuclideanSpace.single l (1 : ℝ)‖ := by
  have hvol_pos : 0 < dgsemCellVolume J := dgsemCellVolume_pos hp hJ
  have hw_pos : 0 < DiscontinuousGalerkin.gllRefWeights p k.sideIdx :=
    DiscontinuousGalerkin.gllRefWeights_pos hp k.sideIdx
  have hfw_pos : 0 < dgsemFacetRefWeight k := dgsemFacetRefWeight_pos hp k
  have hm_pos : (0 : ℝ) < (dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ) :=
    Nat.cast_pos.mpr (one_le_dgsemBoundaryMultiplicity_facetNode k)
  have hsurf : dgsemSurfaceWeight Ja k =
      dgsemFacetRefWeight k *
        ‖∑ l : Fin d, Ja k.axis l (dgsemFacetNode k) • EuclideanSpace.single l (1 : ℝ)‖ := by
    rw [dgsemSurfaceWeight_def, dgsemScaledNormal_def, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hfw_pos.le, DGSEMFacet.abs_sign, mul_one]
  rw [hsurf, dgsemTildeWeight_def, dgsemNormVolWeight_def, tensorWeight_dgsemFacetNode]
  field_simp [hvol_pos.ne', hw_pos.ne', hfw_pos.ne', hm_pos.ne', (hJ (dgsemFacetNode k)).ne']

/-- Updated DGSEM boundary face state defined via `faceIDPUpdate` with trace weight
`β k = dgsemTildeWeight J k` and volume-normalized surface weight
`sVol k = dgsemSurfaceWeight Ja k / dgsemCellVolume J`, indexed via
`Fintype.equivFin (DGSEMFacet d p)`. -/
noncomputable def dgsemFaceUpdate {d p m : ℕ}
    (J : (Fin d → Fin (p + 1)) → ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ)
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (Δt : ℝ) (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ))
    (uPlus : DGSEMFacet d p → (Fin m → ℝ)) (uStar : Fin m → ℝ)
    (lamLoc : DGSEMFacet d p → ℝ) (k : DGSEMFacet d p) : Fin m → ℝ :=
  let e : DGSEMFacet d p ≃ Fin (Fintype.card (DGSEMFacet d p)) := Fintype.equivFin (DGSEMFacet d p)
  faceIDPUpdate f hFlux Δt
    (fun j ↦ dgsemSurfaceWeight Ja (e.symm j) / dgsemCellVolume J)
    (fun j ↦ dgsemTildeWeight J (e.symm j))
    (fun j ↦ dgsemOutwardNormal Ja (e.symm j))
    (fun j ↦ u (dgsemFacetNode (e.symm j)))
    (fun j ↦ uPlus (e.symm j))
    uStar (fun j ↦ lamLoc (e.symm j)) (e k)

theorem dgsemFaceUpdate_def {d p m : ℕ}
    (J : (Fin d → Fin (p + 1)) → ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ)
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (Δt : ℝ) (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ))
    (uPlus : DGSEMFacet d p → (Fin m → ℝ)) (uStar : Fin m → ℝ)
    (lamLoc : DGSEMFacet d p → ℝ) (k : DGSEMFacet d p) :
    dgsemFaceUpdate J Ja f hFlux Δt u uPlus uStar lamLoc k =
      let e : DGSEMFacet d p ≃ Fin (Fintype.card (DGSEMFacet d p)) :=
        Fintype.equivFin (DGSEMFacet d p)
      faceIDPUpdate f hFlux Δt
        (fun j ↦ dgsemSurfaceWeight Ja (e.symm j) / dgsemCellVolume J)
        (fun j ↦ dgsemTildeWeight J (e.symm j))
        (fun j ↦ dgsemOutwardNormal Ja (e.symm j))
        (fun j ↦ u (dgsemFacetNode (e.symm j)))
        (fun j ↦ uPlus (e.symm j))
        uStar (fun j ↦ lamLoc (e.symm j)) (e k) := rfl

@[simp, grind =]
theorem dgsemFaceUpdate_apply {d p m : ℕ}
    (J : (Fin d → Fin (p + 1)) → ℝ)
    (Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ)
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (Δt : ℝ) (u : (Fin d → Fin (p + 1)) → (Fin m → ℝ))
    (uPlus : DGSEMFacet d p → (Fin m → ℝ)) (uStar : Fin m → ℝ)
    (lamLoc : DGSEMFacet d p → ℝ) (k : DGSEMFacet d p) :
    dgsemFaceUpdate J Ja f hFlux Δt u uPlus uStar lamLoc k =
      u (dgsemFacetNode k) -
        (Δt * ((dgsemSurfaceWeight Ja k / dgsemCellVolume J) / dgsemTildeWeight J k)) •
          (hFlux (u (dgsemFacetNode k)) (uPlus k) (dgsemOutwardNormal Ja k) -
            rusanovDirFlux f (lamLoc k) uStar (u (dgsemFacetNode k))
              (dgsemOutwardNormal Ja k)) := by
  rw [dgsemFaceUpdate_def]
  dsimp only
  rw [faceIDPUpdate_def]
  simp only [(Fintype.equivFin (DGSEMFacet d p)).symm_apply_apply k, mul_div_assoc]

/-- **Curvilinear DGSEM High-Order IDP Cell-Average Bound**:
under `[NeZero d]`, `1 ≤ p`, positive nodal Jacobians `J > 0`, nondegenerate facet normals
`dgsemScaledNormal Ja k ≠ 0`, consistent symmetric two-point volume fluxes `Fnum l`,
`IsInvariantDomain f waveSpeed B`, `SatisfiesLeftInterfaceIDP f waveSpeed B hFlux`, admissible
nodal and exterior trace states in `B`, and any localized or global pseudo-equilibrium pair
`(uStar ∈ B, lamLoc > 0)` satisfying the Rusanov balance and the boundary-multiplicity CFL
condition `Δt * (m_k / (gllRefWeights p k.sideIdx * J_k) * ‖J a_k‖) *
max (lamLoc k) (waveSpeed (u_k^-) (u_k^+) n_k) ≤ 1 / 2` (with endpoint GLL weight
`ω_{k.sideIdx} = gllRefWeights p k.sideIdx`): every updated face state `dgsemFaceUpdate` belongs
to `B`, the updated DGSEM cell average `dgsemCellAverage J uNext` belongs to `B`, and every
quasiconcave functional `ψ` on `B` satisfies the interior-and-face `cellQuasiconcaveBound` lower
bound. -/
theorem dgsem_idp_of_cfl {d p m : ℕ} [NeZero d] (hp : 1 ≤ p)
    {J : (Fin d → Fin (p + 1)) → ℝ} (hJ : ∀ idx, 0 < J idx)
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ}
    {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {waveSpeed : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (Fin m → ℝ)}
    {hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)}
    (hB : IsInvariantDomain f waveSpeed B)
    (hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux)
    (hFcons : ∀ l, IsConsistentFlux B (f l) (Fnum l))
    (hFsym : ∀ l, IsSymmetricFlux B (Fnum l))
    (hne : ∀ k : DGSEMFacet d p, dgsemScaledNormal Ja k ≠ 0)
    {u : (Fin d → Fin (p + 1)) → (Fin m → ℝ)} (hu : ∀ idx, u idx ∈ B)
    {uPlus : DGSEMFacet d p → (Fin m → ℝ)} (huPlus : ∀ k, uPlus k ∈ B)
    {uStar : Fin m → ℝ} (huStar : uStar ∈ B) {lamLoc : DGSEMFacet d p → ℝ}
    (hlam_pos : ∀ k, 0 < lamLoc k)
    (hlam_ge : ∀ k, waveSpeed uStar (u (dgsemFacetNode k)) (dgsemOutwardNormal Ja k) ≤ lamLoc k)
    (hbal : ∑ k : DGSEMFacet d p,
      dgsemSurfaceWeight Ja k •
        rusanovDirFlux f (lamLoc k) uStar (u (dgsemFacetNode k)) (dgsemOutwardNormal Ja k) = 0)
    {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hcfl : ∀ k : DGSEMFacet d p,
      Δt * ((dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ) /
          (DiscontinuousGalerkin.gllRefWeights p k.sideIdx * J (dgsemFacetNode k)) *
          ‖∑ l : Fin d, Ja k.axis l (dgsemFacetNode k) • EuclideanSpace.single l (1 : ℝ)‖) *
        max (lamLoc k) (waveSpeed (u (dgsemFacetNode k)) (uPlus k) (dgsemOutwardNormal Ja k)) ≤
          1 / 2) :
    let e : DGSEMFacet d p ≃ Fin (Fintype.card (DGSEMFacet d p)) :=
      Fintype.equivFin (DGSEMFacet d p)
    let idxE : (Fin d → Fin (p + 1)) ≃ Fin ((p + 1) ^ d) := finFunctionFinEquiv
    let M : (Fin d → Fin (p + 1)) → ℝ :=
      fun idx ↦ tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx
    let uNext : (Fin d → Fin (p + 1)) → (Fin m → ℝ) :=
      fun idx ↦ spectralEulerUpdate (fun i ↦ M (idxE.symm i)) (fun i ↦ u (idxE.symm i))
        (fun i ↦ dgsemResidual (gllDiffMatrix p) Ja f Fnum hFlux u uPlus (idxE.symm i))
        Δt (idxE idx)
    let uAvgNext := dgsemCellAverage J uNext
    let uFaceNext := dgsemFaceUpdate J Ja f hFlux Δt u uPlus uStar lamLoc
    (∀ k : DGSEMFacet d p, uFaceNext k ∈ B) ∧
      uAvgNext ∈ B ∧
      ∀ ψ : (Fin m → ℝ) → ℝ, QuasiconcaveOn ℝ B ψ →
        cellQuasiconcaveBound ψ (fun i ↦ u (idxE.symm i)) (fun j ↦ uFaceNext (e.symm j)) ≤
          ψ uAvgNext := by
  intro e idxE M uNext uAvgNext uFaceNext
  let sVol : Fin (Fintype.card (DGSEMFacet d p)) → ℝ :=
    fun j ↦ dgsemSurfaceWeight Ja (e.symm j) / dgsemCellVolume J
  let β : Fin (Fintype.card (DGSEMFacet d p)) → ℝ :=
    fun j ↦ dgsemTildeWeight J (e.symm j)
  let nFin : Fin (Fintype.card (DGSEMFacet d p)) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ dgsemOutwardNormal Ja (e.symm j)
  let uMinusFin : Fin (Fintype.card (DGSEMFacet d p)) → (Fin m → ℝ) :=
    fun j ↦ u (dgsemFacetNode (e.symm j))
  let uPlusFin : Fin (Fintype.card (DGSEMFacet d p)) → (Fin m → ℝ) :=
    fun j ↦ uPlus (e.symm j)
  let lamFin : Fin (Fintype.card (DGSEMFacet d p)) → ℝ := fun j ↦ lamLoc (e.symm j)
  let νFin : Fin ((p + 1) ^ d) → ℝ := fun i ↦ dgsemInteriorWeight J (idxE.symm i)
  let uVolFin : Fin ((p + 1) ^ d) → (Fin m → ℝ) := fun i ↦ u (idxE.symm i)
  have hvol_pos : 0 < dgsemCellVolume J := dgsemCellVolume_pos hp hJ
  have hν_nn : ∀ i, 0 ≤ νFin i := fun i ↦ dgsemInteriorWeight_nonneg hp hJ (idxE.symm i)
  have hsVol_nn : ∀ j, 0 ≤ sVol j := fun j ↦
    div_nonneg (dgsemOutwardNormal_spec (hne (e.symm j))).1.le hvol_pos.le
  have hβ_pos : ∀ j, 0 < β j := fun j ↦ dgsemTildeWeight_pos hp hJ (e.symm j)
  have hquad_wts := dgsem_trace_quadrature_weights hp hJ
  have hsum : (∑ i : Fin ((p + 1) ^ d), νFin i) +
      ∑ j : Fin (Fintype.card (DGSEMFacet d p)), β j = 1 := by
    rw [idxE.symm.sum_comp (fun idx ↦ dgsemInteriorWeight J idx),
      e.symm.sum_comp (fun k ↦ dgsemTildeWeight J k)]
    exact hquad_wts.2.2
  have hnFin : ∀ j, ‖nFin j‖ = 1 := fun j ↦ (dgsemOutwardNormal_spec (hne (e.symm j))).2.1
  have hM_ne : ∀ idx : Fin d → Fin (p + 1), M idx ≠ 0 := fun idx ↦
    mul_ne_zero (tensorWeight_pos (DiscontinuousGalerkin.gllRefWeights_pos hp) idx).ne' (hJ idx).ne'
  have hmean : uAvgNext =
      dgsemCellAverage J u -
        Δt • ∑ j : Fin (Fintype.card (DGSEMFacet d p)),
          sVol j • hFlux (uMinusFin j) (uPlusFin j) (nFin j) := by
    dsimp only [uAvgNext]
    have hterm : ∀ idx : Fin d → Fin (p + 1), M idx • uNext idx =
        M idx • u idx - Δt • dgsemResidual (gllDiffMatrix p) Ja f Fnum hFlux u uPlus idx :=
      fun idx ↦ by
        dsimp only [uNext]
        rw [spectralEulerUpdate_apply, idxE.symm_apply_apply, smul_sub, smul_smul,
          mul_div_cancel₀ _ (hM_ne idx)]
    rw [dgsemCellAverage_def, dgsemCellAverage_def,
      Finset.sum_congr rfl (fun idx _ ↦ hterm idx), Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_dgsemResidual_eq_surface_flux hp hFlux u uPlus hFcons hFsym hu hne, smul_sub,
      smul_smul, ← e.symm.sum_comp (fun k ↦
        dgsemSurfaceWeight Ja k •
          hFlux (u (dgsemFacetNode k)) (uPlus k) (dgsemOutwardNormal Ja k))]
    simp only [sVol, uMinusFin, uPlusFin, nFin, div_eq_inv_mul, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  have hquad : dgsemCellAverage J u =
      (∑ i : Fin ((p + 1) ^ d), νFin i • uVolFin i) +
        ∑ j : Fin (Fintype.card (DGSEMFacet d p)), β j • uMinusFin j := by
    rw [dgsemCellAverage_eq_interior_add_tilde J u,
      idxE.symm.sum_comp (fun idx ↦ dgsemInteriorWeight J idx • u idx),
      e.symm.sum_comp (fun k ↦ dgsemTildeWeight J k • u (dgsemFacetNode k))]
  have hbalFin : ∑ j : Fin (Fintype.card (DGSEMFacet d p)),
      sVol j • rusanovDirFlux f (lamFin j) uStar (uMinusFin j) (nFin j) = 0 := by
    have hfactor : (∑ j : Fin (Fintype.card (DGSEMFacet d p)),
        sVol j • rusanovDirFlux f (lamFin j) uStar (uMinusFin j) (nFin j)) =
        (dgsemCellVolume J)⁻¹ • ∑ k : DGSEMFacet d p,
          dgsemSurfaceWeight Ja k •
            rusanovDirFlux f (lamLoc k) uStar (u (dgsemFacetNode k)) (dgsemOutwardNormal Ja k) := by
      rw [← e.symm.sum_comp (fun k ↦
        dgsemSurfaceWeight Ja k •
          rusanovDirFlux f (lamLoc k) uStar (u (dgsemFacetNode k)) (dgsemOutwardNormal Ja k)),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [sVol, lamFin, uMinusFin, nFin]
      rw [div_eq_inv_mul, mul_smul]
    rw [hfactor, hbal, smul_zero]
  have hcflFin : ∀ j : Fin (Fintype.card (DGSEMFacet d p)),
      Δt * (sVol j / β j) * max (lamFin j) (waveSpeed (uMinusFin j) (uPlusFin j) (nFin j)) ≤
        1 / 2 := by
    intro j
    dsimp only [sVol, β, lamFin, uMinusFin, uPlusFin, nFin]
    rw [dgsem_sVol_div_tildeWeight_eq hp hJ Ja (e.symm j)]
    exact hcfl (e.symm j)
  have hcore := cellAverage_mem_invariantDomain_of_local_cfl (Nf := Fintype.card (DGSEMFacet d p))
    (Nv := (p + 1) ^ d) hB hFlux_idp hΔt hν_nn hsVol_nn hβ_pos hsum hnFin
    (fun i ↦ hu (idxE.symm i)) (fun j ↦ hu (dgsemFacetNode (e.symm j)))
    (fun j ↦ huPlus (e.symm j)) huStar (fun j ↦ hlam_pos (e.symm j))
    (fun j ↦ hlam_ge (e.symm j)) hmean hquad hbalFin hcflFin
  have hface_eq : ∀ k : DGSEMFacet d p,
      uFaceNext k =
        faceIDPUpdate f hFlux Δt sVol β nFin uMinusFin uPlusFin uStar lamFin (e k) := by
    intro k
    rfl
  have hface_symm : (fun j ↦ uFaceNext (e.symm j)) =
      faceIDPUpdate f hFlux Δt sVol β nFin uMinusFin uPlusFin uStar lamFin := by
    ext j c
    rw [hface_eq (e.symm j), e.apply_symm_apply]
  refine ⟨fun k ↦ by rw [hface_eq k]; exact hcore.1 (e k), hcore.2.1, fun ψ hψ ↦ ?_⟩
  rw [hface_symm]
  exact hcore.2.2 ψ hψ

/-- **End-to-End Curvilinear DGSEM Pseudo-Equilibrium and Quasiconcave Limiter Bound**:
combining `dgsem_satisfiesSurfaceClosure_of_metricIdentities`,
`exists_pseudoEquilibrium_of_continuousOn`, `dgsem_idp_of_cfl`, and
`multiQuasiconcaveTheta_mem_and_le_of_continuousOn`, whenever `[NeZero d]`, `1 ≤ p`, `J > 0`,
`SatisfiesMetricIdentities (gllDiffMatrix p) Ja`, `dgsemScaledNormal Ja k ≠ 0`, and face wave
speeds are continuous on `B`, there exists `(uStar, lamStar)` fulfilling the DGSEM Rusanov balance
such that under the DGSEM boundary-multiplicity CFL condition, all face updates and
`dgsemCellAverage J uNext` lie in `B`, satisfy `cellQuasiconcaveBound` for every quasiconcave
functional `ψ c`, and any limited nodal update around `uAvgNext` via `multiQuasiconcaveTheta`
preserves `B`, preserves `dgsemCellAverage J`, and enforces `m c ≤ ψ c` simultaneously at all
nodes. -/
theorem dgsem_exists_pseudoEquilibrium_and_idp {d p m : ℕ} [NeZero d] (hp : 1 ≤ p)
    {J : (Fin d → Fin (p + 1)) → ℝ} (hJ : ∀ idx, 0 < J idx)
    {Ja : Fin d → Fin d → (Fin d → Fin (p + 1)) → ℝ}
    {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Fnum : Fin d → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {waveSpeed : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (Fin m → ℝ)}
    {hFlux : (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)}
    (hB : IsInvariantDomain f waveSpeed B)
    (hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux)
    (hFcons : ∀ l, IsConsistentFlux B (f l) (Fnum l))
    (hFsym : ∀ l, IsSymmetricFlux B (Fnum l))
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix p) Ja)
    (hne : ∀ k : DGSEMFacet d p, dgsemScaledNormal Ja k ≠ 0)
    {u : (Fin d → Fin (p + 1)) → (Fin m → ℝ)} (hu : ∀ idx, u idx ∈ B)
    {uPlus : DGSEMFacet d p → (Fin m → ℝ)} (huPlus : ∀ k, uPlus k ∈ B)
    (hcont_ws : ∀ k : DGSEMFacet d p,
      ContinuousOn (fun v ↦ waveSpeed v (u (dgsemFacetNode k)) (dgsemOutwardNormal Ja k)) B)
    {ι : Type*} (C : Finset ι) {ψ : ι → (Fin m → ℝ) → ℝ}
    (hψ : ∀ c ∈ C, QuasiconcaveOn ℝ B (ψ c)) (hcont_ψ : ∀ c ∈ C, ContinuousOn (ψ c) B) :
    let e : DGSEMFacet d p ≃ Fin (Fintype.card (DGSEMFacet d p)) :=
      Fintype.equivFin (DGSEMFacet d p)
    let idxE : (Fin d → Fin (p + 1)) ≃ Fin ((p + 1) ^ d) := finFunctionFinEquiv
    let uMinus : DGSEMFacet d p → (Fin m → ℝ) := fun k ↦ u (dgsemFacetNode k)
    let M : (Fin d → Fin (p + 1)) → ℝ :=
      fun idx ↦ tensorWeight (DiscontinuousGalerkin.gllRefWeights p) idx * J idx
    ∃ uStar ∈ B, ∃ lamStar : ℝ,
      0 < lamStar ∧
      uStar =
        pseudoEquilibriumState f (fun j ↦ dgsemSurfaceWeight Ja (e.symm j))
          (fun j ↦ dgsemOutwardNormal Ja (e.symm j)) (fun j ↦ uMinus (e.symm j)) lamStar ∧
      (∀ k : DGSEMFacet d p, waveSpeed uStar (uMinus k) (dgsemOutwardNormal Ja k) ≤ lamStar) ∧
      ∑ k : DGSEMFacet d p,
        dgsemSurfaceWeight Ja k •
          rusanovDirFlux f lamStar uStar (uMinus k) (dgsemOutwardNormal Ja k) = 0 ∧
      ∀ {Δt : ℝ}, 0 ≤ Δt →
        (∀ k : DGSEMFacet d p,
          Δt * ((dgsemBoundaryMultiplicity (dgsemFacetNode k) : ℝ) /
              (DiscontinuousGalerkin.gllRefWeights p k.sideIdx * J (dgsemFacetNode k)) *
              ‖∑ l : Fin d, Ja k.axis l (dgsemFacetNode k) • EuclideanSpace.single l (1 : ℝ)‖) *
            max lamStar (waveSpeed (uMinus k) (uPlus k) (dgsemOutwardNormal Ja k)) ≤ 1 / 2) →
        let uNext : (Fin d → Fin (p + 1)) → (Fin m → ℝ) :=
          fun idx ↦ spectralEulerUpdate (fun i ↦ M (idxE.symm i)) (fun i ↦ u (idxE.symm i))
            (fun i ↦ dgsemResidual (gllDiffMatrix p) Ja f Fnum hFlux u uPlus (idxE.symm i))
            Δt (idxE idx)
        let uAvgNext := dgsemCellAverage J uNext
        let uFaceNext := dgsemFaceUpdate J Ja f hFlux Δt u uPlus uStar (fun _ ↦ lamStar)
        (∀ k : DGSEMFacet d p, uFaceNext k ∈ B) ∧
          uAvgNext ∈ B ∧
          (∀ c ∈ C,
            cellQuasiconcaveBound (ψ c) (fun i ↦ u (idxE.symm i))
              (fun j ↦ uFaceNext (e.symm j)) ≤ ψ c uAvgNext) ∧
          ∀ (uLimIn : (Fin d → Fin (p + 1)) → (Fin m → ℝ)),
            (∀ idx, uLimIn idx ∈ B) →
            dgsemCellAverage J uLimIn = uAvgNext →
            let m := fun c ↦
              cellQuasiconcaveBound (ψ c) (fun i ↦ u (idxE.symm i))
                (fun j ↦ uFaceNext (e.symm j))
            let θ := multiQuasiconcaveTheta C Finset.univ Finset.univ_nonempty ψ m uAvgNext uLimIn
            let uLim := entropyScalingPath uAvgNext uLimIn θ
            (∀ idx : Fin d → Fin (p + 1), uLim idx ∈ B) ∧
              (∀ c ∈ C, ∀ idx : Fin d → Fin (p + 1), m c ≤ ψ c (uLim idx)) ∧
              dgsemCellAverage J uLim = uAvgNext := by
  intro e idxE uMinus M
  have hcl_pack := dgsem_satisfiesSurfaceClosure_of_metricIdentities hp hmetric hne
  let sFin : Fin (Fintype.card (DGSEMFacet d p)) → ℝ := fun j ↦ dgsemSurfaceWeight Ja (e.symm j)
  let nFin : Fin (Fintype.card (DGSEMFacet d p)) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ dgsemOutwardNormal Ja (e.symm j)
  let uMinusFin : Fin (Fintype.card (DGSEMFacet d p)) → (Fin m → ℝ) := fun j ↦ uMinus (e.symm j)
  have hsFin : ∀ j, 0 < sFin j := fun j ↦ hcl_pack.1 (e.symm j)
  have hnFin : ∀ j, ‖nFin j‖ = 1 := fun j ↦ hcl_pack.2.1 (e.symm j)
  have hclFin : SatisfiesSurfaceClosure sFin nFin := hcl_pack.2.2.2
  have huFin : ∀ j, uMinusFin j ∈ B := fun j ↦ hu (dgsemFacetNode (e.symm j))
  have hcontFin : ∀ j, ContinuousOn (fun v ↦ waveSpeed v (uMinusFin j) (nFin j)) B :=
    fun j ↦ hcont_ws (e.symm j)
  obtain ⟨uStar, huStar_mem, lamStar, hlam_pos, hpeqFin, hbdFin, hbalFin⟩ :=
    exists_pseudoEquilibrium_of_continuousOn hB hsFin hnFin hclFin huFin hcontFin
  have hbd : ∀ k : DGSEMFacet d p,
      waveSpeed uStar (uMinus k) (dgsemOutwardNormal Ja k) ≤ lamStar := fun k ↦ by
    simpa [uMinusFin, nFin, e.symm_apply_apply] using hbdFin (e k)
  have hbal : ∑ k : DGSEMFacet d p,
      dgsemSurfaceWeight Ja k •
        rusanovDirFlux f lamStar uStar (uMinus k) (dgsemOutwardNormal Ja k) = 0 := by
    rw [← e.symm.sum_comp (fun k ↦
      dgsemSurfaceWeight Ja k •
        rusanovDirFlux f lamStar uStar (uMinus k) (dgsemOutwardNormal Ja k))]
    exact hbalFin
  refine ⟨uStar, huStar_mem, lamStar, hlam_pos, hpeqFin, hbd, hbal, fun {Δt} hΔt hcfl ↦ ?_⟩
  intro uNext uAvgNext uFaceNext
  have hidp := dgsem_idp_of_cfl hp hJ hB hFlux_idp hFcons hFsym hne hu huPlus huStar_mem
    (fun _ ↦ hlam_pos) hbd hbal hΔt hcfl
  refine ⟨hidp.1, hidp.2.1, fun c hc ↦ hidp.2.2 (ψ c) (hψ c hc), ?_⟩
  intro uLimIn huLimIn hquadLim m θ uLim
  have hm_adm : ∀ c ∈ C, m c ≤ ψ c uAvgNext := fun c hc ↦ hidp.2.2 (ψ c) (hψ c hc)
  have hlim := multiQuasiconcaveTheta_mem_and_le_of_continuousOn
    Finset.univ_nonempty hB.convex hidp.2.1 (fun idx _ ↦ huLimIn idx) hψ hm_adm hcont_ψ
  have hvol_pos : 0 < dgsemCellVolume J := dgsemCellVolume_pos hp hJ
  have havg_lim : dgsemCellAverage J uLim = uAvgNext := by
    rw [dgsemCellAverage_eq_sum_normVolWeight]
    have hq0 : ∑ idx : Fin d → Fin (p + 1), dgsemNormVolWeight J idx • uLimIn idx = uAvgNext := by
      rw [← dgsemCellAverage_eq_sum_normVolWeight]
      exact hquadLim
    exact quadrature_entropyScalingPath_eq Finset.univ
      (sum_dgsemNormVolWeight hvol_pos.ne') hq0 θ
  exact ⟨fun idx ↦ hlim.1 idx (Finset.mem_univ idx),
    fun c hc idx ↦ hlim.2 c hc idx (Finset.mem_univ idx), havg_lim⟩

end DGSEMMultiplicityAndIDP


/-! ### 5. Concrete Curvilinear Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Concrete Curvilinear 2D Witness on `shearMetric2D`** (`d = 2, p = 1`, Burgers flux `u²/2`):
on the spatially varying divergence-free metric field `shearMetric2D` (`shearMetric2D_nonconst`,
`satisfiesMetricIdentities_shear2D`), every boundary facet satisfies `dgsemScaledNormal ≠ 0`,
the closed-surface metric identity `∑ k, dgsemSurfaceWeight shearMetric2D k •
dgsemOutwardNormal shearMetric2D k = 0` and `SatisfiesSurfaceClosure` hold strictly, and
`dgsemResidual` vanishes identically on any uniform state `q₀`. -/
theorem dgsem_shearMetric2D_curvilinear_witness (q₀ : Fin 1 → ℝ) :
    let e := Fintype.equivFin (DGSEMFacet 2 1)
    shearMetric2D 0 0 ![0, 0] ≠ shearMetric2D 0 0 ![0, 1] ∧
      (∀ k : DGSEMFacet 2 1, dgsemScaledNormal shearMetric2D k ≠ 0) ∧
      (∀ k : DGSEMFacet 2 1, 0 < dgsemSurfaceWeight shearMetric2D k) ∧
      (∀ k : DGSEMFacet 2 1, ‖dgsemOutwardNormal shearMetric2D k‖ = 1) ∧
      (∑ k : DGSEMFacet 2 1,
        dgsemSurfaceWeight shearMetric2D k • dgsemOutwardNormal shearMetric2D k = 0) ∧
      SatisfiesSurfaceClosure (fun j ↦ dgsemSurfaceWeight shearMetric2D (e.symm j))
        (fun j ↦ dgsemOutwardNormal shearMetric2D (e.symm j)) ∧
      dgsemResidual (gllDiffMatrix 1) shearMetric2D
        (fun _ ↦ burgersFlux) (fun _ ↦ burgersECFlux)
        (fun uL uR n ↦ rusanovDirFlux (fun _ ↦ burgersFlux) 2 uL uR n)
        (fun _ ↦ q₀) (fun _ ↦ q₀) = 0 := by
  intro e
  have hne : ∀ k : DGSEMFacet 2 1, dgsemScaledNormal shearMetric2D k ≠ 0 := by
    intro k h0
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [PiLp.zero_apply, dgsemScaledNormal_apply] at hcomp
    have hfw : dgsemFacetRefWeight k ≠ 0 := (dgsemFacetRefWeight_pos (le_refl 1) k).ne'
    have hsign : k.sign ≠ 0 := DGSEMFacet.sign_ne_zero k
    have hJ : shearMetric2D k.axis 0 (dgsemFacetNode k) ≠ 0 := by
      rcases k with ⟨axis, side, perp⟩
      fin_cases axis
      · have hother : dgsemFacetNode ⟨0, side, perp⟩ 1 = perp ⟨1, by decide⟩ := by
          simp [dgsemFacetNode_of_ne]
        have hax : shearMetric2D 0 0 (dgsemFacetNode ⟨0, side, perp⟩) =
            gllRefNodes 1 (dgsemFacetNode ⟨0, side, perp⟩ 1) := by
          simp [shearMetric2D_def]
        have hnode : gllRefNodes 1 (perp ⟨1, by decide⟩) =
            if perp ⟨1, by decide⟩ = 0 then -1 else 1 := by
          cases hfin : perp ⟨1, by decide⟩ using Fin.cases with
          | zero => simp [gllRefNodes_zero]
          | succ m =>
            have hm0 : m = 0 := Fin.eq_zero m
            subst hm0
            simp [show gllRefNodes 1 1 = 1 from gllRefNodes_last (P := 1) le_rfl]
        change shearMetric2D 0 0 (dgsemFacetNode ⟨0, side, perp⟩) ≠ 0
        rw [hax, hother, hnode]
        split_ifs <;> norm_num
      · have hother : dgsemFacetNode ⟨1, side, perp⟩ 0 = perp ⟨0, by decide⟩ := by
          simp [dgsemFacetNode_of_ne]
        have hax : shearMetric2D 1 0 (dgsemFacetNode ⟨1, side, perp⟩) =
            -gllRefNodes 1 (dgsemFacetNode ⟨1, side, perp⟩ 0) := by
          simp [shearMetric2D_def]
        have hnode : gllRefNodes 1 (perp ⟨0, by decide⟩) =
            if perp ⟨0, by decide⟩ = 0 then -1 else 1 := by
          cases hfin : perp ⟨0, by decide⟩ using Fin.cases with
          | zero => simp [gllRefNodes_zero]
          | succ m =>
            have hm0 : m = 0 := Fin.eq_zero m
            subst hm0
            simp [show gllRefNodes 1 1 = 1 from gllRefNodes_last (P := 1) le_rfl]
        change shearMetric2D 1 0 (dgsemFacetNode ⟨1, side, perp⟩) ≠ 0
        rw [hax, hother, hnode]
        split_ifs <;> norm_num
    exact absurd (mul_eq_zero.mp hcomp) (by simp [hfw, hsign, hJ])
  have hcl := dgsem_satisfiesSurfaceClosure_of_metricIdentities (le_refl 1)
    satisfiesMetricIdentities_shear2D hne
  have hres := dgsemResidual_freeStream_eq_zero (p := 1)
    (fun _ ↦ isEntropyConservativeFlux_burgersECFlux.isConsistent)
    (isConsistentTwoPointFlux_rusanovDirFlux univ (fun _ ↦ burgersFlux) 2)
    satisfiesMetricIdentities_shear2D hne (mem_univ q₀)
  exact ⟨shearMetric2D_nonconst, hne, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2, hres⟩

/-- **Negative Free-Stream Sharpness Witness (`badMetric1D`, `d = 1, p = 1`)**: when
`SatisfiesMetricIdentities` fails (`not_satisfiesMetricIdentities_badMetric1D`), `dgsemResidual` is
strictly nonzero on a uniform state `q₀` (`≠ 0`), even with exact consistent volume and surface
fluxes. -/
theorem dgsemResidual_freeStream_ne_zero_badMetric1D (q₀ : Fin 1 → ℝ) :
    dgsemResidual (gllDiffMatrix 1) badMetric1D
      (fun _ _ ↦ fun _ ↦ (1 : ℝ))
      (fun _ ↦ arithmeticMeanFlux (fun _ : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ))))
      (fun _ _ n ↦ normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) n 0)
      (fun _ ↦ q₀) (fun _ ↦ q₀) ≠ 0 := by
  intro hzero
  have hval := congr_fun (congr_fun hzero (fun _ ↦ 0)) 0
  rw [Pi.zero_apply, dgsemResidual_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply] at hval
  have hvol_ne := curvilinearFluxDiff_const_ne_zero_of_badMetric1D q₀
  have hsurf_zero : ∑ k : DGSEMFacet 1 1,
      (if (fun _ : Fin 1 ↦ (0 : Fin 2)) = dgsemFacetNode k then
        dgsemSurfaceWeight badMetric1D k •
          (normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) (dgsemOutwardNormal badMetric1D k) 0 -
            normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) (dgsemOutwardNormal badMetric1D k)
              q₀)
      else 0) 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs
    · have hnf :
          normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) (dgsemOutwardNormal badMetric1D k) 0 =
            normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) (dgsemOutwardNormal badMetric1D k)
              q₀ := by
        simp [normalFlux_def]
      rw [hnf, sub_self, smul_zero, Pi.zero_apply]
    · rfl
  rw [hsurf_zero, add_zero] at hval
  have hwt : tensorWeight (DiscontinuousGalerkin.gllRefWeights 1) (fun _ : Fin 1 ↦ 0) = 1 := by
    rw [tensorWeight_apply, Fin.prod_univ_one]
    have hsum := DiscontinuousGalerkin.sum_gllRefWeights (N := 1) (le_refl 1)
    rw [Fin.sum_univ_two] at hsum
    have hm := gllRefWeights_exact (P := 1) (le_refl 1) (q := Polynomial.X) (by simp)
    have hlast : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) (le_refl 1)
    rw [Fin.sum_univ_two, Polynomial.eval_X, Polynomial.eval_X, gllRefNodes_zero, hlast] at hm
    have hint : ∫ ξ in (-1 : ℝ)..1, Polynomial.eval ξ Polynomial.X = 0 := by
      simp_rw [Polynomial.eval_X]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ξ : ℝ ↦ ξ ^ 2 / 2)
        (fun ξ _ ↦ by simpa using ((hasDerivAt_pow 2 ξ).div_const 2))
        (continuous_id'.intervalIntegrable (-1) 1)]
      norm_num
    rw [hint] at hm
    linarith
  rw [hwt, one_mul] at hval
  have hvol_at0 : curvilinearFluxDiff (gllDiffMatrix 1) badMetric1D
      (fun _ ↦ arithmeticMeanFlux (fun _ : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ))))
      (fun _ ↦ q₀) (fun _ ↦ 0) 0 ≠ 0 := by
    intro h0
    apply hvol_ne
    ext idx c
    rw [Fin.eq_zero c]
    have hidx : idx = (fun _ ↦ 0) ∨ idx = (fun _ ↦ 1) := by
      cases h : idx 0 using Fin.cases with
      | zero => left; ext a; rw [Fin.eq_zero a]; exact congrArg Fin.val h
      | succ m =>
        right; ext a; rw [Fin.eq_zero a]
        have hm0 : m = 0 := Fin.eq_zero m
        rw [hm0] at h
        exact congrArg Fin.val h
    rcases hidx with rfl | rfl
    · exact h0
    · exfalso
      have hd01 : gllDiffMatrix 1 0 1 = 1 / 2 := by
        have hq := gllDiffMatrix_mulVec_eval_poly (P := 1) (p := Polynomial.X) (by simp)
        have hq0 := congr_fun hq 0
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hq0
        have hrow0 := sum_gllDiffMatrix_row 1 0
        rw [Fin.sum_univ_two] at hrow0
        have hlast : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) (le_refl 1)
        simp only [Polynomial.eval_X, gllRefNodes_zero, hlast, Polynomial.derivative_X,
          Polynomial.eval_one] at hq0
        linarith
      have h0' :
          curvilinearFluxDiff (gllDiffMatrix 1) badMetric1D
            (fun _ ↦ arithmeticMeanFlux (fun _ : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ))))
            (fun _ ↦ q₀) (fun _ ↦ 0) 0 = 1 / 2 := by
        simp only [curvilinearFluxDiff_apply, Fintype.sum_unique, Fin.default_eq_zero,
          curvilinearFluxDiffDir_eq_sum, arithmeticMeanFlux_apply]
        rw [Fin.sum_univ_two,
          show badMetric1D 0 0 (fun _ ↦ 0) = 0 by simp [badMetric1D_def],
          show badMetric1D 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 0) = 0 by
            simp [badMetric1D_def],
          show badMetric1D 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 1) = 1 by
            simp [badMetric1D_def]]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hd01]
        norm_num
      rw [h0'] at h0
      norm_num at h0
  exact hvol_at0 hval

/-- **Polynomial Degree `p = 2` Non-Tautology Witness (`d = 1, p = 2`)**: on `3`-node GLL
collocation with `p = 2`, a spatially varying metric breaking `SatisfiesMetricIdentities` produces
nonzero `dgsemResidual` on a uniform state `q₀` (`not_tautology`). -/
theorem dgsemResidual_freeStream_ne_zero_dim1_deg2 (q₀ : Fin 1 → ℝ) :
    let badMetric2 : Fin 1 → Fin 1 → (Fin 1 → Fin 3) → ℝ :=
      fun _ _ idx ↦ if idx 0 = 1 then 1 else 0
    dgsemResidual (gllDiffMatrix 2) badMetric2
      (fun _ _ ↦ fun _ ↦ (1 : ℝ))
      (fun _ ↦ arithmeticMeanFlux (fun _ : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ))))
      (fun _ _ n ↦ normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) n 0)
      (fun _ ↦ q₀) (fun _ ↦ q₀) ≠ 0 := by
  intro badMetric2 hzero
  have hval := congr_fun (congr_fun hzero (fun _ ↦ 0)) 0
  rw [Pi.zero_apply, dgsemResidual_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply] at hval
  have hsurf_zero : ∑ k : DGSEMFacet 1 2,
      (if (fun _ : Fin 1 ↦ (0 : Fin 3)) = dgsemFacetNode k then
        dgsemSurfaceWeight badMetric2 k •
          (normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) (dgsemOutwardNormal badMetric2 k) 0 -
            normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) (dgsemOutwardNormal badMetric2 k)
              q₀)
      else 0) 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs
    · have hnf :
          normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) (dgsemOutwardNormal badMetric2 k) 0 =
            normalFlux (fun _ _ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) (dgsemOutwardNormal badMetric2 k)
              q₀ := by
        simp [normalFlux_def]
      rw [hnf, sub_self, smul_zero, Pi.zero_apply]
    · rfl
  rw [hsurf_zero, add_zero] at hval
  let q2 : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (1 : ℝ)
  have hdeg2 : q2.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have hm_poly : (gllDiffMatrix 2).mulVec (fun i : Fin 3 ↦ q2.eval (gllRefNodes 2 i)) =
      fun i : Fin 3 ↦ q2.derivative.eval (gllRefNodes 2 i) :=
    gllDiffMatrix_mulVec_eval_poly hdeg2
  have h0_eval : (fun i : Fin 3 ↦ q2.eval (gllRefNodes 2 i)) =
      fun i : Fin 3 ↦ if i = 1 then (-1 : ℝ) else 0 := by
    ext i
    fin_cases i
    · simp [q2, gllRefNodes_zero]
    · simp [q2, gllRefNodes_two_one]
    · have hlast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by decide)
      simp [q2, hlast]
  have hd0 := congr_fun hm_poly 0
  rw [h0_eval, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hd0
  have hq2_deriv : q2.derivative.eval (gllRefNodes 2 0) = -2 := by
    simp [q2, gllRefNodes_zero]
    norm_num
  rw [hq2_deriv] at hd0
  have hd01 : gllDiffMatrix 2 0 1 = 2 := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, h21] at hd0
    linarith
  have hw0_pos : 0 < tensorWeight (DiscontinuousGalerkin.gllRefWeights 2) (fun _ : Fin 1 ↦ 0) :=
    tensorWeight_pos (DiscontinuousGalerkin.gllRefWeights_pos (by decide)) _
  have hcd : curvilinearFluxDiff (gllDiffMatrix 2) badMetric2
      (fun _ ↦ arithmeticMeanFlux (fun _ : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ))))
      (fun _ ↦ q₀) (fun _ ↦ 0) 0 = 2 := by
    simp only [curvilinearFluxDiff_apply, Fintype.sum_unique, Fin.default_eq_zero,
      curvilinearFluxDiffDir_eq_sum, arithmeticMeanFlux_apply]
    rw [Fin.sum_univ_three,
      show badMetric2 0 0 (fun _ ↦ 0) = 0 by simp [badMetric2],
      show badMetric2 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 3)) 0 0) = 0 by
        simp [badMetric2],
      show badMetric2 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 3)) 0 1) = 1 by
        simp [badMetric2],
      show badMetric2 0 0 (Function.update (fun _ : Fin 1 ↦ (0 : Fin 3)) 0 2) = 0 by
        simp [badMetric2]]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hd01]
    norm_num
  rw [hcd] at hval
  simp only [Pi.zero_apply] at hval
  nlinarith

end Witnesses

end NumericalAnalysis

end Papers.arxiv_2203_05452
