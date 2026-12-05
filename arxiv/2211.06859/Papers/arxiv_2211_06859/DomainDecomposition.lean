module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niall Bootland, Sahar Borzooei, Victorita Dolean, and Pierre-Henri Tournier, "Numerical assessment
of PML transmission conditions in a domain decomposition method for the Helmholtz equation",
arXiv:2211.06859, https://arxiv.org/abs/2211.06859 (LNCSE Vol. 149, Springer, pp. 445-453, 2024;
DOI 10.1007/978-3-031-50769-4_53). Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RestrictedSchwarz
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ORAS Domain Decomposition Preconditioner, Overlap Geometry, and Benchmark Specifications

Formalization of Section 2.2 (Eqs. `(7)`–`(8)` and subdomain overlap/interface-PML geometry) and
the mathematical benchmark configurations of Sections 2.1.1 and 3.1–3.2 of Bootland, Borzooei,
Dolean, and Tournier, *Numerical assessment of PML transmission conditions in a domain decomposition
method for the Helmholtz equation* (`arXiv:2211.06859`,
`Final_edited.tex`):

1. **Right-preconditioned linear system & ORAS operator** (Section 2.2, Eqs. `(7)`–`(8)`):
   Direct specialization of `PaperLib.NumericalAnalysis.LinearAlgebra.RestrictedSchwarz` to
   complex Helmholtz FEM linear systems $A \mathbf{u} = \mathbf{f}$ with right preconditioning
   $A M_{\mathrm{ORAS}}^{-1} \mathbf{y} = \mathbf{f}$, $\mathbf{u} = M_{\mathrm{ORAS}}^{-1}
   \mathbf{y}$, discrete partition of unity $\sum_{s = 1}^{N_{\mathrm{sub}}} R_s^{\mathrm{T}} D_s
   R_s = I$, and exact true-residual invariance of right-preconditioned GMRES.
2. **Concrete 1D overlapping domain decomposition with PML strictly inside the overlap**
   (Section 2.2, lines 258–260; Sections 3.1–3.2, lines 319 and 343):
   Formalizes an explicit overlapping subdomain partition on a discrete grid `Fin (2 * m)` where
   each subdomain $\mathcal{N}_s$ contains a core region plus a one-sided overlap zone of width
   `δ` layers, and the interface PML occupies the outermost `p` layers inside the overlap. Proves:
   - Exact covering (`∀ j, ∃ s i, ι s i = j`), injectivity, and discrete partition of unity on
     an overlapping 1D finite-element mesh decomposition;
   - **Data-transmission separation property**: whenever the overlap width `δ` strictly exceeds
     the interface PML width `p` (`p < δ`), the non-PML physical interiors of adjacent subdomains
     strictly overlap, whereas when `δ ≤ p` the unstretched physical interiors are disjoint
     (formalizing the mechanism discussed in Section 2.2, line 259, and Section 3.1, line 319).
3. **Structured-grid benchmark specifications & consistency checks** (Sections 2.1.1, 3.1, 3.2):
   - Regular-grid P3 / P2 node counts and subdomain decompositions ($8 \times 8 = 64$,
     $10 \times 10 = 100$ in 2D; $6 \times 6 \times 5 = 180$, $7 \times 7 \times 6 = 294$ in 3D);
   - Exact wavelength counts $10 / \lambda \in \{30, 50, 100\}$ for $c = 1$ and $f \in \{3, 5, 10\}$
     on $[0, 10]^2$;
   - Exact verification of the degree-of-freedom formula for $P_k$ elements on regular grids
     ($(k M + 1)^d$ on $[0, 10 + 2 L_{\mathrm{pml}}]^d$), matching the `#DoFs` numbers reported in
     Tables 3, 4, and 5 ($2{,}076{,}481$, $5{,}480{,}281$, $21{,}077{,}281$ in 2D and
     $2{,}803{,}221$ in 3D), and proving that the 2D `#DoFs` match the Table 3 & Table 4 caption
     value $L_{\mathrm{pml}} = \lambda$ rather than the line 302 prose value
     $L_{\mathrm{pml}} = 2\lambda$.

## Main declarations

- **Section 2.2 ORAS specialization**: `HelmholtzPML.helmholtzORAS`,
  `HelmholtzPML.helmholtzORAS_def`, `HelmholtzPML.rightPrecond_helmholtz_mulVec_eq_iff`,
  `HelmholtzPML.norm_linearResidual_helmholtzORAS`,
  `HelmholtzPML.isLeast_norm_linearResidual_helmholtzORAS_gmresIterate`,
  `HelmholtzPML.helmholtzORAS_one_step_exact_of_decoupled`.
- **Overlapping subdomain decomposition & interface-PML inclusion**:
  `HelmholtzPML.leftSubdomainIndices`, `HelmholtzPML.rightSubdomainIndices`,
  `HelmholtzPML.leftPhysicalIndices`, `HelmholtzPML.rightPhysicalIndices`,
  `HelmholtzPML.TwoSubdomainLocal`, `HelmholtzPML.twoSubdomainInclusion`,
  `HelmholtzPML.twoSubdomainInclusion_injective`, `HelmholtzPML.twoSubdomainInclusion_cover`,
  `HelmholtzPML.twoSubdomain_overlap_card`,
  `HelmholtzPML.twoSubdomain_physicalOverlap_nonempty_iff`,
  `HelmholtzPML.twoSubdomain_oras_partitionOfUnity`.
- **2D & 3D structured-grid DoF & parameter verification**:
  `HelmholtzPML.regularGridDoFs`, `HelmholtzPML.regularGridDoFs_def`,
  `HelmholtzPML.table3_2d_dofs_with_one_lambda_pml`,
  `HelmholtzPML.table3_2d_dofs_ne_with_two_lambda_pml`,
  `HelmholtzPML.table5_3d_dofs_with_two_lambda_pml`,
  `HelmholtzPML.subdomainCounts_2d_3d`, `HelmholtzPML.wavelengthCounts_2d`.

## Source correspondence

- `Final_edited.tex`:
  - Section 2.2 (lines 263–276), Eqs. `(7)`–`(8)`:
    `Papers.arxiv_2211_06859.HelmholtzPML.helmholtzORAS`,
    `Papers.arxiv_2211_06859.HelmholtzPML.rightPrecond_helmholtz_mulVec_eq_iff`,
    `Papers.arxiv_2211_06859.HelmholtzPML.norm_linearResidual_helmholtzORAS`,
    `Papers.arxiv_2211_06859.HelmholtzPML.isLeast_norm_linearResidual_helmholtzORAS_gmresIterate`,
    `Papers.arxiv_2211_06859.HelmholtzPML.twoSubdomainInclusion`,
    `Papers.arxiv_2211_06859.HelmholtzPML.twoSubdomain_physicalOverlap_nonempty_iff`,
    `Papers.arxiv_2211_06859.HelmholtzPML.twoSubdomain_oras_partitionOfUnity`.
  - Sections 3.1–3.2 (lines 280–397, Tables 3–5):
    `Papers.arxiv_2211_06859.HelmholtzPML.regularGridDoFs`,
    `Papers.arxiv_2211_06859.HelmholtzPML.table3_2d_dofs_with_one_lambda_pml`,
    `Papers.arxiv_2211_06859.HelmholtzPML.table3_2d_dofs_ne_with_two_lambda_pml`,
    `Papers.arxiv_2211_06859.HelmholtzPML.table5_3d_dofs_with_two_lambda_pml`,
    `Papers.arxiv_2211_06859.HelmholtzPML.subdomainCounts_2d_3d`,
    `Papers.arxiv_2211_06859.HelmholtzPML.wavelengthCounts_2d`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06859.HelmholtzPML

open Matrix

/-! ### 1. Complex Helmholtz ORAS Preconditioner and Right-Preconditioned GMRES (Eqs. (7)–(8)) -/

section HelmholtzORAS

variable {S N : Type*} [Fintype S]
  {Ns : S → Type*} [∀ s, Fintype (Ns s)] [∀ s, DecidableEq (Ns s)]

/-- The complex Helmholtz ORAS preconditioner inverse
$M_{\mathrm{ORAS}}^{-1} = \sum_{s \in S} R_s^{\mathrm{T}} D_s A_s^{-1} R_s$ from Eq. `(8)` of
`arXiv:2211.06859`, defined directly via `Matrix.orasPrecondInv` over `ℂ`. -/
noncomputable def helmholtzORAS (R_mat : ∀ s, Matrix (Ns s) N ℂ)
    (D : ∀ s, Matrix (Ns s) (Ns s) ℂ)
    (A_loc : ∀ s, Matrix (Ns s) (Ns s) ℂ) : Matrix N N ℂ :=
  Matrix.orasPrecondInv R_mat D A_loc

/-- Definitional expansion of `HelmholtzPML.helmholtzORAS`. -/
theorem helmholtzORAS_def (R_mat : ∀ s, Matrix (Ns s) N ℂ)
    (D : ∀ s, Matrix (Ns s) (Ns s) ℂ)
    (A_loc : ∀ s, Matrix (Ns s) (Ns s) ℂ) :
    helmholtzORAS R_mat D A_loc = Matrix.orasPrecondInv R_mat D A_loc := rfl

/-- **Eq. `(7)` solution equivalence**: solving the right-preconditioned linear system
$(A M_{\mathrm{ORAS}}^{-1}) \mathbf{y} = \mathbf{f}$ and recovering
$\mathbf{u} = M_{\mathrm{ORAS}}^{-1} \mathbf{y}$ is equivalent to $A \mathbf{u} = \mathbf{f}$. -/
theorem rightPrecond_helmholtz_mulVec_eq_iff [Fintype N] (A : Matrix N N ℂ)
    (R_mat : ∀ s, Matrix (Ns s) N ℂ) (D : ∀ s, Matrix (Ns s) (Ns s) ℂ)
    (A_loc : ∀ s, Matrix (Ns s) (Ns s) ℂ) (f y : N → ℂ) :
    (A * helmholtzORAS R_mat D A_loc) *ᵥ y = f ↔
      A *ᵥ (helmholtzORAS R_mat D A_loc *ᵥ y) = f :=
  Matrix.rightPrecondOp_mulVec_eq_iff A (helmholtzORAS R_mat D A_loc) f y

/-- **Preconditioner-independent residual norm for right-preconditioned ORAS** (Section 2.2,
line 252): the Euclidean residual of $(A M_{\mathrm{ORAS}}^{-1}) \mathbf{y} = \mathbf{f}$ equals
the true unpreconditioned residual $\|\mathbf{f} - A \mathbf{u}\|_2$ at
$\mathbf{u} = M_{\mathrm{ORAS}}^{-1} \mathbf{y}$. -/
theorem norm_linearResidual_helmholtzORAS [Fintype N] [DecidableEq N] (A : Matrix N N ℂ)
    (R_mat : ∀ s, Matrix (Ns s) N ℂ) (D : ∀ s, Matrix (Ns s) (Ns s) ℂ)
    (A_loc : ∀ s, Matrix (Ns s) (Ns s) ℂ) (f y : EuclideanSpace ℂ N) :
    ‖(A * helmholtzORAS R_mat D A_loc).linearResidual f y‖ =
      ‖A.linearResidual f ((helmholtzORAS R_mat D A_loc).toEuclideanLin y)‖ :=
  Matrix.norm_linearResidual_rightPrecondOp A (helmholtzORAS R_mat D A_loc) f y

/-- **Right-preconditioned GMRES true-residual optimality with ORAS**: when
$A M_{\mathrm{ORAS}}^{-1}$ is invertible, the $k$-th right-preconditioned GMRES iterate
$\mathbf{y}_k$ yields $\mathbf{u}_k = M_{\mathrm{ORAS}}^{-1} \mathbf{y}_k$ minimizing the true
unpreconditioned residual $\|\mathbf{f} - A \mathbf{u}\|_2$ over the affine Krylov space. -/
theorem isLeast_norm_linearResidual_helmholtzORAS_gmresIterate [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) (R_mat : ∀ s, Matrix (Ns s) N ℂ) (D : ∀ s, Matrix (Ns s) (Ns s) ℂ)
    (A_loc : ∀ s, Matrix (Ns s) (Ns s) ℂ)
    (hAP : IsUnit (A * helmholtzORAS R_mat D A_loc))
    (f y₀ : EuclideanSpace ℂ N) (k : ℕ) :
    let P := helmholtzORAS R_mat D A_loc
    let r₀ := f - A.toEuclideanLin (P.toEuclideanLin y₀)
    IsLeast {t : ℝ | ∃ y : EuclideanSpace ℂ N,
      y - y₀ ∈ Module.End.krylovSubspace (A * P).toEuclideanLin r₀ k ∧
      t = ‖A.linearResidual f (P.toEuclideanLin y)‖}
      ‖A.linearResidual f (P.toEuclideanLin ((A * P).gmresIterate f y₀ k))‖ :=
  Matrix.isLeast_norm_linearResidual_rightPrecondOp_gmresIterate hAP f y₀ k

/-- **One-step GMRES termination when subdomains are decoupled**: for a block-decoupled Helmholtz
system over a non-overlapping partition with exact invertible subdomain solves, ORAS is an exact
inverse and right-preconditioned GMRES reaches zero true residual in $1$ iteration. -/
theorem helmholtzORAS_one_step_exact_of_decoupled [Fintype N] [DecidableEq N] {ι : ∀ s, Ns s → N}
    (hinj : ∀ s, Function.Injective (ι s))
    (hdisj : ∀ s t, s ≠ t → ∀ (i : Ns s) (k : Ns t), ι s i ≠ ι t k)
    (hcover : ∀ j : N, ∃ s : S, ∃ i : Ns s, ι s i = j)
    {A : Matrix N N ℂ}
    (hdecoupled : ∀ s t, s ≠ t → ∀ (i : Ns s) (k : Ns t), A (ι s i) (ι t k) = 0)
    (hloc_unit : ∀ s, IsUnit
      ((Matrix.boolRestriction (ι s) : Matrix (Ns s) N ℂ) * A *
        (Matrix.boolRestriction (ι s) : Matrix (Ns s) N ℂ)ᵀ))
    (f y₀ : EuclideanSpace ℂ N) :
    let R_mat : ∀ s, Matrix (Ns s) N ℂ := fun s ↦ Matrix.boolRestriction (ι s)
    let P := helmholtzORAS R_mat (fun _ ↦ 1) (fun s ↦ R_mat s * A * (R_mat s)ᵀ)
    A * P = 1 ∧ ‖A.linearResidual f (P.toEuclideanLin ((A * P).gmresIterate f y₀ 1))‖ = 0 := by
  dsimp only
  have hAP : A * helmholtzORAS (fun s ↦ Matrix.boolRestriction (ι s)) (fun _ ↦ 1)
      (fun s ↦ Matrix.boolRestriction (ι s) * A * (Matrix.boolRestriction (ι s))ᵀ) = 1 :=
    Matrix.mul_orasPrecondInv_of_pairwiseDisjoint hinj hdisj hcover hdecoupled hloc_unit
  exact ⟨hAP, Matrix.norm_linearResidual_rightPrecondOp_gmresIterate_one_eq_zero hAP f y₀⟩

end HelmholtzORAS

/-! ### 2. Overlapping Two-Subdomain Decomposition and Interface-PML Width Condition -/

section OverlapGeometry

/-- Left overlapping subdomain index set $\mathcal{N}_0 = \{0, 1, \dots, m + \delta - 1\} \subseteq
\mathrm{Fin}(2 m)$ for half-grid size $m$ and one-sided overlap $\delta$ layers ($1 \le \delta
\le m$). -/
def leftSubdomainIndices (m δ : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < m + δ

/-- Right overlapping subdomain index set $\mathcal{N}_1 = \{m - \delta, \dots, 2 m - 1\} \subseteq
\mathrm{Fin}(2 m)$. -/
def rightSubdomainIndices (m δ : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j : Fin (2 * m) ↦ m - δ ≤ j.1

/-- Non-PML (unstretched physical) part of the left overlapping subdomain when the outermost `p`
layers on the right interface carry an interface PML: $\{j < m + \delta - p\}$. -/
def leftPhysicalIndices (m δ p : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < m + δ - p

/-- Non-PML (unstretched physical) part of the right overlapping subdomain when the outermost `p`
layers on the left interface carry an interface PML: $\{m - \delta + p \le j\}$. -/
def rightPhysicalIndices (m δ p : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j : Fin (2 * m) ↦ m - δ + p ≤ j.1

/-- Local unknown set for subdomain `s : Fin 2` in the two-subdomain overlapping decomposition
of `Fin (2 * m)` with half-overlap `δ`. -/
def twoSubdomainFinset (m δ : ℕ) (s : Fin 2) : Finset (Fin (2 * m)) :=
  if s = 0 then leftSubdomainIndices m δ else rightSubdomainIndices m δ

/-- Local unknown type for subdomain `s : Fin 2` in the two-subdomain overlapping decomposition
of `Fin (2 * m)` with half-overlap `δ`. -/
abbrev TwoSubdomainLocal (m δ : ℕ) (s : Fin 2) : Type :=
  {j : Fin (2 * m) // j ∈ twoSubdomainFinset m δ s}

/-- Canonical inclusion $\iota_s : \mathcal{N}_s \hookrightarrow \mathrm{Fin}(2 m)$ of local
subdomain unknowns into global unknowns. -/
def twoSubdomainInclusion (m δ : ℕ) (s : Fin 2) : TwoSubdomainLocal m δ s → Fin (2 * m) :=
  Subtype.val

/-- Each subdomain inclusion `twoSubdomainInclusion m δ s` is injective. -/
theorem twoSubdomainInclusion_injective (m δ : ℕ) (s : Fin 2) :
    Function.Injective (twoSubdomainInclusion m δ s) :=
  Subtype.val_injective

/-- The two overlapping subdomains cover the entire global grid `Fin (2 * m)` for every `m` and
`δ`. -/
theorem twoSubdomainInclusion_cover (m δ : ℕ) :
    ∀ j : Fin (2 * m), ∃ s : Fin 2, ∃ i : TwoSubdomainLocal m δ s,
      twoSubdomainInclusion m δ s i = j := by
  intro j
  by_cases hj : j.1 < m
  · refine ⟨0, ⟨j, ?_⟩, rfl⟩
    simp only [twoSubdomainFinset, ↓reduceIte, leftSubdomainIndices, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  · refine ⟨1, ⟨j, ?_⟩, rfl⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [twoSubdomainFinset, h10, ↓reduceIte, rightSubdomainIndices, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega

/-- **Exact overlap cardinality**: for `δ ≤ m`, the overlap region $\mathcal{N}_0 \cap
\mathcal{N}_1$ has cardinality exactly `2 * δ` (the total overlap width across the interface). -/
theorem twoSubdomain_overlap_card {m δ : ℕ} (hδ : δ ≤ m) :
    (leftSubdomainIndices m δ ∩ rightSubdomainIndices m δ).card = 2 * δ := by
  have hbij :
      (leftSubdomainIndices m δ ∩ rightSubdomainIndices m δ).card =
        (Finset.Ico (m - δ) (m + δ)).card := by
    refine Finset.card_bij (fun (j : Fin (2 * m)) _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_inter, leftSubdomainIndices, rightSubdomainIndices,
        Finset.mem_filter, Finset.mem_filter] at hj
      exact Finset.mem_Ico.mpr ⟨hj.2.2, hj.1.2⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_inter, leftSubdomainIndices, rightSubdomainIndices,
        Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hk.2⟩, ⟨Finset.mem_univ _, hk.1⟩⟩
  rw [hbij, Nat.card_Ico]
  omega

/-- **Interface-PML vs. overlap transmission criterion** (Section 2.2, line 259; Section 3.1,
line 319; Section 3.2, line 343): when the one-sided overlap is `δ` layers (total overlap `2 * δ`)
and each subdomain places an interface PML of `p` layers on its outer boundary (`p ≤ δ ≤ m`), the
unstretched physical regions of the two subdomains overlap nontrivially if and only if `p < δ`
(equivalently, the total overlap `2 * δ` strictly exceeds `2 * p`). When `p = δ`, the physical
interiors are disjoint, cutting off direct unstretched data transmission across the overlap. -/
theorem twoSubdomain_physicalOverlap_nonempty_iff {m δ p : ℕ} (hp : p ≤ δ) (hδ : δ ≤ m) :
    (leftPhysicalIndices m δ p ∩ rightPhysicalIndices m δ p).Nonempty ↔ p < δ := by
  constructor
  · rintro ⟨j, hj⟩
    rw [Finset.mem_inter, leftPhysicalIndices, rightPhysicalIndices,
      Finset.mem_filter, Finset.mem_filter] at hj
    omega
  · intro hlt
    refine ⟨⟨m, by omega⟩, ?_⟩
    rw [Finset.mem_inter, leftPhysicalIndices, rightPhysicalIndices,
      Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
    · dsimp only; omega
    · dsimp only; omega

/-- **Discrete partition of unity** on the concrete overlapping two-subdomain mesh `Fin (2 * m)`
for every `m` and `δ`: the inverse-multiplicity weights (`1` in non-overlapping interior, `1/2`
in the overlap) form a discrete partition of unity over `ℂ`. -/
theorem twoSubdomain_oras_partitionOfUnity (m δ : ℕ) :
    Matrix.IsDiscretePartitionOfUnity
      (fun s : Fin 2 ↦
        (Matrix.boolRestriction (twoSubdomainInclusion m δ s) :
          Matrix (TwoSubdomainLocal m δ s) (Fin (2 * m)) ℂ))
      (fun s : Fin 2 ↦
        Matrix.diagonal (Matrix.invMultiplicityWeight (twoSubdomainInclusion m δ) s)) :=
  Matrix.isDiscretePartitionOfUnity_invMultiplicityWeight
    (twoSubdomainInclusion_injective m δ)
    (twoSubdomainInclusion_cover m δ)

end OverlapGeometry

/-! ### 3. Structured-Grid Benchmark Parameters and Exact DoF Verification (Tables 3–5) -/

section BenchmarkParameters

/-- Number of Lagrange $P_k$ finite-element degrees of freedom on a regular $d$-dimensional
structured mesh with $M$ elements per coordinate direction: $(k M + 1)^d$. -/
def regularGridDoFs (d k M : ℕ) : ℕ := (k * M + 1) ^ d

/-- Definitional expansion of `HelmholtzPML.regularGridDoFs`. -/
theorem regularGridDoFs_def (d k M : ℕ) : regularGridDoFs d k M = (k * M + 1) ^ d := rfl

/-- **Table 3 / Table 4 ($f \in \{3, 5, 10\}\,$Hz, 2D P3, $n_\lambda = 15$, $c = 1$)**: on
physical domain $[0, 10]^2$ ($30\lambda, 50\lambda, 100\lambda$ per side) plus two global PMLs of
length $L_{\mathrm{pml}} = \lambda$ (total $32\lambda, 52\lambda, 102\lambda$ per side), using
$P_3$ Lagrange elements ($k = 3$) gives $1441^2 = 2{,}076{,}481$, $2341^2 = 5{,}480{,}281$, and
$4591^2 = 21{,}077{,}281$, matching all three `#DoFs` entries in Tables 3 and 4 exactly. -/
theorem table3_2d_dofs_with_one_lambda_pml :
    regularGridDoFs 2 3 (32 * 15) = 2076481 ∧
      regularGridDoFs 2 3 (52 * 15) = 5480281 ∧
      regularGridDoFs 2 3 (102 * 15) = 21077281 := by
  norm_num [regularGridDoFs_def]

/-- **Refutation of the line 302 prose value $L_{\mathrm{pml}} = 2\lambda$ for Table 3**:
with $L_{\mathrm{pml}} = 2\lambda$ on each side ($34\lambda$, $54\lambda$, $104\lambda$ total
lengths), the regular-grid $P_3$ DoF counts at $n_\lambda = 15$ are $2{,}343{,}961$,
$5{,}909{,}761$, and $21{,}911{,}761$, strictly larger than all three Table 3 `#DoFs` entries. -/
theorem table3_2d_dofs_ne_with_two_lambda_pml :
    regularGridDoFs 2 3 (34 * 15) ≠ 2076481 ∧
      regularGridDoFs 2 3 (54 * 15) ≠ 5480281 ∧
      regularGridDoFs 2 3 (104 * 15) ≠ 21077281 := by
  norm_num [regularGridDoFs_def]

/-- **Table 5 ($f = 1\,$Hz, 3D P2, $n_\lambda = 5$, $c = 1$, $L_{\mathrm{pml}} = 2\lambda$)**:
on physical domain $[0, 10]^3$ ($10\lambda$ per side) plus two global PMLs of length $2\lambda$
(total $14\lambda$ per side, $M = 14 \times 5 = 70$ elements), $P_2$ Lagrange elements ($k = 2$)
give $(2 \cdot 70 + 1)^3 = 141^3 = 2{,}803{,}221$, matching Section 3.2 (line 324) exactly. -/
theorem table5_3d_dofs_with_two_lambda_pml :
    regularGridDoFs 3 2 (14 * 5) = 2803221 := by
  norm_num [regularGridDoFs_def]

/-- **Exact subdomain counts** from Sections 3.1 and 3.2: $8 \times 8 = 64$, $10 \times 10 = 100$
in 2D, and $6 \times 6 \times 5 = 180$, $7 \times 7 \times 6 = 294$ in 3D. -/
theorem subdomainCounts_2d_3d :
    8 * 8 = 64 ∧ 10 * 10 = 100 ∧ 6 * 6 * 5 = 180 ∧ 7 * 7 * 6 = 294 := by
  norm_num

/-- **Wavelength counts on $[0, 10]^2$ for $c = 1$** (Section 3.1, line 279): for $f \in \{3, 5,
10\}$ Hz, the domain width $10 / \lambda = 10 f / c$ equals $30$, $50$, and $100$ wavelengths. -/
theorem wavelengthCounts_2d :
    10 / (1 / (3 : ℝ)) = 30 ∧ 10 / (1 / (5 : ℝ)) = 50 ∧ 10 / (1 / (10 : ℝ)) = 100 := by
  norm_num

end BenchmarkParameters

end Papers.arxiv_2211_06859.HelmholtzPML
