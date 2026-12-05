module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2210_03111.VSystemDefs

import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Spectral Decomposition of Euclidean Trigonometric V-Systems and Trigonometric Duality

This module formalizes Subsection 4.1 of Maali Alkadhem and Misha Feigin,
*Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111v2`), establishing
the spectral decomposition of the canonical operator $M_{\mathcal{A}, c}$ of a Euclidean
trigonometric $\vee$-system, the structure and orthogonality of eigenspace subsystems, the
relationship between Euclidean trigonometric $\vee$-systems and trigonometric $\vee$-systems,
reducibility versus well-distribution on spanned subspaces, and the duality back from
trigonometric $\vee$-systems via the dual bilinear form $\langle u, v \rangle =
G_{\mathcal{A}, c}(u^\vee, v^\vee)$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.03111».wedge2_eq_zero_iff`, `Papers.«arxiv-2210.03111».wedge2_sum_right`:
  collinearity characterization and finite-sum linearity of $\alpha \wedge v$.
- `Papers.«arxiv-2210.03111».canonicalEigenvalue`, `Papers.«arxiv-2210.03111».canonicalSpectrum`,
  `Papers.«arxiv-2210.03111».canonicalOp_eigenvector`,
  `Papers.«arxiv-2210.03111».directSum_isInternal_canonicalOp_eigenspace`,
  `Papers.«arxiv-2210.03111».biUnion_eigenspace_subsystem_eq`: eigenvalues and direct-sum
  decomposition $V = \bigoplus_{\mu} V_\mu$, $\mathcal{A} = \bigsqcup_{\mu} \mathcal{A}_\mu$.
- `Papers.«arxiv-2210.03111».alphaString_subset_eigenspace_or_pair`,
  `Papers.«arxiv-2210.03111».alphaString_eigenspace_subsystem_eq`: string dichotomy and equality of
  $\alpha$-strings in $\mathcal{A}$ and $\mathcal{A}_\mu$.
- `Papers.«arxiv-2210.03111».canonicalOp_eigenspace_orthogonal`,
  `Papers.«arxiv-2210.03111».nondegenerate_restrict_canonicalOp_eigenspace`: orthogonality of
  distinct eigenspaces and non-degeneracy of $B|_{V_\mu}$.
- `Papers.«arxiv-2210.03111».isWellDistributedOn_eigenspace_subsystem`,
  `Papers.«arxiv-2210.03111».canonicalForm_restrict_eigenspace_nondegenerate_iff`,
  `Papers.«arxiv-2210.03111».isTrigVSystem_eigenspace_subsystem`,
  `Papers.«arxiv-2210.03111».isTrigVSystem_of_isEuclideanTrigVSystem`: well-distribution of
  $\mathcal{A}_\mu$ and trigonometric $\vee$-system structure.
- `Papers.«arxiv-2210.03111».isWellDistributedOn_or_isReducibleSubsystem`: dichotomy for
  $\mathcal{A} \cap U$ on any subspace $U = \langle \mathcal{A} \cap U \rangle$.
- `Papers.«arxiv-2210.03111».dualBilinForm_isSymm`,
  `Papers.«arxiv-2210.03111».dualBilinForm_nondegenerate`,
  `Papers.«arxiv-2210.03111».isEuclideanTrigVSystem_dualBilinForm`: Euclidean trigonometric
  $\vee$-system structure with respect to $\langle u, v \rangle = G_{\mathcal{A}, c}(u^\vee,
  v^\vee)$.

## Source correspondence

- `\label{decomposition of V.FF}`, `\eqref{V-decomposition.FF}`
  (`main.tex:596-630`)
- `\label{series in components of A.FF}`, `\label{seriesrelations. Components of A.FF}`
  (`main.tex:633-705`)
- `\label{orthogonal vectors in V decompos}`, `\label{restricted bilinear.non-deg}`
  (`main.tex:712-728`)
- `\label{ierrEucTri is Trig}`, `\eqref{GA on V_i}`, `\eqref{GA in A and A_i}`
  (`main.tex:734-793`)
- `\label{well-dis on 2-dim}` (`main.tex:826-887`)
- `\eqref{dual vector}`, `\eqref{new inner product}`, Proposition on dual bilinear form
  (`main.tex:975-1019`)

## Formalization notes

None in Subsection 4.1; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_03111

open scoped BigOperators

noncomputable section

section ExteriorHelpers

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def wedge2RightLinear (α : V) : V →ₗ[ℂ] ⋀[ℂ]^2 V where
  toFun := wedge2 α
  map_add' := wedge2_add_right α
  map_smul' c β := by simp only [RingHom.id_apply]; exact wedge2_smul_right α c β

/-- Finite-sum linearity of `wedge2` in its second argument. -/
theorem wedge2_sum_right {ι : Type*} (α : V) (s : Finset ι) (f : ι → V) :
    wedge2 α (∑ i ∈ s, f i) = ∑ i ∈ s, wedge2 α (f i) :=
  map_sum (wedge2RightLinear α) f s

/-- For a nonzero vector $\alpha \in V$, the exterior bivector $\alpha \wedge v \in
\bigwedge^2_{\mathbb{C}} V$ vanishes if and only if $v$ is a scalar multiple of $\alpha$. -/
theorem wedge2_eq_zero_iff {α v : V} (hα : α ≠ 0) :
    wedge2 α v = 0 ↔ ∃ μ : ℂ, v = μ • α := by
  constructor
  · intro hw
    have hli : LinearIndependent ℂ (![α] : Fin 1 → V) :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i; simpa using (smul_eq_zero.mp (by simpa using hg)).resolve_right hα
    have hmul : ExteriorAlgebra.ι ℂ v *
        (exteriorPower.ιMulti ℂ 1 ![α] : ExteriorAlgebra ℂ V) = 0 := by
      rw [← TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
        TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
      have hcons : (Fin.cons v ![α] : Fin 2 → V) = ![v, α] := by ext i; fin_cases i <;> rfl
      rw [hcons, ← wedge2_def, wedge2_swap, hw, neg_zero, ZeroMemClass.coe_zero]
    have hmem : v ∈ Submodule.span ℂ (Set.range (![α] : Fin 1 → V)) :=
      (TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hli v).mpr hmul
    have hrange : Set.range (![α] : Fin 1 → V) = {α} := by ext x; simp
    rw [hrange, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨μ, rfl⟩
    exact ⟨μ, rfl⟩
  · rintro ⟨μ, rfl⟩
    rw [wedge2_smul_right, wedge2_self, smul_zero]

/-- If $\gamma$ is collinear with $\alpha$, then $\alpha \wedge \gamma = 0$. -/
theorem wedge2_eq_zero_of_collinear {α γ : V} (hcol : IsCollinear γ α) :
    wedge2 α γ = 0 := by
  rcases (isCollinear_iff γ α).mp hcol with ⟨k, _, rfl⟩
  rw [wedge2_smul_right, wedge2_self, smul_zero]

private lemma sum_sdiff_collinearSet_eq_zero {M : Type*} [AddCommMonoid M]
    (A : Finset V) (α : V) (f : V → M)
    (hstr : ∀ β ∈ A, ¬IsCollinear β α → ∑ γ ∈ alphaString A α β, f γ = 0) :
    (by classical exact ∑ γ ∈ A \ collinearSet A α, f γ : M) = 0 := by
  classical
  let S := A \ collinearSet A α
  let strings := S.image (alphaString A α)
  have hdisj : (strings : Set (Finset V)).PairwiseDisjoint (fun Γ ↦ Γ) := by
    intro Γ₁ h₁ Γ₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨β₂, _, rfl⟩
    exact (alphaString_eq_or_disjoint A α β₁ β₂).resolve_left hne
  have hbiUnion : strings.biUnion (fun Γ ↦ Γ) = S := by
    ext γ
    simp only [strings, S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
      mem_collinearSet, not_and]
    constructor
    · rintro ⟨_, ⟨β, _, rfl⟩, hmem⟩
      rw [mem_alphaString] at hmem
      exact ⟨hmem.1, fun _ ↦ hmem.2.1⟩
    · rintro ⟨hγA, hγcol⟩
      refine ⟨alphaString A α γ, ⟨γ, ⟨hγA, hγcol⟩, rfl⟩, ?_⟩
      exact mem_alphaString.mpr ⟨hγA, hγcol hγA, InSameAlphaString.refl α γ⟩
  change ∑ γ ∈ S, f γ = 0
  rw [← hbiUnion, Finset.sum_biUnion hdisj]
  refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
  rcases Finset.mem_image.mp hΓ with ⟨β, hβS, rfl⟩
  rw [Finset.mem_sdiff, mem_collinearSet, not_and] at hβS
  exact hstr β hβS.1 (hβS.2 hβS.1)

end ExteriorHelpers

section SpectralDecomposition

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Every vector $\alpha \in \mathcal{A}$ of a Euclidean trigonometric $\vee$-system $(\mathcal{A},
c)$ with respect to a symmetric bilinear form $B$ is an eigenvector of the canonical operator
$M_{\mathcal{A}, c}$. -/
theorem canonicalOp_eigenvector {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) {α : V} (hα : α ∈ A) :
    ∃ μ : ℂ, canonicalOp B A c α = μ • α := by
  classical
  rw [isEuclideanTrigVSystem_iff] at hV
  refine (wedge2_eq_zero_iff (hV.1 α hα)).mp ?_
  change wedge2RightLinear α (canonicalOp B A c α) = 0
  rw [canonicalOp_apply, map_sum,
    ← Finset.sum_sdiff (s₁ := collinearSet A α) (fun γ hγ ↦ (mem_collinearSet.mp hγ).1)]
  have hcol0 : ∑ β ∈ collinearSet A α, wedge2RightLinear α ((c β * B β α) • β) = 0 :=
    Finset.sum_eq_zero fun β hβ ↦ by
      change wedge2 α ((c β * B β α) • β) = 0
      rw [wedge2_smul_right, wedge2_eq_zero_of_collinear (mem_collinearSet.mp hβ).2, smul_zero]
  have hsdiff : ∑ β ∈ A \ collinearSet A α, wedge2RightLinear α ((c β * B β α) • β) = 0 := by
    have hcongr : ∑ β ∈ A \ collinearSet A α, wedge2RightLinear α ((c β * B β α) • β) =
        ∑ β ∈ A \ collinearSet A α, c β • B α β • wedge2 α β :=
      Finset.sum_congr rfl fun β _ ↦ by
        change wedge2 α ((c β * B β α) • β) = c β • B α β • wedge2 α β
        rw [wedge2_smul_right, hB.eq β α, mul_smul]
    rw [hcongr]
    exact sum_sdiff_collinearSet_eq_zero A α (fun β ↦ c β • B α β • wedge2 α β) (hV.2 α hα)
  rw [hsdiff, hcol0, add_zero]

/-- Eigenvalue $\lambda_\alpha \in \mathbb{C}$ satisfying $M_{\mathcal{A}, c}(\alpha) =
\lambda_\alpha \alpha$ for an eigenvector $\alpha \in \mathcal{A}$ of $M_{\mathcal{A}, c}$. -/
def canonicalEigenvalue (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) (α : V) : ℂ :=
  collinearRatio α (canonicalOp B A c α)

theorem canonicalEigenvalue_def (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ)
    (α : V) :
    canonicalEigenvalue B A c α = collinearRatio α (canonicalOp B A c α) := by
  rfl

/-- Finite set of eigenvalues $\{\lambda_\alpha \mid \alpha \in \mathcal{A}\}$ of the canonical
operator $M_{\mathcal{A}, c}$ on $\mathcal{A}$. -/
def canonicalSpectrum (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) : Finset ℂ :=
  by classical exact A.image (canonicalEigenvalue B A c)

@[simp]
theorem mem_canonicalSpectrum {B : LinearMap.BilinForm ℂ V} {A : Finset V} {c : V → ℂ} {μ : ℂ} :
    μ ∈ canonicalSpectrum B A c ↔ ∃ α ∈ A, canonicalEigenvalue B A c α = μ := by
  classical simp [canonicalSpectrum]

/-- Explicit eigenvector equation $M_{\mathcal{A}, c}(\alpha) = \lambda_\alpha \alpha$ for every
$\alpha \in \mathcal{A}$ in a Euclidean trigonometric $\vee$-system. -/
theorem canonicalOp_apply_mem {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) {α : V} (hα : α ∈ A) :
    canonicalOp B A c α = canonicalEigenvalue B A c α • α := by
  rcases canonicalOp_eigenvector hB hV hα with ⟨μ, hμ⟩
  have hα0 : α ≠ 0 := ((isEuclideanTrigVSystem_iff B A c).mp hV).1 α hα
  rw [canonicalEigenvalue_def, collinearRatio_spec hα0 hμ, hμ]

/-- Every $\alpha \in \mathcal{A}$ belongs to the eigenspace of $M_{\mathcal{A}, c}$ corresponding
to `canonicalEigenvalue B A c α`. -/
theorem mem_eigenspace_canonicalEigenvalue {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) {α : V} (hα : α ∈ A) :
    α ∈ Module.End.eigenspace (canonicalOp B A c) (canonicalEigenvalue B A c α) := by
  rw [Module.End.mem_eigenspace_iff]
  exact canonicalOp_apply_mem hB hV hα

/-- If $\alpha \in \mathcal{A}$ belongs to the $\mu$-eigenspace of $M_{\mathcal{A}, c}$ and
$0 \notin \mathcal{A}$, then `canonicalEigenvalue B A c α = μ`. -/
theorem canonicalEigenvalue_eq_of_mem_eigenspace {B : LinearMap.BilinForm ℂ V}
    {A : Finset V} {c : V → ℂ} (h0 : ∀ α ∈ A, α ≠ 0) {α : V} {μ : ℂ} (hα : α ∈ A)
    (hmem : α ∈ Module.End.eigenspace (canonicalOp B A c) μ) :
    canonicalEigenvalue B A c α = μ := by
  rw [Module.End.mem_eigenspace_iff] at hmem
  exact collinearRatio_spec (h0 α hα) hmem

/-- Every $\mu \in \mathrm{canonicalSpectrum}$ is an eigenvalue of $M_{\mathcal{A}, c}$ (its
eigenspace is nontrivial). -/
theorem hasEigenvalue_of_mem_canonicalSpectrum {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c)
    {μ : ℂ} (hμ : μ ∈ canonicalSpectrum B A c) :
    Module.End.HasEigenvalue (canonicalOp B A c) μ := by
  rcases mem_canonicalSpectrum.mp hμ with ⟨α, hα, rfl⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := α) ?_
  rw [Module.End.hasEigenvector_iff]
  exact ⟨mem_eigenspace_canonicalEigenvalue hB hV hα,
    ((isEuclideanTrigVSystem_iff B A c).mp hV).1 α hα⟩

/-- When $\langle \mathcal{A} \rangle = V$, the eigenspaces of $M_{\mathcal{A}, c}$ indexed by
`canonicalSpectrum B A c` span $V$. -/
theorem iSup_canonicalOp_eigenspace_eq_top {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c)
    (hspan : Submodule.span ℂ (A : Set V) = ⊤) :
    (⨆ μ : canonicalSpectrum B A c, Module.End.eigenspace (canonicalOp B A c) μ.1) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  intro α hα
  have hαA : α ∈ A := hα
  let μ₀ : canonicalSpectrum B A c :=
    ⟨canonicalEigenvalue B A c α, mem_canonicalSpectrum.mpr ⟨α, hαA, rfl⟩⟩
  exact le_iSup (fun μ : canonicalSpectrum B A c ↦
    Module.End.eigenspace (canonicalOp B A c) μ.1) μ₀ (mem_eigenspace_canonicalEigenvalue hB hV hαA)

/-- Internal direct-sum decomposition $V = \bigoplus_{\mu \in \mathrm{Spec}} V_\mu$ of $V$ into
distinct-eigenvalue eigenspaces of $M_{\mathcal{A}, c}$ when $(\mathcal{A}, c)$ is a Euclidean
trigonometric $\vee$-system spanning $V$. -/
theorem directSum_isInternal_canonicalOp_eigenspace {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c)
    (hspan : Submodule.span ℂ (A : Set V) = ⊤) :
    DirectSum.IsInternal (fun μ : canonicalSpectrum B A c ↦
      Module.End.eigenspace (canonicalOp B A c) μ.1) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.eigenspaces_iSupIndep (canonicalOp B A c)).comp Subtype.coe_injective)
    (iSup_canonicalOp_eigenspace_eq_top hB hV hspan)

/-- Pairwise disjointness of the eigenspace subsystems $\mathcal{A}_\mu = \mathcal{A} \cap V_\mu$
for distinct eigenvalues $\mu \neq \nu$. -/
theorem disjoint_eigenspace_subsystems {B : LinearMap.BilinForm ℂ V}
    {A : Finset V} {c : V → ℂ} (h0 : ∀ α ∈ A, α ≠ 0) {μ ν : ℂ} (hμν : μ ≠ ν) :
    Disjoint (subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ))
      (subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) ν)) := by
  classical
  rw [Finset.disjoint_left]
  intro α h₁ h₂
  rw [mem_subsystemOfSubspace] at h₁ h₂
  have hdisj : Disjoint (Module.End.eigenspace (canonicalOp B A c) μ)
      (Module.End.eigenspace (canonicalOp B A c) ν) :=
    Module.End.disjoint_genEigenspace (canonicalOp B A c) hμν 1 1
  have hα0 : α = 0 := (Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨h₁.2, h₂.2⟩)
  exact h0 α h₁.1 hα0

/-- Decomposition $\mathcal{A} = \bigsqcup_{\mu \in \mathrm{Spec}} (\mathcal{A} \cap V_\mu)$ of a
Euclidean trigonometric $\vee$-system into pairwise disjoint eigenspace subsystems. -/
theorem biUnion_eigenspace_subsystem_eq {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) :
    (by classical exact (canonicalSpectrum B A c).biUnion fun μ ↦
      subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ)) = A := by
  classical
  ext α
  simp only [Finset.mem_biUnion, mem_subsystemOfSubspace]
  exact ⟨fun ⟨_, _, hα, _⟩ ↦ hα, fun hα ↦ ⟨canonicalEigenvalue B A c α,
    mem_canonicalSpectrum.mpr ⟨α, hα, rfl⟩, hα, mem_eigenspace_canonicalEigenvalue hB hV hα⟩⟩

/-! ### Strings in Components and Orthogonality of Eigenspaces -/

private lemma coeff_eq_zero_of_not_isCollinear {α β : V} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hcol : ¬IsCollinear β α) {a b : ℂ} (hab : a • α + b • β = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    have hβeq : β = (-b⁻¹ * a) • α := by
      calc β = b⁻¹ • (b • β) := (inv_smul_smul₀ hb0 β).symm
        _ = b⁻¹ • (-a • α) := by rw [eq_neg_of_add_eq_zero_right hab, neg_smul]
        _ = (-b⁻¹ * a) • α := by rw [smul_smul]; ring_nf
    by_cases ha0 : -b⁻¹ * a = 0
    · rw [ha0, zero_smul] at hβeq
      exact hβ hβeq
    · exact hcol ((isCollinear_iff β α).mpr ⟨-b⁻¹ * a, ha0, hβeq⟩)
  rw [hb, zero_smul, add_zero] at hab
  exact ⟨(smul_eq_zero.mp hab).resolve_right hα, hb⟩

/-- Every $\alpha$-string in a subspace subsystem $\mathcal{A} \cap W$ is automatically contained
in $W$. -/
theorem alphaString_subsystemOfSubspace_subset (A : Finset V) (W : Submodule ℂ V) (α s : V) :
    ∀ γ ∈ alphaString (subsystemOfSubspace A W) α s, γ ∈ W := by
  intro γ hγ
  exact (mem_subsystemOfSubspace.mp (mem_alphaString.mp hγ).1).2

/-- String dichotomy for a Euclidean trigonometric $\vee$-system: for $\alpha \in \mathcal{A} \cap
V_\mu$ and any $\beta$ in an $\alpha$-string $\Gamma_\alpha^s$ of $\mathcal{A}$, either
$\Gamma_\alpha^s \subseteq V_\mu$ or $\Gamma_\alpha^s \subseteq \{\beta, -\beta\}$. -/
theorem alphaString_subset_eigenspace_or_pair {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c)
    {α s β : V} {μ : ℂ} (hα : α ∈ A)
    (hαμ : α ∈ Module.End.eigenspace (canonicalOp B A c) μ)
    (hβ : β ∈ alphaString A α s) :
    (∀ γ ∈ alphaString A α s, γ ∈ Module.End.eigenspace (canonicalOp B A c) μ) ∨
      (∀ γ ∈ alphaString A α s, γ = β ∨ γ = -β) := by
  let Vμ := Module.End.eigenspace (canonicalOp B A c) μ
  by_cases hβμ : β ∈ Vμ
  · left
    intro γ hγ
    rcases (inSameAlphaString_iff α γ β).mp
        ((mem_alphaString.mp hγ).2.2.trans (mem_alphaString.mp hβ).2.2.symm) with ⟨m, h | h⟩
    · rw [eq_sub_of_add_eq h]; exact Vμ.sub_mem (zsmul_mem hαμ m) hβμ
    · rw [eq_add_of_sub_eq h]; exact Vμ.add_mem (zsmul_mem hαμ m) hβμ
  · right
    intro γ hγ
    have h0 := ((isEuclideanTrigVSystem_iff B A c).mp hV).1
    have hβA : β ∈ A := (mem_alphaString.mp hβ).1
    have hβcol : ¬IsCollinear β α := (mem_alphaString.mp hβ).2.1
    have hγA : γ ∈ A := (mem_alphaString.mp hγ).1
    let ν := canonicalEigenvalue B A c β
    let τ := canonicalEigenvalue B A c γ
    have hνμ : ν ≠ μ := fun h ↦ hβμ (by
      change β ∈ Module.End.eigenspace _ μ; rw [← h]
      exact mem_eigenspace_canonicalEigenvalue hB hV hβA)
    have hMα : canonicalOp B A c α = μ • α := Module.End.mem_eigenspace_iff.mp hαμ
    have hMβ : canonicalOp B A c β = ν • β := canonicalOp_apply_mem hB hV hβA
    have hMγ : canonicalOp B A c γ = τ • γ := canonicalOp_apply_mem hB hV hγA
    have hex : ∃ (m : ℤ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ γ = (m : ℂ) • α + ε • β := by
      rcases (inSameAlphaString_iff α γ β).mp
          ((mem_alphaString.mp hγ).2.2.trans (mem_alphaString.mp hβ).2.2.symm) with ⟨m, h | h⟩
      · exact ⟨m, -1, Or.inr rfl, by
          rw [eq_sub_of_add_eq h, Int.cast_smul_eq_zsmul, neg_one_smul, sub_eq_add_neg]⟩
      · exact ⟨m, 1, Or.inl rfl, by rw [eq_add_of_sub_eq h, Int.cast_smul_eq_zsmul, one_smul]⟩
    rcases hex with ⟨m, ε, hε, hγeq⟩
    have hlin : ((τ - μ) * (m : ℂ)) • α + ((τ - ν) * ε) • β = 0 := by
      have h1 : τ • ((m : ℂ) • α + ε • β) = (m : ℂ) • (μ • α) + ε • (ν • β) := by
        calc τ • ((m : ℂ) • α + ε • β) = τ • γ := by rw [← hγeq]
          _ = canonicalOp B A c γ := hMγ.symm
          _ = (m : ℂ) • (μ • α) + ε • (ν • β) := by
            rw [hγeq, map_add, map_smul, map_smul, hMα, hMβ]
      calc ((τ - μ) * (m : ℂ)) • α + ((τ - ν) * ε) • β
          = τ • ((m : ℂ) • α + ε • β) - ((m : ℂ) • (μ • α) + ε • (ν • β)) := by module
        _ = 0 := sub_eq_zero.mpr h1
    have hcoeff := coeff_eq_zero_of_not_isCollinear (h0 α hα) (h0 β hβA) hβcol hlin
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hτν : τ = ν := sub_eq_zero.mp ((mul_eq_zero.mp hcoeff.2).resolve_right hε0)
    have hm0 : (m : ℂ) = 0 :=
      (mul_eq_zero.mp hcoeff.1).resolve_left (sub_ne_zero.mpr (hτν ▸ hνμ))
    rw [hγeq, hm0, zero_smul, zero_add]
    exact hε.elim (fun h ↦ Or.inl (h ▸ one_smul ℂ β)) (fun h ↦ Or.inr (h ▸ neg_one_smul ℂ β))

/-- For any subspace $W \subseteq V$ and $\alpha, \beta \in \mathcal{A} \cap W$, the $\alpha$-string
through $\beta$ in $\mathcal{A}$ coincides with the $\alpha$-string through $\beta$ in $\mathcal{A}
\cap W$. -/
theorem alphaString_subsystemOfSubspace_eq {A : Finset V} {W : Submodule ℂ V} {α β : V}
    (hα : α ∈ subsystemOfSubspace A W) (hβ : β ∈ subsystemOfSubspace A W) :
    alphaString A α β = alphaString (subsystemOfSubspace A W) α β := by
  have hαW : α ∈ W := (mem_subsystemOfSubspace.mp hα).2
  have hβW : β ∈ W := (mem_subsystemOfSubspace.mp hβ).2
  ext γ
  simp only [mem_alphaString, mem_subsystemOfSubspace]
  refine ⟨fun ⟨hγA, hcol, hrel⟩ ↦ ⟨⟨hγA, ?_⟩, hcol, hrel⟩,
    fun ⟨⟨hγA, _⟩, hcol, hrel⟩ ↦ ⟨hγA, hcol, hrel⟩⟩
  rcases (inSameAlphaString_iff α γ β).mp hrel with ⟨m, hsum | hdiff⟩
  · rw [eq_sub_of_add_eq hsum]
    exact W.sub_mem (zsmul_mem hαW m) hβW
  · rw [eq_add_of_sub_eq hdiff]
    exact W.add_mem (zsmul_mem hαW m) hβW

/-- Equality of $\alpha$-strings ${^{\mathcal{A}}\Gamma_\alpha^s} =
{^{\mathcal{A}_\mu}\Gamma_\alpha^t}$ containing $\beta$ when both $\alpha$ and $\beta$ lie in the
eigenspace component $\mathcal{A}_\mu = \mathcal{A} \cap V_\mu$. -/
theorem alphaString_eigenspace_subsystem_eq {B : LinearMap.BilinForm ℂ V}
    {A : Finset V} {c : V → ℂ} {μ : ℂ} {α β : V}
    (hα : α ∈ subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ))
    (hβ : β ∈ subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ)) :
    alphaString A α β =
      alphaString (subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ)) α β :=
  alphaString_subsystemOfSubspace_eq hα hβ

/-- Every subspace subsystem $\mathcal{A} \cap W$ of a Euclidean trigonometric $\vee$-system
$(\mathcal{A}, c)$ is again a Euclidean trigonometric $\vee$-system with respect to $B$. -/
theorem IsEuclideanTrigVSystem.subsystemOfSubspace {B : LinearMap.BilinForm ℂ V}
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) (W : Submodule ℂ V) :
    IsEuclideanTrigVSystem B (subsystemOfSubspace A W) c := by
  rw [isEuclideanTrigVSystem_iff] at hV ⊢
  refine ⟨fun α hα ↦ hV.1 α (mem_subsystemOfSubspace.mp hα).1, fun α hα β hβ hcol ↦ ?_⟩
  rw [← alphaString_subsystemOfSubspace_eq hα hβ]
  exact hV.2 α (mem_subsystemOfSubspace.mp hα).1 β (mem_subsystemOfSubspace.mp hβ).1 hcol

/-- Eigenspaces of the canonical operator $M_{\mathcal{A}, c}$ corresponding to distinct
eigenvalues are orthogonal with respect to a symmetric bilinear form $B$. -/
theorem canonicalOp_eigenspace_orthogonal {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    (A : Finset V) (c : V → ℂ) {μ ν : ℂ} (hμν : μ ≠ ν) {u v : V}
    (hu : u ∈ Module.End.eigenspace (canonicalOp B A c) μ)
    (hv : v ∈ Module.End.eigenspace (canonicalOp B A c) ν) :
    B u v = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hu hv
  have h1 : μ * B u v = B (canonicalOp B A c u) v := by rw [hu, LinearMap.BilinForm.smul_left]
  have h2 : B (canonicalOp B A c u) v = ν * B u v := by
    rw [canonicalOp_symm hB A c u v, hv, LinearMap.BilinForm.smul_right]
  have hsub : (μ - ν) * B u v = 0 := by linear_combination h1.trans h2
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμν)

/-- The restriction of a symmetric non-degenerate bilinear form $B$ to any eigenspace $V_\mu$ of
$M_{\mathcal{A}, c}$ is non-degenerate when $(\mathcal{A}, c)$ is a Euclidean trigonometric
$\vee$-system spanning $V$. -/
theorem nondegenerate_restrict_canonicalOp_eigenspace {B : LinearMap.BilinForm ℂ V}
    (hB : B.IsSymm) (hB_nondeg : B.Nondegenerate) {A : Finset V} {c : V → ℂ}
    (hV : IsEuclideanTrigVSystem B A c) (hspan : Submodule.span ℂ (A : Set V) = ⊤) (μ : ℂ) :
    (B.restrict (Module.End.eigenspace (canonicalOp B A c) μ)).Nondegenerate := by
  let Vμ := Module.End.eigenspace (canonicalOp B A c) μ
  have hleft : ∀ x : Vμ, (∀ y : Vμ, B.restrict Vμ x y = 0) → x = 0 := by
    rintro ⟨v, hv⟩ hv0
    ext
    change v = 0
    refine hB_nondeg.1 v fun w ↦ ?_
    have hker : ⊤ ≤ LinearMap.ker (B v) := by
      rw [← hspan, Submodule.span_le]
      intro α hα
      have hαA : α ∈ A := hα
      change B v α = 0
      let ν := canonicalEigenvalue B A c α
      have hαν : α ∈ Module.End.eigenspace (canonicalOp B A c) ν :=
        mem_eigenspace_canonicalEigenvalue hB hV hαA
      by_cases hμν : μ = ν
      · exact hv0 ⟨α, by change α ∈ Module.End.eigenspace _ μ; rwa [hμν]⟩
      · exact canonicalOp_eigenspace_orthogonal hB A c hμν hv hαν
    exact hker Submodule.mem_top
  refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
  simpa [LinearMap.BilinForm.restrict_apply, hB.eq y.1 x.1] using hy x

/-! ### Relation Between Euclidean Trigonometric V-Systems and Trigonometric V-Systems -/

/-- On the $\mu$-eigenspace $V_\mu$ of $M_{\mathcal{A}, c}$, the canonical form satisfies
$G_{\mathcal{A}, c}(u, v) = \mu B(u, v)$ for all $u \in V_\mu$ and $v \in V$. -/
theorem canonicalForm_eq_smul_on_eigenspace (B : LinearMap.BilinForm ℂ V) (A : Finset V)
    (c : V → ℂ) {μ : ℂ} {u : V} (hu : u ∈ Module.End.eigenspace (canonicalOp B A c) μ) (v : V) :
    canonicalForm B A c u v = μ * B u v := by
  rw [canonicalForm_eq_bilin_canonicalOp, Module.End.mem_eigenspace_iff.mp hu,
    LinearMap.BilinForm.smul_left]

/-- For a Euclidean trigonometric $\vee$-system with symmetric $B$, the canonical form of the
eigenspace subsystem $\mathcal{A}_\mu = \mathcal{A} \cap V_\mu$ agrees with $G_{\mathcal{A}, c}$
whenever the first argument lies in $V_\mu$. -/
theorem canonicalForm_eigenspace_subsystem_eq {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) {μ : ℂ} {u : V}
    (hu : u ∈ Module.End.eigenspace (canonicalOp B A c) μ) (v : V) :
    canonicalForm B (subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ)) c u v =
      canonicalForm B A c u v := by
  classical
  let Vμ := Module.End.eigenspace (canonicalOp B A c) μ
  rw [canonicalForm_apply, canonicalForm_apply,
    ← Finset.sum_sdiff (s₁ := subsystemOfSubspace A Vμ)
      (fun α hα ↦ (mem_subsystemOfSubspace.mp hα).1)]
  have hsdiff : ∑ α ∈ A \ subsystemOfSubspace A Vμ, c α * B α u * B α v = 0 :=
    Finset.sum_eq_zero fun α hα ↦ by
      rw [Finset.mem_sdiff, mem_subsystemOfSubspace, not_and] at hα
      let ν := canonicalEigenvalue B A c α
      have hαν : α ∈ Module.End.eigenspace (canonicalOp B A c) ν :=
        mem_eigenspace_canonicalEigenvalue hB hV hα.1
      have hνμ : ν ≠ μ := fun h ↦ hα.2 hα.1 (by change α ∈ Module.End.eigenspace _ μ; rwa [← h])
      rw [canonicalOp_eigenspace_orthogonal hB A c hνμ hαν hu, mul_zero, zero_mul]
  rw [hsdiff, zero_add]

/-- Every eigenspace subsystem $\mathcal{A}_\mu = \mathcal{A} \cap V_\mu$ of a Euclidean
trigonometric $\vee$-system $(\mathcal{A}, c)$ is well-distributed in $V_\mu$ with proportionality
constant $\mu$. -/
theorem isWellDistributedOn_eigenspace_subsystem {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) (μ : ℂ) :
    IsWellDistributedOn B
      (subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ)) c
      (Module.End.eigenspace (canonicalOp B A c) μ) := by
  rw [isWellDistributedOn_iff]
  refine ⟨μ, fun u hu v _ ↦ ?_⟩
  rw [canonicalForm_eigenspace_subsystem_eq hB hV hu v,
    canonicalForm_eq_smul_on_eigenspace B A c hu v]

/-- For any eigenvalue $\mu \in \mathrm{canonicalSpectrum}$, the restriction of
$G_{\mathcal{A}_\mu, c}$ to $V_\mu$ is non-degenerate if and only if it is non-zero (and both are
equivalent to $\mu \neq 0$). -/
theorem canonicalForm_restrict_eigenspace_nondegenerate_iff {B : LinearMap.BilinForm ℂ V}
    (hB : B.IsSymm) (hB_nondeg : B.Nondegenerate) {A : Finset V} {c : V → ℂ}
    (hV : IsEuclideanTrigVSystem B A c) (hspan : Submodule.span ℂ (A : Set V) = ⊤)
    {μ : ℂ} (hμ : μ ∈ canonicalSpectrum B A c) :
    ((canonicalForm B (subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ)) c
        ).restrict (Module.End.eigenspace (canonicalOp B A c) μ)).Nondegenerate ↔
      (canonicalForm B (subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ)) c
        ).restrict (Module.End.eigenspace (canonicalOp B A c) μ) ≠ 0 := by
  let Vμ := Module.End.eigenspace (canonicalOp B A c) μ
  let Aμ := subsystemOfSubspace A Vμ
  have hBμ := nondegenerate_restrict_canonicalOp_eigenspace hB hB_nondeg hV hspan μ
  have hrel : (canonicalForm B Aμ c).restrict Vμ = μ • B.restrict Vμ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    change canonicalForm B Aμ c u v = μ * B u v
    rw [canonicalForm_eigenspace_subsystem_eq hB hV hu v,
      canonicalForm_eq_smul_on_eigenspace B A c hu v]
  rcases mem_canonicalSpectrum.mp hμ with ⟨α, hα, rfl⟩
  let μ₀ := canonicalEigenvalue B A c α
  have hαVμ : α ∈ Vμ := mem_eigenspace_canonicalEigenvalue hB hV hα
  have hα0 : (⟨α, hαVμ⟩ : Vμ) ≠ 0 := fun h0 ↦
    ((isEuclideanTrigVSystem_iff B A c).mp hV).1 α hα (congrArg Subtype.val h0)
  rw [hrel]
  constructor
  · intro hnd hzero
    refine hα0 (hnd.1 ⟨α, hαVμ⟩ fun y ↦ ?_)
    rw [hzero, LinearMap.BilinForm.zero_apply]
  · intro hne
    have hμ0 : μ₀ ≠ 0 := fun h0 ↦ hne (by change μ₀ • B.restrict Vμ = 0; rw [h0, zero_smul])
    exact ⟨fun x hx ↦ hBμ.1 x fun y ↦ (mul_eq_zero.mp (hx y)).resolve_left hμ0,
      fun y hy ↦ hBμ.2 y fun x ↦ (mul_eq_zero.mp (hy x)).resolve_left hμ0⟩

/-- Every eigenspace subsystem $\mathcal{A}_\mu = \mathcal{A} \cap V_\mu$ of a Euclidean
trigonometric $\vee$-system $(\mathcal{A}, c)$ is a trigonometric $\vee$-system. -/
theorem isTrigVSystem_eigenspace_subsystem {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) (μ : ℂ) :
    IsTrigVSystem B (subsystemOfSubspace A (Module.End.eigenspace (canonicalOp B A c) μ)) c := by
  let Vμ := Module.End.eigenspace (canonicalOp B A c) μ
  let Aμ := subsystemOfSubspace A Vμ
  have hVAμ := (isEuclideanTrigVSystem_iff B Aμ c).mp (hV.subsystemOfSubspace Vμ)
  rw [isTrigVSystem_iff]
  refine ⟨hVAμ.1, fun α hα β hβ hcol ↦ ?_⟩
  have hαVμ : α ∈ Vμ := (mem_subsystemOfSubspace.mp hα).2
  have hcongr : ∑ γ ∈ alphaString Aμ α β, c γ • canonicalForm B Aμ c α γ • wedge2 α γ =
      μ • ∑ γ ∈ alphaString Aμ α β, c γ • B α γ • wedge2 α γ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [canonicalForm_eigenspace_subsystem_eq hB hV hαVμ γ,
      canonicalForm_eq_smul_on_eigenspace B A c hαVμ γ, mul_smul, smul_comm (c γ) μ]
  rw [hcongr, hVAμ.2 α hα β hβ hcol, smul_zero]

/-- Every Euclidean trigonometric $\vee$-system $(\mathcal{A}, c)$ with respect to a symmetric
bilinear form $B$ is a trigonometric $\vee$-system. -/
theorem isTrigVSystem_of_isEuclideanTrigVSystem {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c) :
    IsTrigVSystem B A c := by
  rcases (isEuclideanTrigVSystem_iff B A c).mp hV with ⟨h0, hstr⟩
  rw [isTrigVSystem_iff]
  refine ⟨h0, fun α hα β hβ hcol ↦ ?_⟩
  let μ := canonicalEigenvalue B A c α
  have hαVμ : α ∈ Module.End.eigenspace (canonicalOp B A c) μ :=
    mem_eigenspace_canonicalEigenvalue hB hV hα
  have hcongr : ∑ γ ∈ alphaString A α β, c γ • canonicalForm B A c α γ • wedge2 α γ =
      μ • ∑ γ ∈ alphaString A α β, c γ • B α γ • wedge2 α γ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [canonicalForm_eq_smul_on_eigenspace B A c hαVμ γ, mul_smul, smul_comm (c γ) μ]
  rw [hcongr, hstr α hα β hβ hcol, smul_zero]

/-! ### Subspace Dichotomy and Trigonometric Duality -/

/-- For any Euclidean trigonometric $\vee$-system $(\mathcal{A}, c)$ with symmetric $B$ and any
linear subspace $U \subseteq V$ satisfying $\langle \mathcal{A} \cap U \rangle = U$, the subsystem
$\mathcal{A} \cap U$ is either well-distributed in $U$ or reducible. -/
theorem isWellDistributedOn_or_isReducibleSubsystem {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c)
    (U : Submodule ℂ V) (hU : Submodule.span ℂ (subsystemOfSubspace A U : Set V) = U) :
    IsWellDistributedOn B (subsystemOfSubspace A U) c U ∨
      IsReducibleSubsystem A (subsystemOfSubspace A U) := by
  classical
  let BU := subsystemOfSubspace A U
  have hVBU : IsEuclideanTrigVSystem B BU c := hV.subsystemOfSubspace U
  let MU := canonicalOp B BU c
  let SpecU := canonicalSpectrum B BU c
  by_cases hcard : SpecU.card ≤ 1
  · left
    rw [isWellDistributedOn_iff]
    rcases SpecU.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, fun u hu v _ ↦ ?_⟩
      have hBU_empty : subsystemOfSubspace A U = ∅ := by
        ext α
        simp only [Finset.notMem_empty, iff_false]
        intro hα
        have hmem : canonicalEigenvalue B BU c α ∈ SpecU :=
          mem_canonicalSpectrum.mpr ⟨α, hα, rfl⟩
        exact Finset.notMem_empty _ (hemp ▸ hmem)
      have hU_bot : U = ⊥ := by rw [← hU, hBU_empty, Finset.coe_empty, Submodule.span_empty]
      rw [hU_bot, Submodule.mem_bot] at hu
      rw [hu, map_zero, LinearMap.zero_apply, zero_mul]
    · rcases Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne)) with ⟨μ, hSpecμ⟩
      have hU_le : U ≤ Module.End.eigenspace MU μ := by
        rw [← hU, Submodule.span_le]
        intro α hα
        have hαBU : α ∈ BU := hα
        have hμ_mem : canonicalEigenvalue B BU c α = μ := Finset.mem_singleton.mp
          (hSpecμ ▸ mem_canonicalSpectrum.mpr ⟨α, hαBU, rfl⟩)
        simpa [MU, hμ_mem] using mem_eigenspace_canonicalEigenvalue hB hVBU hαBU
      exact ⟨μ, fun u hu v _ ↦ canonicalForm_eq_smul_on_eigenspace B BU c (hU_le hu) v⟩
  · right
    rcases Finset.one_lt_card.mp (Nat.lt_of_not_ge hcard) with ⟨μ₁, hμ₁, μ₂, hμ₂, hμ₁₂⟩
    let W₁ : Submodule ℂ V := Module.End.eigenspace MU μ₁ ⊓ U
    let W₂ : Submodule ℂ V := (SpecU.erase μ₁).sup (Module.End.eigenspace MU) ⊓ U
    let B₁ := subsystemOfSubspace A W₁
    let B₂ := subsystemOfSubspace A W₂
    rw [isReducibleSubsystem_iff]
    refine ⟨B₁, B₂, isSubsystem_subsystemOfSubspace A W₁, isSubsystem_subsystemOfSubspace A W₂,
      ?_, ?_, ?_, ?_⟩
    · rcases mem_canonicalSpectrum.mp hμ₁ with ⟨α₁, hα₁, rfl⟩
      exact ⟨α₁, mem_subsystemOfSubspace.mpr ⟨(mem_subsystemOfSubspace.mp hα₁).1,
        mem_eigenspace_canonicalEigenvalue hB hVBU hα₁, (mem_subsystemOfSubspace.mp hα₁).2⟩⟩
    · rcases mem_canonicalSpectrum.mp hμ₂ with ⟨α₂, hα₂, rfl⟩
      exact ⟨α₂, mem_subsystemOfSubspace.mpr ⟨(mem_subsystemOfSubspace.mp hα₂).1,
        Finset.le_sup (f := Module.End.eigenspace MU) (Finset.mem_erase.mpr ⟨hμ₁₂.symm, hμ₂⟩)
          (mem_eigenspace_canonicalEigenvalue hB hVBU hα₂),
        (mem_subsystemOfSubspace.mp hα₂).2⟩⟩
    · rw [Finset.disjoint_left]
      intro α h₁ h₂
      rw [mem_subsystemOfSubspace] at h₁ h₂
      have hdisj : Disjoint (Module.End.eigenspace MU μ₁)
          ((SpecU.erase μ₁).sup (Module.End.eigenspace MU)) :=
        (Finset.supIndep_iff_disjoint_erase.mp
          (iSupIndep_iff_supIndep.mp (Module.End.eigenspaces_iSupIndep MU) SpecU)) μ₁ hμ₁
      exact ((isEuclideanTrigVSystem_iff B A c).mp hV).1 α h₁.1
        ((Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨h₁.2.1, h₂.2.1⟩))
    · ext α
      simp only [B₁, B₂, Finset.mem_union, mem_subsystemOfSubspace]
      refine ⟨fun ⟨hαA, hαU⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hαA, hW⟩ ↦ ⟨hαA, hW.2⟩)
        (fun ⟨hαA, hW⟩ ↦ ⟨hαA, hW.2⟩)⟩
      have hαBU : α ∈ BU := mem_subsystemOfSubspace.mpr ⟨hαA, hαU⟩
      let μ := canonicalEigenvalue B BU c α
      have hμSpec : μ ∈ SpecU := mem_canonicalSpectrum.mpr ⟨α, hαBU, rfl⟩
      have hαeig : α ∈ Module.End.eigenspace MU μ :=
        mem_eigenspace_canonicalEigenvalue hB hVBU hαBU
      by_cases h : μ = μ₁
      · exact Or.inl ⟨hαA, ⟨by change α ∈ Module.End.eigenspace MU μ₁; rwa [← h], hαU⟩⟩
      · exact Or.inr ⟨hαA, ⟨Finset.le_sup (f := Module.End.eigenspace MU)
          (Finset.mem_erase.mpr ⟨h, hμSpec⟩) hαeig, hαU⟩⟩

private lemma canonicalOp_injective {B : LinearMap.BilinForm ℂ V} {A : Finset V} {c : V → ℂ}
    (hG : (canonicalForm B A c).Nondegenerate) :
    Function.Injective (canonicalOp B A c) := fun x y hxy ↦
  sub_eq_zero.mp <| hG.1 (x - y) fun z ↦ by
    rw [canonicalForm_eq_bilin_canonicalOp, map_sub, hxy, sub_self, map_zero, LinearMap.zero_apply]

end SpectralDecomposition

section TrigonometricDuality

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Symmetry of the dual bilinear form $\langle u, v \rangle = G_{\mathcal{A}, c}(u^\vee,
v^\vee)$. -/
theorem dualBilinForm_isSymm (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ)
    (hG : (canonicalForm B A c).Nondegenerate) :
    (dualBilinForm B A c hG).IsSymm :=
  ⟨fun u v ↦ by
    simpa only [dualBilinForm_apply] using (canonicalForm_isSymm B A c).eq _ _⟩

/-- The canonical operator $M_{\mathcal{A}, c}$ is left-inverse to $u \mapsto u^\vee$ when $B$ and
$G_{\mathcal{A}, c}$ are non-degenerate: $M_{\mathcal{A}, c}(u^\vee) = u$. -/
theorem canonicalOp_dualVec {B : LinearMap.BilinForm ℂ V} (hB_nondeg : B.Nondegenerate)
    (A : Finset V) (c : V → ℂ) (hG : (canonicalForm B A c).Nondegenerate) (u : V) :
    canonicalOp B A c (dualVec B A c hG u) = u :=
  sub_eq_zero.mp <| hB_nondeg.1 (canonicalOp B A c (dualVec B A c hG u) - u) fun x ↦ by
    rw [map_sub, LinearMap.sub_apply, ← canonicalForm_eq_bilin_canonicalOp,
      canonicalForm_dualVec_left, sub_self]

/-- Identity $\langle u, v \rangle = B(u^\vee, v)$ relating the dual bilinear form to $B$ when $B$
is symmetric. -/
theorem dualBilinForm_eq_bilin_dualVec_left {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    (A : Finset V) (c : V → ℂ) (hG : (canonicalForm B A c).Nondegenerate) (u v : V) :
    dualBilinForm B A c hG u v = B (dualVec B A c hG u) v := by
  rw [dualBilinForm_apply, (canonicalForm_isSymm B A c).eq,
    canonicalForm_dualVec_left, hB.eq v (dualVec B A c hG u)]

/-- For any eigenvector $u \in V_\mu$ of $M_{\mathcal{A}, c}$ under non-degenerate
$G_{\mathcal{A}, c}$, if $u \neq 0$ then $\mu \neq 0$, and $u^\vee = \mu^{-1} u$. -/
theorem dualVec_eq_inv_smul_of_mem_eigenspace (B : LinearMap.BilinForm ℂ V)
    (A : Finset V) (c : V → ℂ) (hG : (canonicalForm B A c).Nondegenerate) {u : V} {μ : ℂ}
    (hu : u ∈ Module.End.eigenspace (canonicalOp B A c) μ) :
    dualVec B A c hG u = μ⁻¹ • u := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hμ0 : μ ≠ 0 := fun h0 ↦ hu0 <| hG.1 u fun x ↦ by
      have hMu : canonicalOp B A c u = 0 := by
        simpa [h0] using Module.End.mem_eigenspace_iff.mp hu
      rw [canonicalForm_eq_bilin_canonicalOp, hMu, map_zero, LinearMap.zero_apply]
    refine sub_eq_zero.mp (hG.1 (dualVec B A c hG u - μ⁻¹ • u) fun x ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, canonicalForm_dualVec_left, LinearMap.BilinForm.smul_left,
      canonicalForm_eq_bilin_canonicalOp, Module.End.mem_eigenspace_iff.mp hu,
      LinearMap.BilinForm.smul_left, inv_mul_cancel_left₀ hμ0, sub_self]

/-- Non-degeneracy of the dual bilinear form $\langle u, v \rangle = G_{\mathcal{A}, c}(u^\vee,
v^\vee)$ when $B$ and $G_{\mathcal{A}, c}$ are non-degenerate. -/
theorem dualBilinForm_nondegenerate {B : LinearMap.BilinForm ℂ V} (hB_nondeg : B.Nondegenerate)
    (A : Finset V) (c : V → ℂ) (hG : (canonicalForm B A c).Nondegenerate) :
    (dualBilinForm B A c hG).Nondegenerate := by
  have hM_inj := canonicalOp_injective hG
  have hleft : ∀ u : V, (∀ v : V, dualBilinForm B A c hG u v = 0) → u = 0 := fun u hu ↦ by
    have hdu : dualVec B A c hG u = 0 := hG.1 (dualVec B A c hG u) fun y ↦ by
      have hMy : dualVec B A c hG (canonicalOp B A c y) = y :=
        hM_inj (canonicalOp_dualVec hB_nondeg A c hG (canonicalOp B A c y))
      rw [← hMy, ← dualBilinForm_apply]
      exact hu (canonicalOp B A c y)
    calc u = canonicalOp B A c (dualVec B A c hG u) := (canonicalOp_dualVec hB_nondeg A c hG u).symm
      _ = 0 := by rw [hdu, map_zero]
  refine ⟨hleft, fun v hv ↦ hleft v fun u ↦ ?_⟩
  rw [(dualBilinForm_isSymm B A c hG).eq v u]; exact hv u

/-- Every trigonometric $\vee$-system $(\mathcal{A}, c)$ with symmetric non-degenerate $B$ and
non-degenerate canonical form $G_{\mathcal{A}, c}$ is a Euclidean trigonometric $\vee$-system with
respect to the dual bilinear form $\langle u, v \rangle = G_{\mathcal{A}, c}(u^\vee, v^\vee)$. -/
theorem isEuclideanTrigVSystem_dualBilinForm {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) {A : Finset V} {c : V → ℂ}
    (hG : (canonicalForm B A c).Nondegenerate) (hTrig : IsTrigVSystem B A c) :
    IsEuclideanTrigVSystem (dualBilinForm B A c hG) A c := by
  have hM_inj := canonicalOp_injective hG
  have hVG : IsEuclideanTrigVSystem (canonicalForm B A c) A c := by
    rwa [isEuclideanTrigVSystem_iff, ← isTrigVSystem_iff]
  rw [isTrigVSystem_iff] at hTrig
  rw [isEuclideanTrigVSystem_iff]
  refine ⟨hTrig.1, fun α hα β hβ hcol ↦ ?_⟩
  rcases canonicalOp_eigenvector (canonicalForm_isSymm B A c) hVG hα with ⟨ν, hν⟩
  have hM2 : canonicalOp (canonicalForm B A c) A c α =
      canonicalOp B A c (canonicalOp B A c α) := by
    rw [canonicalOp_apply, canonicalOp_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [(canonicalForm_isSymm B A c).eq γ α, canonicalForm_eq_bilin_canonicalOp,
      hB.eq (canonicalOp B A c α) γ]
  rw [hM2] at hν
  have hν0 : ν ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hν
    have hMα0 : canonicalOp B A c α = 0 := hM_inj (by rw [hν, map_zero])
    exact hTrig.1 α hα (hM_inj (by rw [hMα0, map_zero]))
  have hdα : dualVec B A c hG α = ν⁻¹ • canonicalOp B A c α :=
    hM_inj (by rw [canonicalOp_dualVec hB_nondeg A c hG α, map_smul, hν, inv_smul_smul₀ hν0])
  have hcongr : ∑ γ ∈ alphaString A α β, c γ • dualBilinForm B A c hG α γ • wedge2 α γ =
      ν⁻¹ • ∑ γ ∈ alphaString A α β, c γ • canonicalForm B A c α γ • wedge2 α γ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [dualBilinForm_eq_bilin_dualVec_left hB A c hG α γ, hdα,
      LinearMap.BilinForm.smul_left, ← canonicalForm_eq_bilin_canonicalOp, mul_smul,
      smul_comm (c γ) ν⁻¹]
  rw [hcongr, hTrig.2 α hα β hβ hcol, smul_zero]

end TrigonometricDuality

end

end Papers.arxiv_2210_03111
