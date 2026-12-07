module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Wei, Anna Zhao, "A Non-iterative
   Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation", arXiv:2203.10477v2,
   https://arxiv.org/abs/2203.10477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10477.Defs
import PaperLib.Analysis.PDE.Wave1D.Cone
import PaperLib.Analysis.PDE.Wave1D.Reflection

/-!
# Neumann Overlapping Domain Decomposition Theorem (`arXiv:2203.10477v2`)

This module formalizes the consistency, overlap agreement, global gluing reconstruction, and
uniqueness equivalence of overlapping Neumann domain decomposition for the one-dimensional wave
initial-boundary value problem from Section 2.2 of Fei Wei and Anna Zhao, *A Non-iterative
Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation*, `arXiv:2203.10477v2`.

Both the two-subdomain system (`OverlapPartition2`) and the general $N$-subdomain chain system
(`OverlapChain n`, $N = n + 1$) are proved on finite time horizons `[0, T]` (`0 ≤ T`) and on the
semi-infinite time horizon `[0, +∞)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_10477.IsTrueSolutionOn.subdomain1DecompSolOn`,
  `Papers.arxiv_2203_10477.IsTrueSolutionOn.subdomain2DecompSolOn`,
  `Papers.arxiv_2203_10477.IsTrueSolution.subdomain1DecompSol`,
  `Papers.arxiv_2203_10477.IsTrueSolution.subdomain2DecompSol`,
  `Papers.arxiv_2203_10477.IsTrueSolutionOn.chainDecompSolOn`,
  `Papers.arxiv_2203_10477.IsTrueSolution.chainDecompSol`:
  consistency of Neumann domain decomposition (restricting any global true solution yields coupled
  subdomain solutions).
* `Papers.arxiv_2203_10477.eqOn_overlap_of_subdomainDecompSolOn_Icc`,
  `Papers.arxiv_2203_10477.eqOn_overlap_of_subdomainDecompSol`,
  `Papers.arxiv_2203_10477.OverlapChain.eqOn_overlap_of_isChainDecompSolOn_Icc`,
  `Papers.arxiv_2203_10477.OverlapChain.eqOn_overlap_of_isChainDecompSol`:
  pointwise equality of Neumann-coupled subdomain solutions on every adjacent overlap region via
  energy uniqueness with homogeneous Neumann boundary conditions at both overlap endpoints.
* `Papers.arxiv_2203_10477.isTrueSolutionOn_glue_of_subdomainDecompSolOn_Icc`,
  `Papers.arxiv_2203_10477.isTrueSolution_glue_of_subdomainDecompSol`,
  `Papers.arxiv_2203_10477.OverlapChain.isTrueSolutionOn_glueChain_of_isChainDecompSolOn_Icc`,
  `Papers.arxiv_2203_10477.OverlapChain.isTrueSolution_glueChain_of_isChainDecompSol`:
  existence of a global $C^2$ true solution glued from any Neumann-coupled subdomain solution
  family, without assuming a global solution in advance.
* `Papers.arxiv_2203_10477.decomposition_theorem_two_Icc`,
  `Papers.arxiv_2203_10477.decomposition_theorem_two`,
  `Papers.arxiv_2203_10477.decomposition_theorem_two_of_correspondingWaveforms`,
  `Papers.arxiv_2203_10477.decomposition_theorem_chain_Icc`,
  `Papers.arxiv_2203_10477.decomposition_theorem_chain`:
  the Decomposition Theorem (, `main.tex:317-343`) for $N = 2$ and general
  $N = n + 1$ overlapping subdomains on `[0, T]` and `[0, +∞)`.
* `Papers.arxiv_2203_10477.decomposition_nonvacuous_witness`,
  `Papers.arxiv_2203_10477.decomposition_chain_nonvacuous_witness`,
  `Papers.arxiv_2203_10477.decomposition_neumann_coupling_sharpness_witness`:
  concrete non-zero causal traveling-wave witnesses and sharpness of the Neumann flux coupling.

## Source correspondence

* `main.tex:317-326` (, Theorem 2.7): `decomposition_theorem_chain_Icc`,
  `decomposition_theorem_chain`, `decomposition_theorem_two_of_correspondingWaveforms`,
  `IsTrueSolutionOn.chainDecompSolOn`, `IsTrueSolution.chainDecompSol`,
  `OverlapChain.isTrueSolution_glueChain_of_isChainDecompSol`.
* `main.tex:328-343` (two-subdomain equations for $p_1 = u$ on $\Omega_1$ and $p_2 = u$ on
  $\Omega_2$): `decomposition_theorem_two_Icc`, `decomposition_theorem_two`,
  `decomposition_subdomain1_eq_true`, `decomposition_subdomain2_eq_true`,
  `isSubdomainDecompSol_iff_eq_true`.

## Formalization Notes

* In `main.tex:330`, the displayed formula writes
  $\partial p_1(x, t) / \partial t |_{x = X_{1B}} =
  \partial p_2(x, t) / \partial x |_{x = X_{1B}}$
  with $\partial t$ on the left-hand side instead of $\partial x$; the decomposed problem
  `IsSubdomain1DecompSol` uses the spatial Neumann flux $\partial p_1 / \partial x |_{x = X_{1B}}$
  from `main.tex:238, 258, 299`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_10477

open Filter Function Set Wave1D

/-! ### 1. Partition Covering and Consistency of Neumann Decomposition -/

private lemma glue_eq_left {X₁B x t : ℝ} {p₁ p₂ : ℝ → ℝ → ℝ} (hx : x ≤ X₁B) :
    (if x ≤ X₁B then p₁ t x else p₂ t x) = p₁ t x :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim

private lemma glue_eq_right {X₁B x t : ℝ} {p₁ p₂ : ℝ → ℝ → ℝ}
    (hxa : x ≤ X₁B → p₁ t x = p₂ t x) :
    (if x ≤ X₁B then p₁ t x else p₂ t x) = p₂ t x := by
  by_cases hx : x ≤ X₁B
  · rw [glue_eq_left hx, hxa hx]
  · exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim

private lemma exists_mem_subdomain_of_mem_domain :
    ∀ (n : ℕ) (C : OverlapChain n) {x : ℝ},
      x ∈ C.domain → ∃ i : Fin (n + 1), x ∈ C.subdomain i
  | 0, _, _, hx => ⟨0, hx⟩
  | n + 1, C, x, hx => by
      by_cases hle : x ≤ C.XB 0
      · exact ⟨0, hx.1, hle⟩
      · let C' : OverlapChain n :=
          { XA := fun i ↦ C.XA i.succ
            XB := fun i ↦ C.XB i.succ
            lt_sub := fun i ↦ C.lt_sub i.succ
            adj_overlap := fun i ↦ C.adj_overlap i.succ }
        have hxB : x ≤ C'.XB (Fin.last n) := by
          simpa [C', Fin.succ_last] using hx.2
        have hx' : x ∈ C'.domain :=
          ⟨(C.adj_overlap 0).2.1.le.trans (le_of_not_ge hle), hxB⟩
        rcases exists_mem_subdomain_of_mem_domain n C' hx' with ⟨j, hj⟩
        exact ⟨j.succ, hj⟩

/-- The subdomains $\Omega_0, \dots, \Omega_n$ of an `OverlapChain n` cover the full spatial
domain $\Omega = [X_{0A}, X_{nB}]$. -/
@[simp]
theorem OverlapChain.iUnion_subdomain {n : ℕ} (C : OverlapChain n) :
    (⋃ i : Fin (n + 1), C.subdomain i) = C.domain := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hxi⟩
    exact C.subdomain_subset_domain i hxi
  · exact exists_mem_subdomain_of_mem_domain n C

/-- Consistency on the left subdomain $\Omega_1$: any global solution `u` of the wave IBVP on a
`UniqueDiffOn` time set `I` satisfies the Neumann-coupled first subdomain problem with coupling
partner `u`. -/
theorem IsTrueSolutionOn.subdomain1DecompSolOn {P : OverlapPartition2} {a : ℝ} {I : Set ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTrueSolutionOn a P.X₁A P.X₂B I f_A f_B u) (hI : UniqueDiffOn ℝ I) :
    IsSubdomain1DecompSolOn P a I f_A u u := by
  rcases isTrueSolutionOn_iff.mp hu with ⟨hu_wave, hu_0, hu_t0, hu_A, _⟩
  have hUdom : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
  have hU1 : UniqueDiffOn ℝ P.subdomain1 := uniqueDiffOn_Icc P.lt_sub1
  have hU2 : UniqueDiffOn ℝ P.subdomain2 := uniqueDiffOn_Icc P.lt_sub2
  refine isSubdomain1DecompSolOn_iff.mpr
    ⟨hu_wave.mono hI hI hU1 hUdom Subset.rfl P.subdomain1_subset_domain,
      fun x hx ↦ hu_0 x (P.subdomain1_subset_domain hx),
      fun x hx ↦ hu_t0 x (P.subdomain1_subset_domain hx),
      hu_A, fun t ht ↦ ?_⟩
  have hx1 : P.X₁B ∈ P.subdomain1 := ⟨P.lt_sub1.le, le_rfl⟩
  have hx2 : P.X₁B ∈ P.subdomain2 := ⟨P.lt_overlap.le, P.lt_right.le⟩
  rw [spaceDerivWithin_mono hu_wave.contDiffOn hU1 hUdom P.subdomain1_subset_domain ht hx1,
    spaceDerivWithin_mono hu_wave.contDiffOn hU2 hUdom P.subdomain2_subset_domain ht hx2]

/-- Consistency on the right subdomain $\Omega_2$: any global solution `u` of the wave IBVP on a
`UniqueDiffOn` time set `I` satisfies the Neumann-coupled second subdomain problem with coupling
partner `u`. -/
theorem IsTrueSolutionOn.subdomain2DecompSolOn {P : OverlapPartition2} {a : ℝ} {I : Set ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTrueSolutionOn a P.X₁A P.X₂B I f_A f_B u) (hI : UniqueDiffOn ℝ I) :
    IsSubdomain2DecompSolOn P a I f_B u u := by
  rcases isTrueSolutionOn_iff.mp hu with ⟨hu_wave, hu_0, hu_t0, _, hu_B⟩
  have hUdom : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
  have hU1 : UniqueDiffOn ℝ P.subdomain1 := uniqueDiffOn_Icc P.lt_sub1
  have hU2 : UniqueDiffOn ℝ P.subdomain2 := uniqueDiffOn_Icc P.lt_sub2
  refine isSubdomain2DecompSolOn_iff.mpr
    ⟨hu_wave.mono hI hI hU2 hUdom Subset.rfl P.subdomain2_subset_domain,
      fun x hx ↦ hu_0 x (P.subdomain2_subset_domain hx),
      fun x hx ↦ hu_t0 x (P.subdomain2_subset_domain hx),
      fun t ht ↦ ?_, hu_B⟩
  have hx2 : P.X₂A ∈ P.subdomain2 := ⟨le_rfl, P.lt_sub2.le⟩
  have hx1 : P.X₂A ∈ P.subdomain1 := ⟨P.lt_left.le, P.lt_overlap.le⟩
  rw [spaceDerivWithin_mono hu_wave.contDiffOn hU2 hUdom P.subdomain2_subset_domain ht hx2,
    spaceDerivWithin_mono hu_wave.contDiffOn hU1 hUdom P.subdomain1_subset_domain ht hx1]

/-- Semi-infinite consistency on $\Omega_1$: any global solution `u` on `[0, +∞)` satisfies
`IsSubdomain1DecompSol P a f_A u u`. -/
theorem IsTrueSolution.subdomain1DecompSol {P : OverlapPartition2} {a : ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a P.X₁A P.X₂B f_A f_B u) :
    IsSubdomain1DecompSol P a f_A u u :=
  isSubdomain1DecompSol_iff.mpr
    ((isTrueSolution_iff.mp hu).subdomain1DecompSolOn (uniqueDiffOn_Ici 0))

/-- Semi-infinite consistency on $\Omega_2$: any global solution `u` on `[0, +∞)` satisfies
`IsSubdomain2DecompSol P a f_B u u`. -/
theorem IsTrueSolution.subdomain2DecompSol {P : OverlapPartition2} {a : ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a P.X₁A P.X₂B f_A f_B u) :
    IsSubdomain2DecompSol P a f_B u u :=
  isSubdomain2DecompSol_iff.mpr
    ((isTrueSolution_iff.mp hu).subdomain2DecompSolOn (uniqueDiffOn_Ici 0))

/-- Consistency for an $N$-subdomain chain (`N = n + 1`): restricting any global solution `u` on a
`UniqueDiffOn` time set `I` to the subdomains of `C` solves the Neumann-coupled chain system. -/
theorem IsTrueSolutionOn.chainDecompSolOn {n : ℕ} {C : OverlapChain n} {a : ℝ} {I : Set ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTrueSolutionOn a (C.XA 0) (C.XB (Fin.last n)) I f_A f_B u)
    (hI : UniqueDiffOn ℝ I) :
    C.IsChainDecompSolOn a I f_A f_B (fun _ ↦ u) := by
  rcases isTrueSolutionOn_iff.mp hu with ⟨hu_wave, hu_0, hu_t0, hu_A, hu_B⟩
  have hUdom : UniqueDiffOn ℝ C.domain := uniqueDiffOn_Icc C.lt_dom
  refine C.isChainDecompSolOn_iff.mpr
    ⟨fun i ↦ hu_wave.mono hI hI (uniqueDiffOn_Icc (C.lt_sub i)) hUdom
        Subset.rfl (C.subdomain_subset_domain i),
      fun i x hx ↦ hu_0 x (C.subdomain_subset_domain i hx),
      fun i x hx ↦ hu_t0 x (C.subdomain_subset_domain i hx),
      hu_A, hu_B, fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · have hUL : UniqueDiffOn ℝ (C.subdomain i.castSucc) := uniqueDiffOn_Icc (C.lt_sub i.castSucc)
    have hUR : UniqueDiffOn ℝ (C.subdomain i.succ) := uniqueDiffOn_Icc (C.lt_sub i.succ)
    have hxL : C.XB i.castSucc ∈ C.subdomain i.castSucc := ⟨(C.lt_sub i.castSucc).le, le_rfl⟩
    have hxR : C.XB i.castSucc ∈ C.subdomain i.succ := C.leftOutputBoundary_mem_subdomain i
    rw [spaceDerivWithin_mono hu_wave.contDiffOn hUL hUdom
        (C.subdomain_subset_domain i.castSucc) ht hxL,
      spaceDerivWithin_mono hu_wave.contDiffOn hUR hUdom
        (C.subdomain_subset_domain i.succ) ht hxR]
  · have hUR : UniqueDiffOn ℝ (C.subdomain i.succ) := uniqueDiffOn_Icc (C.lt_sub i.succ)
    have hUL : UniqueDiffOn ℝ (C.subdomain i.castSucc) := uniqueDiffOn_Icc (C.lt_sub i.castSucc)
    have hxR : C.XA i.succ ∈ C.subdomain i.succ := ⟨le_rfl, (C.lt_sub i.succ).le⟩
    have hxL : C.XA i.succ ∈ C.subdomain i.castSucc := C.rightOutputBoundary_mem_subdomain i
    rw [spaceDerivWithin_mono hu_wave.contDiffOn hUR hUdom
        (C.subdomain_subset_domain i.succ) ht hxR,
      spaceDerivWithin_mono hu_wave.contDiffOn hUL hUdom
        (C.subdomain_subset_domain i.castSucc) ht hxL]

/-- Semi-infinite consistency for an $N$-subdomain chain (`N = n + 1`): restricting any global
solution `u` on `[0, +∞)` to the subdomains of `C` solves `C.IsChainDecompSol`. -/
theorem IsTrueSolution.chainDecompSol {n : ℕ} {C : OverlapChain n} {a : ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a (C.XA 0) (C.XB (Fin.last n)) f_A f_B u) :
    C.IsChainDecompSol a f_A f_B (fun _ ↦ u) :=
  C.isChainDecompSol_iff.mpr
    ((isTrueSolution_iff.mp hu).chainDecompSolOn (uniqueDiffOn_Ici 0))

/-! ### 2. Overlap Equality and Global Gluing Reconstruction -/

private lemma overlap_eq_on_Icc_aux {a T X₁A X₂A X₁B X₂B : ℝ} {p₁ p₂ : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (h1 : X₁A < X₂A) (h2 : X₂A < X₁B) (h3 : X₁B < X₂B)
    (hp₁ : IsWave1DSolOn a (Icc 0 T) (Icc X₁A X₁B) p₁)
    (hp₂ : IsWave1DSolOn a (Icc 0 T) (Icc X₂A X₂B) p₂)
    (hp₁_0 : ∀ x ∈ Icc X₁A X₁B, p₁ 0 x = 0)
    (hp₂_0 : ∀ x ∈ Icc X₂A X₂B, p₂ 0 x = 0)
    (hp₁_t0 : ∀ x ∈ Icc X₁A X₁B, timeDerivWithin (Icc 0 T) p₁ 0 x = 0)
    (hp₂_t0 : ∀ x ∈ Icc X₂A X₂B, timeDerivWithin (Icc 0 T) p₂ 0 x = 0)
    (hfluxA : ∀ t ∈ Icc 0 T,
      spaceDerivWithin (Icc X₂A X₂B) p₂ t X₂A = spaceDerivWithin (Icc X₁A X₁B) p₁ t X₂A)
    (hfluxB : ∀ t ∈ Icc 0 T,
      spaceDerivWithin (Icc X₁A X₁B) p₁ t X₁B = spaceDerivWithin (Icc X₂A X₂B) p₂ t X₁B)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc X₂A X₁B) :
    p₁ t x = p₂ t x := by
  have hsub1 : Icc X₂A X₁B ⊆ Icc X₁A X₁B := fun y hy ↦ ⟨h1.le.trans hy.1, hy.2⟩
  have hsub2 : Icc X₂A X₁B ⊆ Icc X₂A X₂B := fun y hy ↦ ⟨hy.1, hy.2.trans h3.le⟩
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hp₁_0 x (hsub1 hx), hp₂_0 x (hsub2 hx)]
  · have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hTpos
    have hUO : UniqueDiffOn ℝ (Icc X₂A X₁B) := uniqueDiffOn_Icc h2
    have hU1 : UniqueDiffOn ℝ (Icc X₁A X₁B) := uniqueDiffOn_Icc (h1.trans h2)
    have hU2 : UniqueDiffOn ℝ (Icc X₂A X₂B) := uniqueDiffOn_Icc (h2.trans h3)
    refine eqOn_of_isWave1DSolOn_eq_bc hT h2
      (hp₁.mono hI hI hUO hU1 Subset.rfl hsub1)
      (hp₂.mono hI hI hUO hU2 Subset.rfl hsub2)
      (fun y hy ↦ by rw [hp₁_0 y (hsub1 hy), hp₂_0 y (hsub2 hy)])
      (fun y hy ↦ by rw [hp₁_t0 y (hsub1 hy), hp₂_t0 y (hsub2 hy)])
      (Or.inr fun τ hτ ↦ ?_) (Or.inr fun τ hτ ↦ ?_) ht hx
    · have hxO : X₂A ∈ Icc X₂A X₁B := ⟨le_rfl, h2.le⟩
      rw [spaceDerivWithin_mono hp₁.contDiffOn hUO hU1 hsub1 hτ hxO,
        spaceDerivWithin_mono hp₂.contDiffOn hUO hU2 hsub2 hτ hxO, ← hfluxA τ hτ]
    · have hxO : X₁B ∈ Icc X₂A X₁B := ⟨h2.le, le_rfl⟩
      rw [spaceDerivWithin_mono hp₁.contDiffOn hUO hU1 hsub1 hτ hxO,
        spaceDerivWithin_mono hp₂.contDiffOn hUO hU2 hsub2 hτ hxO, hfluxB τ hτ]

private lemma overlap_eq_on_Ici_aux {a X₁A X₂A X₁B X₂B : ℝ} {p₁ p₂ : ℝ → ℝ → ℝ}
    (h1 : X₁A < X₂A) (h2 : X₂A < X₁B) (h3 : X₁B < X₂B)
    (hp₁ : IsWave1DSolOn a (Ici 0) (Icc X₁A X₁B) p₁)
    (hp₂ : IsWave1DSolOn a (Ici 0) (Icc X₂A X₂B) p₂)
    (hp₁_0 : ∀ x ∈ Icc X₁A X₁B, p₁ 0 x = 0)
    (hp₂_0 : ∀ x ∈ Icc X₂A X₂B, p₂ 0 x = 0)
    (hp₁_t0 : ∀ x ∈ Icc X₁A X₁B, timeDerivWithin (Ici 0) p₁ 0 x = 0)
    (hp₂_t0 : ∀ x ∈ Icc X₂A X₂B, timeDerivWithin (Ici 0) p₂ 0 x = 0)
    (hfluxA : ∀ t ∈ Ici 0,
      spaceDerivWithin (Icc X₂A X₂B) p₂ t X₂A = spaceDerivWithin (Icc X₁A X₁B) p₁ t X₂A)
    (hfluxB : ∀ t ∈ Ici 0,
      spaceDerivWithin (Icc X₁A X₁B) p₁ t X₁B = spaceDerivWithin (Icc X₂A X₂B) p₂ t X₁B)
    {t x : ℝ} (ht : t ∈ Ici 0) (hx : x ∈ Icc X₂A X₁B) :
    p₁ t x = p₂ t x := by
  have hI : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hUO : UniqueDiffOn ℝ (Icc X₂A X₁B) := uniqueDiffOn_Icc h2
  have hU1 : UniqueDiffOn ℝ (Icc X₁A X₁B) := uniqueDiffOn_Icc (h1.trans h2)
  have hU2 : UniqueDiffOn ℝ (Icc X₂A X₂B) := uniqueDiffOn_Icc (h2.trans h3)
  have hsub1 : Icc X₂A X₁B ⊆ Icc X₁A X₁B := fun y hy ↦ ⟨h1.le.trans hy.1, hy.2⟩
  have hsub2 : Icc X₂A X₁B ⊆ Icc X₂A X₂B := fun y hy ↦ ⟨hy.1, hy.2.trans h3.le⟩
  refine eqOn_Ici_of_isWave1DSolOn_eq_bc h2
    (hp₁.mono hI hI hUO hU1 Subset.rfl hsub1)
    (hp₂.mono hI hI hUO hU2 Subset.rfl hsub2)
    (fun y hy ↦ by rw [hp₁_0 y (hsub1 hy), hp₂_0 y (hsub2 hy)])
    (fun y hy ↦ by rw [hp₁_t0 y (hsub1 hy), hp₂_t0 y (hsub2 hy)])
    (Or.inr fun τ hτ ↦ ?_) (Or.inr fun τ hτ ↦ ?_) ht hx
  · have hxO : X₂A ∈ Icc X₂A X₁B := ⟨le_rfl, h2.le⟩
    rw [spaceDerivWithin_mono hp₁.contDiffOn hUO hU1 hsub1 hτ hxO,
      spaceDerivWithin_mono hp₂.contDiffOn hUO hU2 hsub2 hτ hxO, ← hfluxA τ hτ]
  · have hxO : X₁B ∈ Icc X₂A X₁B := ⟨h2.le, le_rfl⟩
    rw [spaceDerivWithin_mono hp₁.contDiffOn hUO hU1 hsub1 hτ hxO,
      spaceDerivWithin_mono hp₂.contDiffOn hUO hU2 hsub2 hτ hxO, hfluxB τ hτ]

/-- On any finite time horizon `[0, T]` (`0 ≤ T`), coupled Neumann subdomain solutions `(p₁, p₂)`
agree identically on the overlapping region $O_{1,2} = \Omega_1 \cap \Omega_2$. -/
theorem eqOn_overlap_of_subdomainDecompSolOn_Icc {P : OverlapPartition2} {a T : ℝ}
    {f_A f_B : ℝ → ℝ} {p₁ p₂ : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hp₁ : IsSubdomain1DecompSolOn P a (Icc 0 T) f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSolOn P a (Icc 0 T) f_B p₁ p₂)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ P.overlap) :
    p₁ t x = p₂ t x := by
  rcases isSubdomain1DecompSolOn_iff.mp hp₁ with ⟨hw1, h1_0, h1_t0, _, hfluxB⟩
  rcases isSubdomain2DecompSolOn_iff.mp hp₂ with ⟨hw2, h2_0, h2_t0, hfluxA, _⟩
  rw [P.overlap_eq_Icc] at hx
  exact overlap_eq_on_Icc_aux hT P.lt_left P.lt_overlap P.lt_right hw1 hw2 h1_0 h2_0 h1_t0 h2_t0
    hfluxA hfluxB ht hx

/-- On `[0, +∞)`, coupled Neumann subdomain solutions `(p₁, p₂)` agree identically on the
overlapping region $O_{1,2} = \Omega_1 \cap \Omega_2$. -/
theorem eqOn_overlap_of_subdomainDecompSol {P : OverlapPartition2} {a : ℝ}
    {f_A f_B : ℝ → ℝ} {p₁ p₂ : ℝ → ℝ → ℝ}
    (hp₁ : IsSubdomain1DecompSol P a f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSol P a f_B p₁ p₂)
    {t x : ℝ} (ht : t ∈ Ici 0) (hx : x ∈ P.overlap) :
    p₁ t x = p₂ t x := by
  rcases isSubdomain1DecompSolOn_iff.mp (isSubdomain1DecompSol_iff.mp hp₁) with
    ⟨hw1, h1_0, h1_t0, _, hfluxB⟩
  rcases isSubdomain2DecompSolOn_iff.mp (isSubdomain2DecompSol_iff.mp hp₂) with
    ⟨hw2, h2_0, h2_t0, hfluxA, _⟩
  rw [P.overlap_eq_Icc] at hx
  exact overlap_eq_on_Ici_aux P.lt_left P.lt_overlap P.lt_right hw1 hw2 h1_0 h2_0 h1_t0 h2_t0
    hfluxA hfluxB ht hx

/-- For an $N$-subdomain chain (`N = n + 1`) on `[0, T]` (`0 ≤ T`), any Neumann-coupled tuple `p`
agrees on every adjacent overlap $\Omega_i \cap \Omega_{i+1}$. -/
theorem OverlapChain.eqOn_overlap_of_isChainDecompSolOn_Icc {n : ℕ} (C : OverlapChain n)
    {a T : ℝ} {f_A f_B : ℝ → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hp : C.IsChainDecompSolOn a (Icc 0 T) f_A f_B p)
    (i : Fin n) {t x : ℝ} (ht : t ∈ Icc 0 T)
    (hx : x ∈ C.subdomain i.castSucc ∩ C.subdomain i.succ) :
    p i.castSucc t x = p i.succ t x := by
  rcases C.isChainDecompSolOn_iff.mp hp with ⟨hw, h0, ht0, _, _, hfluxB, hfluxA⟩
  have hadj := C.adj_overlap i
  rw [C.subdomain_inter_succ i] at hx
  exact overlap_eq_on_Icc_aux hT hadj.1 hadj.2.1 hadj.2.2
    (hw i.castSucc) (hw i.succ) (h0 i.castSucc) (h0 i.succ) (ht0 i.castSucc) (ht0 i.succ)
    (hfluxA i) (hfluxB i) ht hx

/-- For an $N$-subdomain chain (`N = n + 1`) on `[0, +∞)`, any Neumann-coupled tuple `p` agrees on
every adjacent overlap $\Omega_i \cap \Omega_{i+1}$. -/
theorem OverlapChain.eqOn_overlap_of_isChainDecompSol {n : ℕ} (C : OverlapChain n)
    {a : ℝ} {f_A f_B : ℝ → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ}
    (hp : C.IsChainDecompSol a f_A f_B p)
    (i : Fin n) {t x : ℝ} (ht : t ∈ Ici 0)
    (hx : x ∈ C.subdomain i.castSucc ∩ C.subdomain i.succ) :
    p i.castSucc t x = p i.succ t x := by
  rcases C.isChainDecompSolOn_iff.mp (C.isChainDecompSol_iff.mp hp) with
    ⟨hw, h0, ht0, _, _, hfluxB, hfluxA⟩
  have hadj := C.adj_overlap i
  rw [C.subdomain_inter_succ i] at hx
  exact overlap_eq_on_Ici_aux hadj.1 hadj.2.1 hadj.2.2
    (hw i.castSucc) (hw i.succ) (h0 i.castSucc) (h0 i.succ) (ht0 i.castSucc) (ht0 i.succ)
    (hfluxA i) (hfluxB i) ht hx

private lemma isTrueSolutionOn_glue_of_overlap {P : OverlapPartition2} {a : ℝ} {I : Set ℝ}
    {f_A f_B : ℝ → ℝ} {p₁ p₂ : ℝ → ℝ → ℝ} (h0 : (0 : ℝ) ∈ I) (hI : UniqueDiffOn ℝ I)
    (hp₁ : IsSubdomain1DecompSolOn P a I f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSolOn P a I f_B p₁ p₂)
    (hov : ∀ t ∈ I, ∀ x ∈ P.overlap, p₁ t x = p₂ t x) :
    IsTrueSolutionOn a P.X₁A P.X₂B I f_A f_B
      (fun t x ↦ if x ≤ P.X₁B then p₁ t x else p₂ t x) := by
  rcases isSubdomain1DecompSolOn_iff.mp hp₁ with ⟨hw1, h1_0, h1_t0, hA, _⟩
  rcases isSubdomain2DecompSolOn_iff.mp hp₂ with ⟨hw2, h2_0, h2_t0, _, hB⟩
  have hovIcc : ∀ t ∈ I, ∀ x ∈ Icc P.X₂A P.X₁B, p₁ t x = p₂ t x := by
    intro t ht x hx
    exact hov t ht x (P.overlap_eq_Icc ▸ hx)
  refine isTrueSolutionOn_iff.mpr
    ⟨hw1.glue P.lt_left P.lt_overlap P.lt_right hI hw2 hovIcc,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hle : x ≤ P.X₁B
    · rw [glue_eq_left hle]
      exact h1_0 x ⟨hx.1, hle⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim]
      exact h2_0 x ⟨P.lt_overlap.le.trans (le_of_not_ge hle), hx.2⟩
  · by_cases hle : x ≤ P.X₁B
    · rw [timeDerivWithin_congrOn (v := p₁) h0 fun _ _ ↦ glue_eq_left hle]
      exact h1_t0 x ⟨hx.1, hle⟩
    · rw [timeDerivWithin_congrOn (v := p₂) h0 fun _ _ ↦
        ite_eq_right_iff.mpr fun h ↦ (hle h).elim]
      exact h2_t0 x ⟨P.lt_overlap.le.trans (le_of_not_ge hle), hx.2⟩
  · rw [glue_eq_left P.lt_sub1.le]
    exact hA t ht
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt P.lt_right h).elim]
    exact hB t ht

/-- Global two-subdomain gluing on `[0, T]` (`0 < T`): any coupled Neumann subdomain pair
`(p₁, p₂)` glues into a classical true solution `(t, x) ↦ if x ≤ X₁B then p₁ t x else p₂ t x`
of the original wave IBVP on `[0, T] ×ˢ [X₁A, X₂B]`. -/
theorem isTrueSolutionOn_glue_of_subdomainDecompSolOn_Icc {P : OverlapPartition2} {a T : ℝ}
    {f_A f_B : ℝ → ℝ} {p₁ p₂ : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hp₁ : IsSubdomain1DecompSolOn P a (Icc 0 T) f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSolOn P a (Icc 0 T) f_B p₁ p₂) :
    IsTrueSolutionOn a P.X₁A P.X₂B (Icc 0 T) f_A f_B
      (fun t x ↦ if x ≤ P.X₁B then p₁ t x else p₂ t x) :=
  isTrueSolutionOn_glue_of_overlap ⟨le_rfl, hT.le⟩ (uniqueDiffOn_Icc hT) hp₁ hp₂
    fun _ ht _ hx ↦ eqOn_overlap_of_subdomainDecompSolOn_Icc hT.le hp₁ hp₂ ht hx

/-- Global two-subdomain gluing on `[0, +∞)`: any coupled Neumann subdomain pair `(p₁, p₂)` glues
into a classical true solution `(t, x) ↦ if x ≤ X₁B then p₁ t x else p₂ t x` of the original wave
IBVP on `[0, +∞) ×ˢ [X₁A, X₂B]`. -/
theorem isTrueSolution_glue_of_subdomainDecompSol {P : OverlapPartition2} {a : ℝ}
    {f_A f_B : ℝ → ℝ} {p₁ p₂ : ℝ → ℝ → ℝ}
    (hp₁ : IsSubdomain1DecompSol P a f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSol P a f_B p₁ p₂) :
    IsTrueSolution a P.X₁A P.X₂B f_A f_B
      (fun t x ↦ if x ≤ P.X₁B then p₁ t x else p₂ t x) :=
  isTrueSolution_iff.mpr <|
    isTrueSolutionOn_glue_of_overlap (le_rfl : (0 : ℝ) ∈ Ici 0) (uniqueDiffOn_Ici 0)
      (isSubdomain1DecompSol_iff.mp hp₁) (isSubdomain2DecompSol_iff.mp hp₂)
      fun _ ht _ hx ↦ eqOn_overlap_of_subdomainDecompSol hp₁ hp₂ ht hx

private lemma isTrueSolutionOn_glueChain_of_overlap {n : ℕ} (C : OverlapChain n) {a : ℝ}
    {I : Set ℝ} {f_A f_B : ℝ → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ I) (hI : UniqueDiffOn ℝ I)
    (hp : C.IsChainDecompSolOn a I f_A f_B p)
    (hov : ∀ i : Fin n, ∀ t ∈ I,
      ∀ x ∈ C.subdomain i.castSucc ∩ C.subdomain i.succ, p i.castSucc t x = p i.succ t x) :
    IsTrueSolutionOn a (C.XA 0) (C.XB (Fin.last n)) I f_A f_B (glueChainFun n C.XB p) := by
  rcases C.isChainDecompSolOn_iff.mp hp with ⟨hw, hp0, hpt0, hA, hB, _, _⟩
  have hovIcc : ∀ i : Fin n, ∀ t ∈ I, ∀ x ∈ Icc (C.XA i.succ) (C.XB i.castSucc),
      p i.castSucc t x = p i.succ t x := by
    intro i t ht x hx
    exact hov i t ht x ((C.subdomain_inter_succ i).symm ▸ hx)
  refine isTrueSolutionOn_iff.mpr
    ⟨IsWave1DSolOn.glueChain n hI C.lt_sub C.adj_overlap hw hovIcc,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases exists_mem_subdomain_of_mem_domain n C hx with ⟨i, hxi⟩
    rw [glueChainFun_eq_of_mem n C.adj_overlap hovIcc h0 hxi]
    exact hp0 i x hxi
  · rcases exists_mem_subdomain_of_mem_domain n C hx with ⟨i, hxi⟩
    rw [timeDerivWithin_congrOn (v := p i) h0 fun τ hτ ↦
      glueChainFun_eq_of_mem n C.adj_overlap hovIcc hτ hxi]
    exact hpt0 i x hxi
  · have hx0 : C.XA 0 ∈ C.subdomain 0 := ⟨le_rfl, (C.lt_sub 0).le⟩
    rw [glueChainFun_eq_of_mem n C.adj_overlap hovIcc ht hx0]
    exact hA t ht
  · have hxn : C.XB (Fin.last n) ∈ C.subdomain (Fin.last n) :=
      ⟨(C.lt_sub (Fin.last n)).le, le_rfl⟩
    rw [glueChainFun_eq_of_mem n C.adj_overlap hovIcc ht hxn]
    exact hB t ht

/-- Global $N$-subdomain gluing on `[0, T]` (`0 < T`): any Neumann-coupled chain solution `p` on
`C : OverlapChain n` glues via `glueChainFun n C.XB p` into a classical true solution of the
original wave IBVP on `[0, T] ×ˢ [XA 0, XB n]`. -/
theorem OverlapChain.isTrueSolutionOn_glueChain_of_isChainDecompSolOn_Icc {n : ℕ}
    (C : OverlapChain n) {a T : ℝ} {f_A f_B : ℝ → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ} (hT : 0 < T)
    (hp : C.IsChainDecompSolOn a (Icc 0 T) f_A f_B p) :
    IsTrueSolutionOn a (C.XA 0) (C.XB (Fin.last n)) (Icc 0 T) f_A f_B
      (glueChainFun n C.XB p) :=
  isTrueSolutionOn_glueChain_of_overlap C ⟨le_rfl, hT.le⟩ (uniqueDiffOn_Icc hT) hp
    fun i _ ht _ hx ↦ C.eqOn_overlap_of_isChainDecompSolOn_Icc hT.le hp i ht hx

/-- Global $N$-subdomain gluing on `[0, +∞)`: any Neumann-coupled chain solution `p` on
`C : OverlapChain n` glues via `glueChainFun n C.XB p` into a classical true solution of the
original wave IBVP on `[0, +∞) ×ˢ [XA 0, XB n]`. -/
theorem OverlapChain.isTrueSolution_glueChain_of_isChainDecompSol {n : ℕ}
    (C : OverlapChain n) {a : ℝ} {f_A f_B : ℝ → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ}
    (hp : C.IsChainDecompSol a f_A f_B p) :
    IsTrueSolution a (C.XA 0) (C.XB (Fin.last n)) f_A f_B (glueChainFun n C.XB p) :=
  isTrueSolution_iff.mpr <|
    isTrueSolutionOn_glueChain_of_overlap C (le_rfl : (0 : ℝ) ∈ Ici 0) (uniqueDiffOn_Ici 0)
      (C.isChainDecompSol_iff.mp hp)
      fun i _ ht _ hx ↦ C.eqOn_overlap_of_isChainDecompSol hp i ht hx

/-! ### 3. Uniqueness and the Decomposition Theorem (`N = 2` and General `N = n + 1`) -/

/-- Uniqueness of classical solutions to the original wave IBVP on `[0, T] ×ˢ [X_A, X_B]`
(`0 ≤ T`, `X_A < X_B`). -/
theorem eqOn_of_isTrueSolutionOn_Icc {a T X_A X_B : ℝ} {f_A f_B : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hAB : X_A < X_B)
    (hu : IsTrueSolutionOn a X_A X_B (Icc 0 T) f_A f_B u)
    (hv : IsTrueSolutionOn a X_A X_B (Icc 0 T) f_A f_B v)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc X_A X_B) :
    u t x = v t x := by
  rcases isTrueSolutionOn_iff.mp hu with ⟨hu_w, hu_0, hu_t0, hu_A, hu_B⟩
  rcases isTrueSolutionOn_iff.mp hv with ⟨hv_w, hv_0, hv_t0, hv_A, hv_B⟩
  exact eqOn_of_isWave1DSolOn_eq_bc hT hAB hu_w hv_w
    (fun y hy ↦ by rw [hu_0 y hy, hv_0 y hy])
    (fun y hy ↦ by rw [hu_t0 y hy, hv_t0 y hy])
    (Or.inl fun τ hτ ↦ by rw [hu_A τ hτ, hv_A τ hτ])
    (Or.inl fun τ hτ ↦ by rw [hu_B τ hτ, hv_B τ hτ]) ht hx

/-- Uniqueness of classical solutions to the original wave IBVP on `[0, +∞) ×ˢ [X_A, X_B]`
(`X_A < X_B`). -/
theorem eqOn_of_isTrueSolution {a X_A X_B : ℝ} {f_A f_B : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hAB : X_A < X_B)
    (hu : IsTrueSolution a X_A X_B f_A f_B u)
    (hv : IsTrueSolution a X_A X_B f_A f_B v)
    {t x : ℝ} (ht : t ∈ Ici 0) (hx : x ∈ Icc X_A X_B) :
    u t x = v t x := by
  rcases isTrueSolutionOn_iff.mp (isTrueSolution_iff.mp hu) with ⟨hu_w, hu_0, hu_t0, hu_A, hu_B⟩
  rcases isTrueSolutionOn_iff.mp (isTrueSolution_iff.mp hv) with ⟨hv_w, hv_0, hv_t0, hv_A, hv_B⟩
  exact eqOn_Ici_of_isWave1DSolOn_eq_bc hAB hu_w hv_w
    (fun y hy ↦ by rw [hu_0 y hy, hv_0 y hy])
    (fun y hy ↦ by rw [hu_t0 y hy, hv_t0 y hy])
    (Or.inl fun τ hτ ↦ by rw [hu_A τ hτ, hv_A τ hτ])
    (Or.inl fun τ hτ ↦ by rw [hu_B τ hτ, hv_B τ hτ]) ht hx

/-- Two-subdomain overlapping decomposition uniqueness on a finite horizon `[0, T]` (`0 ≤ T`): if
`u` is the true solution of the original wave IBVP and `(p₁, p₂)` solves the Neumann-coupled
two-subdomain system, then `p₁ = u` on `[0, T] ×ˢ Ω₁` and `p₂ = u` on `[0, T] ×ˢ Ω₂`. -/
theorem decomposition_theorem_two_Icc {P : OverlapPartition2} {a T : ℝ} {f_A f_B : ℝ → ℝ}
    {u p₁ p₂ : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hu : IsTrueSolutionOn a P.X₁A P.X₂B (Icc 0 T) f_A f_B u)
    (hp₁ : IsSubdomain1DecompSolOn P a (Icc 0 T) f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSolOn P a (Icc 0 T) f_B p₁ p₂) :
    (∀ t ∈ Icc 0 T, ∀ x ∈ P.subdomain1, p₁ t x = u t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ P.subdomain2, p₂ t x = u t x) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · rcases isTrueSolutionOn_iff.mp hu with ⟨_, hu_0, _, _, _⟩
    rcases isSubdomain1DecompSolOn_iff.mp hp₁ with ⟨_, h1_0, _, _, _⟩
    rcases isSubdomain2DecompSolOn_iff.mp hp₂ with ⟨_, h2_0, _, _, _⟩
    refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rw [h1_0 x hx, hu_0 x (P.subdomain1_subset_domain hx)]
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rw [h2_0 x hx, hu_0 x (P.subdomain2_subset_domain hx)]
  · have hglue := isTrueSolutionOn_glue_of_subdomainDecompSolOn_Icc hTpos hp₁ hp₂
    refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
    · have heq := eqOn_of_isTrueSolutionOn_Icc hT P.lt_dom hglue hu ht
        (P.subdomain1_subset_domain hx)
      rwa [glue_eq_left hx.2] at heq
    · have heq := eqOn_of_isTrueSolutionOn_Icc hT P.lt_dom hglue hu ht
        (P.subdomain2_subset_domain hx)
      have hright : (if x ≤ P.X₁B then p₁ t x else p₂ t x) = p₂ t x :=
        glue_eq_right fun hle ↦
          eqOn_overlap_of_subdomainDecompSolOn_Icc hT hp₁ hp₂ ht
            (P.overlap_eq_Icc ▸ ⟨hx.1, hle⟩)
      rwa [hright] at heq

/-- Two-subdomain overlapping decomposition uniqueness on `[0, +∞)`: if `u` is the true solution of
the original wave IBVP and `(p₁, p₂)` solves the Neumann-coupled two-subdomain system, then
`p₁ = u` on `[0, +∞) ×ˢ Ω₁` and `p₂ = u` on `[0, +∞) ×ˢ Ω₂`. -/
theorem decomposition_theorem_two {P : OverlapPartition2} {a : ℝ} {f_A f_B : ℝ → ℝ}
    {u p₁ p₂ : ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a P.X₁A P.X₂B f_A f_B u)
    (hp₁ : IsSubdomain1DecompSol P a f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSol P a f_B p₁ p₂) :
    (∀ t ∈ Ici 0, ∀ x ∈ P.subdomain1, p₁ t x = u t x) ∧
      (∀ t ∈ Ici 0, ∀ x ∈ P.subdomain2, p₂ t x = u t x) := by
  have hglue := isTrueSolution_glue_of_subdomainDecompSol hp₁ hp₂
  refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have heq := eqOn_of_isTrueSolution P.lt_dom hglue hu ht (P.subdomain1_subset_domain hx)
    rwa [glue_eq_left hx.2] at heq
  · have heq := eqOn_of_isTrueSolution P.lt_dom hglue hu ht (P.subdomain2_subset_domain hx)
    have hright : (if x ≤ P.X₁B then p₁ t x else p₂ t x) = p₂ t x :=
      glue_eq_right fun hle ↦
        eqOn_overlap_of_subdomainDecompSol hp₁ hp₂ ht (P.overlap_eq_Icc ▸ ⟨hx.1, hle⟩)
    rwa [hright] at heq

/-- Relational formulation of two-subdomain decomposition uniqueness in terms of
`OverlapPartition2.AreCorrespondingWaveforms` on `[0, +∞)`: if `p₁` and `p₂` solve the wave
equation on $\Omega_1$ and $\Omega_2$ with zero initial Cauchy data, exterior Dirichlet conditions
`f_A` and `f_B`, and equality `w_in = w_out` for every pair of corresponding boundary waveforms,
then `p₁ = u` on `[0, +∞) ×ˢ Ω₁` and `p₂ = u` on `[0, +∞) ×ˢ Ω₂`. -/
theorem decomposition_theorem_two_of_correspondingWaveforms {P : OverlapPartition2} {a : ℝ}
    {f_A f_B : ℝ → ℝ} {u p₁ p₂ : ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a P.X₁A P.X₂B f_A f_B u)
    (hw₁ : IsWave1DSolOn a (Ici 0) P.subdomain1 p₁)
    (hw₂ : IsWave1DSolOn a (Ici 0) P.subdomain2 p₂)
    (h1_0 : ∀ x ∈ P.subdomain1, p₁ 0 x = 0)
    (h2_0 : ∀ x ∈ P.subdomain2, p₂ 0 x = 0)
    (h1_t0 : ∀ x ∈ P.subdomain1, timeDerivWithin (Ici 0) p₁ 0 x = 0)
    (h2_t0 : ∀ x ∈ P.subdomain2, timeDerivWithin (Ici 0) p₂ 0 x = 0)
    (hA : ∀ t ∈ Ici 0, p₁ t P.X₁A = f_A t)
    (hB : ∀ t ∈ Ici 0, p₂ t P.X₂B = f_B t)
    (hcorr : ∀ x_in w_in x_out w_out,
      P.AreCorrespondingWaveforms (Ici 0) p₁ p₂ x_in w_in x_out w_out → w_in = w_out) :
    (∀ t ∈ Ici 0, ∀ x ∈ P.subdomain1, p₁ t x = u t x) ∧
      (∀ t ∈ Ici 0, ∀ x ∈ P.subdomain2, p₂ t x = u t x) := by
  rcases P.correspondingWaveforms_eq_iff.mp hcorr with ⟨h12, h21⟩
  exact decomposition_theorem_two hu
    (isSubdomain1DecompSol_iff.mpr (by rw [isSubdomain1DecompSolOn_def]; exact ⟨hw₁, h1_0, h1_t0,
      hA, h12⟩))
    (isSubdomain2DecompSol_iff.mpr (by rw [isSubdomain2DecompSolOn_def]; exact ⟨hw₂, h2_0, h2_t0,
      h21, hB⟩))

/-- Left-subdomain identity $p_1(t, x) = u(t, x)$ on $[0, +\infty) \times \Omega_1$ under coupled
Neumann transmission. -/
theorem decomposition_subdomain1_eq_true {P : OverlapPartition2} {a : ℝ} {f_A f_B : ℝ → ℝ}
    {u p₁ p₂ : ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a P.X₁A P.X₂B f_A f_B u)
    (hp₁ : IsSubdomain1DecompSol P a f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSol P a f_B p₁ p₂)
    {t x : ℝ} (ht : t ∈ Ici 0) (hx : x ∈ P.subdomain1) :
    p₁ t x = u t x :=
  (decomposition_theorem_two hu hp₁ hp₂).1 t ht x hx

/-- Right-subdomain identity $p_2(t, x) = u(t, x)$ on $[0, +\infty) \times \Omega_2$ under coupled
Neumann transmission. -/
theorem decomposition_subdomain2_eq_true {P : OverlapPartition2} {a : ℝ} {f_A f_B : ℝ → ℝ}
    {u p₁ p₂ : ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a P.X₁A P.X₂B f_A f_B u)
    (hp₁ : IsSubdomain1DecompSol P a f_A p₁ p₂)
    (hp₂ : IsSubdomain2DecompSol P a f_B p₁ p₂)
    {t x : ℝ} (ht : t ∈ Ici 0) (hx : x ∈ P.subdomain2) :
    p₂ t x = u t x :=
  (decomposition_theorem_two hu hp₁ hp₂).2 t ht x hx

/-- Complete two-way equivalence between the original wave IBVP on `[0, +∞) ×ˢ Ω` and the
Neumann-coupled two-subdomain system on $\Omega_1$ and $\Omega_2$: given a true solution `u`, a
pair `(p₁, p₂)` solves the coupled subdomain system if and only if `p₁` agrees with `u` on
`[0, +∞) ×ˢ Ω₁` and `p₂` agrees with `u` on `[0, +∞) ×ˢ Ω₂`. -/
theorem isSubdomainDecompSol_iff_eq_true {P : OverlapPartition2} {a : ℝ} {f_A f_B : ℝ → ℝ}
    {u p₁ p₂ : ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a P.X₁A P.X₂B f_A f_B u) :
    (IsSubdomain1DecompSol P a f_A p₁ p₂ ∧ IsSubdomain2DecompSol P a f_B p₁ p₂) ↔
      (∀ t ∈ Ici 0, ∀ x ∈ P.subdomain1, p₁ t x = u t x) ∧
        (∀ t ∈ Ici 0, ∀ x ∈ P.subdomain2, p₂ t x = u t x) := by
  constructor
  · rintro ⟨hp₁, hp₂⟩
    exact decomposition_theorem_two hu hp₁ hp₂
  · rintro ⟨heq1, heq2⟩
    rcases isSubdomain1DecompSolOn_iff.mp
        (isSubdomain1DecompSol_iff.mp hu.subdomain1DecompSol) with
      ⟨hu1_w, hu1_0, hu1_t0, hu1_A, hu1_flux⟩
    rcases isSubdomain2DecompSolOn_iff.mp
        (isSubdomain2DecompSol_iff.mp hu.subdomain2DecompSol) with
      ⟨hu2_w, hu2_0, hu2_t0, hu2_flux, hu2_B⟩
    have h0Ici : (0 : ℝ) ∈ Ici 0 := le_rfl
    have hEqOn1 : EqOn (uncurry u) (uncurry p₁) (Ici 0 ×ˢ P.subdomain1) :=
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (heq1 t ht x hx).symm
    have hEqOn2 : EqOn (uncurry u) (uncurry p₂) (Ici 0 ×ˢ P.subdomain2) :=
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (heq2 t ht x hx).symm
    have hx1B_1 : P.X₁B ∈ P.subdomain1 := ⟨P.lt_sub1.le, le_rfl⟩
    have hx1B_2 : P.X₁B ∈ P.subdomain2 := ⟨P.lt_overlap.le, P.lt_right.le⟩
    have hx2A_1 : P.X₂A ∈ P.subdomain1 := ⟨P.lt_left.le, P.lt_overlap.le⟩
    have hx2A_2 : P.X₂A ∈ P.subdomain2 := ⟨le_rfl, P.lt_sub2.le⟩
    refine ⟨isSubdomain1DecompSol_iff.mpr <| isSubdomain1DecompSolOn_iff.mpr
        ⟨hu1_w.congrOn hEqOn1,
          fun x hx ↦ (heq1 0 h0Ici x hx).trans (hu1_0 x hx),
          fun x hx ↦ by
            rw [timeDerivWithin_congrOn (v := u) h0Ici fun τ hτ ↦ heq1 τ hτ x hx]
            exact hu1_t0 x hx,
          fun t ht ↦ (heq1 t ht P.X₁A ⟨le_rfl, P.lt_sub1.le⟩).trans (hu1_A t ht),
          fun t ht ↦ ?_⟩,
      isSubdomain2DecompSol_iff.mpr <| isSubdomain2DecompSolOn_iff.mpr
        ⟨hu2_w.congrOn hEqOn2,
          fun x hx ↦ (heq2 0 h0Ici x hx).trans (hu2_0 x hx),
          fun x hx ↦ by
            rw [timeDerivWithin_congrOn (v := u) h0Ici fun τ hτ ↦ heq2 τ hτ x hx]
            exact hu2_t0 x hx,
          fun t ht ↦ ?_,
          fun t ht ↦ (heq2 t ht P.X₂B ⟨P.lt_sub2.le, le_rfl⟩).trans (hu2_B t ht)⟩⟩
    · rw [spaceDerivWithin_congrOn (v := u) hx1B_1 (fun y hy ↦ heq1 t ht y hy),
        spaceDerivWithin_congrOn (v := u) hx1B_2 (fun y hy ↦ heq2 t ht y hy)]
      exact hu1_flux t ht
    · rw [spaceDerivWithin_congrOn (v := u) hx2A_2 (fun y hy ↦ heq2 t ht y hy),
        spaceDerivWithin_congrOn (v := u) hx2A_1 (fun y hy ↦ heq1 t ht y hy)]
      exact hu2_flux t ht

/-- General $N$-subdomain overlapping decomposition uniqueness (`N = n + 1`) on a finite horizon
`[0, T]` (`0 ≤ T`): if `u` is the true solution of the original wave IBVP on
`[0, T] ×ˢ [XA 0, XB n]` and `p` solves the Neumann-coupled chain system on `C : OverlapChain n`,
then every subdomain solution `p i` agrees identically with `u` on `[0, T] ×ˢ Ω_i`. -/
theorem decomposition_theorem_chain_Icc {n : ℕ} {C : OverlapChain n} {a T : ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hu : IsTrueSolutionOn a (C.XA 0) (C.XB (Fin.last n)) (Icc 0 T) f_A f_B u)
    (hp : C.IsChainDecompSolOn a (Icc 0 T) f_A f_B p)
    (i : Fin (n + 1)) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ C.subdomain i) :
    p i t x = u t x := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · rcases isTrueSolutionOn_iff.mp hu with ⟨_, hu_0, _, _, _⟩
    rcases C.isChainDecompSolOn_iff.mp hp with ⟨_, hp_0, _, _, _, _, _⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hp_0 i x hx, hu_0 x (C.subdomain_subset_domain i hx)]
  · have hglue := C.isTrueSolutionOn_glueChain_of_isChainDecompSolOn_Icc hTpos hp
    have hovIcc : ∀ j : Fin n, ∀ τ ∈ Icc 0 T, ∀ y ∈ Icc (C.XA j.succ) (C.XB j.castSucc),
        p j.castSucc τ y = p j.succ τ y := fun j τ hτ y hy ↦
      C.eqOn_overlap_of_isChainDecompSolOn_Icc hT hp j hτ
        ((C.subdomain_inter_succ j).symm ▸ hy)
    have heq := eqOn_of_isTrueSolutionOn_Icc hT C.lt_dom hglue hu ht
      (C.subdomain_subset_domain i hx)
    rwa [glueChainFun_eq_of_mem n C.adj_overlap hovIcc ht hx] at heq

/-- General $N$-subdomain overlapping decomposition uniqueness (`N = n + 1`) on `[0, +∞)`: if `u`
is the true solution of the original wave IBVP on `[0, +∞) ×ˢ [XA 0, XB n]` and `p` solves the
Neumann-coupled chain system on `C : OverlapChain n`, then every subdomain solution `p i` agrees
identically with `u` on `[0, +∞) ×ˢ Ω_i`. -/
theorem decomposition_theorem_chain {n : ℕ} {C : OverlapChain n} {a : ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ}
    (hu : IsTrueSolution a (C.XA 0) (C.XB (Fin.last n)) f_A f_B u)
    (hp : C.IsChainDecompSol a f_A f_B p)
    (i : Fin (n + 1)) {t x : ℝ} (ht : t ∈ Ici 0) (hx : x ∈ C.subdomain i) :
    p i t x = u t x := by
  have hglue := C.isTrueSolution_glueChain_of_isChainDecompSol hp
  have hovIcc : ∀ j : Fin n, ∀ τ ∈ Ici 0, ∀ y ∈ Icc (C.XA j.succ) (C.XB j.castSucc),
      p j.castSucc τ y = p j.succ τ y := fun j τ hτ y hy ↦
    C.eqOn_overlap_of_isChainDecompSol hp j hτ ((C.subdomain_inter_succ j).symm ▸ hy)
  have heq := eqOn_of_isTrueSolution C.lt_dom hglue hu ht (C.subdomain_subset_domain i hx)
  rwa [glueChainFun_eq_of_mem n C.adj_overlap hovIcc ht hx] at heq

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness on $[0, 1] \times [0, 3]$ with partition $\Omega_1 = [0, 2]$ and
$\Omega_2 = [1, 3]$: the right-moving cubic causal wave $u(t, x) = \max(t - x, 0)^3$ with unit
wave speed $a = 1$ satisfies `IsTrueSolutionOn`, `IsSubdomain1DecompSolOn`, and
`IsSubdomain2DecompSolOn` simultaneously, has homogeneous right Dirichlet data $f_B = 0$ on
$[0, 1]$, and attains the strictly positive value $u(1, 0) = 1$. -/
theorem decomposition_nonvacuous_witness :
    let P : OverlapPartition2 := ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
    let f_A : ℝ → ℝ := fun t ↦ max t 0 ^ 3
    let u : ℝ → ℝ → ℝ := fun t x ↦ max (t - x) 0 ^ 3
    IsTrueSolutionOn 1 P.X₁A P.X₂B (Icc 0 1) f_A 0 u ∧
      IsSubdomain1DecompSolOn P 1 (Icc 0 1) f_A u u ∧
      IsSubdomain2DecompSolOn P 1 (Icc 0 1) 0 u u ∧
      u 1 P.X₁A = 1 := by
  dsimp only
  let P : OverlapPartition2 := ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  have hu_eq : (fun t x : ℝ ↦ max (t - x) 0 ^ 3) = rightCausalWave 1 0 posCube := by
    ext t x
    simp [rightCausalWave_apply, posCube_def]
  have hfA_eq : (fun t : ℝ ↦ max t 0 ^ 3) = posCube := by
    ext t
    simp [posCube_def]
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hΩ : UniqueDiffOn ℝ (Icc P.X₁A P.X₂B) := uniqueDiffOn_Icc P.lt_dom
  have hφ0 : ∀ s ≤ 0, posCube s = 0 := fun _ hs ↦ posCube_of_nonpos hs
  have htrue : IsTrueSolutionOn 1 P.X₁A P.X₂B (Icc 0 1) posCube 0
      (rightCausalWave 1 0 posCube) := by
    refine isTrueSolutionOn_iff.mpr
      ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hI hΩ,
        fun x hx ↦ rightCausalWave_zero_time hφ0 1 hx.1,
        fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time hφ0
          (contDiff_posCube.differentiable two_ne_zero) hI ⟨le_rfl, zero_le_one⟩ hx.1,
        fun t _ ↦ by simp [P, rightCausalWave_apply],
        fun t ht ↦ rightCausalWave_eq_zero_of_le hφ0 (by linarith [ht.2])⟩
  refine ⟨by rwa [hu_eq, hfA_eq], ?_, ?_, by norm_num⟩
  · rw [hu_eq, hfA_eq]
    exact htrue.subdomain1DecompSolOn hI
  · rw [hu_eq]
    exact htrue.subdomain2DecompSolOn hI

/-- Semi-infinite $N$-subdomain chain non-vacuity witness for every $n \in \mathbb{N}$
($N = n + 1$ overlapping subdomains $\Omega_i = [i, i + 2]$): the causal cubic traveling wave
$u(t, x) = \max(t - x, 0)^3$ satisfies `IsTrueSolution` and `OverlapChain.IsChainDecompSol` on all
of $[0, +\infty)$ with $u(1, X_{0A}) = 1$. -/
theorem decomposition_chain_nonvacuous_witness (n : ℕ) :
    ∃ (C : OverlapChain n),
      let f_A : ℝ → ℝ := fun t ↦ max t 0 ^ 3
      let f_B : ℝ → ℝ := fun t ↦ max (t - C.XB (Fin.last n)) 0 ^ 3
      let u : ℝ → ℝ → ℝ := fun t x ↦ max (t - x) 0 ^ 3
      IsTrueSolution 1 (C.XA 0) (C.XB (Fin.last n)) f_A f_B u ∧
        C.IsChainDecompSol 1 f_A f_B (fun _ ↦ u) ∧
        u 1 (C.XA 0) = 1 := by
  let C : OverlapChain n :=
    { XA := fun i ↦ (i : ℝ)
      XB := fun i ↦ (i : ℝ) + 2
      lt_sub := fun i ↦ by linarith
      adj_overlap := fun i ↦ by
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        exact ⟨by linarith, by linarith, by linarith⟩ }
  refine ⟨C, ?_⟩
  dsimp only
  have hu_eq : (fun t x : ℝ ↦ max (t - x) 0 ^ 3) = rightCausalWave 1 0 posCube := by
    ext t x
    simp [rightCausalWave_apply, posCube_def]
  have hI : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hΩ : UniqueDiffOn ℝ (Icc (C.XA 0) (C.XB (Fin.last n))) := uniqueDiffOn_Icc C.lt_dom
  have hφ0 : ∀ s ≤ 0, posCube s = 0 := fun _ hs ↦ posCube_of_nonpos hs
  have hXA0 : C.XA 0 = 0 := by simp [C]
  have htrue : IsTrueSolution 1 (C.XA 0) (C.XB (Fin.last n))
      (fun t ↦ max t 0 ^ 3) (fun t ↦ max (t - C.XB (Fin.last n)) 0 ^ 3)
      (fun t x ↦ max (t - x) 0 ^ 3) := by
    rw [isTrueSolution_iff, hu_eq]
    refine isTrueSolutionOn_iff.mpr
      ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hI hΩ,
        fun x hx ↦ rightCausalWave_zero_time hφ0 1 (hXA0 ▸ hx.1),
        fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time hφ0
          (contDiff_posCube.differentiable two_ne_zero) hI (le_rfl : (0 : ℝ) ∈ Ici 0)
          (hXA0 ▸ hx.1),
        fun t _ ↦ by simp [hXA0, rightCausalWave_apply, posCube_def],
        fun t _ ↦ by simp [rightCausalWave_apply, posCube_def]⟩
  refine ⟨htrue, htrue.chainDecompSol, ?_⟩
  simp [hXA0]

/-- Sharpness of Neumann flux coupling in two-subdomain overlapping decomposition: on
$[0, 2] \times [0, 3]$ with $\Omega_1 = [0, 2]$ and $\Omega_2 = [1, 3]$, the trivial function
$q_2 = 0$ solves the wave equation on $[0, 2] \times \Omega_2$ with zero initial conditions,
matching outer Dirichlet data $f_B = 0$ at $X_{2B} = 3$, and homogeneous Neumann flux at
$X_{2A} = 1$, yet $q_2(2, 1) = 0 \ne 1 = u(2, 1)$ because cross-subdomain Neumann transmission at
$X_{2A} = 1$ is omitted. -/
theorem decomposition_neumann_coupling_sharpness_witness :
    let P : OverlapPartition2 := ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
    let f_A : ℝ → ℝ := fun t ↦ max t 0 ^ 3
    let u : ℝ → ℝ → ℝ := fun t x ↦ max (t - x) 0 ^ 3
    let q₂ : ℝ → ℝ → ℝ := 0
    IsTrueSolutionOn 1 P.X₁A P.X₂B (Icc 0 2) f_A 0 u ∧
      IsWave1DSolOn 1 (Icc 0 2) P.subdomain2 q₂ ∧
      (∀ x ∈ P.subdomain2, q₂ 0 x = 0) ∧
      (∀ x ∈ P.subdomain2, timeDerivWithin (Icc 0 2) q₂ 0 x = 0) ∧
      (∀ t ∈ Icc 0 2, q₂ t P.X₂B = 0) ∧
      P.X₂A ∈ P.subdomain2 ∧ (2 : ℝ) ∈ Icc 0 2 ∧
      q₂ 2 P.X₂A ≠ u 2 P.X₂A := by
  dsimp only
  let P : OverlapPartition2 := ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  have hu_eq : (fun t x : ℝ ↦ max (t - x) 0 ^ 3) = rightCausalWave 1 0 posCube := by
    ext t x
    simp [rightCausalWave_apply, posCube_def]
  have hfA_eq : (fun t : ℝ ↦ max t 0 ^ 3) = posCube := by
    ext t
    simp [posCube_def]
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc zero_lt_two
  have hΩ : UniqueDiffOn ℝ (Icc P.X₁A P.X₂B) := uniqueDiffOn_Icc P.lt_dom
  have hφ0 : ∀ s ≤ 0, posCube s = 0 := fun _ hs ↦ posCube_of_nonpos hs
  have htrue : IsTrueSolutionOn 1 P.X₁A P.X₂B (Icc 0 2) posCube 0
      (rightCausalWave 1 0 posCube) := by
    refine isTrueSolutionOn_iff.mpr
      ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hI hΩ,
        fun x hx ↦ rightCausalWave_zero_time hφ0 1 hx.1,
        fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time hφ0
          (contDiff_posCube.differentiable two_ne_zero) hI ⟨le_rfl, zero_le_two⟩ hx.1,
        fun t _ ↦ by simp [P, rightCausalWave_apply],
        fun t ht ↦ rightCausalWave_eq_zero_of_le hφ0 (by linarith [ht.2])⟩
  refine ⟨by rwa [hu_eq, hfA_eq], IsWave1DSolOn.zero 1 (Icc 0 2) P.subdomain2,
    fun _ _ ↦ rfl, fun x _ ↦ timeDerivWithin_zero (Icc 0 2) 0 x, fun _ _ ↦ rfl,
    ⟨le_rfl, P.lt_sub2.le⟩, ⟨zero_le_two, le_rfl⟩, ?_⟩
  norm_num [P]

end Papers.arxiv_2203_10477
