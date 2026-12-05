module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v1,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.PrescribedZerosPotential

import Papers.arxiv_2208_03706.BlaschkeFSpace
import Papers.arxiv_2208_03706.PrescribedZerosProp
import Papers.arxiv_2208_03706.SpaceEmbeddings

/-!
# Prescribed-Zero Solutions of $f'' + A f = 0$ in $F(p, p-2, s) \cap H^\infty(\mathbb{D})$

Subspace hypothesis verification for $X = F(p, p-2, s)$, main existence theorems for nontrivial
solutions $f \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$ of $f'' + A f = 0$ on the open unit disc
$\mathbb{D}$ with prescribed separated $s$-Carleson zero sequences and $N_{q, s}$ ($s$-Carleson)
analytic potentials $A$, $H^\infty_2$ pointwise growth comparisons, and concrete intended-domain
non-vacuity benchmarks on the dyadic radial sequence $z_n = 1 - 2^{-(n+1)}$, proved in Lean with
standard axioms for Guanlong Bao and Fangqin Ye, *"A Carleson type measure and a family of Möbius
invariant function spaces"* (`arXiv:2208.03706v1`).

## Main declarations
- **Zero-sequence nontriviality & $Q_s$ / $N_{2, s}$ weight identities**:
  `HasZeroSequenceOnDisk.exists_mem_ball_ne_zero`,
  `HasZeroSequenceOnDisk.not_forall_eq_zero_on_ball`,
  `HasZeroSequenceOnDisk.zero_set_inter_ball_eq`, `fSpaceEnergy_two_eq`, `nSpaceMeasure_two_eq`.
- **Subspace criteria verification for $X = F(p, p-2, s)$**:
  `blaschke_memFSpace_of_pseudoHyperbolicDist_le`, `fSpaceSubmodule_blaschke_perturbation`,
  `fSpaceSubmodule_cexp_const_mul_mul`, `fSpaceSubmodule_mul_of_memDiskHInfty`,
  `fSpaceSubmodule_satisfies_subspace_criteria`, `exists_secondOrderODESolution_fSpaceSubmodule`,
  `exists_secondOrderODESolution_fSpaceSubmodule_remark1`.
- **Main prescribed-zero existence theorems in $F(p, p-2, s) \cap H^\infty$ and
  $Q_s \cap H^\infty$**:
  `exists_secondOrderODESolution_memFSpace_sq`, `exists_secondOrderODESolution_memFSpace`,
  `exists_secondOrderODESolution_of_one_lt`, `exists_secondOrderODESolution_of_one_lt_sq`,
  `exists_secondOrderODESolution_qSpace`, `exists_secondOrderODESolution_qSpace_sq`,
  `exists_secondOrderODESolution_of_two_le`.
- **Potential growth comparison ($N_{q, s} \subseteq H^\infty_2$) and dyadic non-vacuity**:
  `memDiskGrowthSpace_two_of_isSCarlesonMeasure_nSpaceMeasure`,
  `memDiskGrowthSpace_two_of_sCarleson_of_max_lt`,
  `exists_secondOrderODESolution_memFSpace_with_growth`,
  `exists_secondOrderODESolution_memFSpace_dyadicRadialSeq`,
  `exists_secondOrderODESolution_qSpace_dyadicRadialSeq`,
  `exists_secondOrderODESolution_dyadicRadialSeq`.

## Source correspondence
`main.tex` (`arXiv:2208.03706v1`), Section 4:
- Theorem F (`\label{JGranne}`, lines 666–668): `exists_secondOrderODESolution_qSpace`.
- Theorem G (`\label{Ye}`, lines 683–685): `exists_secondOrderODESolution_of_one_lt`.
- Proposition 4.1 verification for $X = F(p, p-2, s)$ (lines 703–716):
  `fSpaceSubmodule_blaschke_perturbation`, `fSpaceSubmodule_satisfies_subspace_criteria`,
  `exists_secondOrderODESolution_fSpaceSubmodule`.
- Theorem 4.2 (`\label{Bao-Fp1}`, lines 696–728):
  `exists_secondOrderODESolution_memFSpace`, `exists_secondOrderODESolution_memFSpace_sq`.
- Potential growth comparison remark (lines 730–735):
  `memDiskGrowthSpace_two_of_isSCarlesonMeasure_nSpaceMeasure`,
  `memDiskGrowthSpace_two_of_sCarleson_of_max_lt`,
  `exists_secondOrderODESolution_memFSpace_with_growth`.

## Formalization notes
None.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. Zero-Sequence Nontriviality and $Q_s$ / $N_{2, s}$ Weight Identities -/

section ZeroSequenceAndQSpaceHelpers

private lemma priv_pos_of_max_lt {p s : ℝ} (hs0 : 0 < s) (hp : max s (1 - s) < p) : 0 < p :=
  hs0.trans ((le_max_left s (1 - s)).trans_lt hp)

/-- Any function $f$ admitting a prescribed zero sequence on $\mathbb{D}$ is nonzero at some point
of $\mathbb{D}$. -/
theorem HasZeroSequenceOnDisk.exists_mem_ball_ne_zero {f : ℂ → ℂ} {ι : Type*} {z : ι → ℂ}
    (hf : HasZeroSequenceOnDisk f z) : ∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0 := hf.2.2.1

/-- Any function $f$ admitting a prescribed zero sequence on $\mathbb{D}$ is not identically zero
on $\mathbb{D}$. -/
theorem HasZeroSequenceOnDisk.not_forall_eq_zero_on_ball {f : ℂ → ℂ} {ι : Type*} {z : ι → ℂ}
    (hf : HasZeroSequenceOnDisk f z) : ¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0 := fun hall ↦ by
  obtain ⟨w, hw, hne⟩ := hf.exists_mem_ball_ne_zero; exact hne (hall w hw)

/-- Exact zero-locus identification on $\mathbb{D}$: if `HasZeroSequenceOnDisk f z`, then the zero
set of $f$ in $\mathbb{D}$ is precisely `Set.range z`. -/
theorem HasZeroSequenceOnDisk.zero_set_inter_ball_eq {f : ℂ → ℂ} {ι : Type*} {z : ι → ℂ}
    (hf : HasZeroSequenceOnDisk f z) : {w ∈ ball (0 : ℂ) 1 | f w = 0} = Set.range z := by
  rcases hasZeroSequenceOnDisk_iff.mp hf with ⟨hz_ball, _, _, hzero_iff, _⟩
  ext w; simp only [Set.mem_sep_iff, Set.mem_range]
  exact ⟨fun ⟨hw, hfw⟩ ↦ let ⟨n, hn⟩ := (hzero_iff w hw).mp hfw; ⟨n, hn.symm⟩,
    fun ⟨n, hn⟩ ↦ hn ▸ ⟨hz_ball n, (hzero_iff (z n) (hz_ball n)).mpr ⟨n, rfl⟩⟩⟩

/-- Explicit $Q_s$ Dirichlet–Möbius energy formula at $p = 2$:
`fSpaceEnergy 2 s f` coincides with $\sup_{a \in \mathbb{D}} \int_{\mathbb{D}} \|f'(z)\|^2
(1 - \|\sigma_a(z)\|^2)^s\,dm(z)$. -/
theorem fSpaceEnergy_two_eq (s : ℝ) (f : ℂ → ℂ) :
    fSpaceEnergy 2 s f = ⨆ a ∈ ball (0 : ℂ) 1, ∫⁻ z, ENNReal.ofReal
      (‖deriv f z‖ ^ 2 * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea := by
  rw [fSpaceEnergy_def]
  refine iSup_congr fun a ↦ iSup_congr fun _ ↦ lintegral_congr fun z ↦ ?_
  rw [Real.rpow_two, sub_self, Real.rpow_zero, mul_one]

/-- Explicit $N_{2, s}$ weighted area measure identity at $q = 2$: `nSpaceMeasure 2 s A` has
density $\|A(z)\|^2 (1 - \|z\|^2)^{2 + s}$ with respect to normalized area measure on
$\mathbb{D}$. -/
theorem nSpaceMeasure_two_eq (s : ℝ) (A : ℂ → ℂ) :
    nSpaceMeasure 2 s A = Complex.diskArea.withDensity
      (fun z ↦ ENNReal.ofReal (‖A z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ (2 + s))) := by
  rw [nSpaceMeasure_def]; congr 1; ext z
  rw [Real.rpow_two, show (2 : ℝ) * 2 - 2 + s = 2 + s by ring]

end ZeroSequenceAndQSpaceHelpers

/-! ### 2. Subspace Prescribed-Zero Hypotheses for $X = F(p, p-2, s)$ -/

section SubspaceVerificationForFSpace

/-- **Pseudo-hyperbolic perturbation stability of Blaschke products in $F(p, p-2, s)$**: for
$0 < s < 1$, $p > \max\{s, 1 - s\}$, and $r < 1$, if $B \in F(p, p-2, s)$ and $I$ are Blaschke
products on $\mathbb{D}$ whose zero families $(a_k)$ and $(b_k)$ satisfy $\rho(a_k, b_k) \le r$
for every index $k$, then $I \in F(p, p-2, s)$. -/
theorem blaschke_memFSpace_of_pseudoHyperbolicDist_le {ι : Type*} {a b : ι → ℂ} {B I : ℂ → ℂ}
    {p s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) (hr1 : r < 1)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B a)
    (hI : Complex.IsDiskBlaschkeProductWithZeros I b)
    (hdist : ∀ k : ι, TauCeti.pseudoHyperbolicExpr (a k) (b k) ≤ r) (hB_mem : MemFSpace p s B) :
    MemFSpace p s I := by
  have ha_car := isSCarlesonMeasure_of_blaschke_memFSpace (priv_pos_of_max_lt hs0 hp) hs0 hs1
    hB hB_mem
  have hb_car := (sCarleson_iff_of_pseudoHyperbolicDist_le hs0.le hr1
    hB.satisfiesDiskBlaschkeCondition.mem_ball hI.satisfiesDiskBlaschkeCondition.mem_ball
    hdist).mp ha_car
  exact blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 hp hI hb_car

/-- Perturbation closure of `fSpaceSubmodule` for $\mathbb{N}$-indexed Blaschke products under
uniform pseudo-hyperbolic shifts $\rho(a_k, b_k) \le r < 1$ when $0 < s < 1$ and
$p > \max\{s, 1 - s\}$. -/
theorem fSpaceSubmodule_blaschke_perturbation {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) {hp_pos : 0 < p}
    {B I : ℂ → ℂ} {a b : ℕ → ℂ} {r : ℝ} (hr1 : r < 1)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B a)
    (hI : Complex.IsDiskBlaschkeProductWithZeros I b)
    (hdist : ∀ k : ℕ, TauCeti.pseudoHyperbolicExpr (a k) (b k) ≤ r)
    (hB_mem : B ∈ fSpaceSubmodule hp_pos s) : I ∈ fSpaceSubmodule hp_pos s :=
  blaschke_memFSpace_of_pseudoHyperbolicDist_le hs0 hs1 hp hr1 hB hI hdist hB_mem

/-- Exponential product closure on `fSpaceSubmodule`: for $p > 0$ and $c \in \mathbb{C}$, if
$B, I \in F(p, p-2, s)$ are interpolating Blaschke products, then
$w \mapsto \exp(c B(w) I(w))$ belongs to `fSpaceSubmodule`. -/
theorem fSpaceSubmodule_cexp_const_mul_mul {p s : ℝ} {hp_pos : 0 < p} (c : ℂ) {B I : ℂ → ℂ}
    (hB_ibp : IsInterpolatingBlaschkeProduct B) (hB : B ∈ fSpaceSubmodule hp_pos s)
    (hI_ibp : IsInterpolatingBlaschkeProduct I) (hI : I ∈ fSpaceSubmodule hp_pos s) :
    (fun w ↦ Complex.exp (c * B w * I w)) ∈ fSpaceSubmodule hp_pos s :=
  (memFSpace_cexp_const_mul_mul_of_isInterpolatingBlaschkeProduct hp_pos c hB_ibp hB hI_ibp hI).2

/-- Bounded-algebra product closure on `fSpaceSubmodule`: for $p > 0$, $H^\infty(\mathbb{D}) \cap
F(p, p-2, s)$ is closed under pointwise multiplication. -/
theorem fSpaceSubmodule_mul_of_memDiskHInfty {p s : ℝ} {hp_pos : 0 < p} {f g : ℂ → ℂ}
    (hf_bdd : MemDiskHInfty f) (hf : f ∈ fSpaceSubmodule hp_pos s)
    (hg_bdd : MemDiskHInfty g) (hg : g ∈ fSpaceSubmodule hp_pos s) :
    MemDiskHInfty (fun w ↦ f w * g w) ∧ (fun w ↦ f w * g w) ∈ fSpaceSubmodule hp_pos s :=
  MemFSpace.mul_of_memDiskHInfty hp_pos hf_bdd hf hg_bdd hg

/-- Complete verification of all abstract subspace prescribed-zero hypotheses for
`X = fSpaceSubmodule hp_pos s` when $0 < s < 1$ and $p > \max\{s, 1 - s\}$. -/
theorem fSpaceSubmodule_satisfies_subspace_criteria {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) (hp_pos : 0 < p) :
    (∀ g ∈ fSpaceSubmodule hp_pos s, DifferentiableOn ℂ g (ball (0 : ℂ) 1)) ∧
    (∀ ⦃B I : ℂ → ℂ⦄ ⦃a b : ℕ → ℂ⦄ ⦃γ r : ℝ⦄,
      Complex.IsDiskBlaschkeProductWithZeros B a → γ ∈ Ioo (0 : ℝ) 1 →
      (∀ m : ℕ, γ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (a n.1) (a m)) →
      Complex.IsDiskBlaschkeProductWithZeros I b → r ∈ Ioo (0 : ℝ) (γ / 2) →
      (∀ k : ℕ, TauCeti.pseudoHyperbolicExpr (a k) (b k) ≤ r) →
      B ∈ fSpaceSubmodule hp_pos s → I ∈ fSpaceSubmodule hp_pos s) ∧
    (∀ ⦃B I : ℂ → ℂ⦄ (c : ℂ),
      IsInterpolatingBlaschkeProduct B → B ∈ fSpaceSubmodule hp_pos s →
      IsInterpolatingBlaschkeProduct I → I ∈ fSpaceSubmodule hp_pos s →
      (fun w ↦ Complex.exp (c * B w * I w)) ∈ fSpaceSubmodule hp_pos s) ∧
    (∀ ⦃f g : ℂ → ℂ⦄,
      MemDiskHInfty f → f ∈ fSpaceSubmodule hp_pos s →
      MemDiskHInfty g → g ∈ fSpaceSubmodule hp_pos s →
      MemDiskHInfty (fun w ↦ f w * g w) ∧ (fun w ↦ f w * g w) ∈ fSpaceSubmodule hp_pos s) :=
  ⟨fun _ hg ↦ hg.1,
    fun _ _ _ _ _ _ hB hγ _ hI hr hdist hB_mem ↦
      fSpaceSubmodule_blaschke_perturbation hs0 hs1 hp (hr.2.trans (by linarith [hγ.2])) hB hI
        hdist hB_mem,
    fun _ _ c hB_ibp hB hI_ibp hI ↦ fSpaceSubmodule_cexp_const_mul_mul c hB_ibp hB hI_ibp hI,
    fun _ _ hf_bdd hf hg_bdd hg ↦ fSpaceSubmodule_mul_of_memDiskHInfty hf_bdd hf hg_bdd hg⟩

/-- Direct instantiation of `exists_secondOrderODESolution_of_subspace` on
`X = fSpaceSubmodule hp_pos s`: for $0 < s < 1$, $p > \max\{s, 1 - s\}$, and any interpolating
Blaschke product $J \in F(p, p-2, s)$ with zero sequence $(z_n)_{n \in \mathbb{N}}$, there exist an
analytic potential $A \in H^\infty_2$ and a nontrivial bounded solution
$f \in H^\infty(\mathbb{D}) \cap F(p, p-2, s)$ of $f'' + A f = 0$ with exact simple zero sequence
$(z_n)_{n \in \mathbb{N}}$. -/
theorem exists_secondOrderODESolution_fSpaceSubmodule {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) {hp_pos : 0 < p}
    {z : ℕ → ℂ} {J : ℂ → ℂ} (hJ : IsInterpolatingBlaschkeProductWithZeros J z)
    (hJX : J ∈ fSpaceSubmodule hp_pos s) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 2 A ∧
      ∃ f : ℂ → ℂ, MemDiskHInfty f ∧ f ∈ fSpaceSubmodule hp_pos s ∧
        IsSecondOrderODESolution A f ∧ HasZeroSequenceOnDisk f z := by
  obtain ⟨hhol, ha, hb, hc⟩ := fSpaceSubmodule_satisfies_subspace_criteria hs0 hs1 hp hp_pos
  exact exists_secondOrderODESolution_of_subspace hhol ha hb hc hJ hJX

/-- Direct instantiation of the Carleson–Newman subspace criterion
`exists_secondOrderODESolution_of_subspace_remark1` on `X = fSpaceSubmodule hp_pos s` for
$0 < s < 1$ and $p > \max\{s, 1 - s\}$. -/
theorem exists_secondOrderODESolution_fSpaceSubmodule_remark1 {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) {hp_pos : 0 < p}
    {z : ℕ → ℂ} {J : ℂ → ℂ} (hJ : IsInterpolatingBlaschkeProductWithZeros J z)
    (hJX : J ∈ fSpaceSubmodule hp_pos s) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 2 A ∧
      ∃ f : ℂ → ℂ, MemDiskHInfty f ∧ f ∈ fSpaceSubmodule hp_pos s ∧
        IsSecondOrderODESolution A f ∧ HasZeroSequenceOnDisk f z :=
  exists_secondOrderODESolution_of_subspace_remark1 (X := fSpaceSubmodule hp_pos s)
    (fun _ hg ↦ hg.1)
    (fun _ _ _ _ _ hB hI hr hdist hB_mem ↦
      fSpaceSubmodule_blaschke_perturbation hs0 hs1 hp hr.2 hB.1 hI (fun k ↦ (hdist k).le) hB_mem)
    (fun _ _ c hB_ibp hB hI_cn hI ↦
      (memFSpace_cexp_const_mul_mul_of_isCarlesonNewmanBlaschkeProduct
        hp_pos c hB_ibp hB hI_cn hI).2)
    (fun _ _ hf_bdd hf hg_bdd hg ↦ fSpaceSubmodule_mul_of_memDiskHInfty hf_bdd hf hg_bdd hg)
    hJ hJX

end SubspaceVerificationForFSpace

/-! ### 3. Main Prescribed-Zero Second-Order ODE Theorems in $F(p, p-2, s)$ and $Q_s$ -/

section MainPrescribedZeroTheorems

/-- **Prescribed-zero second-order ODE existence in $F(p, p-2, s) \cap H^\infty$** (squared-weight
$s$-Carleson zero measure): let $0 < s < 1$, $p > \max\{s, 1 - s\}$, and $q > \max\{s, 1 - s\}$.
If $(z_n)_{n \in \mathbb{N}}$ is a separated sequence in $\mathbb{D}$ such that
$\sum_{n=0}^\infty (1 - \|z_n\|^2)^s \delta_{z_n}$ is an $s$-Carleson measure, then there exist an
analytic coefficient $A \in H(\mathbb{D})$ such that $\|A(z)\|^q (1 - \|z\|^2)^{2q - 2 + s}\,dm(z)$
is an $s$-Carleson measure (`MemNSpace q s A`) and a nontrivial solution
$f \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$ of $f'' + A f = 0$ whose exact simple zero sequence
on $\mathbb{D}$ is $(z_n)_{n \in \mathbb{N}}$. -/
theorem exists_secondOrderODESolution_memFSpace_sq {p q s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) (hq : max s (1 - s) < q)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace q s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧ MemFSpace p s f ∧ MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧ (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧
      HasZeroSequenceOnDisk f z := by
  have hp_pos : 0 < p := priv_pos_of_max_lt hs0 hp
  have hq_pos : 0 < q := priv_pos_of_max_lt hs0 hq
  have hz_unif : Complex.IsUniformlySeparatedSeq z :=
    isUniformlySeparatedSeq_of_isSeparatedSeq_of_isSCarlesonMeasure hs0 hs1.le hsep hcarl
  let J : ℂ → ℂ := Complex.blaschkeSeqMap (1 : Circle) z
  have hJ : IsInterpolatingBlaschkeProductWithZeros J z :=
    ⟨isDiskBlaschkeProductWithZeros_blaschkeSeqMap (1 : Circle) hz_unif.isBlaschkeSeq, hz_unif⟩
  obtain ⟨γ₁, hγ₁, C_const, η, J₁, h, A, f, hprod, hdist, hη_unif, hJ₁, hh_eq, hf_eq,
    hA_diff, _, hvan, hA_eq, hf_bdd, hode, hf_zeros⟩ :=
    exists_secondOrderODE_blaschke_decomposition hJ
  have hcarl_η : IsSCarlesonMeasure s (seqCarlesonMeasureSq s η) :=
    (sCarleson_iff_of_pseudoHyperbolicDist_le hs0.le (by linarith [hγ₁.2])
      hsep.1 hη_unif.isBlaschkeSeq.1 hdist).mp hcarl
  have hJ_p : MemFSpace p s J := blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 hp hJ.1 hcarl
  have hJ₁_p : MemFSpace p s J₁ := blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 hp hJ₁.1 hcarl_η
  have hJ_q : MemFSpace q s J := blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 hq hJ.1 hcarl
  have hJ₁_q : MemFSpace q s J₁ := blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 hq hJ₁.1 hcarl_η
  obtain ⟨hA_ns, hA_carl, _, hf_fs⟩ :=
    memNSpace_potential_of_decomposition hp_pos hq_pos hs0 hγ₁ C_const hprod hcarl
      hJ hJ₁ hJ_p hJ₁_p hJ_q hJ₁_q hh_eq hf_eq hA_diff hvan hA_eq
  exact ⟨A, f, hA_diff, hA_ns, hA_carl, hf_fs, hf_bdd, hode,
    hf_zeros.not_forall_eq_zero_on_ball, hf_zeros⟩

/-- **Prescribed-zero second-order ODE existence in $F(p, p-2, s) \cap H^\infty$**: suppose
$0 < s < 1$, $p > \max\{s, 1 - s\}$, and $q > \max\{s, 1 - s\}$. If $(z_n)_{n \in \mathbb{N}}$ is a
separated sequence in $\mathbb{D}$ such that $\sum_{n=0}^\infty (1 - \|z_n\|)^s \delta_{z_n}$ is an
$s$-Carleson measure, then there exist an analytic coefficient $A \in H(\mathbb{D})$ such that
$\|A(z)\|^q (1 - \|z\|^2)^{2q - 2 + s}\,dm(z)$ is an $s$-Carleson measure (`MemNSpace q s A`) and a
nontrivial solution $f \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$ of $f'' + A f = 0$ whose exact
simple zero sequence on $\mathbb{D}$ is $(z_n)_{n \in \mathbb{N}}$. -/
theorem exists_secondOrderODESolution_memFSpace {p q s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) (hq : max s (1 - s) < q)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace q s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧ MemFSpace p s f ∧ MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧ (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧
      HasZeroSequenceOnDisk f z :=
  exists_secondOrderODESolution_memFSpace_sq hs0 hs1 hp hq hsep
    ((isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le hsep.1).mpr hcarl)

/-- **Prescribed-zero second-order ODE existence in the supercritical exponent range $p > 1$,
$q > 1$**: let $0 < s < 1$, $1 < p$, and $1 < q$. For every separated sequence
$(z_n)_{n \in \mathbb{N}}$ in $\mathbb{D}$ such that
$\sum_{n=0}^\infty (1 - \|z_n\|)^s \delta_{z_n}$ is an $s$-Carleson measure, there exist an
analytic coefficient $A \in H(\mathbb{D})$ with $\|A(z)\|^q (1 - \|z\|^2)^{2q - 2 + s}\,dm(z)$ an
$s$-Carleson measure and a nontrivial solution $f \in F(p, p-2, s) \cap H^\infty(\mathbb{D})$ of
$f'' + A f = 0$ whose exact simple zero sequence on $\mathbb{D}$ is $(z_n)_{n \in \mathbb{N}}$. -/
theorem exists_secondOrderODESolution_of_one_lt {p q s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 < p) (hq : 1 < q)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace q s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧ MemFSpace p s f ∧ MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧ (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧
      HasZeroSequenceOnDisk f z := by
  have hmax_lt_one : max s (1 - s) < 1 := max_lt hs1 (sub_lt_self 1 hs0)
  exact exists_secondOrderODESolution_memFSpace hs0 hs1
    (hmax_lt_one.trans hp) (hmax_lt_one.trans hq) hsep hcarl

/-- Squared-weight counterpart of `exists_secondOrderODESolution_of_one_lt`. -/
theorem exists_secondOrderODESolution_of_one_lt_sq {p q s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 < p) (hq : 1 < q)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace q s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧ MemFSpace p s f ∧ MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧ (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧
      HasZeroSequenceOnDisk f z :=
  exists_secondOrderODESolution_of_one_lt hs0 hs1 hp hq hsep
    ((isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le hsep.1).mp hcarl)

/-- **Gröhn's prescribed-zero second-order ODE theorem in $Q_s \cap H^\infty(\mathbb{D})$** across
the full range $0 < s \le 1$: if $(z_n)_{n \in \mathbb{N}}$ is a separated sequence in $\mathbb{D}$
such that $\sum_{n=0}^\infty (1 - \|z_n\|)^s \delta_{z_n}$ is an $s$-Carleson measure, then there
exist an analytic coefficient $A \in H(\mathbb{D})$ such that
$\|A(z)\|^2 (1 - \|z\|^2)^{2 + s}\,dm(z)$ (`nSpaceMeasure 2 s A`) is an $s$-Carleson measure and a
nontrivial solution $f \in Q_s \cap H^\infty(\mathbb{D})$ (`MemFSpace 2 s f ∧ MemDiskHInfty f`) of
$f'' + A f = 0$ whose exact simple zero sequence on $\mathbb{D}$ is $(z_n)_{n \in \mathbb{N}}$. -/
theorem exists_secondOrderODESolution_qSpace {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace 2 s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure 2 s A) ∧ MemFSpace 2 s f ∧ MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧ (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧
      HasZeroSequenceOnDisk f z := by
  rcases lt_or_eq_of_le hs1 with hslt | rfl
  · exact exists_secondOrderODESolution_of_one_lt hs0 hslt one_lt_two one_lt_two hsep hcarl
  · obtain ⟨A, f, hA_diff, hA_ns, hA_carl, hf_fs, hf_bdd, hode, hf_zeros⟩ :=
      exists_secondOrderODESolution_qs_one hsep hcarl
    exact ⟨A, f, hA_diff, hA_ns, hA_carl, hf_fs, hf_bdd, hode,
      hf_zeros.not_forall_eq_zero_on_ball, hf_zeros⟩

/-- Squared-weight counterpart of `exists_secondOrderODESolution_qSpace` across $0 < s \le 1$. -/
theorem exists_secondOrderODESolution_qSpace_sq {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace 2 s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure 2 s A) ∧ MemFSpace 2 s f ∧ MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧ (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧
      HasZeroSequenceOnDisk f z :=
  exists_secondOrderODESolution_qSpace hs0 hs1 hsep
    ((isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le hsep.1).mp hcarl)

/-- Unified prescribed-zero second-order ODE existence across the full endpoint-inclusive range
$0 < s \le 1$ whenever $p \ge 2$ and $q \ge 2$. -/
theorem exists_secondOrderODESolution_of_two_le {p q s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hp : 2 ≤ p) (hq : 2 ≤ q)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace q s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧ MemFSpace p s f ∧ MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧ (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧
      HasZeroSequenceOnDisk f z := by
  rcases lt_or_eq_of_le hs1 with hslt | rfl
  · exact exists_secondOrderODESolution_of_one_lt hs0 hslt
      (one_lt_two.trans_le hp) (one_lt_two.trans_le hq) hsep hcarl
  · obtain ⟨A, f, hA_diff, hA_ns, hA_carl, hf_fs, hf_bdd, hode, hf_zeros⟩ :=
      exists_secondOrderODESolution_s_one_of_two_le hp hq hsep hcarl
    exact ⟨A, f, hA_diff, hA_ns, hA_carl, hf_fs, hf_bdd, hode,
      hf_zeros.not_forall_eq_zero_on_ball, hf_zeros⟩

end MainPrescribedZeroTheorems

/-! ### 4. $N_{q, s} \subseteq H^\infty_2$ Potential Growth Comparison and Dyadic Non-Vacuity -/

section GrowthComparisonAndNonVacuity

/-- **Pointwise $H^\infty_2$ growth bound from $s$-Carleson potential regularity**: for all $q > 0$,
$s > 0$, and $A \in H(\mathbb{D})$, if `nSpaceMeasure q s A` is an $s$-Carleson measure, then
$A \in N_{q, s}$ and $A \in H^\infty_2$, i.e., $\sup_{w \in \mathbb{D}} (1 - \|w\|^2)^2 \|A(w)\| <
\infty$. -/
theorem memDiskGrowthSpace_two_of_isSCarlesonMeasure_nSpaceMeasure {q s : ℝ}
    (hq : 0 < q) (hs : 0 < s) {A : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) 1))
    (hcarl : IsSCarlesonMeasure s (nSpaceMeasure q s A)) :
    MemNSpace q s A ∧ MemDiskGrowthSpace 2 A ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ 2 * ‖A w‖ ≤ M := by
  have hns : MemNSpace q s A := (memNSpace_iff_isSCarlesonMeasure_nSpaceMeasure hs hA).mpr hcarl
  have hgr : MemDiskGrowthSpace 2 A := memDiskGrowthSpace_two_of_memNSpace hq hs hns
  refine ⟨hns, hgr, diskGrowthNorm 2 A, ENNReal.toReal_nonneg, fun w hw ↦ ?_⟩
  simpa only [Real.rpow_two] using hgr.weighted_norm_le hw

/-- Specialization of `memDiskGrowthSpace_two_of_isSCarlesonMeasure_nSpaceMeasure` to exponents
$0 < s$ and $q > \max\{s, 1 - s\}$: the $s$-Carleson condition on
$\|A(z)\|^q (1 - \|z\|^2)^{2q - 2 + s}\,dm(z)$ implies the $H^\infty_2$ growth condition
`MemDiskGrowthSpace 2 A` of the abstract subspace prescribed-zero criterion. -/
theorem memDiskGrowthSpace_two_of_sCarleson_of_max_lt {q s : ℝ}
    (hs0 : 0 < s) (hq : max s (1 - s) < q) {A : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) 1))
    (hcarl : IsSCarlesonMeasure s (nSpaceMeasure q s A)) :
    MemDiskGrowthSpace 2 A :=
  (memDiskGrowthSpace_two_of_isSCarlesonMeasure_nSpaceMeasure
    (priv_pos_of_max_lt hs0 hq) hs0 hA hcarl).2.1

/-- Combined existence and $H^\infty_2$ growth theorem: the analytic potential $A$ constructed in
`exists_secondOrderODESolution_memFSpace` simultaneously satisfies `MemNSpace q s A`,
`IsSCarlesonMeasure s (nSpaceMeasure q s A)`, and `MemDiskGrowthSpace 2 A`. -/
theorem exists_secondOrderODESolution_memFSpace_with_growth {p q s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) (hq : max s (1 - s) < q)
    {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z)) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace q s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧ MemDiskGrowthSpace 2 A ∧
      MemFSpace p s f ∧ MemDiskHInfty f ∧ IsSecondOrderODESolution A f ∧
      (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧ HasZeroSequenceOnDisk f z := by
  obtain ⟨A, f, hA_diff, hA_ns, hA_carl, hf_fs, hf_bdd, hode, hne, hf_zeros⟩ :=
    exists_secondOrderODESolution_memFSpace hs0 hs1 hp hq hsep hcarl
  exact ⟨A, f, hA_diff, hA_ns, hA_carl,
    memDiskGrowthSpace_two_of_memNSpace (priv_pos_of_max_lt hs0 hq) hs0 hA_ns,
    hf_fs, hf_bdd, hode, hne, hf_zeros⟩

/-- Concrete intended-domain instantiation of `exists_secondOrderODESolution_memFSpace` on the
infinite dyadic radial sequence $z_n = 1 - 2^{-(n+1)}$ for all $0 < s < 1$,
$p > \max\{s, 1 - s\}$, and $q > \max\{s, 1 - s\}$. -/
theorem exists_secondOrderODESolution_memFSpace_dyadicRadialSeq {p q s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) (hq : max s (1 - s) < q) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace q s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧ MemDiskGrowthSpace 2 A ∧
      MemFSpace p s f ∧ MemDiskHInfty f ∧ IsSecondOrderODESolution A f ∧
      (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧ HasZeroSequenceOnDisk f dyadicRadialSeq :=
  exists_secondOrderODESolution_memFSpace_with_growth hs0 hs1 hp hq isSeparatedSeq_dyadicRadialSeq
    (isSCarlesonMeasure_seqCarlesonMeasureRadial_dyadicRadialSeq hs0)

/-- Concrete intended-domain instantiation of `exists_secondOrderODESolution_qSpace` on the
infinite dyadic radial sequence $z_n = 1 - 2^{-(n+1)}$ across the full range $0 < s \le 1$. -/
theorem exists_secondOrderODESolution_qSpace_dyadicRadialSeq {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ A f : ℂ → ℂ,
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace 2 s A ∧
      IsSCarlesonMeasure s (nSpaceMeasure 2 s A) ∧ MemDiskGrowthSpace 2 A ∧
      MemFSpace 2 s f ∧ MemDiskHInfty f ∧ IsSecondOrderODESolution A f ∧
      (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧ HasZeroSequenceOnDisk f dyadicRadialSeq := by
  obtain ⟨A, f, hA_diff, hA_ns, hA_carl, hf_fs, hf_bdd, hode, hne, hf_zeros⟩ :=
    exists_secondOrderODESolution_qSpace hs0 hs1 isSeparatedSeq_dyadicRadialSeq
      (isSCarlesonMeasure_seqCarlesonMeasureRadial_dyadicRadialSeq hs0)
  exact ⟨A, f, hA_diff, hA_ns, hA_carl,
    memDiskGrowthSpace_two_of_memNSpace zero_lt_two hs0 hA_ns,
    hf_fs, hf_bdd, hode, hne, hf_zeros⟩

/-- **Intended-domain non-vacuity benchmark on `dyadicRadialSeq` ($z_n = 1 - 2^{-(n+1)}$)**: the
infinite radial sequence `dyadicRadialSeq` in $\mathbb{D}$ is separated with $s$-Carleson radial and
squared discrete measures for every $s > 0$, instantiating both the general $F(p, p-2, s) \cap
H^\infty$ prescribed-zero ODE theorem for all $0 < s < 1$, $p > \max\{s, 1 - s\}$,
$q > \max\{s, 1 - s\}$ and the $Q_s \cap H^\infty$ prescribed-zero ODE theorem across the full range
$0 < s \le 1$. -/
theorem exists_secondOrderODESolution_dyadicRadialSeq :
    (Set.range dyadicRadialSeq).Infinite ∧
    IsSeparatedSeq dyadicRadialSeq ∧
    (∀ s : ℝ, 0 < s → IsSCarlesonMeasure s (seqCarlesonMeasureRadial s dyadicRadialSeq)) ∧
    (∀ p q s : ℝ, 0 < s → s < 1 → max s (1 - s) < p → max s (1 - s) < q →
      ∃ A f : ℂ → ℂ,
        DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace q s A ∧
        IsSCarlesonMeasure s (nSpaceMeasure q s A) ∧ MemDiskGrowthSpace 2 A ∧
        MemFSpace p s f ∧ MemDiskHInfty f ∧ IsSecondOrderODESolution A f ∧
        (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧ HasZeroSequenceOnDisk f dyadicRadialSeq) ∧
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      ∃ A f : ℂ → ℂ,
        DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemNSpace 2 s A ∧
        IsSCarlesonMeasure s (nSpaceMeasure 2 s A) ∧ MemDiskGrowthSpace 2 A ∧
        MemFSpace 2 s f ∧ MemDiskHInfty f ∧ IsSecondOrderODESolution A f ∧
        (¬ ∀ w ∈ ball (0 : ℂ) 1, f w = 0) ∧ HasZeroSequenceOnDisk f dyadicRadialSeq) :=
  ⟨Set.infinite_range_of_injective injective_dyadicRadialSeq,
    isSeparatedSeq_dyadicRadialSeq,
    fun _ hs0 ↦ isSCarlesonMeasure_seqCarlesonMeasureRadial_dyadicRadialSeq hs0,
    fun _ _ _ hs0 hs1 hp hq ↦ exists_secondOrderODESolution_memFSpace_dyadicRadialSeq hs0 hs1 hp hq,
    fun _ hs0 hs1 ↦ exists_secondOrderODESolution_qSpace_dyadicRadialSeq hs0 hs1⟩

end GrowthComparisonAndNonVacuity

end Papers.arxiv_2208_03706
