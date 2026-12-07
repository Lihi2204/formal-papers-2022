module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v2,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.Defs

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Operator.Banach
import Papers.arxiv_2208_03706.BasicProperties
import Papers.arxiv_2208_03706.Earl
import Papers.arxiv_2208_03706.InterpolatingBlaschke

/-!
# Prescribed-Zero Second-Order Complex Differential Equations: Subspace and Multiplier Criteria

Constructive Earl–Blaschke decomposition for $f'' + A f = 0$ on the open unit disc $\mathbb{D}$,
abstract analytic subspace criteria, Carleson–Newman perturbation variants, and multiplier-space
boundedness on Banach spaces of analytic functions under standard Lean axioms for Guanlong Bao
and Fangqin Ye, *"A Carleson type measure and a family of Möbius invariant function spaces"*
(`arXiv:2208.03706v2`).

## Main declarations
- **Bounded holomorphic and Blaschke zero helpers**:
  `MemDiskHInfty.const`, `MemDiskHInfty.add`, `MemDiskHInfty.sub`, `MemDiskHInfty.const_mul`,
  `MemDiskHInfty.mul`, `MemDiskHInfty.cexp`, `memDiskHInfty_of_isDiskInnerFunction`,
  `memDiskHInfty_of_isDiskBlaschkeProductWithZeros`, `blaschke_eq_zero_iff_of_mem_ball`,
  `hasZeroSequenceOnDisk_of_isInterpolatingBlaschkeProductWithZeros`, `diskHInftySubmodule`.
- **Holomorphic division by simple-zero Blaschke products**:
  `exists_differentiableOn_div_of_vanish_at_blaschke_zeros`.
- **Explicit prescribed-zero ODE construction**:
  `exists_secondOrderODE_blaschke_decomposition`.
- **Abstract subspace criteria and Carleson–Newman variant**:
  `exists_secondOrderODESolution_of_subspace`,
  `exists_secondOrderODESolution_of_subspace_remark1`.
- **Multiplier spaces of Banach spaces of analytic functions**:
  `multiplierSpace_mul_mem`, `multiplierSpaceSubmodule`,
  `multiplierSpace_eqOn_subset_memDiskHInfty`, `multiplierSpace_subset_memDiskHInfty`,
  `exists_secondOrderODESolution_multiplierSpace`,
  `exists_secondOrderODESolution_dyadicBlaschkeSeq_hInfty`.

## Source correspondence
`main.tex`, Section 4 (Proposition 4.1, lines 548–633; Remark 1,
lines 637–642; Remark 2, lines 646–651; structural ODE decomposition used in Theorem 4.2, lines
717–725).

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. Bounded Holomorphic Algebra and Simple-Zero Blaschke Helpers -/

section BoundedHolomorphicAndBlaschkeZeros

private lemma priv_one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-- Every constant function on $\mathbb{C}$ belongs to $H^\infty(\mathbb{D})$. -/
theorem MemDiskHInfty.const (c : ℂ) : MemDiskHInfty (fun _ ↦ c) :=
  memDiskHInfty_iff_exists_bound.mpr ⟨differentiableOn_const c, ‖c‖, norm_nonneg c,
    fun _ _ ↦ le_rfl⟩

/-- Pointwise sum closure for $H^\infty(\mathbb{D})$. -/
theorem MemDiskHInfty.add {f g : ℂ → ℂ} (hf : MemDiskHInfty f) (hg : MemDiskHInfty g) :
    MemDiskHInfty (fun z ↦ f z + g z) :=
  memDiskHInfty_iff_exists_bound.mpr ⟨hf.1.add hg.1, diskHInftyNorm f + diskHInftyNorm g,
    add_nonneg (diskHInftyNorm_nonneg f) (diskHInftyNorm_nonneg g),
    fun _ hz ↦ (norm_add_le _ _).trans (add_le_add (hf.norm_le hz) (hg.norm_le hz))⟩

/-- Scalar multiplication closure for $H^\infty(\mathbb{D})$. -/
theorem MemDiskHInfty.const_mul (c : ℂ) {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    MemDiskHInfty (fun z ↦ c * f z) :=
  memDiskHInfty_iff_exists_bound.mpr ⟨hf.1.const_mul c, ‖c‖ * diskHInftyNorm f,
    mul_nonneg (norm_nonneg c) (diskHInftyNorm_nonneg f),
    fun _ hz ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.norm_le hz) (norm_nonneg c)⟩

/-- Pointwise difference closure for $H^\infty(\mathbb{D})$. -/
theorem MemDiskHInfty.sub {f g : ℂ → ℂ} (hf : MemDiskHInfty f) (hg : MemDiskHInfty g) :
    MemDiskHInfty (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

/-- Pointwise product closure for $H^\infty(\mathbb{D})$. -/
theorem MemDiskHInfty.mul {f g : ℂ → ℂ} (hf : MemDiskHInfty f) (hg : MemDiskHInfty g) :
    MemDiskHInfty (fun z ↦ f z * g z) :=
  memDiskHInfty_iff_exists_bound.mpr ⟨hf.1.mul hg.1, diskHInftyNorm f * diskHInftyNorm g,
    mul_nonneg (diskHInftyNorm_nonneg f) (diskHInftyNorm_nonneg g),
    fun _ hz ↦ by
      rw [norm_mul]
      exact mul_le_mul (hf.norm_le hz) (hg.norm_le hz) (norm_nonneg _) (diskHInftyNorm_nonneg f)⟩

/-- Exponential composition closure for $H^\infty(\mathbb{D})$: if $f \in H^\infty(\mathbb{D})$,
then $\exp \circ f \in H^\infty(\mathbb{D})$. -/
theorem MemDiskHInfty.cexp {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    MemDiskHInfty (fun z ↦ Complex.exp (f z)) :=
  memDiskHInfty_iff_exists_bound.mpr ⟨hf.1.cexp, Real.exp (diskHInftyNorm f),
    (Real.exp_pos _).le, fun z hz ↦ by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm (f z)).trans (hf.norm_le hz))⟩

/-- Every inner function on $\mathbb{D}$ belongs to $H^\infty(\mathbb{D})$ with supremum norm at
most $1$. -/
theorem memDiskHInfty_of_isDiskInnerFunction {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ) :
    MemDiskHInfty Θ ∧ diskHInftyNorm Θ ≤ 1 :=
  ⟨memDiskHInfty_iff_exists_bound.mpr ⟨hΘ.differentiableOn, 1, zero_le_one,
      fun _ hz ↦ hΘ.norm_le_one hz⟩,
    diskHInftyNorm_le_of_forall zero_le_one fun _ hz ↦ hΘ.norm_le_one hz⟩

/-- Every Blaschke product on $\mathbb{D}$ belongs to $H^\infty(\mathbb{D})$ with supremum norm at
most $1$. -/
theorem memDiskHInfty_of_isDiskBlaschkeProductWithZeros {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    MemDiskHInfty B ∧ diskHInftyNorm B ≤ 1 :=
  memDiskHInfty_of_isDiskInnerFunction hB.isDiskInnerFunction

/-- The $\mathbb{C}$-submodule of functions in `ℂ → ℂ` belonging to $H^\infty(\mathbb{D})$. -/
def diskHInftySubmodule : Submodule ℂ (ℂ → ℂ) where
  carrier := {f : ℂ → ℂ | MemDiskHInfty f}
  zero_mem' := MemDiskHInfty.const 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_mul c

/-- Underlying carrier set of `diskHInftySubmodule`. -/
theorem diskHInftySubmodule_def :
    (diskHInftySubmodule : Set (ℂ → ℂ)) = {f : ℂ → ℂ | MemDiskHInfty f} := rfl

/-- Membership in `diskHInftySubmodule` is equivalent to `MemDiskHInfty`. -/
@[simp, grind =]
theorem mem_diskHInftySubmodule_iff {f : ℂ → ℂ} :
    f ∈ diskHInftySubmodule ↔ MemDiskHInfty f := Iff.rfl

/-- Interior zero-set characterization of a Blaschke product on $\mathbb{D}$: $B(w) = 0$ at
$w \in \mathbb{D}$ if and only if $w = z_n$ for some index $n$. -/
theorem blaschke_eq_zero_iff_of_mem_ball {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    B w = 0 ↔ ∃ n : ι, w = z n := by
  obtain ⟨_, hz_bl, u, hBeq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  rw [hBeq w hw, ← Complex.coe_blaschkeSeqHInfty_apply u hz_bl ⟨w, hw⟩,
    Complex.coe_blaschkeSeqHInfty_eq_zero_iff]

private lemma priv_uniform_sep_lower_bound {ι : Type*} {z : ι → ℂ}
    (hz : Complex.IsUniformlySeparatedSeq z) :
    ∃ γ₁ ∈ Ioo (0 : ℝ) 1,
      (∀ m : ι, γ₁ ≤ ∏' n : {n : ι // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1)) ∧
      (∀ m n : ι, m ≠ n → γ₁ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n)) := by
  rcases Complex.isUniformlySeparatedSeq_iff.mp hz with ⟨hz_ball, δ, hδ_pos, hprod⟩
  set γ₁ : ℝ := min δ (1 / 2)
  have hγ₁_mem : γ₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hδ_pos (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩
  have hprod_ge :
      ∀ m : ι, γ₁ ≤ ∏' n : {n : ι // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1) :=
    fun m ↦ by
      have heq : (∏' n : {n : ι // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1)) =
          ∏' n : {n : ι // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z n.1) (z m) :=
        tprod_congr fun n ↦ TauCeti.pseudoHyperbolicExpr_comm _ _
      rw [heq]
      exact (min_le_left _ _).trans (hprod m).2
  refine ⟨γ₁, hγ₁_mem, hprod_ge, fun m n hmn ↦ ?_⟩
  obtain ⟨hm, hle⟩ := hprod n
  have hfac : (∏' j : {j : ι // j ≠ n}, TauCeti.pseudoHyperbolicExpr (z j.1) (z n)) ≤
      TauCeti.pseudoHyperbolicExpr (z m) (z n) := by
    let j₀ : {j : ι // j ≠ n} := ⟨m, hmn⟩
    refine (le_of_tendsto hm.hasProd ?_).trans_eq
      (Finset.prod_singleton (fun j : {j : ι // j ≠ n} ↦ TauCeti.pseudoHyperbolicExpr (z j.1) (z n))
        j₀)
    filter_upwards [Filter.eventually_ge_atTop ({j₀} : Finset {j : ι // j ≠ n})] with s hs
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
      (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz_ball j.1) (hz_ball n)).le)
  exact ((min_le_left _ _).trans hle).trans hfac

/-- Every interpolating Blaschke product with $\mathbb{N}$-indexed zero sequence `z` has `z` as its
exact simple zero sequence on $\mathbb{D}$. -/
theorem hasZeroSequenceOnDisk_of_isInterpolatingBlaschkeProductWithZeros {z : ℕ → ℂ} {J : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z) :
    HasZeroSequenceOnDisk J z := by
  rcases isInterpolatingBlaschkeProductWithZeros_iff.mp hJ with ⟨hJ_bl, hz_unif⟩
  obtain ⟨γ₁, hγ₁, hprod_ge, _⟩ := priv_uniform_sep_lower_bound hz_unif
  have hz_ball : ∀ n, z n ∈ ball (0 : ℂ) 1 := hz_unif.isBlaschkeSeq.1
  have hJ'_ne : ∀ n : ℕ, deriv J (z n) ≠ 0 := fun n h0 ↦ by
    have h1 := norm_deriv_blaschke_at_zero_eq hJ_bl n
    have heq : (∏' m : {m : ℕ // m ≠ n}, TauCeti.pseudoHyperbolicExpr (z m.1) (z n)) =
        ∏' m : {m : ℕ // m ≠ n}, TauCeti.pseudoHyperbolicExpr (z n) (z m.1) :=
      tprod_congr fun m ↦ TauCeti.pseudoHyperbolicExpr_comm _ _
    rw [h0, norm_zero, mul_zero, heq] at h1
    linarith [hγ₁.1, hprod_ge n]
  have hne_zero : ∃ w ∈ ball (0 : ℂ) 1, J w ≠ 0 := by
    by_contra! hall
    have hev : J =ᶠ[𝓝 (z 0)] 0 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hz_ball 0)) hall
    exact hJ'_ne 0 (hev.deriv_eq.trans (deriv_const (z 0) (0 : ℂ)))
  exact hasZeroSequenceOnDisk_iff.mpr ⟨hz_ball, hz_unif.injective, hne_zero,
    fun _ hw ↦ blaschke_eq_zero_iff_of_mem_ball hJ_bl hw, hJ'_ne⟩

end BoundedHolomorphicAndBlaschkeZeros

/-! ### 2. Holomorphic Division and Growth-Space Bounds Near Simple Blaschke Zeros -/

section HolomorphicDivisionByBlaschke

private lemma priv_memDiskGrowthSpace_of_exists_bound {α : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (M : ℝ)
    (hbd : ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ α * ‖g w‖ ≤ M) :
    MemDiskGrowthSpace α g := by
  rw [memDiskGrowthSpace_iff, diskGrowthENorm_def]
  exact ⟨hg, (iSup₂_le fun w hw ↦ ENNReal.ofReal_le_ofReal (hbd w hw)).trans_lt
    ENNReal.ofReal_lt_top⟩

/-- Removable-singularity holomorphic quotient and $H^\infty_2$ growth bound: if $J$ is an
interpolating Blaschke product with zero sequence $(z_n)_{n \in \mathbb{N}}$ and $N \in H^\infty_2$
vanishes at every $z_n$, then $N / J$ extends to a function $Q \in H^\infty_2$ holomorphic across
all zeros of $J$ on $\mathbb{D}$ satisfying $Q(w) J(w) = N(w)$ everywhere on $\mathbb{D}$. -/
theorem exists_differentiableOn_div_of_vanish_at_blaschke_zeros {z : ℕ → ℂ} {J N : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z)
    (hN : MemDiskGrowthSpace 2 N) (hN_zero : ∀ n : ℕ, N (z n) = 0) :
    ∃ Q : ℂ → ℂ,
      DifferentiableOn ℂ Q (ball (0 : ℂ) 1) ∧
      MemDiskGrowthSpace 2 Q ∧
      (∀ w ∈ ball (0 : ℂ) 1, Q w * J w = N w) ∧
      (∀ w ∈ ball (0 : ℂ) 1, J w ≠ 0 → Q w = N w / J w) := by
  rcases isInterpolatingBlaschkeProductWithZeros_iff.mp hJ with ⟨hJ_bl, hz_unif⟩
  obtain ⟨γ₁, ⟨hγ₁_pos, hγ₁_lt⟩, hprod_ge, _⟩ := priv_uniform_sep_lower_bound hz_unif
  have hz_ball : ∀ n, z n ∈ ball (0 : ℂ) 1 := hz_unif.isBlaschkeSeq.1
  have hJ_diff : DifferentiableOn ℂ J (ball (0 : ℂ) 1) := hJ_bl.isDiskInnerFunction.differentiableOn
  have hN_diff : DifferentiableOn ℂ N (ball (0 : ℂ) 1) := hN.1
  have hJ_zeros := hasZeroSequenceOnDisk_of_isInterpolatingBlaschkeProductWithZeros hJ
  rcases hasZeroSequenceOnDisk_iff.mp hJ_zeros with ⟨_, _, _, hJ_zero_iff, hJ'_ne⟩
  let Q : ℂ → ℂ := fun w ↦ by classical exact if J w = 0 then deriv N w / deriv J w else N w / J w
  have hQ_of_ne : ∀ w : ℂ, J w ≠ 0 → Q w = N w / J w := fun w hw ↦ by
    classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hw
  have hQ_of_eq : ∀ w : ℂ, J w = 0 → Q w = deriv N w / deriv J w := fun w hw ↦ by
    classical exact ite_eq_left_iff.mpr fun h ↦ absurd hw h
  have hQJ_eq : ∀ w ∈ ball (0 : ℂ) 1, Q w * J w = N w := fun w hw ↦ by
    by_cases hJw : J w = 0
    · obtain ⟨n, rfl⟩ := (hJ_zero_iff w hw).mp hJw
      rw [hJw, mul_zero, hN_zero n]
    · rw [hQ_of_ne w hJw, div_mul_cancel₀ _ hJw]
  have hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) 1) := fun w₀ hw₀ ↦ by
    by_cases hJw₀ : J w₀ = 0
    · obtain ⟨n, hw₀_eq⟩ := (hJ_zero_iff w₀ hw₀).mp hJw₀
      have hNw₀ : N w₀ = 0 := hw₀_eq ▸ hN_zero n
      have hJ'w₀ : deriv J w₀ ≠ 0 := hw₀_eq ▸ hJ'_ne n
      have hdN_on : DifferentiableOn ℂ (dslope N w₀) (ball (0 : ℂ) 1) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hw₀)).mpr hN_diff
      have hdJ_on : DifferentiableOn ℂ (dslope J w₀) (ball (0 : ℂ) 1) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hw₀)).mpr hJ_diff
      have hdN_at : DifferentiableAt ℂ (dslope N w₀) w₀ :=
        hdN_on.differentiableAt (isOpen_ball.mem_nhds hw₀)
      have hdJ_at : DifferentiableAt ℂ (dslope J w₀) w₀ :=
        hdJ_on.differentiableAt (isOpen_ball.mem_nhds hw₀)
      have hdJ_same : dslope J w₀ w₀ ≠ 0 := by rwa [dslope_same]
      have hg_diff : DifferentiableAt ℂ (fun w ↦ dslope N w₀ w / dslope J w₀ w) w₀ :=
        hdN_at.div hdJ_at hdJ_same
      have hev_eq : Q =ᶠ[𝓝 w₀] fun w ↦ dslope N w₀ w / dslope J w₀ w := by
        filter_upwards [isOpen_ball.mem_nhds hw₀, hdJ_at.continuousAt.eventually_ne hdJ_same]
          with w _ hdJ_ne
        by_cases hww₀ : w = w₀
        · subst hww₀; rw [hQ_of_eq w hJw₀, dslope_same, dslope_same]
        · have hJ_fac : (w - w₀) * dslope J w₀ w = J w := by
            simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hJw₀ w
          have hN_fac : (w - w₀) * dslope N w₀ w = N w := by
            simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hNw₀ w
          have hsub_ne : w - w₀ ≠ 0 := sub_ne_zero.mpr hww₀
          have hJw_ne : J w ≠ 0 := hJ_fac ▸ mul_ne_zero hsub_ne hdJ_ne
          rw [hQ_of_ne w hJw_ne, ← hN_fac, ← hJ_fac, mul_div_mul_left _ _ hsub_ne]
      exact (hg_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
    · have hN_at : DifferentiableAt ℂ N w₀ := hN_diff.differentiableAt (isOpen_ball.mem_nhds hw₀)
      have hJ_at : DifferentiableAt ℂ J w₀ := hJ_diff.differentiableAt (isOpen_ball.mem_nhds hw₀)
      have hev_eq : Q =ᶠ[𝓝 w₀] fun w ↦ N w / J w := by
        filter_upwards [hJ_at.continuousAt.eventually_ne hJw₀] with w hw_ne
        exact hQ_of_ne w hw_ne
      exact ((hN_at.div hJ_at hJw₀).congr_of_eventuallyEq hev_eq).differentiableWithinAt
  obtain ⟨γ₀, hγ₀_pos, hfar_lb⟩ := exists_norm_blaschke_ge_of_pseudoHyperbolicDist_ge
    hγ₁_pos (show (0 : ℝ) < γ₁ / 4 by positivity)
  obtain ⟨C_B, hCB_pos, hnear_lb⟩ := exists_norm_blaschke_ge_mul_pseudoHyperbolicDist hγ₁_pos
  obtain ⟨C_G, hCG_pos, hnear_ub⟩ := norm_le_mul_pseudoHyperbolicDist_of_memDiskGrowthSpace
    (α := 2) (γ := γ₁ / 4) zero_le_two (by positivity) (by linarith)
  set M_N : ℝ := diskGrowthNorm 2 N
  have hMN_nn : 0 ≤ M_N := ENNReal.toReal_nonneg
  set K_far : ℝ := M_N / γ₀
  set K_loc : ℝ := ((1 + γ₁ / 4) / (1 - γ₁ / 4)) ^ 2 * (C_G * M_N / C_B)
  have hloc_punctured : ∀ (n : ℕ) {u : ℂ}, u ∈ pseudoHyperbolicDisk (z n) (γ₁ / 4) → u ≠ z n →
      (1 - ‖u‖ ^ 2) ^ 2 * ‖Q u‖ ≤ K_loc := fun n {u} hu hun ↦ by
    have hdist_pos : 0 < TauCeti.pseudoHyperbolicExpr u (z n) :=
      lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball
          hu.1 (hz_ball n)).not.mpr hun))
    have hJu_ge : C_B * TauCeti.pseudoHyperbolicExpr u (z n) ≤ ‖J u‖ :=
      hnear_lb hJ_bl hprod_ge n u hu
    have hJu_pos : 0 < ‖J u‖ := (mul_pos hCB_pos hdist_pos).trans_le hJu_ge
    have hJu_ne : J u ≠ 0 := norm_ne_zero_iff.mp hJu_pos.ne'
    have hNu_le :
        ‖N u‖ ≤ C_G * M_N * TauCeti.pseudoHyperbolicExpr u (z n) / (1 - ‖z n‖ ^ 2) ^ 2 := by
      simpa only [Real.rpow_ofNat] using hnear_ub hN (hz_ball n) (hN_zero n) u hu
    have hzn_pos : 0 < 1 - ‖z n‖ ^ 2 := priv_one_sub_norm_sq_pos (hz_ball n)
    have hrad_hi : 1 - ‖u‖ ^ 2 ≤ ((1 + γ₁ / 4) / (1 - γ₁ / 4)) * (1 - ‖z n‖ ^ 2) :=
      (pseudoHyperbolicDisk_radial_bounds (hz_ball n) (by linarith) hu).2.1
    have hrad_sq : (1 - ‖u‖ ^ 2) ^ 2 ≤
        ((1 + γ₁ / 4) / (1 - γ₁ / 4)) ^ 2 * (1 - ‖z n‖ ^ 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (priv_one_sub_norm_sq_pos hu.1).le hrad_hi 2
      rwa [mul_pow] at h1
    have hQu_le : ‖Q u‖ ≤ (C_G * M_N / C_B) / (1 - ‖z n‖ ^ 2) ^ 2 := by
      rw [hQ_of_ne u hJu_ne, norm_div]
      calc ‖N u‖ / ‖J u‖
          ≤ (C_G * M_N * TauCeti.pseudoHyperbolicExpr u (z n) / (1 - ‖z n‖ ^ 2) ^ 2) /
              (C_B * TauCeti.pseudoHyperbolicExpr u (z n)) :=
            div_le_div₀ (div_nonneg (mul_nonneg (mul_nonneg hCG_pos.le hMN_nn) hdist_pos.le)
              (sq_nonneg _)) hNu_le (mul_pos hCB_pos hdist_pos) hJu_ge
        _ = (C_G * M_N / C_B) / (1 - ‖z n‖ ^ 2) ^ 2 := by
            field_simp [hCB_pos.ne', hdist_pos.ne', hzn_pos.ne']
    calc (1 - ‖u‖ ^ 2) ^ 2 * ‖Q u‖
        ≤ (((1 + γ₁ / 4) / (1 - γ₁ / 4)) ^ 2 * (1 - ‖z n‖ ^ 2) ^ 2) *
            ((C_G * M_N / C_B) / (1 - ‖z n‖ ^ 2) ^ 2) :=
          mul_le_mul hrad_sq hQu_le (norm_nonneg _)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = K_loc := by
          dsimp [K_loc]; field_simp [hzn_pos.ne']
  have hQ_bd : ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ (2 : ℝ) * ‖Q w‖ ≤ max K_far K_loc :=
    fun w hw ↦ by
      rw [Real.rpow_ofNat]
      by_cases hfar : ∀ n : ℕ, γ₁ / 4 ≤ TauCeti.pseudoHyperbolicExpr w (z n)
      · have hJw_ge : γ₀ ≤ ‖J w‖ := hfar_lb hJ_bl hprod_ge w hw hfar
        have hJw_ne : J w ≠ 0 := norm_ne_zero_iff.mp (hγ₀_pos.trans_le hJw_ge).ne'
        have hNw_bd : (1 - ‖w‖ ^ 2) ^ 2 * ‖N w‖ ≤ M_N := by
          simpa only [Real.rpow_ofNat] using hN.weighted_norm_le hw
        rw [hQ_of_ne w hJw_ne, norm_div, ← mul_div_assoc]
        exact (div_le_div₀ hMN_nn hNw_bd hγ₀_pos hJw_ge).trans (le_max_left _ _)
      · push Not at hfar
        obtain ⟨n, hn⟩ := hfar
        have hw_disk : w ∈ pseudoHyperbolicDisk (z n) (γ₁ / 4) := by
          rw [mem_pseudoHyperbolicDisk_iff, TauCeti.pseudoHyperbolicExpr_comm]; exact ⟨hw, hn⟩
        by_cases hwn : w = z n
        · subst hwn
          let φ : ℂ → ℝ := fun u ↦ (1 - ‖u‖ ^ 2) ^ 2 * ‖Q u‖
          have hφ_cont : ContinuousAt φ (z n) :=
            ((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).pow 2).mul
              (hQ_diff.differentiableAt (isOpen_ball.mem_nhds (hz_ball n))).continuousAt.norm
          have hmob_cont :
              ContinuousAt (fun u : ℂ ↦ TauCeti.pseudoHyperbolicExpr (z n) u) (z n) := by
            have h1 := ((Complex.differentiableOn_mobiusInvolution
              (mem_ball_zero_iff.mp (hz_ball n))).differentiableAt
              (isOpen_ball.mem_nhds (hz_ball n))).continuousAt.norm
            simpa only [pseudoHyperbolicExpr_eq_norm_mobiusInvolution] using h1
          have hdisk_nhds : pseudoHyperbolicDisk (z n) (γ₁ / 4) ∈ 𝓝 (z n) := by
            have hlt0 : TauCeti.pseudoHyperbolicExpr (z n) (z n) < γ₁ / 4 := by
              rw [TauCeti.pseudoHyperbolicExpr_self]; positivity
            refine Filter.mem_of_superset (Filter.inter_mem (isOpen_ball.mem_nhds (hz_ball n))
              (hmob_cont.eventually (gt_mem_nhds hlt0))) fun u hu ↦ ?_
            exact mem_pseudoHyperbolicDisk_iff.mpr hu
          have hev_le : ∀ᶠ u in 𝓝[≠] (z n), φ u ≤ K_loc := by
            rw [eventually_nhdsWithin_iff]
            filter_upwards [hdisk_nhds] with u hu hun
            exact hloc_punctured n hu hun
          exact (le_of_tendsto (hφ_cont.tendsto.mono_left nhdsWithin_le_nhds) hev_le).trans
            (le_max_right _ _)
        · exact (hloc_punctured n hw_disk hwn).trans (le_max_right _ _)
  exact ⟨Q, hQ_diff, priv_memDiskGrowthSpace_of_exists_bound hQ_diff (max K_far K_loc) hQ_bd,
    hQJ_eq, fun w _ hJw ↦ hQ_of_ne w hJw⟩

end HolomorphicDivisionByBlaschke

/-! ### 3. Explicit Prescribed-Zero Second-Order ODE Construction -/

section PrescribedZeroODEConstruction

private lemma priv_secondOrderODE_blaschke_core {z : ℕ → ℂ} {J : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z) :
    ∃ γ₁ ∈ Ioo (0 : ℝ) 1, ∃ (C_const : ℂ) (η : ℕ → ℂ) (J₁ A : ℂ → ℂ),
      (∀ m : ℕ, γ₁ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1)) ∧
      (∀ n : ℕ, TauCeti.pseudoHyperbolicExpr (z n) (η n) ≤ γ₁ / 3) ∧
      Complex.IsUniformlySeparatedSeq η ∧
      IsInterpolatingBlaschkeProductWithZeros J₁ η ∧
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧
      MemDiskGrowthSpace 2 A ∧
      (∀ n : ℕ,
        deriv (deriv J) (z n) +
          2 * deriv J (z n) * deriv (fun w ↦ C_const * J₁ w * J w) (z n) = 0) ∧
      (∀ w ∈ ball (0 : ℂ) 1, J w ≠ 0 →
        A w = -(deriv (deriv J) w +
            2 * deriv J w * deriv (fun u ↦ C_const * J₁ u * J u) w) / J w -
          (deriv (fun u ↦ C_const * J₁ u * J u) w) ^ 2 -
          deriv (deriv (fun u ↦ C_const * J₁ u * J u)) w) ∧
      MemDiskHInfty (fun w ↦ J w * Complex.exp (C_const * J₁ w * J w)) ∧
      IsSecondOrderODESolution A (fun w ↦ J w * Complex.exp (C_const * J₁ w * J w)) ∧
      HasZeroSequenceOnDisk (fun w ↦ J w * Complex.exp (C_const * J₁ w * J w)) z := by
  rcases isInterpolatingBlaschkeProductWithZeros_iff.mp hJ with ⟨hJ_bl, hz_unif⟩
  obtain ⟨γ₁, hγ₁_mem, hprod_ge, hsep_pair⟩ := priv_uniform_sep_lower_bound hz_unif
  rcases hγ₁_mem with ⟨hγ₁_pos, hγ₁_lt⟩
  have hz_bl : Complex.IsBlaschkeSeq z := hz_unif.isBlaschkeSeq
  have hz_ball : ∀ n, z n ∈ ball (0 : ℂ) 1 := hz_bl.1
  have hJ_hinfty : MemDiskHInfty J := (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ_bl).1
  have hJ_diff : DifferentiableOn ℂ J (ball (0 : ℂ) 1) := hJ_hinfty.1
  have hJ_bloch : MemBlochSpace J := hJ_hinfty.memBlochSpace
  have hJ''_growth : MemDiskGrowthSpace 2 (deriv (deriv J)) :=
    (memBlochSpace_iff_memDiskGrowthSpace_two_iteratedDeriv.mp hJ_bloch).2
  have hJ'_lb : ∀ n : ℕ, γ₁ ≤ (1 - ‖z n‖ ^ 2) * ‖deriv J (z n)‖ := fun n ↦ by
    rw [norm_deriv_blaschke_at_zero_eq hJ_bl n]
    have heq : (∏' m : {m : ℕ // m ≠ n}, TauCeti.pseudoHyperbolicExpr (z m.1) (z n)) =
        ∏' m : {m : ℕ // m ≠ n}, TauCeti.pseudoHyperbolicExpr (z n) (z m.1) :=
      tprod_congr fun m ↦ TauCeti.pseudoHyperbolicExpr_comm _ _
    rw [heq]; exact hprod_ge n
  have hJ'_ne : ∀ n : ℕ, deriv J (z n) ≠ 0 := fun n h0 ↦ by
    have h1 := hJ'_lb n; rw [h0, norm_zero, mul_zero] at h1; linarith
  let ζ : ℕ → ℂ := fun n ↦ -deriv (deriv J) (z n) / (2 * deriv J (z n) ^ 2)
  have hζ_bdd : BddAbove (Set.range fun k ↦ ‖ζ k‖) := by
    refine ⟨diskGrowthNorm 2 (deriv (deriv J)) / (2 * γ₁ ^ 2), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hzn_pos : 0 < 1 - ‖z n‖ ^ 2 := priv_one_sub_norm_sq_pos (hz_ball n)
    have hsq_ge : γ₁ ^ 2 ≤ (1 - ‖z n‖ ^ 2) ^ 2 * ‖deriv J (z n)‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ hγ₁_pos.le (hJ'_lb n) 2
      rwa [mul_pow] at h1
    have hnum_le : (1 - ‖z n‖ ^ 2) ^ 2 * ‖deriv (deriv J) (z n)‖ ≤
        diskGrowthNorm 2 (deriv (deriv J)) := by
      simpa only [Real.rpow_ofNat] using hJ''_growth.weighted_norm_le (hz_ball n)
    dsimp [ζ]
    rw [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, norm_pow]
    calc ‖deriv (deriv J) (z n)‖ / (2 * ‖deriv J (z n)‖ ^ 2)
        = ((1 - ‖z n‖ ^ 2) ^ 2 * ‖deriv (deriv J) (z n)‖) /
            (2 * ((1 - ‖z n‖ ^ 2) ^ 2 * ‖deriv J (z n)‖ ^ 2)) := by
          field_simp [hzn_pos.ne']
      _ ≤ diskGrowthNorm 2 (deriv (deriv J)) / (2 * γ₁ ^ 2) :=
          div_le_div₀ ENNReal.toReal_nonneg hnum_le (by positivity)
            (mul_le_mul_of_nonneg_left hsq_ge zero_le_two)
  obtain ⟨c_earl, h_earl⟩ := earl_interpolation hγ₁_pos hγ₁_lt
  obtain ⟨η, J₁, hJ₁_bl, hη_ball, hη_dist, hJ₁_interp⟩ := h_earl hz_bl hprod_ge hζ_bdd
  have hη_sep : IsSeparatedSeq η :=
    isSeparatedSeq_of_pseudoHyperbolicDist_le hγ₁_pos (by linarith : 2 * (γ₁ / 3) < γ₁)
      hz_ball hη_ball hsep_pair hη_dist
  have hη_unif : Complex.IsUniformlySeparatedSeq η :=
    isUniformlySeparatedSeq_of_pseudoHyperbolicDist_le (by linarith : γ₁ / 3 < 1)
      hz_unif hη_sep hη_dist
  have hJ₁_int : IsInterpolatingBlaschkeProductWithZeros J₁ η :=
    isInterpolatingBlaschkeProductWithZeros_iff.mpr ⟨hJ₁_bl, hη_unif⟩
  set C_const : ℂ := c_earl * ((⨆ k : ℕ, ‖ζ k‖ : ℝ) : ℂ)
  let h : ℂ → ℂ := fun w ↦ C_const * J₁ w * J w
  let f : ℂ → ℂ := fun w ↦ J w * Complex.exp (h w)
  have hJ₁_hinfty : MemDiskHInfty J₁ := (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ₁_bl).1
  have hh_hinfty : MemDiskHInfty h := (hJ₁_hinfty.const_mul C_const).mul hJ_hinfty
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hh_hinfty.1
  have hh_bloch : MemBlochSpace h := hh_hinfty.memBlochSpace
  have hh''_growth : MemDiskGrowthSpace 2 (deriv (deriv h)) :=
    (memBlochSpace_iff_memDiskGrowthSpace_two_iteratedDeriv.mp hh_bloch).2
  have hf_hinfty : MemDiskHInfty f := hJ_hinfty.mul hh_hinfty.cexp
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf_hinfty.1
  have hJ_zero_at : ∀ n : ℕ, J (z n) = 0 := fun n ↦
    (blaschke_eq_zero_iff_of_mem_ball hJ_bl (hz_ball n)).mpr ⟨n, rfl⟩
  let N : ℂ → ℂ := fun w ↦ deriv (deriv J) w + 2 * deriv J w * deriv h w
  have hN_zero : ∀ n : ℕ, N (z n) = 0 := fun n ↦ by
    have hd_CJ₁ : DifferentiableAt ℂ (fun w ↦ C_const * J₁ w) (z n) :=
      (hJ₁_hinfty.1.const_mul C_const).differentiableAt (isOpen_ball.mem_nhds (hz_ball n))
    have hd_J : DifferentiableAt ℂ J (z n) :=
      hJ_diff.differentiableAt (isOpen_ball.mem_nhds (hz_ball n))
    have hdh_zn : deriv h (z n) = ζ n * deriv J (z n) := by
      have hmul := (hd_CJ₁.hasDerivAt.mul hd_J.hasDerivAt).deriv
      change deriv h (z n) = _ at hmul
      rw [hmul, hJ_zero_at n, mul_zero, zero_add, hJ₁_interp n]
    dsimp [N, ζ] at hdh_zn ⊢
    rw [hdh_zn]
    have hne := hJ'_ne n
    field_simp [hne]; ring
  have hJ'_diff : DifferentiableOn ℂ (deriv J) (ball (0 : ℂ) 1) :=
    (hJ_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hh'_diff : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) :=
    (hh_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hN_diff : DifferentiableOn ℂ N (ball (0 : ℂ) 1) :=
    hJ''_growth.1.add ((hJ'_diff.const_mul 2).mul hh'_diff)
  have hN_growth : MemDiskGrowthSpace 2 N := by
    refine priv_memDiskGrowthSpace_of_exists_bound hN_diff
      (diskGrowthNorm 2 (deriv (deriv J)) + 2 * blochSeminorm J * blochSeminorm h) fun w hw ↦ ?_
    rw [Real.rpow_ofNat]
    have h1 : (1 - ‖w‖ ^ 2) ^ 2 * ‖deriv (deriv J) w‖ ≤ diskGrowthNorm 2 (deriv (deriv J)) := by
      simpa only [Real.rpow_ofNat] using hJ''_growth.weighted_norm_le hw
    have h2 : (1 - ‖w‖ ^ 2) * ‖deriv J w‖ ≤ blochSeminorm J :=
      hJ_bloch.one_sub_norm_sq_mul_norm_deriv_le hw
    have h3 : (1 - ‖w‖ ^ 2) * ‖deriv h w‖ ≤ blochSeminorm h :=
      hh_bloch.one_sub_norm_sq_mul_norm_deriv_le hw
    have hprod : (1 - ‖w‖ ^ 2) ^ 2 * ‖2 * deriv J w * deriv h w‖ ≤
        2 * blochSeminorm J * blochSeminorm h := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat,
        show (1 - ‖w‖ ^ 2) ^ 2 * (2 * ‖deriv J w‖ * ‖deriv h w‖) =
          2 * ((1 - ‖w‖ ^ 2) * ‖deriv J w‖) * ((1 - ‖w‖ ^ 2) * ‖deriv h w‖) by ring]
      have hm := mul_le_mul h2 h3
        (mul_nonneg (priv_one_sub_norm_sq_pos hw).le (norm_nonneg _)) ENNReal.toReal_nonneg
      linarith
    calc (1 - ‖w‖ ^ 2) ^ 2 * ‖N w‖
        ≤ (1 - ‖w‖ ^ 2) ^ 2 * (‖deriv (deriv J) w‖ + ‖2 * deriv J w * deriv h w‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
      _ = (1 - ‖w‖ ^ 2) ^ 2 * ‖deriv (deriv J) w‖ +
            (1 - ‖w‖ ^ 2) ^ 2 * ‖2 * deriv J w * deriv h w‖ := mul_add _ _ _
      _ ≤ diskGrowthNorm 2 (deriv (deriv J)) + 2 * blochSeminorm J * blochSeminorm h :=
          add_le_add h1 hprod
  obtain ⟨Q, hQ_diff, hQ_growth, hQJ_eq, hQ_of_ne⟩ :=
    exists_differentiableOn_div_of_vanish_at_blaschke_zeros hJ hN_growth hN_zero
  let A : ℂ → ℂ := fun w ↦ -Q w - (deriv h w) ^ 2 - deriv (deriv h) w
  have hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) 1) :=
    (hQ_diff.neg.sub (hh'_diff.pow 2)).sub hh''_growth.1
  have hA_growth : MemDiskGrowthSpace 2 A := by
    refine priv_memDiskGrowthSpace_of_exists_bound hA_diff
      (diskGrowthNorm 2 Q + blochSeminorm h ^ 2 + diskGrowthNorm 2 (deriv (deriv h)))
      fun w hw ↦ ?_
    rw [Real.rpow_ofNat]
    have h1 : (1 - ‖w‖ ^ 2) ^ 2 * ‖Q w‖ ≤ diskGrowthNorm 2 Q := by
      simpa only [Real.rpow_ofNat] using hQ_growth.weighted_norm_le hw
    have h2 : (1 - ‖w‖ ^ 2) ^ 2 * ‖(deriv h w) ^ 2‖ ≤ blochSeminorm h ^ 2 := by
      rw [norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (priv_one_sub_norm_sq_pos hw).le (norm_nonneg _))
        (hh_bloch.one_sub_norm_sq_mul_norm_deriv_le hw) 2
    have h3 : (1 - ‖w‖ ^ 2) ^ 2 * ‖deriv (deriv h) w‖ ≤ diskGrowthNorm 2 (deriv (deriv h)) := by
      simpa only [Real.rpow_ofNat] using hh''_growth.weighted_norm_le hw
    have htri : ‖A w‖ ≤ ‖Q w‖ + ‖(deriv h w) ^ 2‖ + ‖deriv (deriv h) w‖ := by
      dsimp [A]
      calc ‖-Q w - deriv h w ^ 2 - deriv (deriv h) w‖
          ≤ ‖-Q w - deriv h w ^ 2‖ + ‖deriv (deriv h) w‖ := norm_sub_le _ _
        _ ≤ (‖-Q w‖ + ‖deriv h w ^ 2‖) + ‖deriv (deriv h) w‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖Q w‖ + ‖deriv h w ^ 2‖ + ‖deriv (deriv h) w‖ := by rw [norm_neg]
    calc (1 - ‖w‖ ^ 2) ^ 2 * ‖A w‖
        ≤ (1 - ‖w‖ ^ 2) ^ 2 * (‖Q w‖ + ‖(deriv h w) ^ 2‖ + ‖deriv (deriv h) w‖) :=
          mul_le_mul_of_nonneg_left htri (sq_nonneg _)
      _ = (1 - ‖w‖ ^ 2) ^ 2 * ‖Q w‖ + (1 - ‖w‖ ^ 2) ^ 2 * ‖(deriv h w) ^ 2‖ +
            (1 - ‖w‖ ^ 2) ^ 2 * ‖deriv (deriv h) w‖ := by ring
      _ ≤ diskGrowthNorm 2 Q + blochSeminorm h ^ 2 + diskGrowthNorm 2 (deriv (deriv h)) :=
          add_le_add (add_le_add h1 h2) h3
  have hdf_on : ∀ u ∈ ball (0 : ℂ) 1,
      deriv f u = (deriv J u + J u * deriv h u) * Complex.exp (h u) := fun u hu ↦ by
    have hdJ := (hJ_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have hdh := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have hmul := (hdJ.fun_mul hdh.cexp).deriv
    change deriv f u = _ at hmul
    rw [hmul]; ring
  have hode : IsSecondOrderODESolution A f := by
    refine isSecondOrderODESolution_iff_of_differentiableOn.mpr ⟨hf_diff, fun w hw ↦ ?_⟩
    have hev : deriv f =ᶠ[𝓝 w] fun u ↦ (deriv J u + J u * deriv h u) * Complex.exp (h u) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hdf_on
    have hdJ := (hJ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hdJ' := (hJ'_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hdh := (hh_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hdh' := (hh'_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hd2 := ((hdJ'.fun_add (hdJ.fun_mul hdh')).fun_mul hdh.cexp).deriv
    rw [hev.deriv_eq, hd2]
    have hN_eq : deriv (deriv J) w + 2 * deriv J w * deriv h w = Q w * J w := (hQJ_eq w hw).symm
    dsimp [A, f]
    linear_combination Complex.exp (h w) * hN_eq
  have hf_zeros : HasZeroSequenceOnDisk f z := by
    have hJ_zeros := hasZeroSequenceOnDisk_of_isInterpolatingBlaschkeProductWithZeros hJ
    rcases hasZeroSequenceOnDisk_iff.mp hJ_zeros with ⟨_, hz_inj, ⟨w₀, hw₀, hJw₀⟩, hJz_iff, _⟩
    refine hasZeroSequenceOnDisk_iff.mpr ⟨hz_ball, hz_inj,
      ⟨w₀, hw₀, mul_ne_zero hJw₀ (Complex.exp_ne_zero _)⟩,
      fun w hw ↦ ?_, fun n ↦ ?_⟩
    · rw [show f w = J w * Complex.exp (h w) from rfl, mul_eq_zero,
        or_iff_left (Complex.exp_ne_zero _), hJz_iff w hw]
    · rw [hdf_on (z n) (hz_ball n), hJ_zero_at n, zero_mul, add_zero]
      exact mul_ne_zero (hJ'_ne n) (Complex.exp_ne_zero _)
  refine ⟨γ₁, ⟨hγ₁_pos, hγ₁_lt⟩, C_const, η, J₁, A, hprod_ge, hη_dist, hη_unif, hJ₁_int,
    hA_diff, hA_growth, hN_zero, fun w hw hJw ↦ ?_, hf_hinfty, hode, hf_zeros⟩
  dsimp [A, N] at hQ_of_ne ⊢
  rw [hQ_of_ne w hw hJw, neg_div]

/-- **Constructive Earl–Blaschke decomposition for prescribed-zero second-order ODEs**: given an
interpolating Blaschke product $J$ on $\mathbb{D}$ with $\mathbb{N}$-indexed zero sequence $(z_n)$,
there exist $\gamma_1 \in (0, 1)$, $C_{\mathrm{const}} \in \mathbb{C}$, an interpolating sequence
$(\eta_n)$ with $\rho(z_n, \eta_n) \le \gamma_1 / 3$ and interpolating Blaschke product $J_1$,
$h = C_{\mathrm{const}} J_1 J$, a coefficient $A \in H^\infty_2$, and a bounded solution
$f = J e^h \in H^\infty(\mathbb{D})$ of $f'' + A f = 0$ on $\mathbb{D}$ whose exact simple zero
sequence is $(z_n)$. -/
theorem exists_secondOrderODE_blaschke_decomposition {z : ℕ → ℂ} {J : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z) :
    ∃ γ₁ ∈ Ioo (0 : ℝ) 1, ∃ (C_const : ℂ) (η : ℕ → ℂ) (J₁ h A f : ℂ → ℂ),
      (∀ m : ℕ, γ₁ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1)) ∧
      (∀ n : ℕ, TauCeti.pseudoHyperbolicExpr (z n) (η n) ≤ γ₁ / 3) ∧
      Complex.IsUniformlySeparatedSeq η ∧
      IsInterpolatingBlaschkeProductWithZeros J₁ η ∧
      (∀ w ∈ ball (0 : ℂ) 1, h w = C_const * J₁ w * J w) ∧
      (∀ w ∈ ball (0 : ℂ) 1, f w = J w * Complex.exp (h w)) ∧
      DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧
      MemDiskGrowthSpace 2 A ∧
      (∀ n : ℕ, deriv (deriv J) (z n) + 2 * deriv J (z n) * deriv h (z n) = 0) ∧
      (∀ w ∈ ball (0 : ℂ) 1, J w ≠ 0 →
        A w = -(deriv (deriv J) w + 2 * deriv J w * deriv h w) / J w -
          (deriv h w) ^ 2 - deriv (deriv h) w) ∧
      MemDiskHInfty f ∧
      IsSecondOrderODESolution A f ∧
      HasZeroSequenceOnDisk f z := by
  obtain ⟨γ₁, hγ₁, C_const, η, J₁, A, hprod, hdist, hη_unif, hJ₁, hA_diff, hA_growth,
    hvan, hA_eq, hf_hinfty, hode, hf_zeros⟩ := priv_secondOrderODE_blaschke_core hJ
  exact ⟨γ₁, hγ₁, C_const, η, J₁, fun w ↦ C_const * J₁ w * J w, A,
    fun w ↦ J w * Complex.exp (C_const * J₁ w * J w),
    hprod, hdist, hη_unif, hJ₁, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    hA_diff, hA_growth, hvan, hA_eq, hf_hinfty, hode, hf_zeros⟩

end PrescribedZeroODEConstruction

/-! ### 4. Abstract Subspace Criteria for Prescribed-Zero Second-Order ODEs -/

section SubspaceCriteria

/-- **Subspace criterion for prescribed-zero solutions of $f'' + A f = 0$**: let $X$ be a vector
space of analytic functions on $\mathbb{D}$ closed under small pseudo-hyperbolic perturbations of
interpolating Blaschke products, exponentials $\exp(c B I)$ of products of two interpolating
Blaschke products in $X$, and multiplication on $H^\infty(\mathbb{D}) \cap X$. For every
interpolating Blaschke product $J \in X$ associated with $(z_k)_{k \in \mathbb{N}}$, there exist an
analytic coefficient $A \in H^\infty_2$ and a bounded solution $f \in H^\infty(\mathbb{D}) \cap X$
of $f'' + A f = 0$ whose exact simple zero sequence on $\mathbb{D}$ is $(z_k)$. -/
theorem exists_secondOrderODESolution_of_subspace
    {X : Submodule ℂ (ℂ → ℂ)}
    (hX_hol : ∀ g ∈ X, DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (ha : ∀ ⦃B I : ℂ → ℂ⦄ ⦃a b : ℕ → ℂ⦄ ⦃γ s : ℝ⦄,
      Complex.IsDiskBlaschkeProductWithZeros B a →
      γ ∈ Ioo (0 : ℝ) 1 →
      (∀ m : ℕ, γ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (a n.1) (a m)) →
      Complex.IsDiskBlaschkeProductWithZeros I b →
      s ∈ Ioo (0 : ℝ) (γ / 2) →
      (∀ k : ℕ, TauCeti.pseudoHyperbolicExpr (a k) (b k) ≤ s) →
      B ∈ X → I ∈ X)
    (hb : ∀ ⦃B I : ℂ → ℂ⦄ (c : ℂ),
      IsInterpolatingBlaschkeProduct B → B ∈ X →
      IsInterpolatingBlaschkeProduct I → I ∈ X →
      (fun w ↦ Complex.exp (c * B w * I w)) ∈ X)
    (hc : ∀ ⦃f g : ℂ → ℂ⦄,
      MemDiskHInfty f → f ∈ X → MemDiskHInfty g → g ∈ X →
      MemDiskHInfty (fun w ↦ f w * g w) ∧ (fun w ↦ f w * g w) ∈ X)
    {z : ℕ → ℂ} {J : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z)
    (hJX : J ∈ X) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 2 A ∧
      ∃ f : ℂ → ℂ, MemDiskHInfty f ∧ f ∈ X ∧ IsSecondOrderODESolution A f ∧
        HasZeroSequenceOnDisk f z := by
  obtain ⟨γ₁, hγ₁, C_const, η, J₁, A, hprod, hdist, _, hJ₁, hA_diff, hA_growth,
    _, _, _, hode, hf_zeros⟩ := priv_secondOrderODE_blaschke_core hJ
  have hprod_rev :
      ∀ m : ℕ, γ₁ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z n.1) (z m) :=
    fun m ↦ (hprod m).trans_eq (tprod_congr fun n ↦ TauCeti.pseudoHyperbolicExpr_comm _ _)
  have hs_mem : γ₁ / 3 ∈ Ioo (0 : ℝ) (γ₁ / 2) := ⟨by linarith [hγ₁.1], by linarith [hγ₁.1]⟩
  have hJ_bl := (isInterpolatingBlaschkeProductWithZeros_iff.mp hJ).1
  have hJ₁_bl := (isInterpolatingBlaschkeProductWithZeros_iff.mp hJ₁).1
  have hJ₁X : J₁ ∈ X := ha hJ_bl hγ₁ hprod_rev hJ₁_bl hs_mem hdist hJX
  have hJ_ibp : IsInterpolatingBlaschkeProduct J :=
    isInterpolatingBlaschkeProduct_iff.mpr ⟨ℕ, inferInstance, z, hJ⟩
  have hJ₁_ibp : IsInterpolatingBlaschkeProduct J₁ :=
    isInterpolatingBlaschkeProduct_iff.mpr ⟨ℕ, inferInstance, η, hJ₁⟩
  have hexpX : (fun w ↦ Complex.exp (C_const * J₁ w * J w)) ∈ X :=
    hb C_const hJ₁_ibp hJ₁X hJ_ibp hJX
  have hJ_hinfty : MemDiskHInfty J := (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ_bl).1
  have hexp_hinfty : MemDiskHInfty (fun w ↦ Complex.exp (C_const * J₁ w * J w)) := by
    refine memDiskHInfty_iff_exists_bound.mpr ⟨hX_hol _ hexpX, Real.exp ‖C_const‖,
      (Real.exp_pos _).le, fun w hw ↦ ?_⟩
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul]
    have h1 : ‖J₁ w‖ ≤ 1 := hJ₁_bl.isDiskInnerFunction.norm_le_one hw
    have h2 : ‖J w‖ ≤ 1 := hJ_bl.isDiskInnerFunction.norm_le_one hw
    calc ‖C_const‖ * ‖J₁ w‖ * ‖J w‖
        ≤ ‖C_const‖ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) zero_le_one)
      _ = ‖C_const‖ := by ring
  obtain ⟨hf_hinfty, hfX⟩ := hc hJ_hinfty hJX hexp_hinfty hexpX
  exact ⟨A, hA_diff, hA_growth, _, hf_hinfty, hfX, hode, hf_zeros⟩

/-- **Carleson–Newman perturbation variant of the subspace prescribed-zero criterion**: in the
subspace criterion for $f'' + A f = 0$, the uniform-separation perturbation hypothesis and the
interpolating-product exponential hypothesis may be replaced simultaneously by perturbation under
$\rho(a_k, b_k) < s$ for arbitrary $s \in (0, 1)$ together with membership of $\exp(c B I) \in X$
whenever $B \in X$ is an interpolating Blaschke product and $I \in X$ is a Carleson–Newman Blaschke
product. -/
theorem exists_secondOrderODESolution_of_subspace_remark1
    {X : Submodule ℂ (ℂ → ℂ)}
    (hX_hol : ∀ g ∈ X, DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hc_pert : ∀ ⦃B I : ℂ → ℂ⦄ ⦃a b : ℕ → ℂ⦄ ⦃s : ℝ⦄,
      IsInterpolatingBlaschkeProductWithZeros B a →
      Complex.IsDiskBlaschkeProductWithZeros I b →
      s ∈ Ioo (0 : ℝ) 1 →
      (∀ k : ℕ, TauCeti.pseudoHyperbolicExpr (a k) (b k) < s) →
      B ∈ X → I ∈ X)
    (hd_exp : ∀ ⦃B I : ℂ → ℂ⦄ (c : ℂ),
      IsInterpolatingBlaschkeProduct B → B ∈ X →
      IsCarlesonNewmanBlaschkeProduct I → I ∈ X →
      (fun w ↦ Complex.exp (c * B w * I w)) ∈ X)
    (hc_mul : ∀ ⦃f g : ℂ → ℂ⦄,
      MemDiskHInfty f → f ∈ X → MemDiskHInfty g → g ∈ X →
      MemDiskHInfty (fun w ↦ f w * g w) ∧ (fun w ↦ f w * g w) ∈ X)
    {z : ℕ → ℂ} {J : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z)
    (hJX : J ∈ X) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 2 A ∧
      ∃ f : ℂ → ℂ, MemDiskHInfty f ∧ f ∈ X ∧ IsSecondOrderODESolution A f ∧
        HasZeroSequenceOnDisk f z := by
  obtain ⟨γ₁, hγ₁, C_const, η, J₁, A, _, hdist, _, hJ₁, hA_diff, hA_growth,
    _, _, _, hode, hf_zeros⟩ := priv_secondOrderODE_blaschke_core hJ
  have hs_mem : γ₁ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hγ₁.1], by linarith [hγ₁.2]⟩
  have hdist_lt : ∀ k : ℕ, TauCeti.pseudoHyperbolicExpr (z k) (η k) < γ₁ / 2 :=
    fun k ↦ (hdist k).trans_lt (by linarith [hγ₁.1])
  have hJ_bl := (isInterpolatingBlaschkeProductWithZeros_iff.mp hJ).1
  have hJ₁_bl := (isInterpolatingBlaschkeProductWithZeros_iff.mp hJ₁).1
  have hJ₁X : J₁ ∈ X := hc_pert hJ hJ₁_bl hs_mem hdist_lt hJX
  have hJ_ibp : IsInterpolatingBlaschkeProduct J :=
    isInterpolatingBlaschkeProduct_iff.mpr ⟨ℕ, inferInstance, z, hJ⟩
  have hJ₁_ibp : IsInterpolatingBlaschkeProduct J₁ :=
    isInterpolatingBlaschkeProduct_iff.mpr ⟨ℕ, inferInstance, η, hJ₁⟩
  have hexpX' : (fun w ↦ Complex.exp (C_const * J w * J₁ w)) ∈ X :=
    hd_exp C_const hJ_ibp hJX hJ₁_ibp.isCarlesonNewmanBlaschkeProduct hJ₁X
  have hexp_eq : (fun w ↦ Complex.exp (C_const * J w * J₁ w)) =
      fun w ↦ Complex.exp (C_const * J₁ w * J w) :=
    funext fun w ↦ congrArg Complex.exp (by ring)
  have hexpX : (fun w ↦ Complex.exp (C_const * J₁ w * J w)) ∈ X := hexp_eq ▸ hexpX'
  have hJ_hinfty : MemDiskHInfty J := (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ_bl).1
  have hexp_hinfty : MemDiskHInfty (fun w ↦ Complex.exp (C_const * J₁ w * J w)) := by
    refine memDiskHInfty_iff_exists_bound.mpr ⟨hX_hol _ hexpX, Real.exp ‖C_const‖,
      (Real.exp_pos _).le, fun w hw ↦ ?_⟩
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul]
    have h1 : ‖J₁ w‖ ≤ 1 := hJ₁_bl.isDiskInnerFunction.norm_le_one hw
    have h2 : ‖J w‖ ≤ 1 := hJ_bl.isDiskInnerFunction.norm_le_one hw
    calc ‖C_const‖ * ‖J₁ w‖ * ‖J w‖
        ≤ ‖C_const‖ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) zero_le_one)
      _ = ‖C_const‖ := by ring
  obtain ⟨hf_hinfty, hfX⟩ := hc_mul hJ_hinfty hJX hexp_hinfty hexpX
  exact ⟨A, hA_diff, hA_growth, _, hf_hinfty, hfX, hode, hf_zeros⟩

end SubspaceCriteria

/-! ### 5. Multiplier Spaces of Banach Spaces of Analytic Functions -/

section MultiplierSpaces

/-- Pointwise multiplication closure of `multiplierSpace S` for any function class `S`. -/
theorem multiplierSpace_mul_mem {S : Set (ℂ → ℂ)} {f g : ℂ → ℂ}
    (hf : f ∈ multiplierSpace S) (hg : g ∈ multiplierSpace S) :
    (fun z ↦ f z * g z) ∈ multiplierSpace S := by
  rw [mem_multiplierSpace_iff] at hf hg ⊢
  refine ⟨hf.2 g hg.1, fun u hu ↦ ?_⟩
  have hmul : (fun z ↦ (f z * g z) * u z) = fun z ↦ f z * (g z * u z) :=
    funext fun z ↦ mul_assoc (f z) (g z) (u z)
  rw [hmul]
  exact hf.2 _ (hg.2 u hu)

/-- For any $\mathbb{C}$-submodule $Y$ of `ℂ → ℂ`, `multiplierSpace Y` forms a
$\mathbb{C}$-submodule of `ℂ → ℂ`. -/
def multiplierSpaceSubmodule (Y : Submodule ℂ (ℂ → ℂ)) : Submodule ℂ (ℂ → ℂ) where
  carrier := multiplierSpace (Y : Set (ℂ → ℂ))
  zero_mem' := mem_multiplierSpace_iff.mpr ⟨Y.zero_mem, fun g _ ↦ by
    have heq : (fun z : ℂ ↦ (0 : ℂ → ℂ) z * g z) = 0 := funext fun z ↦ zero_mul (g z)
    rw [heq]; exact Y.zero_mem⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rw [mem_multiplierSpace_iff] at hf₁ hf₂ ⊢
    refine ⟨Y.add_mem hf₁.1 hf₂.1, fun g hg ↦ ?_⟩
    have heq : (fun z ↦ (f₁ + f₂) z * g z) =
        (fun z ↦ f₁ z * g z) + (fun z ↦ f₂ z * g z) :=
      funext fun z ↦ add_mul (f₁ z) (f₂ z) (g z)
    rw [heq]; exact Y.add_mem (hf₁.2 g hg) (hf₂.2 g hg)
  smul_mem' c {f} hf := by
    rw [mem_multiplierSpace_iff] at hf ⊢
    refine ⟨Y.smul_mem c hf.1, fun g hg ↦ ?_⟩
    have heq : (fun z ↦ (c • f) z * g z) = c • (fun z ↦ f z * g z) :=
      funext fun z ↦ mul_assoc c (f z) (g z)
    rw [heq]; exact Y.smul_mem c (hf.2 g hg)

/-- Underlying carrier set of `multiplierSpaceSubmodule`. -/
theorem multiplierSpaceSubmodule_def (Y : Submodule ℂ (ℂ → ℂ)) :
    (multiplierSpaceSubmodule Y : Set (ℂ → ℂ)) = multiplierSpace (Y : Set (ℂ → ℂ)) := rfl

/-- Membership in `multiplierSpaceSubmodule Y` is equivalent to `multiplierSpace Y`. -/
@[simp, grind =]
theorem mem_multiplierSpaceSubmodule_iff {Y : Submodule ℂ (ℂ → ℂ)} {f : ℂ → ℂ} :
    f ∈ multiplierSpaceSubmodule Y ↔ f ∈ multiplierSpace (Y : Set (ℂ → ℂ)) := Iff.rfl

private def privDiskRangeSubmodule {E : Type*} [AddCommGroup E] [Module ℂ E]
    (toFun : E →ₗ[ℂ] (ℂ → ℂ)) : Submodule ℂ (ℂ → ℂ) where
  carrier := {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)}
  zero_mem' := ⟨0, fun z _ ↦ by simp⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    refine ⟨g₁ + g₂, fun z hz ↦ ?_⟩
    simp [hg₁ hz, hg₂ hz]
  smul_mem' := by
    rintro c f ⟨g, hg⟩
    refine ⟨c • g, fun z hz ↦ ?_⟩
    simp [hg hz]

/-- **Boundedness of multipliers on Banach spaces of analytic functions** (Duren–Romberg–Shields):
let $E$ be a complex Banach space mapped linearly into functions holomorphic on $\mathbb{D}$ such
that elements of $E$ are uniquely determined by their values on $\mathbb{D}$ and every point
evaluation on $\mathbb{D}$ is continuous on $E$. Then every multiplier of the induced analytic
function space $\{h : \mathbb{C} \to \mathbb{C} \mid \exists g \in E,\, h|_{\mathbb{D}} =
(\mathrm{toFun}\, g)|_{\mathbb{D}}\}$ belongs to $H^\infty(\mathbb{D})$. -/
theorem multiplierSpace_eqOn_subset_memDiskHInfty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {toFun : E →ₗ[ℂ] (ℂ → ℂ)}
    (hhol : ∀ g : E, DifferentiableOn ℂ (toFun g) (ball (0 : ℂ) 1))
    (hinj : ∀ g : E, (∀ z ∈ ball (0 : ℂ) 1, toFun g z = 0) → g = 0)
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun g : E ↦ toFun g z))
    {f : ℂ → ℂ}
    (hf : f ∈ multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)}) :
    MemDiskHInfty f := by
  rcases mem_multiplierSpace_iff.mp hf with ⟨⟨g_f, hgf_eq⟩, hmul⟩
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    (hhol g_f).congr fun z hz ↦ hgf_eq hz
  by_cases hnt : Nontrivial E
  · obtain ⟨g₀, hg₀_ne⟩ := exists_ne (0 : E)
    have hex_img : ∀ g : E, ∃ y : E,
        Set.EqOn (fun z ↦ f z * toFun g z) (toFun y) (ball (0 : ℂ) 1) :=
      fun g ↦ hmul (toFun g) ⟨g, fun _ _ ↦ rfl⟩
    choose m hm using hex_img
    let M_lin : E →ₗ[ℂ] E :=
      { toFun := m
        map_add' := fun g₁ g₂ ↦ sub_eq_zero.mp <| hinj (m (g₁ + g₂) - (m g₁ + m g₂)) fun z hz ↦ by
          have h1 := hm (g₁ + g₂) hz
          have h2 := hm g₁ hz
          have h3 := hm g₂ hz
          simp only [map_add, Pi.add_apply, map_sub, Pi.sub_apply] at h1 h2 h3 ⊢
          rw [← h1, ← h2, ← h3]; ring
        map_smul' := fun c g ↦ sub_eq_zero.mp <| hinj (m (c • g) - c • m g) fun z hz ↦ by
          have h1 := hm (c • g) hz
          have h2 := hm g hz
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_sub, Pi.sub_apply] at h1 h2 ⊢
          rw [← h1, ← h2]; ring }
    let M : E →L[ℂ] E := ContinuousLinearMap.ofSeqClosedGraph (g := M_lin)
      fun u x y hu hMu ↦ sub_eq_zero.mp <| hinj (y - M_lin x) fun z hz ↦ by
        have ht₁ : Tendsto (fun n ↦ toFun (M_lin (u n)) z) atTop (𝓝 (toFun y z)) :=
          ((heval z hz).tendsto y).comp hMu
        have ht₂ : Tendsto (fun n ↦ f z * toFun (u n) z) atTop (𝓝 (f z * toFun x z)) :=
          (((heval z hz).tendsto x).comp hu).const_mul (f z)
        have hcongr : (fun n ↦ toFun (M_lin (u n)) z) = fun n ↦ f z * toFun (u n) z :=
          funext fun n ↦ (hm (u n) hz).symm
        have hy_eq : toFun y z = toFun (M_lin x) z :=
          (tendsto_nhds_unique ht₁ (hcongr ▸ ht₂)).trans (hm x hz)
        simp [hy_eq]
    have hM_pow : ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        toFun ((M ^ n) g₀) z = (f z) ^ n * toFun g₀ z := by
      intro n
      induction n with
      | zero => intro z _; simp
      | succ n ih =>
        intro z hz
        rw [pow_succ']
        change toFun (m ((M ^ n) g₀)) z = _
        rw [(hm ((M ^ n) g₀) hz).symm]
        dsimp only
        rw [ih hz, pow_succ']
        ring
    have hpt_off_zeros : ∀ z ∈ ball (0 : ℂ) 1, toFun g₀ z ≠ 0 → ‖f z‖ ≤ ‖M‖ :=
      fun z hz hgz_ne ↦ by
        by_contra! hgt
        have hfz_pos : 0 < ‖f z‖ := (norm_nonneg M).trans_lt hgt
        set r : ℝ := ‖M‖ / ‖f z‖
        have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg M) hfz_pos.le
        have hr_lt : r < 1 := (div_lt_one hfz_pos).mpr hgt
        let evalL : E →L[ℂ] ℂ :=
          { toLinearMap := (LinearMap.proj z).comp toFun
            cont := heval z hz }
        have hbound_n : ∀ n : ℕ, ‖toFun g₀ z‖ ≤ (‖evalL‖ * ‖g₀‖) * r ^ n := fun n ↦ by
          have hp_pos : 0 < ‖f z‖ ^ n := pow_pos hfz_pos n
          have h1 : ‖f z‖ ^ n * ‖toFun g₀ z‖ = ‖evalL ((M ^ n) g₀)‖ := by
            change _ = ‖toFun ((M ^ n) g₀) z‖
            rw [hM_pow n hz, norm_mul, norm_pow]
          have h2 : ‖evalL ((M ^ n) g₀)‖ ≤ ‖evalL‖ * (‖M‖ ^ n * ‖g₀‖) :=
            (evalL.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
              (((M ^ n).le_opNorm g₀).trans
                (mul_le_mul_of_nonneg_right (norm_pow_le M n) (norm_nonneg g₀)))
              (norm_nonneg evalL)
          have hdiv := (le_div_iff₀' hp_pos).mpr (h1.trans_le h2)
          refine hdiv.trans_eq ?_
          dsimp [r]; rw [div_pow]; field_simp [hp_pos.ne']
        have htend : Tendsto (fun n : ℕ ↦ (‖evalL‖ * ‖g₀‖) * r ^ n) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul (‖evalL‖ * ‖g₀‖)
        have hle0 : ‖toFun g₀ z‖ ≤ 0 :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound_n
        linarith [norm_pos_iff.mpr hgz_ne]
    refine memDiskHInfty_iff_exists_bound.mpr ⟨hf_diff, ‖M‖, norm_nonneg M, fun w hw ↦ ?_⟩
    by_contra! hgt_w
    have hf_cont : ContinuousAt (fun u : ℂ ↦ ‖f u‖) w :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hw)).continuousAt.norm
    have hev_zero : toFun g₀ =ᶠ[𝓝 w] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hw, hf_cont.eventually (lt_mem_nhds hgt_w)]
        with u hu hfu_gt
      by_contra hgu_ne
      linarith [hpt_off_zeros u hu hgu_ne]
    have hall_zero : EqOn (toFun g₀) 0 (ball (0 : ℂ) 1) :=
      ((hhol g₀).analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hw hev_zero
    exact hg₀_ne (hinj g₀ fun z hz ↦ hall_zero hz)
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hg0 : g_f = 0 := hsub.elim g_f 0
    refine memDiskHInfty_iff_exists_bound.mpr ⟨hf_diff, 0, le_rfl, fun z hz ↦ ?_⟩
    rw [hgf_eq hz, hg0, map_zero, Pi.zero_apply, norm_zero]

/-- **Boundedness of multipliers on `Set.range toFun`** (Duren–Romberg–Shields): if $E$ is a
complex Banach space mapped linearly into functions holomorphic on $\mathbb{D}$ such that elements
of $E$ are uniquely determined on $\mathbb{D}$ and every point evaluation on $\mathbb{D}$ is
continuous on $E$, then every $f \in M(\mathrm{range}(\mathrm{toFun}))$ belongs to
$H^\infty(\mathbb{D})$. -/
theorem multiplierSpace_subset_memDiskHInfty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {toFun : E →ₗ[ℂ] (ℂ → ℂ)}
    (hhol : ∀ g : E, DifferentiableOn ℂ (toFun g) (ball (0 : ℂ) 1))
    (hinj : ∀ g : E, (∀ z ∈ ball (0 : ℂ) 1, toFun g z = 0) → g = 0)
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun g : E ↦ toFun g z))
    {f : ℂ → ℂ} (hf : f ∈ multiplierSpace (Set.range toFun)) :
    MemDiskHInfty f := by
  refine multiplierSpace_eqOn_subset_memDiskHInfty hhol hinj heval ?_
  rcases mem_multiplierSpace_iff.mp hf with ⟨⟨g_f, rfl⟩, hmul⟩
  refine mem_multiplierSpace_iff.mpr ⟨⟨g_f, fun _ _ ↦ rfl⟩, ?_⟩
  rintro h ⟨g_h, hgh_eq⟩
  obtain ⟨y, hy⟩ := hmul (toFun g_h) ⟨g_h, rfl⟩
  exact ⟨y, fun z hz ↦ by dsimp only; rw [hy, hgh_eq hz]⟩

/-- **Prescribed-zero second-order ODE solutions in multiplier spaces**: for a complex Banach space
$E$ of analytic functions on $\mathbb{D}$ with continuous point evaluations, replacing the subspace
$X$ in the prescribed-zero criterion by the multiplier space $M(X_E)$ of
$X_E = \{h : \mathbb{C} \to \mathbb{C} \mid \exists g \in E,\, h|_{\mathbb{D}} =
(\mathrm{toFun}\, g)|_{\mathbb{D}}\}$ discharges the $H^\infty$-algebra condition automatically and
yields an analytic coefficient $A \in H^\infty_2$ and a bounded solution
$f \in H^\infty(\mathbb{D}) \cap M(X_E)$ of $f'' + A f = 0$ with prescribed simple zeros $(z_k)$. -/
theorem exists_secondOrderODESolution_multiplierSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {toFun : E →ₗ[ℂ] (ℂ → ℂ)}
    (hhol : ∀ g : E, DifferentiableOn ℂ (toFun g) (ball (0 : ℂ) 1))
    (hinj : ∀ g : E, (∀ z ∈ ball (0 : ℂ) 1, toFun g z = 0) → g = 0)
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun g : E ↦ toFun g z))
    (ha : ∀ ⦃B I : ℂ → ℂ⦄ ⦃a b : ℕ → ℂ⦄ ⦃γ s : ℝ⦄,
      Complex.IsDiskBlaschkeProductWithZeros B a →
      γ ∈ Ioo (0 : ℝ) 1 →
      (∀ m : ℕ, γ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (a n.1) (a m)) →
      Complex.IsDiskBlaschkeProductWithZeros I b →
      s ∈ Ioo (0 : ℝ) (γ / 2) →
      (∀ k : ℕ, TauCeti.pseudoHyperbolicExpr (a k) (b k) ≤ s) →
      B ∈ multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)} →
      I ∈ multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)})
    (hb : ∀ ⦃B I : ℂ → ℂ⦄ (c : ℂ),
      IsInterpolatingBlaschkeProduct B →
      B ∈ multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)} →
      IsInterpolatingBlaschkeProduct I →
      I ∈ multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)} →
      (fun w ↦ Complex.exp (c * B w * I w)) ∈
        multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)})
    {z : ℕ → ℂ} {J : ℂ → ℂ}
    (hJ : IsInterpolatingBlaschkeProductWithZeros J z)
    (hJM : J ∈ multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)}) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 2 A ∧
      ∃ f : ℂ → ℂ, MemDiskHInfty f ∧
        f ∈ multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)} ∧
        IsSecondOrderODESolution A f ∧ HasZeroSequenceOnDisk f z := by
  let MSub : Submodule ℂ (ℂ → ℂ) := multiplierSpaceSubmodule (privDiskRangeSubmodule toFun)
  have hM_hol : ∀ h ∈ MSub, DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun h hh ↦ by
    rcases (mem_multiplierSpace_iff.mp hh).1 with ⟨g, hg_eq⟩
    exact (hhol g).congr fun w hw ↦ hg_eq hw
  have hc : ∀ ⦃f₁ g₁ : ℂ → ℂ⦄,
      MemDiskHInfty f₁ → f₁ ∈ MSub → MemDiskHInfty g₁ → g₁ ∈ MSub →
      MemDiskHInfty (fun w ↦ f₁ w * g₁ w) ∧ (fun w ↦ f₁ w * g₁ w) ∈ MSub :=
    fun f₁ g₁ _ hf₁ _ hg₁ ↦
      have hfg_mem : (fun w ↦ f₁ w * g₁ w) ∈
          multiplierSpace {h : ℂ → ℂ | ∃ g : E, Set.EqOn h (toFun g) (ball (0 : ℂ) 1)} :=
        multiplierSpace_mul_mem hf₁ hg₁
      ⟨multiplierSpace_eqOn_subset_memDiskHInfty hhol hinj heval hfg_mem, hfg_mem⟩
  exact exists_secondOrderODESolution_of_subspace (X := MSub) hM_hol ha hb hc hJ hJM

end MultiplierSpaces

/-! ### 6. Intended-Domain Non-Vacuity on $H^\infty(\mathbb{D})$ and Dyadic Interpolating Zeros -/

section IntendedDomainBenchmarks

/-- Canonical $\mathbb{C}$-linear zero-extension map from the Banach space
`Complex.HInftyBanachAlg (ball (0 : ℂ) 1)` into `ℂ → ℂ`. -/
def bcfZeroExtendLinearMap : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →ₗ[ℂ] (ℂ → ℂ) where
  toFun F := Complex.bcfZeroExtend F.1
  map_add' F G := funext fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact Complex.bcfZeroExtend_add_of_mem F G hz
    · simp [Complex.bcfZeroExtend_of_notMem _ hz]
  map_smul' c F := funext fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact Complex.bcfZeroExtend_smul_of_mem c F hz
    · simp [Complex.bcfZeroExtend_of_notMem _ hz]

/-- Explicit function formula for `bcfZeroExtendLinearMap`. -/
theorem bcfZeroExtendLinearMap_def (F : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    bcfZeroExtendLinearMap F = Complex.bcfZeroExtend F.1 := rfl

/-- Pointwise evaluation of `bcfZeroExtendLinearMap`. -/
@[simp, grind =]
theorem bcfZeroExtendLinearMap_apply (F : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    bcfZeroExtendLinearMap F z = Complex.bcfZeroExtend F.1 z := rfl

private lemma priv_eqOn_bcfZeroExtendLinearMap_iff {h : ℂ → ℂ} :
    (∃ g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      Set.EqOn h (bcfZeroExtendLinearMap g) (ball (0 : ℂ) 1)) ↔ MemDiskHInfty h := by
  constructor
  · rintro ⟨g, hg⟩
    have hg_mem := (memDiskHInfty_bcfZeroExtend g).1
    exact memDiskHInfty_iff_exists_bound.mpr
      ⟨hg_mem.1.congr (fun z hz ↦ hg hz), ‖g‖, norm_nonneg g,
        fun z hz ↦ hg hz ▸ Complex.norm_bcfZeroExtend_le_norm g z⟩
  · intro hh
    refine ⟨hh.toHInftyBanachAlg, fun z hz ↦ ?_⟩
    rw [bcfZeroExtendLinearMap_apply, Complex.bcfZeroExtend_of_mem _ hz,
      hh.coe_toHInftyBanachAlg_apply]

private lemma priv_mem_multiplierSpace_hInfty_iff {h : ℂ → ℂ} :
    h ∈ multiplierSpace {u : ℂ → ℂ | ∃ g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      Set.EqOn u (bcfZeroExtendLinearMap g) (ball (0 : ℂ) 1)} ↔ MemDiskHInfty h := by
  rw [mem_multiplierSpace_iff]
  simp only [Set.mem_ofPred_eq, priv_eqOn_bcfZeroExtendLinearMap_iff]
  exact ⟨fun hh ↦ hh.1, fun hh ↦ ⟨hh, fun _ hg ↦ hh.mul hg⟩⟩

/-- Intended-domain non-vacuity benchmark: on the infinite-dimensional Banach space
`Complex.HInftyBanachAlg (ball (0 : ℂ) 1)`, there exists an infinite interpolating zero sequence
`z : ℕ → ℂ` and associated interpolating Blaschke product `J` for which all hypotheses of
`exists_secondOrderODESolution_multiplierSpace` and
`exists_secondOrderODESolution_of_subspace_remark1` hold simultaneously, yielding bounded analytic
solutions of $f'' + A f = 0$ with $A \in H^\infty_2$ and exact simple zero sequence `z`. -/
theorem exists_secondOrderODESolution_dyadicBlaschkeSeq_hInfty :
    ∃ (z : ℕ → ℂ) (J : ℂ → ℂ),
      IsInterpolatingBlaschkeProductWithZeros J z ∧
      (∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 2 A ∧
        ∃ f : ℂ → ℂ, MemDiskHInfty f ∧
          f ∈ multiplierSpace {u : ℂ → ℂ | ∃ g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
            Set.EqOn u (bcfZeroExtendLinearMap g) (ball (0 : ℂ) 1)} ∧
          IsSecondOrderODESolution A f ∧ HasZeroSequenceOnDisk f z) ∧
      (∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 2 A ∧
        ∃ f : ℂ → ℂ, MemDiskHInfty f ∧ f ∈ diskHInftySubmodule ∧ IsSecondOrderODESolution A f ∧
          HasZeroSequenceOnDisk f z) := by
  have hz : Complex.IsUniformlySeparatedSeq Complex.dyadicBlaschkeSeq :=
    Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq
  let J : ℂ → ℂ := Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq
  have hJ : IsInterpolatingBlaschkeProductWithZeros J Complex.dyadicBlaschkeSeq :=
    isInterpolatingBlaschkeProductWithZeros_iff.mpr
      ⟨isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 hz.isBlaschkeSeq, hz⟩
  have hJ_hinfty : MemDiskHInfty J := (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hJ.1).1
  have hhol : ∀ g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      DifferentiableOn ℂ (bcfZeroExtendLinearMap g) (ball (0 : ℂ) 1) :=
    fun g ↦ (memDiskHInfty_bcfZeroExtend g).1.1
  have hinj : ∀ g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtendLinearMap g z = 0) → g = 0 := fun g hg ↦ by
    apply Subtype.ext; ext ⟨z, hz⟩
    have h0 := hg z hz
    rw [bcfZeroExtendLinearMap_apply, Complex.bcfZeroExtend_of_mem _ hz] at h0
    exact h0
  have heval : ∀ z ∈ ball (0 : ℂ) 1,
      Continuous (fun g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦
        bcfZeroExtendLinearMap g z) := fun z hz ↦ by
    have heq : (fun g : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ bcfZeroExtendLinearMap g z) =
        fun g ↦ g.1 ⟨z, hz⟩ :=
      funext fun g ↦ Complex.bcfZeroExtend_of_mem g.1 hz
    rw [heq]
    exact (BoundedContinuousFunction.evalCLM ℂ (⟨z, hz⟩ : ball (0 : ℂ) 1)).continuous.comp
      continuous_subtype_val
  refine ⟨Complex.dyadicBlaschkeSeq, J, hJ, ?_, ?_⟩
  · exact exists_secondOrderODESolution_multiplierSpace hhol hinj heval
      (fun _ _ _ _ _ _ _ _ _ hI _ _ _ ↦ priv_mem_multiplierSpace_hInfty_iff.mpr
        (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hI).1)
      (fun _ _ c _ hB _ hI ↦ priv_mem_multiplierSpace_hInfty_iff.mpr <|
        (((priv_mem_multiplierSpace_hInfty_iff.mp hB).const_mul c).mul
          (priv_mem_multiplierSpace_hInfty_iff.mp hI)).cexp)
      hJ (priv_mem_multiplierSpace_hInfty_iff.mpr hJ_hinfty)
  · exact exists_secondOrderODESolution_of_subspace_remark1 (X := diskHInftySubmodule)
      (fun _ hg ↦ hg.1)
      (fun _ _ _ _ _ _ hI _ _ _ ↦ (memDiskHInfty_of_isDiskBlaschkeProductWithZeros hI).1)
      (fun _ _ c _ hB _ hI ↦ ((hB.const_mul c).mul hI).cexp)
      (fun _ _ hf _ hg _ ↦ ⟨hf.mul hg, hf.mul hg⟩)
      hJ hJ_hinfty

end IntendedDomainBenchmarks

end Papers.arxiv_2208_03706
