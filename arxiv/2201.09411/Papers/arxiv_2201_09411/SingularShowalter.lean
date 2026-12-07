module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.LandweberRegularization
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Singular Systems, Deterministic Showalter Flow, and Commuting Covariance Operators

Formalizes the deterministic operator-theoretic and spectral foundations of Stochastic
Asymptotical Regularization (SAR) for compact linear inverse problems `A x = y` between real
Hilbert spaces (`arXiv:2201.09411v1`, `ChenZhang.tex`):

1. **Type-II ill-posedness**: a compact bounded linear operator `A : X →L[ℝ] Y` between Banach
   spaces with infinite-dimensional algebraic range has non-closed range
   (`not_isClosed_range_of_isCompactOperator`).
2. **Ordered singular system**: `IsSingularBasis A u v lam`, compact-operator existence
   `exists_isSingularBasis` in nonincreasing singular-value order, `lam 0 = ‖A‖`, spectral action
   of `A.gramOp`, `NormedSpace.exp (-t • A.gramOp)`, and continuous functional calculus `cfc`,
   together with Parseval norm-squared expansions on `(ker A)ᗮ`.
3. **Deterministic Showalter flow**: `showalterMean`, initial condition, evolution ODE
   `d/dt x(t) = A* (yδ - A x(t))`, residual propagation, modal coordinate formula, exact-data
   error formula and convergence as `t → ∞`, the Vainikko constant `vainikkoConst`, and the
   perturbed-data `O(√t ‖yδ - y‖)` stability bound.
4. **Commuting covariance operator and inverse-Gram trace**: `IsDiagonalizedOn`, commutativity
   `Q ∘L A.gramOp = A.gramOp ∘L Q`, canonical diagonal constructor `mkDiagonalCovOp`, and
   `SummableInvGramTrace` / `invGramTrace`.

## Main declarations

* `Papers.arxiv_2201_09411.not_isClosed_range_of_isCompactOperator`
* `Papers.arxiv_2201_09411.IsSingularBasis`,
  `Papers.arxiv_2201_09411.exists_isSingularBasis`,
  `Papers.arxiv_2201_09411.lam_zero_eq_opNorm`,
  `Papers.arxiv_2201_09411.gramOp_apply_u`,
  `Papers.arxiv_2201_09411.cfc_gramOp_apply_u`,
  `Papers.arxiv_2201_09411.exp_neg_smul_gramOp_apply_u`,
  `Papers.arxiv_2201_09411.hasSum_inner_u_sq_of_mem_ker_perp`,
  `Papers.arxiv_2201_09411.hasSum_norm_exp_neg_smul_gramOp_sq`,
  `Papers.arxiv_2201_09411.hasSum_norm_apply_sq`
* `Papers.arxiv_2201_09411.showalterMean`,
  `Papers.arxiv_2201_09411.hasDerivAt_showalterMean`,
  `Papers.arxiv_2201_09411.apply_showalterMean_sub`,
  `Papers.arxiv_2201_09411.inner_u_showalterMean`,
  `Papers.arxiv_2201_09411.showalterMean_exact_sub`,
  `Papers.arxiv_2201_09411.tendsto_showalterMean_exact`,
  `Papers.arxiv_2201_09411.vainikkoConst`,
  `Papers.arxiv_2201_09411.norm_showalterMean_sub_showalterMean_sq_le`
* `Papers.arxiv_2201_09411.IsDiagonalizedOn`,
  `Papers.arxiv_2201_09411.commute_gramOp`,
  `Papers.arxiv_2201_09411.mkDiagonalCovOp`,
  `Papers.arxiv_2201_09411.SummableInvGramTrace`,
  `Papers.arxiv_2201_09411.invGramTrace`,
  `Papers.arxiv_2201_09411.summable_q_of_summableInvGramTrace`

## Source correspondence

* `ChenZhang.tex` (`arXiv:2201.09411v1`):
  Section 1 (Eqs. (1), (4), (6), lines 92–123) and
  Section 2 (Eqs. (8), (15), (16), (19), (20), (22)–(24), lines 156, 279–358).

## Formalization Notes

* Indexing convention: `ChenZhang.tex` indexes singular systems by `j ∈ {1, 2, ...}` with
  `λ₁ = ‖A‖`; Lean indexes over `ℕ = {0, 1, ...}` with `lam 0 = ‖A‖`.
* Vainikko constant display (line 355, following Eq. (24)): the prose writes
  `\sup_{\lambda \in \mathbb{R}_+} \sqrt{\lambda}(\lambda - e^{-\lambda}) \approx 0.6382` (which
  is unbounded as `λ → ∞`) as a typographical slip for
  `\sup_{u > 0} (1 - e^{-u}) / \sqrt{u} \approx 0.6382` used in Eq. (24); `vainikkoConst`
  formalizes `sSup ((fun u ↦ (1 - Real.exp (-u)) / Real.sqrt u) '' Set.Ioi 0)`.
-/

public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2201_09411

/-! ### 1. Type-II Ill-Posedness of Infinite-Rank Compact Operators -/

section TypeTwoIllPosed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A compact bounded linear operator `A : X →L[ℝ] Y` between real Banach spaces whose algebraic
range is not finite-dimensional cannot have closed range (`R(A) ≠ closure (R(A))`, Nashed type-II
ill-posedness). -/
theorem not_isClosed_range_of_isCompactOperator {A : X →L[ℝ] Y} (hA : IsCompactOperator A)
    (hinf : ¬ Module.Finite ℝ (LinearMap.range (A : X →ₗ[ℝ] Y))) :
    ¬ IsClosed (Set.range A) := by
  intro hclosed
  let R : Submodule ℝ Y := LinearMap.range (A : X →ₗ[ℝ] Y)
  have hR_set : (R : Set Y) = Set.range A := LinearMap.coe_range (A : X →ₗ[ℝ] Y)
  have hR_closed : IsClosed (R : Set Y) := hR_set.symm ▸ hclosed
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let f : X →L[ℝ] R := A.codRestrict R (fun x ↦ LinearMap.mem_range_self (A : X →ₗ[ℝ] Y) x)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, Subtype.ext rfl⟩
  have hopen : IsOpen (f '' Metric.ball (0 : X) 1) :=
    f.isOpenMap hf_surj (Metric.ball 0 1) Metric.isOpen_ball
  have h0_mem : (0 : R) ∈ f '' Metric.ball (0 : X) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero f⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  have hr : 0 < ε / 2 := half_pos hε
  have hcball : Metric.closedBall (0 : R) (ε / 2) ⊆ f '' Metric.ball (0 : X) 1 :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have himg_sub : ((↑) : R → Y) '' Metric.closedBall (0 : R) (ε / 2) ⊆
      closure (A '' Metric.ball (0 : X) 1) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hcball hw
    exact subset_closure ⟨x, hx, rfl⟩
  have himg_closed : IsClosed (((↑) : R → Y) '' Metric.closedBall (0 : R) (ε / 2)) :=
    (Topology.IsClosedEmbedding.subtypeVal hR_closed).isClosedMap _ Metric.isClosed_closedBall
  have himg_compact : IsCompact (((↑) : R → Y) '' Metric.closedBall (0 : R) (ε / 2)) :=
    (hA.isCompact_closure_image_ball 1).of_isClosed_subset himg_closed himg_sub
  have hcball_compact : IsCompact (Metric.closedBall (0 : R) (ε / 2)) :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr himg_compact
  have : FiniteDimensional ℝ R :=
    FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := ℝ) hr hcball_compact
  exact hinf inferInstance

end TypeTwoIllPosed

/-! ### 2. Ordered Singular System and Spectral Modal Expansions -/

section DecreasingBijection

private lemma exists_max_compl {ι : Type*} [Infinite ι] {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hr_zero : Tendsto r cofinite (𝓝 0)) (U : Finset ι) :
    ∃ m, m ∉ U ∧ ∀ i, i ∉ U → r i ≤ r m := by
  classical
  obtain ⟨k₀, hk₀⟩ := Infinite.exists_notMem_finset U
  have hfin : {i : ι | r k₀ ≤ r i}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hr_zero.eventually_lt_const (hr_pos k₀)
  let C : Finset ι := hfin.toFinset.filter (· ∉ U)
  have hk₀_mem : k₀ ∈ C :=
    Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr le_rfl), hk₀⟩
  obtain ⟨m, hmC, hmax⟩ := Finset.exists_max_image C r ⟨k₀, hk₀_mem⟩
  refine ⟨m, (Finset.mem_filter.mp hmC).2, fun i hi ↦ ?_⟩
  by_cases hle : r k₀ ≤ r i
  · exact hmax i (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr hle), hi⟩)
  · exact (lt_of_not_ge hle).le.trans (hmax k₀ hk₀_mem)

private noncomputable def decForbid {ι : Type*} [Infinite ι] [DecidableEq ι] {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr_zero : Tendsto r cofinite (𝓝 0)) : ℕ → Finset ι
  | 0 => ∅
  | n + 1 =>
    let U := decForbid hr_pos hr_zero n
    insert (Classical.choose (exists_max_compl hr_pos hr_zero U)) U

private noncomputable def decEnum {ι : Type*} [Infinite ι] [DecidableEq ι] {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr_zero : Tendsto r cofinite (𝓝 0)) (n : ℕ) : ι :=
  Classical.choose (exists_max_compl hr_pos hr_zero (decForbid hr_pos hr_zero n))

private lemma mem_decForbid_iff {ι : Type*} [Infinite ι] [DecidableEq ι] {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr_zero : Tendsto r cofinite (𝓝 0)) (n : ℕ) (x : ι) :
    x ∈ decForbid hr_pos hr_zero n ↔ ∃ m < n, decEnum hr_pos hr_zero m = x := by
  induction n with
  | zero => simp [decForbid]
  | succ n ih =>
    change x ∈ insert (decEnum hr_pos hr_zero n) (decForbid hr_pos hr_zero n) ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact Or.inr ⟨m, hlt, rfl⟩
      · exact Or.inl rfl

private lemma exists_equiv_antitone_of_tendsto_cofinite {ι : Type*} [Infinite ι] {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr_zero : Tendsto r cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, Antitone (r ∘ e) ∧ Tendsto (r ∘ e) atTop (𝓝 0) := by
  classical
  let f := decEnum hr_pos hr_zero
  have hf_spec : ∀ n, f n ∉ decForbid hr_pos hr_zero n ∧
      ∀ i, i ∉ decForbid hr_pos hr_zero n → r i ≤ r (f n) :=
    fun n ↦ Classical.choose_spec (exists_max_compl hr_pos hr_zero (decForbid hr_pos hr_zero n))
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd ((mem_decForbid_iff hr_pos hr_zero b (f a)).mpr ⟨a, hlt, rfl⟩)
        (hab ▸ (hf_spec b).1)
    · rfl
    · exact absurd ((mem_decForbid_iff hr_pos hr_zero a (f b)).mpr ⟨b, hgt, rfl⟩)
        (hab.symm ▸ (hf_spec a).1)
  have hf_anti : Antitone (r ∘ f) := antitone_nat_of_succ_le fun n ↦ by
    apply (hf_spec n).2 (f (n + 1))
    intro hmem
    obtain ⟨m, hm, hfm⟩ := (mem_decForbid_iff hr_pos hr_zero n (f (n + 1))).mp hmem
    exact (hf_spec (n + 1)).1 ((mem_decForbid_iff hr_pos hr_zero (n + 1) (f (n + 1))).mpr
      ⟨m, Nat.lt_succ_of_lt hm, hfm⟩)
  have hf_surj : Function.Surjective f := by
    intro x
    by_contra! hne
    have hx_notMem : ∀ n, x ∉ decForbid hr_pos hr_zero n := by
      intro n hmem
      obtain ⟨m, -, hfm⟩ := (mem_decForbid_iff hr_pos hr_zero n x).mp hmem
      exact hne m hfm
    have hfin : {i : ι | r x ≤ r i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hr_zero.eventually_lt_const (hr_pos x)
    let G := hfin.toFinset
    have hsub : Finset.image f (Finset.range (G.card + 1)) ⊆ G := by
      intro y hy
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hy
      exact hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr ((hf_spec n).2 x (hx_notMem n)))
    have hcard := (Finset.card_image_of_injective _ hf_inj).symm.trans_le (Finset.card_le_card hsub)
    rw [Finset.card_range] at hcard
    omega
  let e : ℕ ≃ ι := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have h_tendsto : Tendsto (r ∘ e) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ hr_zero.comp e.injective.tendsto_cofinite
  exact ⟨e, hf_anti, h_tendsto⟩

end DecreasingBijection

section SingularSystem

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- An ordered singular system `(u, v, lam)` for `A : X →L[ℝ] Y` indexed by `ℕ`: `u` is a
Hilbert basis of `(ker A)ᗮ`, `v` is an orthonormal sequence in `Y`, `lam` is a strictly positive
nonincreasing sequence tending to `0`, and `A (u j) = lam j • v j`,
`A.adjoint (v j) = lam j • u j` for all `j : ℕ`. -/
structure IsSingularBasis (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    (v : ℕ → Y) (lam : ℕ → ℝ) : Prop where
  /-- Orthonormality of the left singular vectors `v : ℕ → Y`. -/
  orthonormal_v : Orthonormal ℝ v
  /-- Strict positivity of every singular value `lam j`. -/
  lam_pos : ∀ j, 0 < lam j
  /-- Monotone nonincreasing ordering `lam 0 ≥ lam 1 ≥ ...` of singular values. -/
  lam_antitone : Antitone lam
  /-- Convergence `lam j → 0` as `j → ∞`. -/
  lam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0)
  /-- Forward singular-vector action `A (u j) = lam j • v j`. -/
  apply_u : ∀ j, A (u j) = lam j • v j
  /-- Adjoint singular-vector action `A.adjoint (v j) = lam j • u j`. -/
  adjoint_apply_v : ∀ j, A.adjoint (v j) = lam j • (u j : X)

theorem isSingularBasis_def (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (v : ℕ → Y) (lam : ℕ → ℝ) :
    IsSingularBasis A u v lam ↔
      Orthonormal ℝ v ∧ (∀ j, 0 < lam j) ∧ Antitone lam ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧ (∀ j, A (u j) = lam j • v j) ∧
        (∀ j, A.adjoint (v j) = lam j • (u j : X)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Every compact bounded linear operator `A : X →L[ℝ] Y` between real Hilbert spaces with
infinite-dimensional range admits an ordered singular system `(u, v, lam)`. -/
theorem exists_isSingularBasis {A : X →L[ℝ] Y} (hA : IsCompactOperator A)
    (hinf : ¬ Module.Finite ℝ (LinearMap.range (A : X →ₗ[ℝ] Y))) :
    ∃ (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (v : ℕ → Y) (lam : ℕ → ℝ),
      IsSingularBasis A u v lam := by
  classical
  let K : Submodule ℝ X := LinearMap.ker (A : X →ₗ[ℝ] Y)
  have : K.HasOrthogonalProjection := inferInstance
  let A₀ : Kᗮ →L[ℝ] Y := A ∘L Kᗮ.subtypeL
  have hA₀ : IsCompactOperator A₀ := hA.comp_clm Kᗮ.subtypeL
  obtain ⟨s, b, -, h_orth⟩ := hA₀.exists_hilbertBasis_pairwise_inner_eq_zero
  have hb_ne_zero : ∀ i : s, A₀ (b i) ≠ 0 := by
    intro i h0
    have hker : ((b i : Kᗮ) : X) ∈ K := h0
    have hmem : ((b i : Kᗮ) : X) ∈ K ⊓ Kᗮ := ⟨hker, (b i).2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact b.orthonormal.ne_zero i (Subtype.ext hmem)
  have hr_pos : ∀ i : s, 0 < ‖A₀ (b i)‖ := fun i ↦ norm_pos_iff.mpr (hb_ne_zero i)
  have hr_zero : Tendsto (fun i : s ↦ ‖A₀ (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hA₀
  have hs_inf : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hfin
    let _ : Fintype s := Fintype.ofFinite s
    have hfinA₀ : (A₀ : Kᗮ →ₗ[ℝ] Y).HasFiniteRange :=
      b.hasFiniteRange_of_apply_eq_zero A₀ Finset.univ (by simp)
    have hfinMod : Module.Finite ℝ (LinearMap.range (A₀ : Kᗮ →ₗ[ℝ] Y)) :=
      Module.Finite.iff_fg.mpr hfinA₀
    have hrange : LinearMap.range (A : X →ₗ[ℝ] Y) = LinearMap.range (A₀ : Kᗮ →ₗ[ℝ] Y) := by
      ext y
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨Kᗮ.orthogonalProjectionOnto x, ?_⟩
        change A (Kᗮ.starProjection x) = A x
        exact DFunLike.congr_fun A.comp_starProjection_orthogonal_ker x
      · rintro ⟨w, rfl⟩
        exact ⟨w, rfl⟩
    exact hinf (hrange ▸ hfinMod)
  obtain ⟨e, h_anti, h_tendsto⟩ := exists_equiv_antitone_of_tendsto_cofinite hr_pos hr_zero
  let u_fn : ℕ → Kᗮ := fun j ↦ b (e j)
  have hu_orth : Orthonormal ℝ u_fn := b.orthonormal.comp _ e.injective
  have hu_span : ⊤ ≤ (Submodule.span ℝ (Set.range u_fn)).topologicalClosure := by
    have hrange : Set.range u_fn = Set.range b := by
      ext w
      simp [u_fn, e.surjective.exists]
    rw [hrange, b.dense_span]
  let u : HilbertBasis ℕ ℝ Kᗮ := HilbertBasis.mk hu_orth hu_span
  have hu_eq : ∀ j : ℕ, u j = b (e j) := congrFun (HilbertBasis.coe_mk hu_orth hu_span)
  let lam : ℕ → ℝ := fun j ↦ ‖A₀ (b (e j))‖
  let v : ℕ → Y := fun j ↦ (lam j)⁻¹ • A₀ (b (e j))
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ hr_pos (e j)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      have hne : lam i ≠ 0 := (hlam_pos i).ne'
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hlam_pos i), v]
      change ((lam i)⁻¹ * lam i) ^ 2 = 1
      rw [inv_mul_cancel₀ hne, one_pow]
    · simp only [hij, ↓reduceIte, v, real_inner_smul_left, real_inner_smul_right]
      rw [h_orth (e.injective.ne hij), mul_zero, mul_zero]
  have happly_u : ∀ j, A (u j) = lam j • v j := fun j ↦ by
    have hne : lam j ≠ 0 := (hlam_pos j).ne'
    rw [hu_eq]
    change A₀ (b (e j)) = lam j • ((lam j)⁻¹ • A₀ (b (e j)))
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hadj_v : ∀ j, A.adjoint (v j) = lam j • (u j : X) := by
    intro j
    let lhs : Kᗮ := ⟨A.adjoint (v j), A.adjoint_apply_mem_orthogonal_ker (v j)⟩
    let rhs : Kᗮ := lam j • u j
    suffices h_eq : lhs = rhs from congrArg Subtype.val h_eq
    apply u.repr.injective
    ext k
    rw [u.repr_apply_apply, u.repr_apply_apply]
    change ⟪(u k : X), A.adjoint (v j)⟫_ℝ = ⟪(u k : X), lam j • (u j : X)⟫_ℝ
    rw [real_inner_comm (A.adjoint (v j)) (u k : X), ContinuousLinearMap.adjoint_inner_left,
      happly_u k, real_inner_smul_right (v j) (v k) (lam k),
      real_inner_smul_right (u k : X) (u j : X) (lam j)]
    have hv_ik := orthonormal_iff_ite.mp hv_orth j k
    have hu_ik := orthonormal_iff_ite.mp u.orthonormal k j
    have hu_sub : ⟪(u k : X), (u j : X)⟫_ℝ = ⟪u k, u j⟫_ℝ := rfl
    rw [hu_sub, hv_ik, hu_ik]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  exact ⟨u, v, lam, hv_orth, hlam_pos, h_anti, h_tendsto, happly_u, hadj_v⟩

/-- For an ordered singular system `(u, v, lam)` of `A`, `⟪A x, v j⟫_ℝ = lam j * ⟪x, u j⟫_ℝ`. -/
theorem inner_apply_v {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (x : X) (j : ℕ) :
    ⟪A x, v j⟫_ℝ = lam j * ⟪x, (u j : X)⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, h.adjoint_apply_v, real_inner_smul_right]

/-- For an ordered singular system `(u, v, lam)` of `A`,
`⟪A.adjoint y, u j⟫_ℝ = lam j * ⟪y, v j⟫_ℝ`. -/
theorem inner_adjoint_apply_u {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (y : Y) (j : ℕ) :
    ⟪A.adjoint y, (u j : X)⟫_ℝ = lam j * ⟪y, v j⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_left, h.apply_u, real_inner_smul_right]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Parseval norm-squared expansion on `(ker A)ᗮ`: for `x ∈ (ker A)ᗮ` and any Hilbert basis `u`
of `(ker A)ᗮ`, `∑' j, ⟪x, u j⟫_ℝ ^ 2 = ‖x‖ ^ 2`. -/
theorem hasSum_inner_u_sq_of_mem_ker_perp {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {x : X}
    (hx : x ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    HasSum (fun j ↦ ⟪x, (u j : X)⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  let x' : (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := ⟨x, hx⟩
  have hparseval := u.hasSum_norm_sq_inner x'
  have hnorm : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := rfl
  rw [hnorm] at hparseval
  refine hparseval.congr_fun fun j ↦ ?_
  change ⟪x, (u j : X)⟫_ℝ ^ 2 = ‖⟪(u j : X), x⟫_ℝ‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem summable_inner_u_sq_of_mem_ker_perp {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {x : X}
    (hx : x ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    Summable (fun j ↦ ⟪x, (u j : X)⟫_ℝ ^ 2) :=
  (hasSum_inner_u_sq_of_mem_ker_perp u hx).summable

omit [CompleteSpace X] [CompleteSpace Y] in
theorem tsum_inner_u_sq_of_mem_ker_perp {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {x : X}
    (hx : x ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    (∑' j, ⟪x, (u j : X)⟫_ℝ ^ 2) = ‖x‖ ^ 2 :=
  (hasSum_inner_u_sq_of_mem_ker_perp u hx).tsum_eq

/-- Modal expansion of `‖A x‖ ^ 2`: for every `x : X`,
`HasSum (fun j ↦ (lam j) ^ 2 * ⟪x, u j⟫_ℝ ^ 2) (‖A x‖ ^ 2)`. -/
theorem hasSum_norm_apply_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (x : X) :
    HasSum (fun j ↦ (lam j) ^ 2 * ⟪x, (u j : X)⟫_ℝ ^ 2) (‖A x‖ ^ 2) := by
  let K : Submodule ℝ X := LinearMap.ker (A : X →ₗ[ℝ] Y)
  let A₀ : Kᗮ →L[ℝ] Y := A ∘L Kᗮ.subtypeL
  let x' : Kᗮ := Kᗮ.orthogonalProjectionOnto x
  have horth : Pairwise fun i j ↦ ⟪A₀ (u i), A₀ (u j)⟫_ℝ = 0 := by
    intro i j hij
    change ⟪A (u i), A (u j)⟫_ℝ = 0
    rw [h.apply_u, h.apply_u, real_inner_smul_left, real_inner_smul_right,
      h.orthonormal_v.inner_eq_zero hij, mul_zero, mul_zero]
  have hsum := u.hasSum_norm_sq_inner_mul_norm_sq_apply horth x'
  have hAx : A₀ x' = A x := by
    change A (Kᗮ.starProjection x) = A x
    exact DFunLike.congr_fun A.comp_starProjection_orthogonal_ker x
  rw [hAx] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  have hinner : ⟪u j, x'⟫_ℝ = ⟪x, (u j : X)⟫_ℝ := by
    rw [Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (u j) x, real_inner_comm]
  have hnorm_u : ‖A₀ (u j)‖ = lam j := by
    change ‖A (u j)‖ = lam j
    rw [h.apply_u, norm_smul, Real.norm_of_nonneg (h.lam_pos j).le, h.orthonormal_v.1 j, mul_one]
  change (lam j) ^ 2 * ⟪x, (u j : X)⟫_ℝ ^ 2 = ‖⟪u j, x'⟫_ℝ‖ ^ 2 * ‖A₀ (u j)‖ ^ 2
  rw [hinner, hnorm_u, Real.norm_eq_abs, sq_abs, mul_comm]

theorem summable_norm_apply_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (x : X) :
    Summable (fun j ↦ (lam j) ^ 2 * ⟪x, (u j : X)⟫_ℝ ^ 2) :=
  (hasSum_norm_apply_sq h x).summable

theorem tsum_norm_apply_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (x : X) :
    (∑' j, (lam j) ^ 2 * ⟪x, (u j : X)⟫_ℝ ^ 2) = ‖A x‖ ^ 2 :=
  (hasSum_norm_apply_sq h x).tsum_eq

/-- The leading singular value `lam 0` of an ordered singular system equals the operator norm
`‖A‖`. -/
theorem lam_zero_eq_opNorm {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) : lam 0 = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · have hnorm_u : ‖(u 0 : X)‖ = 1 := u.orthonormal.1 0
    have hnorm_v : ‖lam 0 • v 0‖ = lam 0 := by
      rw [norm_smul, Real.norm_of_nonneg (h.lam_pos 0).le, h.orthonormal_v.1 0, mul_one]
    calc lam 0 = ‖A (u 0)‖ := by rw [h.apply_u 0, hnorm_v]
      _ ≤ ‖A‖ * ‖(u 0 : X)‖ := A.le_opNorm (u 0)
      _ = ‖A‖ := by rw [hnorm_u, mul_one]
  · refine A.opNorm_le_bound (h.lam_pos 0).le fun x ↦ ?_
    let K : Submodule ℝ X := LinearMap.ker (A : X →ₗ[ℝ] Y)
    let x' : Kᗮ := Kᗮ.orthogonalProjectionOnto x
    have hx_inner : ∀ j, ⟪x, (u j : X)⟫_ℝ = ⟪(x' : X), (u j : X)⟫_ℝ := fun j ↦ by
      rw [real_inner_comm (u j : X) x,
        ← Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (u j) x]
      exact real_inner_comm (x' : X) (u j : X)
    have hsq : ‖A x‖ ^ 2 ≤ (lam 0) ^ 2 * ‖x‖ ^ 2 := by
      rw [← tsum_norm_apply_sq h x]
      have hterm : ∀ j, (lam j) ^ 2 * ⟪x, (u j : X)⟫_ℝ ^ 2 ≤
          (lam 0) ^ 2 * ⟪(x' : X), (u j : X)⟫_ℝ ^ 2 := fun j ↦ by
        rw [hx_inner j]
        have hle : lam j ≤ lam 0 := h.lam_antitone (Nat.zero_le j)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.lam_pos j).le hle 2) (sq_nonneg _)
      have hsum_x' := (hasSum_inner_u_sq_of_mem_ker_perp u x'.2).mul_left ((lam 0) ^ 2)
      have htsum_le := Summable.tsum_le_tsum hterm (hasSum_norm_apply_sq h x).summable
        hsum_x'.summable
      refine htsum_le.trans (hsum_x'.tsum_eq.le.trans ?_)
      have hproj_le : ‖(x' : X)‖ ≤ ‖x‖ := Kᗮ.norm_orthogonalProjectionOnto_apply_le x
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hproj_le 2) (sq_nonneg _)
    have hrhs : (lam 0) ^ 2 * ‖x‖ ^ 2 = (lam 0 * ‖x‖) ^ 2 := by ring
    rw [hrhs] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (h.lam_pos 0).le (norm_nonneg _))).mp hsq

/-- Each right singular vector `u j` is an eigenvector of the Gram operator `A.gramOp = A* A` with
eigenvalue `(lam j) ^ 2`. -/
theorem gramOp_apply_u {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (j : ℕ) :
    A.gramOp (u j) = (lam j) ^ 2 • (u j : X) := by
  rw [ContinuousLinearMap.gramOp_apply, h.apply_u, map_smul, h.adjoint_apply_v, smul_smul, sq]

private lemma isSelfAdjoint_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) (c : ℝ) :
    IsSelfAdjoint (c • T) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, hT.star_eq]

private lemma cfc_apply_eigenvector {T : X →L[ℝ] X} (hT : IsSelfAdjoint T) {w : X} {μ : ℝ}
    (hw : T w = μ • w) {g : ℝ → ℝ} (hg : Continuous g) :
    cfc g T w = g μ • w := by
  let L : ℝ →L[ℝ] X := (1 : ℝ →L[ℝ] ℝ).smulRight w
  let a : ℝ →L[ℝ] ℝ := algebraMap ℝ (ℝ →L[ℝ] ℝ) μ
  have ha : IsSelfAdjoint a := by
    dsimp [a]
    rw [Algebra.algebraMap_eq_smul_one]
    exact isSelfAdjoint_smul_real (IsSelfAdjoint.one _) μ
  have hinter : L ∘L a = T ∘L L := by
    ext1
    simp only [L, a, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, Algebra.algebraMap_eq_smul_one, smul_apply, smul_eq_mul, mul_one,
      one_smul, hw]
  have hstar : L ∘L star a = star T ∘L L := by rwa [ha.star_eq, hT.star_eq]
  have hcfc := L.comp_cfc_eq_cfc_comp hinter hstar g hg.continuousOn hg.continuousOn ha hT
  have heval := DFunLike.congr_fun hcfc (1 : ℝ)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cfc_algebraMap μ g] at heval
  simpa only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    Algebra.algebraMap_eq_smul_one, smul_apply, smul_eq_mul, mul_one, one_smul] using heval.symm

/-- Spectral functional-calculus action of `A.gramOp` on `u j`: for any continuous `g : ℝ → ℝ`,
`cfc g A.gramOp (u j) = g ((lam j) ^ 2) • u j`. -/
theorem cfc_gramOp_apply_u {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) {g : ℝ → ℝ} (hg : Continuous g) (j : ℕ) :
    cfc g A.gramOp (u j) = g ((lam j) ^ 2) • (u j : X) :=
  cfc_apply_eigenvector A.isSelfAdjoint_gramOp (gramOp_apply_u h j) hg

private lemma isSelfAdjoint_exp_smul_gramOp (A : X →L[ℝ] Y) (c : ℝ) :
    IsSelfAdjoint (NormedSpace.exp (c • A.gramOp)) := by
  have hsa := isSelfAdjoint_smul_real A.isSelfAdjoint_gramOp c
  rw [← CFC.real_exp_eq_normedSpace_exp hsa]
  exact cfc_predicate Real.exp (c • A.gramOp)

private lemma adjoint_exp_smul_gramOp (A : X →L[ℝ] Y) (c : ℝ) :
    (NormedSpace.exp (c • A.gramOp)).adjoint = NormedSpace.exp (c • A.gramOp) :=
  (isSelfAdjoint_exp_smul_gramOp A c).star_eq

private lemma exp_smul_gramOp_apply_u {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (c : ℝ) (j : ℕ) :
    NormedSpace.exp (c • A.gramOp) (u j) = Real.exp (c * (lam j) ^ 2) • (u j : X) := by
  have hsa := isSelfAdjoint_smul_real A.isSelfAdjoint_gramOp c
  have heig : (c • A.gramOp) (u j) = (c * (lam j) ^ 2) • (u j : X) := by
    rw [smul_apply, gramOp_apply_u h j, smul_smul]
  rw [← CFC.real_exp_eq_normedSpace_exp hsa, cfc_apply_eigenvector hsa heig Real.continuous_exp]

/-- Action of the semigroup `NormedSpace.exp (-t • A.gramOp)` on a right singular vector `u j`. -/
theorem exp_neg_smul_gramOp_apply_u {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (t : ℝ) (j : ℕ) :
    NormedSpace.exp (-t • A.gramOp) (u j) = Real.exp (-(lam j) ^ 2 * t) • (u j : X) := by
  rw [exp_smul_gramOp_apply_u h (-t) j]
  congr 2
  ring

private lemma exp_smul_gramOp_apply_eq_self_of_mem_ker (A : X →L[ℝ] Y) (c : ℝ) {z : X}
    (hz : z ∈ LinearMap.ker (A : X →ₗ[ℝ] Y)) :
    NormedSpace.exp (c • A.gramOp) z = z := by
  have h0 : (c • A.gramOp) z = (0 : ℝ) • z := by
    have hgz : A.gramOp z = 0 := LinearMap.mem_ker.mp (A.ker_gramOp.symm ▸ hz)
    rw [smul_apply, hgz, smul_zero, zero_smul]
  have hsa := isSelfAdjoint_smul_real A.isSelfAdjoint_gramOp c
  rw [← CFC.real_exp_eq_normedSpace_exp hsa,
    cfc_apply_eigenvector hsa h0 Real.continuous_exp, Real.exp_zero, one_smul]

private lemma exp_smul_gramOp_mem_ker_perp (A : X →L[ℝ] Y) (c : ℝ) {x : X}
    (hx : x ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    NormedSpace.exp (c • A.gramOp) x ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_exp_smul_gramOp A c,
    exp_smul_gramOp_apply_eq_self_of_mem_ker A c hz, (Submodule.mem_orthogonal _ _).mp hx z hz]

/-- Modal Parseval expansion of `‖NormedSpace.exp (-t • A.gramOp) x‖ ^ 2` for `x ∈ (ker A)ᗮ`. -/
theorem hasSum_norm_exp_neg_smul_gramOp_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (t : ℝ) {x : X}
    (hx : x ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    HasSum (fun j ↦ Real.exp (-2 * (lam j) ^ 2 * t) * ⟪x, (u j : X)⟫_ℝ ^ 2)
      (‖NormedSpace.exp (-t • A.gramOp) x‖ ^ 2) := by
  have hmem := exp_smul_gramOp_mem_ker_perp A (-t) hx
  refine (hasSum_inner_u_sq_of_mem_ker_perp u hmem).congr_fun fun j ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_exp_smul_gramOp A (-t),
    exp_neg_smul_gramOp_apply_u h t j, real_inner_smul_right, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

theorem summable_norm_exp_neg_smul_gramOp_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (t : ℝ) {x : X}
    (hx : x ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    Summable (fun j ↦ Real.exp (-2 * (lam j) ^ 2 * t) * ⟪x, (u j : X)⟫_ℝ ^ 2) :=
  (hasSum_norm_exp_neg_smul_gramOp_sq h t hx).summable

theorem tsum_norm_exp_neg_smul_gramOp_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (t : ℝ) {x : X}
    (hx : x ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    (∑' j, Real.exp (-2 * (lam j) ^ 2 * t) * ⟪x, (u j : X)⟫_ℝ ^ 2) =
      ‖NormedSpace.exp (-t • A.gramOp) x‖ ^ 2 :=
  (hasSum_norm_exp_neg_smul_gramOp_sq h t hx).tsum_eq

end SingularSystem

/-! ### 3. Deterministic Showalter Flow and the Vainikko Noise Bound -/

section ShowalterFlow

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The deterministic Showalter (asymptotic regularization) trajectory starting at `x₀` for data
`yδ`, coinciding with the mean `𝔼[x^δ(t)]` of the SAR stochastic evolution:
`exp(-t A* A) x₀ + ∫ s in 0..t, exp(-(t - s) A* A) (A* yδ)`. -/
noncomputable def showalterMean (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (t : ℝ) : X :=
  NormedSpace.exp (-t • A.gramOp) x₀ +
    ∫ s in (0 : ℝ)..t, NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ)

theorem showalterMean_def (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (t : ℝ) :
    showalterMean A x₀ yδ t = NormedSpace.exp (-t • A.gramOp) x₀ +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ) := by rfl

@[simp]
theorem showalterMean_zero (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) :
    showalterMean A x₀ yδ 0 = x₀ := by
  rw [showalterMean_def]
  simp

private lemma exp_add_of_commute_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S T : E →L[ℝ] E} (h : Commute S T) :
    NormedSpace.exp (S + T) = NormedSpace.exp S * NormedSpace.exp T :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)

private lemma continuous_exp_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (z : E) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • T) z) :=
  ((differentiable_exp_smul_const (𝕂 := ℝ) T).continuous).clm_apply continuous_const

private lemma showalterMean_eq_exp_mul_add_integral (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (t : ℝ) :
    showalterMean A x₀ yδ t = NormedSpace.exp (-t • A.gramOp)
      (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A.gramOp) (A.adjoint yδ)) := by
  rw [showalterMean_def, map_add]
  congr 1
  have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A.gramOp) (A.adjoint yδ)) :=
    continuous_exp_smul_apply A.gramOp (A.adjoint yδ)
  rw [← (NormedSpace.exp (-t • A.gramOp)).intervalIntegral_comp_comm
    (hcont.intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hcomm : Commute (-t • A.gramOp) (s • A.gramOp) :=
    ((Commute.refl A.gramOp).smul_left (-t)).smul_right s
  have hsplit : -(t - s) • A.gramOp = -t • A.gramOp + s • A.gramOp := by
    rw [← add_smul]
    congr 1
    ring
  rw [hsplit, exp_add_of_commute_real hcomm, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]

/-- The deterministic Showalter trajectory satisfies the first-order gradient flow ODE
`d/dt x(t) = A.adjoint (yδ - A x(t))`. -/
theorem hasDerivAt_showalterMean (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (t : ℝ) :
    HasDerivAt (showalterMean A x₀ yδ) (A.adjoint (yδ - A (showalterMean A x₀ yδ t))) t := by
  have hfn : showalterMean A x₀ yδ = fun u ↦ NormedSpace.exp (u • (-A.gramOp))
      (x₀ + ∫ s in (0 : ℝ)..u, NormedSpace.exp (s • A.gramOp) (A.adjoint yδ)) := by
    ext u
    rw [showalterMean_eq_exp_mul_add_integral, smul_neg, ← neg_smul]
  have hE : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A.gramOp)))
      ((-A.gramOp) * NormedSpace.exp (t • (-A.gramOp))) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A.gramOp) t
  have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A.gramOp) (A.adjoint yδ)) :=
    continuous_exp_smul_apply A.gramOp (A.adjoint yδ)
  have hI : HasDerivAt
      (fun u : ℝ ↦ x₀ + ∫ s in (0 : ℝ)..u, NormedSpace.exp (s • A.gramOp) (A.adjoint yδ))
      (NormedSpace.exp (t • A.gramOp) (A.adjoint yδ)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).const_add x₀
  have hprod := hE.clm_apply hI
  rw [← hfn] at hprod
  refine hprod.congr_deriv ?_
  have hmean : NormedSpace.exp (t • (-A.gramOp))
      (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A.gramOp) (A.adjoint yδ)) =
      showalterMean A x₀ yδ t := by
    rw [showalterMean_eq_exp_mul_add_integral, smul_neg, ← neg_smul]
  have hexp_cancel : NormedSpace.exp (t • (-A.gramOp))
      (NormedSpace.exp (t • A.gramOp) (A.adjoint yδ)) = A.adjoint yδ := by
    have hcomm : Commute (t • (-A.gramOp)) (t • A.gramOp) := by
      rw [smul_neg, ← neg_smul]
      exact ((Commute.refl A.gramOp).smul_left (-t)).smul_right t
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← exp_add_of_commute_real hcomm, smul_neg, neg_add_cancel, NormedSpace.exp_zero,
      one_apply_eq_self]
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hmean, hexp_cancel,
    neg_apply, ContinuousLinearMap.gramOp_apply, map_sub]
  abel

private lemma integral_exp_sub_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (z : E) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, NormedSpace.exp (-(t - s) • B) (B z)) =
      z - NormedSpace.exp (-t • B) z := by
  let F : ℝ → E := fun s ↦ NormedSpace.exp ((s - t) • B) z
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (NormedSpace.exp (-(t - s) • B) (B z)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - t) • B))
        (NormedSpace.exp ((s - t) • B) * B) s := by
      refine ((hasDerivAt_exp_smul_const (𝕂 := ℝ) B (s - t)).scomp s
        ((hasDerivAt_id s).sub_const t)).congr_deriv ?_
      exact one_smul ℝ _
    refine (h1.clm_apply (hasDerivAt_const s z)).congr_deriv ?_
    rw [map_zero, add_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      show s - t = -(t - s) by ring]
  have hint : IntervalIntegrable (fun s ↦ NormedSpace.exp (-(t - s) • B) (B z)) volume 0 t := by
    have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (-(t - s) • B) (B z)) :=
      (continuous_exp_smul_apply B (B z)).comp (by fun_prop : Continuous fun s : ℝ ↦ -(t - s))
    exact hcont.intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma comp_adjoint_eq_gramOp (A : X →L[ℝ] Y) :
    A ∘L A.adjoint = A.adjoint.gramOp := by
  rw [ContinuousLinearMap.gramOp_def, ContinuousLinearMap.adjoint_adjoint]

private lemma apply_exp_smul_gramOp (A : X →L[ℝ] Y) (c : ℝ) (x : X) :
    A (NormedSpace.exp (c • A.gramOp) x) = NormedSpace.exp (c • (A ∘L A.adjoint)) (A x) := by
  let a : X →L[ℝ] X := c • A.gramOp
  let b : Y →L[ℝ] Y := c • (A ∘L A.adjoint)
  have ha : IsSelfAdjoint a := isSelfAdjoint_smul_real A.isSelfAdjoint_gramOp c
  have hb : IsSelfAdjoint b := by
    dsimp [b]
    rw [comp_adjoint_eq_gramOp]
    exact isSelfAdjoint_smul_real A.adjoint.isSelfAdjoint_gramOp c
  have hinter : A ∘L a = b ∘L A := by
    ext z
    simp [a, b, ContinuousLinearMap.gramOp_apply]
  have hstar : A ∘L star a = star b ∘L A := by rwa [ha.star_eq, hb.star_eq]
  have hcfc := A.comp_cfc_eq_cfc_comp hinter hstar Real.exp
    Real.continuous_exp.continuousOn Real.continuous_exp.continuousOn ha hb
  rw [CFC.real_exp_eq_normedSpace_exp ha, CFC.real_exp_eq_normedSpace_exp hb] at hcfc
  exact DFunLike.congr_fun hcfc x

/-- Residual propagation identity for the Showalter flow:
`A (showalterMean A x₀ yδ t) - yδ = exp(-t (A ∘L A.adjoint)) (A x₀ - yδ)`. -/
theorem apply_showalterMean_sub (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (t : ℝ) :
    A (showalterMean A x₀ yδ t) - yδ =
      NormedSpace.exp (-t • (A ∘L A.adjoint)) (A x₀ - yδ) := by
  let B : Y →L[ℝ] Y := A ∘L A.adjoint
  have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ)) :=
    (continuous_exp_smul_apply A.gramOp (A.adjoint yδ)).comp
      (by fun_prop : Continuous fun s : ℝ ↦ -(t - s))
  rw [showalterMean_def, map_add, ← A.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)]
  have h1 : A (NormedSpace.exp (-t • A.gramOp) x₀) = NormedSpace.exp (-t • B) (A x₀) :=
    apply_exp_smul_gramOp A (-t) x₀
  have h2 : (∫ s in (0 : ℝ)..t, A (NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ))) =
      yδ - NormedSpace.exp (-t • B) yδ := by
    have hcongr : (∫ s in (0 : ℝ)..t, A (NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ))) =
        ∫ s in (0 : ℝ)..t, NormedSpace.exp (-(t - s) • B) (B yδ) :=
      intervalIntegral.integral_congr fun s _ ↦ apply_exp_smul_gramOp A (-(t - s)) (A.adjoint yδ)
    rw [hcongr, integral_exp_sub_smul_apply B yδ t]
  rw [h1, h2, map_sub]
  abel

/-- Modal coordinate formula for the Showalter flow along a right singular vector `u j`. -/
theorem inner_u_showalterMean {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (x₀ : X) (yδ : Y) (t : ℝ) (j : ℕ) :
    ⟪showalterMean A x₀ yδ t, (u j : X)⟫_ℝ =
      Real.exp (-(lam j) ^ 2 * t) * ⟪x₀, (u j : X)⟫_ℝ +
        ((1 - Real.exp (-(lam j) ^ 2 * t)) / lam j) * ⟪yδ, v j⟫_ℝ := by
  rw [showalterMean_def, inner_add_left]
  have hterm1 : ⟪NormedSpace.exp (-t • A.gramOp) x₀, (u j : X)⟫_ℝ =
      Real.exp (-(lam j) ^ 2 * t) * ⟪x₀, (u j : X)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_exp_smul_gramOp A (-t),
      exp_neg_smul_gramOp_apply_u h t j, real_inner_smul_right]
  have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ)) :=
    (continuous_exp_smul_apply A.gramOp (A.adjoint yδ)).comp
      (by fun_prop : Continuous fun s : ℝ ↦ -(t - s))
  let φ : X →L[ℝ] ℝ := innerSL ℝ (u j : X)
  have hcomm_int : ⟪∫ s in (0 : ℝ)..t, NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ),
      (u j : X)⟫_ℝ = ∫ s in (0 : ℝ)..t,
        ⟪NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ), (u j : X)⟫_ℝ := by
    rw [real_inner_comm]
    exact (φ.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)).symm.trans
      (intervalIntegral.integral_congr fun s _ ↦ by
        change ⟪(u j : X), _⟫_ℝ = ⟪_, (u j : X)⟫_ℝ
        exact real_inner_comm _ (u j : X))
  have hint_eval : (∫ s in (0 : ℝ)..t,
      ⟪NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ), (u j : X)⟫_ℝ) =
      ((1 - Real.exp (-(lam j) ^ 2 * t)) / lam j) * ⟪yδ, v j⟫_ℝ := by
    have hcongr : (∫ s in (0 : ℝ)..t,
        ⟪NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint yδ), (u j : X)⟫_ℝ) =
        ∫ s in (0 : ℝ)..t, Real.exp (-(lam j) ^ 2 * (t - s)) * (lam j * ⟪yδ, v j⟫_ℝ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_exp_smul_gramOp A (-(t - s)),
        exp_neg_smul_gramOp_apply_u h (t - s) j, real_inner_smul_right,
        inner_adjoint_apply_u h yδ j]
    rw [hcongr]
    let c : ℝ := (lam j) ^ 2
    have hc_ne : c ≠ 0 := pow_ne_zero 2 (h.lam_pos j).ne'
    let G : ℝ → ℝ := fun s ↦ (Real.exp (-c * (t - s)) / c) * (lam j * ⟪yδ, v j⟫_ℝ)
    have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt G (Real.exp (-c * (t - s)) * (lam j * ⟪yδ, v j⟫_ℝ)) s := by
      intro s _
      have hlin : HasDerivAt (fun u : ℝ ↦ -c * (t - u)) c s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-c)
      have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * (t - u)) / c)
          (Real.exp (-c * (t - s))) s := by
        refine ((Real.hasDerivAt_exp (-c * (t - s))).comp s hlin |>.div_const c).congr_deriv ?_
        field_simp [hc_ne]
      simpa only [G] using hexp_d.mul_const (lam j * ⟪yδ, v j⟫_ℝ)
    have hG_int : IntervalIntegrable
        (fun s ↦ Real.exp (-c * (t - s)) * (lam j * ⟪yδ, v j⟫_ℝ)) volume 0 t :=
      (by fun_prop : Continuous fun s ↦ Real.exp (-c * (t - s)) * (lam j * ⟪yδ, v j⟫_ℝ))
        |>.intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_int]
    simp only [G, sub_self, mul_zero, Real.exp_zero, sub_zero, c]
    have hlam_ne : lam j ≠ 0 := (h.lam_pos j).ne'
    field_simp [hlam_ne]
  rw [hterm1, hcomm_int, hint_eval]

/-- Exact-data error propagation for the Showalter flow: if `A x_dag = y`, then
`showalterMean A x₀ y t - x_dag = exp(-t A* A) (x₀ - x_dag)`. -/
theorem showalterMean_exact_sub (A : X →L[ℝ] Y) (x₀ x_dag : X) {y : Y} (hy : A x_dag = y)
    (t : ℝ) :
    showalterMean A x₀ y t - x_dag = NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag) := by
  have hadj : A.adjoint y = A.gramOp x_dag := by rw [← hy, ContinuousLinearMap.gramOp_apply]
  rw [showalterMean_def, hadj, integral_exp_sub_smul_apply A.gramOp x_dag t, map_sub]
  abel

private lemma opNorm_exp_neg_smul_gramOp_le_one (A : X →L[ℝ] Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (-t • A.gramOp)‖ ≤ 1 := by
  have hsa := isSelfAdjoint_smul_real A.isSelfAdjoint_gramOp (-t)
  rw [← CFC.real_exp_eq_normedSpace_exp hsa,
    ← cfc_comp_smul (-t) Real.exp A.gramOp Real.continuous_exp.continuousOn
      A.isSelfAdjoint_gramOp]
  refine norm_cfc_le (by norm_num) fun s hs ↦ ?_
  have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg A.nonneg_gramOp hs
  have hs_nonpos : (-t) • s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hs0
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr hs_nonpos

private lemma norm_exp_neg_smul_gramOp_adjoint_sq_le (A : X →L[ℝ] Y) {t : ℝ} (ht : 0 < t)
    (z : Y) :
    ‖NormedSpace.exp (-t • A.gramOp) (A.adjoint z)‖ ^ 2 ≤ (1 / (2 * t)) * ‖z‖ ^ 2 := by
  let B : Y →L[ℝ] Y := A ∘L A.adjoint
  have hB_sa : IsSelfAdjoint B := by
    dsimp [B]; rw [comp_adjoint_eq_gramOp]; exact A.adjoint.isSelfAdjoint_gramOp
  have hcomm : Commute (-t • A.gramOp) (-t • A.gramOp) := Commute.refl _
  have hsq_eq : ‖NormedSpace.exp (-t • A.gramOp) (A.adjoint z)‖ ^ 2 =
      ⟪z, A (NormedSpace.exp ((-2 * t) • A.gramOp) (A.adjoint z))⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      adjoint_exp_smul_gramOp A (-t), ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← exp_add_of_commute_real hcomm,
      show -t • A.gramOp + -t • A.gramOp = (-2 * t) • A.gramOp by
        rw [← add_smul]; congr 1; ring,
      ContinuousLinearMap.adjoint_inner_left]
  rw [hsq_eq, apply_exp_smul_gramOp A (-2 * t) (A.adjoint z)]
  have hB_exp : NormedSpace.exp ((-2 * t) • B) (B z) =
      cfc (fun s : ℝ ↦ Real.exp (-2 * t * s) * s) B z := by
    have hsa2 := isSelfAdjoint_smul_real hB_sa (-2 * t)
    rw [← CFC.real_exp_eq_normedSpace_exp hsa2,
      ← cfc_comp_smul (-2 * t) Real.exp B Real.continuous_exp.continuousOn hB_sa]
    have hmul : cfc (fun s : ℝ ↦ Real.exp ((-2 * t) • s)) B ∘L B =
        cfc (fun s : ℝ ↦ Real.exp (-2 * t * s) * s) B := by
      conv_lhs => rhs; rw [← cfc_id' ℝ B]
      rw [← ContinuousLinearMap.mul_def,
        ← cfc_mul (fun s : ℝ ↦ Real.exp ((-2 * t) • s)) (fun s : ℝ ↦ s) B
          (by fun_prop) (by fun_prop)]
      congr 1
    exact DFunLike.congr_fun hmul z
  have hBz : A (A.adjoint z) = B z := rfl
  rw [hBz, hB_exp]
  have hle_op : cfc (fun s : ℝ ↦ Real.exp (-2 * t * s) * s) B ≤
      algebraMap ℝ (Y →L[ℝ] Y) (1 / (2 * t)) := by
    refine cfc_le_algebraMap (fun s : ℝ ↦ Real.exp (-2 * t * s) * s) (1 / (2 * t)) B
      (fun s _ ↦ ?_) (by fun_prop) hB_sa
    have hexp_inv : Real.exp (-2 * t * s) * s = s / Real.exp (2 * t * s) := by
      rw [show -2 * t * s = -(2 * t * s) by ring, Real.exp_neg, inv_mul_eq_div]
    rw [hexp_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith [Real.add_one_le_exp (2 * t * s)]
  have hpos := (ContinuousLinearMap.le_def.mp hle_op).re_inner_nonneg_right z
  simp only [sub_apply, inner_sub_right, RCLike.re_to_real, sub_nonneg,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hpos
  exact hpos

/-- Exact-data convergence of the deterministic Showalter flow: if `A x_dag = y` and
`x₀ - x_dag ∈ (ker A)ᗮ`, then `showalterMean A x₀ y t → x_dag` as `t → ∞`. -/
theorem tendsto_showalterMean_exact (A : X →L[ℝ] Y) {x₀ x_dag : X} {y : Y}
    (hy : A x_dag = y) (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    Tendsto (showalterMean A x₀ y) atTop (nhds x_dag) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcl : x₀ - x_dag ∈ A.adjoint.range.topologicalClosure := by rwa [← A.orthogonal_ker]
  obtain ⟨w, ⟨z, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
  have htend : Tendsto (fun t : ℝ ↦ (1 / (2 * t)) * ‖z‖ ^ 2) atTop (nhds 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ (2 * t)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
    simpa only [one_div, zero_mul] using hinv.mul_const (‖z‖ ^ 2)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend (gt_mem_nhds (sq_pos_of_pos (half_pos hε))))
  refine ⟨max T₀ 1, fun t ht ↦ ?_⟩
  have ht1 : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T₀ 1) ht)
  rw [dist_eq_norm, showalterMean_exact_sub A x₀ x_dag hy t]
  let u_err : X := x₀ - x_dag - A.adjoint z
  have hsplit : x₀ - x_dag = u_err + A.adjoint z := by dsimp [u_err]; abel
  rw [hsplit, map_add]
  have h1 : ‖NormedSpace.exp (-t • A.gramOp) u_err‖ < ε / 2 := by
    have hle := ((NormedSpace.exp (-t • A.gramOp)).le_opNorm u_err).trans
      (mul_le_of_le_one_left (norm_nonneg u_err) (opNorm_exp_neg_smul_gramOp_le_one A ht1.le))
    have hdist : ‖u_err‖ < ε / 2 := by
      simpa only [dist_eq_norm, ContinuousLinearMap.coe_coe, u_err] using hw
    exact hle.trans_lt hdist
  have h2 : ‖NormedSpace.exp (-t • A.gramOp) (A.adjoint z)‖ < ε / 2 := by
    have hsq := (norm_exp_neg_smul_gramOp_adjoint_sq_le A ht1 z).trans_lt
      (hT₀ t (le_trans (le_max_left T₀ 1) ht))
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (half_pos hε).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- The Vainikko spectral stability constant
`ϑ = sup_{u > 0} (1 - exp(-u)) / √u ≈ 0.6382`. -/
noncomputable def vainikkoConst : ℝ :=
  sSup ((fun u : ℝ ↦ (1 - Real.exp (-u)) / Real.sqrt u) '' Set.Ioi 0)

theorem vainikkoConst_def :
    vainikkoConst = sSup ((fun u : ℝ ↦ (1 - Real.exp (-u)) / Real.sqrt u) '' Set.Ioi 0) := by
  rfl

private lemma one_sub_exp_neg_div_sqrt_le_one {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u)) / Real.sqrt u ≤ 1 := by
  rw [div_le_one (Real.sqrt_pos_of_pos hu)]
  rcases le_or_gt u 1 with hu1 | hu1
  · have h1 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hsqrt_le : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu1
    have h2 : u ≤ Real.sqrt u := by
      calc u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu.le).symm
        _ ≤ 1 * Real.sqrt u := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg u)
        _ = Real.sqrt u := one_mul _
    exact h1.trans h2
  · have h1 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
    have h2 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu1.le
    exact h1.trans h2

private lemma bddAbove_vainikkoSet :
    BddAbove ((fun u : ℝ ↦ (1 - Real.exp (-u)) / Real.sqrt u) '' Set.Ioi 0) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact one_sub_exp_neg_div_sqrt_le_one hu

/-- Pointwise bound `(1 - exp(-u)) / √u ≤ vainikkoConst` for all `u > 0`. -/
theorem one_sub_exp_neg_div_sqrt_le_vainikkoConst {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u)) / Real.sqrt u ≤ vainikkoConst :=
  le_csSup bddAbove_vainikkoSet ⟨u, hu, rfl⟩

/-- The Vainikko constant `vainikkoConst` is strictly positive. -/
theorem vainikkoConst_pos : 0 < vainikkoConst := by
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 : 0 < (1 - Real.exp (-1)) / Real.sqrt 1 := by simp [sub_pos.mpr hexp_lt]
  exact h1.trans_le (one_sub_exp_neg_div_sqrt_le_vainikkoConst zero_lt_one)

/-- The Vainikko constant `vainikkoConst` satisfies `vainikkoConst ≤ 1`. -/
theorem vainikkoConst_le_one : vainikkoConst ≤ 1 := by
  refine csSup_le ⟨(1 - Real.exp (-1)) / Real.sqrt 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact one_sub_exp_neg_div_sqrt_le_one hu

private lemma showalterMean_sub_showalterMean_mem_ker_perp (A : X →L[ℝ] Y) (x₀ : X)
    (yδ y : Y) (t : ℝ) :
    showalterMean A x₀ yδ t - showalterMean A x₀ y t ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
  have hc_sub : ∀ w : Y,
      Continuous (fun s : ℝ ↦ NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint w)) :=
    fun w ↦ (continuous_exp_smul_apply A.gramOp (A.adjoint w)).comp
      (by fun_prop : Continuous fun s : ℝ ↦ -(t - s))
  have hdiff : showalterMean A x₀ yδ t - showalterMean A x₀ y t =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint (yδ - y)) := by
    rw [showalterMean_def, showalterMean_def, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((hc_sub yδ).intervalIntegrable 0 t)
        ((hc_sub y).intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← map_sub (NormedSpace.exp (-(t - s) • A.gramOp)), ← map_sub A.adjoint]
  rw [hdiff, Submodule.mem_orthogonal]
  intro z hz
  let φ : X →L[ℝ] ℝ := innerSL ℝ z
  have hcomm : ⟪z, ∫ s in (0 : ℝ)..t,
      NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint (yδ - y))⟫_ℝ =
      ∫ s in (0 : ℝ)..t,
        ⟪z, NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint (yδ - y))⟫_ℝ :=
    (φ.intervalIntegral_comp_comm ((hc_sub (yδ - y)).intervalIntegrable 0 t)).symm
  rw [hcomm]
  have hzero : ∀ s : ℝ, ⟪z, NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint (yδ - y))⟫_ℝ = 0 :=
    fun s ↦ (Submodule.mem_orthogonal _ _).mp
      (exp_smul_gramOp_mem_ker_perp A (-(t - s))
        (A.adjoint_apply_mem_orthogonal_ker (yδ - y))) z hz
  simp_rw [hzero]
  exact intervalIntegral.integral_zero

/-- Vainikko perturbed-data stability bound in squared norm: for `t ≥ 0`,
`‖showalterMean A x₀ yδ t - showalterMean A x₀ y t‖ ^ 2 ≤ vainikkoConst ^ 2 * t * ‖yδ - y‖ ^ 2`. -/
theorem norm_showalterMean_sub_showalterMean_sq_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (x₀ : X) (yδ y : Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖showalterMean A x₀ yδ t - showalterMean A x₀ y t‖ ^ 2 ≤
      vainikkoConst ^ 2 * t * ‖yδ - y‖ ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · let w : X := showalterMean A x₀ yδ t - showalterMean A x₀ y t
    have hw_mem : w ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ :=
      showalterMean_sub_showalterMean_mem_ker_perp A x₀ yδ y t
    rw [← tsum_inner_u_sq_of_mem_ker_perp u hw_mem]
    have hw_coord : ∀ j, ⟪w, (u j : X)⟫_ℝ =
        ((1 - Real.exp (-(lam j) ^ 2 * t)) / lam j) * ⟪yδ - y, v j⟫_ℝ := by
      intro j
      rw [inner_sub_left, inner_u_showalterMean h x₀ yδ t j, inner_u_showalterMean h x₀ y t j,
        inner_sub_left]
      ring
    have hcoeff_le : ∀ j, ((1 - Real.exp (-(lam j) ^ 2 * t)) / lam j) ^ 2 ≤
        vainikkoConst ^ 2 * t := by
      intro j
      let uj : ℝ := (lam j) ^ 2 * t
      have huj_pos : 0 < uj := mul_pos (sq_pos_of_pos (h.lam_pos j)) ht_pos
      have hsqrt_uj : Real.sqrt uj = lam j * Real.sqrt t := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (h.lam_pos j).le]
      have hrewrite : (1 - Real.exp (-(lam j) ^ 2 * t)) / lam j =
          ((1 - Real.exp (-uj)) / Real.sqrt uj) * Real.sqrt t := by
        have hlam_ne : lam j ≠ 0 := (h.lam_pos j).ne'
        have hrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos_of_pos ht_pos).ne'
        rw [hsqrt_uj, show -(lam j) ^ 2 * t = -uj by ring]
        field_simp [hlam_ne, hrt_ne]
      have hpos_num : 0 ≤ (1 - Real.exp (-uj)) / Real.sqrt uj := by
        refine div_nonneg (sub_nonneg.mpr ?_) (Real.sqrt_nonneg _)
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr huj_pos.le)
      have hv_le := one_sub_exp_neg_div_sqrt_le_vainikkoConst huj_pos
      rw [hrewrite, mul_pow, Real.sq_sqrt ht_pos.le]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos_num hv_le 2) ht_pos.le
    have hbessel_summable : Summable (fun j ↦ ⟪yδ - y, v j⟫_ℝ ^ 2) := by
      have hs := h.orthonormal_v.inner_products_summable (x := yδ - y)
      refine hs.congr fun j ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    have hterm_le : ∀ j, ⟪w, (u j : X)⟫_ℝ ^ 2 ≤
        (vainikkoConst ^ 2 * t) * ⟪yδ - y, v j⟫_ℝ ^ 2 := by
      intro j
      rw [hw_coord j, mul_pow]
      exact mul_le_mul_of_nonneg_right (hcoeff_le j) (sq_nonneg _)
    have htsum_le := Summable.tsum_le_tsum hterm_le
      (summable_inner_u_sq_of_mem_ker_perp u hw_mem)
      (hbessel_summable.mul_left (vainikkoConst ^ 2 * t))
    rw [tsum_mul_left] at htsum_le
    have hbessel : (∑' j, ⟪yδ - y, v j⟫_ℝ ^ 2) ≤ ‖yδ - y‖ ^ 2 := by
      have hb := h.orthonormal_v.tsum_inner_products_le (x := yδ - y)
      refine le_trans (le_of_eq (tsum_congr fun j ↦ ?_)) hb
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    exact htsum_le.trans (mul_le_mul_of_nonneg_left hbessel (by positivity))

/-- Norm form of the Vainikko perturbed-data stability bound: for `t ≥ 0`,
`‖showalterMean A x₀ yδ t - showalterMean A x₀ y t‖ ≤ vainikkoConst * √t * ‖yδ - y‖`. -/
theorem norm_showalterMean_sub_showalterMean_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (x₀ : X) (yδ y : Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖showalterMean A x₀ yδ t - showalterMean A x₀ y t‖ ≤
      vainikkoConst * Real.sqrt t * ‖yδ - y‖ := by
  have hsq := norm_showalterMean_sub_showalterMean_sq_le h x₀ yδ y ht
  have hrhs : vainikkoConst ^ 2 * t * ‖yδ - y‖ ^ 2 =
      (vainikkoConst * Real.sqrt t * ‖yδ - y‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht]
  rw [hrhs] at hsq
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg vainikkoConst_pos.le (Real.sqrt_nonneg t)) (norm_nonneg _))).mp hsq

/-- Deterministic bias bound combining exact-data propagation and the Vainikko noise estimate. -/
theorem norm_showalterMean_sub_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (h : IsSingularBasis A u v lam) (x₀ x_dag : X) {yδ y : Y} (hy : A x_dag = y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖showalterMean A x₀ yδ t - x_dag‖ ≤
      ‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ +
        vainikkoConst * Real.sqrt t * ‖yδ - y‖ := by
  have hsplit : showalterMean A x₀ yδ t - x_dag =
      (showalterMean A x₀ y t - x_dag) +
        (showalterMean A x₀ yδ t - showalterMean A x₀ y t) := by abel
  rw [hsplit, showalterMean_exact_sub A x₀ x_dag hy t]
  have htri := norm_add_le (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))
    (showalterMean A x₀ yδ t - showalterMean A x₀ y t)
  have hnoise := norm_showalterMean_sub_showalterMean_le h x₀ yδ y ht
  linarith

end ShowalterFlow

/-! ### 4. Commuting Covariance Operator and Inverse-Gram Trace -/

section CommutingCovariance

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Predicate stating that `Q : X →L[ℝ] X` is a self-adjoint non-negative covariance operator
diagonalized by the Hilbert basis `u` of `(ker A)ᗮ` with eigenvalues `q : ℕ → ℝ` and vanishing on
`ker A`. -/
structure IsDiagonalizedOn (Q : X →L[ℝ] X) (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) : Prop where
  /-- Self-adjointness of `Q`. -/
  isSelfAdjoint : IsSelfAdjoint Q
  /-- Non-negativity of all modal eigenvalues `q j`. -/
  q_nonneg : ∀ j, 0 ≤ q j
  /-- Eigenvector action `Q (u j) = q j • u j` on `(ker A)ᗮ`. -/
  apply_u : ∀ j, Q (u j) = q j • (u j : X)
  /-- Vanishing `Q z = 0` on `ker A`. -/
  apply_ker : ∀ z ∈ LinearMap.ker (A : X →ₗ[ℝ] Y), Q z = 0

omit [CompleteSpace Y] in
theorem isDiagonalizedOn_def (Q : X →L[ℝ] X) (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) :
    IsDiagonalizedOn Q A u q ↔
      IsSelfAdjoint Q ∧ (∀ j, 0 ≤ q j) ∧ (∀ j, Q (u j) = q j • (u j : X)) ∧
        (∀ z ∈ LinearMap.ker (A : X →ₗ[ℝ] Y), Q z = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Any covariance operator satisfying `IsDiagonalizedOn Q A u q` commutes with `A.gramOp`. -/
theorem commute_gramOp {Q : X →L[ℝ] X} {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hQ : IsDiagonalizedOn Q A u q) :
    Q ∘L A.gramOp = A.gramOp ∘L Q := by
  let K : Submodule ℝ X := LinearMap.ker (A : X →ₗ[ℝ] Y)
  have : K.HasOrthogonalProjection := inferInstance
  have heq_perp : (Q ∘L A.gramOp) ∘L Kᗮ.subtypeL = (A.gramOp ∘L Q) ∘L Kᗮ.subtypeL := by
    ext w : 1
    have hs1 := u.hasSum_inner_smul_apply ((Q ∘L A.gramOp) ∘L Kᗮ.subtypeL) w
    have hs2 := u.hasSum_inner_smul_apply ((A.gramOp ∘L Q) ∘L Kᗮ.subtypeL) w
    have hcongr : (fun j ↦ ⟪u j, w⟫_ℝ • (((Q ∘L A.gramOp) ∘L Kᗮ.subtypeL) (u j))) =
        (fun j ↦ ⟪u j, w⟫_ℝ • (((A.gramOp ∘L Q) ∘L Kᗮ.subtypeL) (u j))) := by
      ext j
      change ⟪u j, w⟫_ℝ • Q (A.gramOp (u j)) = ⟪u j, w⟫_ℝ • A.gramOp (Q (u j))
      rw [gramOp_apply_u hA j, map_smul, hQ.apply_u j, map_smul, gramOp_apply_u hA j]
      simp only [smul_smul]
      congr 1
      ring
    rw [hcongr] at hs1
    exact hs1.unique hs2
  ext x
  have hx_decomp : x = K.starProjection x + Kᗮ.starProjection x :=
    (K.starProjection_add_starProjection_orthogonal x).symm
  rw [hx_decomp, map_add, map_add]
  have hk_mem : K.starProjection x ∈ K := K.starProjection_apply_mem x
  have hk1 : (Q ∘L A.gramOp) (K.starProjection x) = 0 := by
    have hg0 : A.gramOp (K.starProjection x) = 0 :=
      LinearMap.mem_ker.mp (A.ker_gramOp.symm ▸ hk_mem)
    rw [ContinuousLinearMap.comp_apply, hg0, map_zero]
  have hk2 : (A.gramOp ∘L Q) (K.starProjection x) = 0 := by
    rw [ContinuousLinearMap.comp_apply, hQ.apply_ker _ hk_mem, map_zero]
  have hp : (Q ∘L A.gramOp) (Kᗮ.starProjection x) = (A.gramOp ∘L Q) (Kᗮ.starProjection x) := by
    simpa [Submodule.coe_orthogonalProjectionOnto_apply] using
      DFunLike.congr_fun heq_perp (Kᗮ.orthogonalProjectionOnto x)
  rw [hk1, hk2, zero_add, zero_add, hp]

/-- Any covariance operator satisfying `IsDiagonalizedOn Q A u q` commutes with
`NormedSpace.exp (c • A.gramOp)` for all `c : ℝ`. -/
theorem commute_exp_smul_gramOp {Q : X →L[ℝ] X} {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hQ : IsDiagonalizedOn Q A u q) (c : ℝ) :
    Q ∘L NormedSpace.exp (c • A.gramOp) = NormedSpace.exp (c • A.gramOp) ∘L Q := by
  have hsa := isSelfAdjoint_smul_real A.isSelfAdjoint_gramOp c
  have hinter : Q ∘L (c • A.gramOp) = (c • A.gramOp) ∘L Q := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, commute_gramOp hA hQ]
  have hstar : Q ∘L star (c • A.gramOp) = star (c • A.gramOp) ∘L Q := by
    rwa [hsa.star_eq]
  have hcfc := Q.comp_cfc_eq_cfc_comp hinter hstar Real.exp
    Real.continuous_exp.continuousOn Real.continuous_exp.continuousOn hsa hsa
  rwa [CFC.real_exp_eq_normedSpace_exp hsa] at hcfc

omit [CompleteSpace Y] in
/-- Any operator `Q` satisfying `IsDiagonalizedOn Q A u q` is positive (`0 ≤ Q`). -/
theorem isPositive_of_isDiagonalizedOn {Q : X →L[ℝ] X} {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {q : ℕ → ℝ}
    (hQ : IsDiagonalizedOn Q A u q) : Q.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨hQ.isSelfAdjoint.isSymmetric, fun x ↦ ?_⟩
  let K : Submodule ℝ X := LinearMap.ker (A : X →ₗ[ℝ] Y)
  have : K.HasOrthogonalProjection := inferInstance
  have hadj : Q.adjoint = Q := hQ.isSelfAdjoint.star_eq
  have hx_decomp : x = K.starProjection x + Kᗮ.starProjection x :=
    (K.starProjection_add_starProjection_orthogonal x).symm
  let w : Kᗮ := Kᗮ.orthogonalProjectionOnto x
  have hw_coe : (w : X) = Kᗮ.starProjection x := Kᗮ.coe_orthogonalProjectionOnto_apply x
  have hQx : Q x = Q (w : X) := by
    rw [hx_decomp, map_add, hQ.apply_ker _ (K.starProjection_apply_mem x), zero_add, hw_coe]
  have hQw_mem : Q (w : X) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, hQ.apply_ker z hz, inner_zero_left]
  have hinner_eq : ⟪Q x, x⟫_ℝ = ⟪Q (w : X), (w : X)⟫_ℝ := by
    have hperp : ⟪Q (w : X), K.starProjection x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hQw_mem _ (K.starProjection_apply_mem x)
    rw [hQx, hx_decomp, inner_add_right, hperp, zero_add, hw_coe]
  change 0 ≤ ⟪Q x, x⟫_ℝ
  rw [hinner_eq]
  have hsum : HasSum (fun j ↦ q j * ⟪(w : X), (u j : X)⟫_ℝ ^ 2) ⟪Q (w : X), (w : X)⟫_ℝ := by
    have hs := (u.hasSum_inner_smul_apply (Q ∘L Kᗮ.subtypeL) w).mapL (innerSL ℝ (w : X))
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hs
    rw [real_inner_comm (Q (w : X)) (w : X)] at hs
    refine hs.congr_fun fun j ↦ ?_
    rw [hQ.apply_u j, smul_smul, real_inner_smul_right]
    have hcomm : ⟪u j, w⟫_ℝ = ⟪(w : X), (u j : X)⟫_ℝ := real_inner_comm (w : X) (u j : X)
    rw [hcomm]
    ring
  exact hsum.nonneg fun j ↦ mul_nonneg (hQ.q_nonneg j) (sq_nonneg _)

/-- Canonical bounded covariance operator on `X` diagonalized on `u` with eigenvalues `q` and
vanishing on `ker A` (and equal to `0` if `q` is unbounded). -/
noncomputable def mkDiagonalCovOp (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) : X →L[ℝ] X :=
  let Kp := (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ
  Kp.subtypeL ∘L ProbabilityTheory.hilbertBasisDiagCLM u q ∘L Kp.orthogonalProjectionOnto

omit [CompleteSpace Y] in
theorem mkDiagonalCovOp_def (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) :
    mkDiagonalCovOp A u q =
      (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeL ∘L
        ProbabilityTheory.hilbertBasisDiagCLM u q ∘L
        (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.orthogonalProjectionOnto := by rfl

omit [CompleteSpace Y] in
@[simp]
theorem mkDiagonalCovOp_zero (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    mkDiagonalCovOp A u 0 = 0 := by
  rw [mkDiagonalCovOp_def, ProbabilityTheory.hilbertBasisDiagCLM_zero]
  simp

omit [CompleteSpace Y] in
theorem isSelfAdjoint_mkDiagonalCovOp (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) :
    IsSelfAdjoint (mkDiagonalCovOp A u q) := by
  let Kp := (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ
  let P : X →L[ℝ] Kp := Kp.orthogonalProjectionOnto
  let D : Kp →L[ℝ] Kp := ProbabilityTheory.hilbertBasisDiagCLM u q
  have hPadj : P.adjoint = Kp.subtypeL := Submodule.adjoint_orthogonalProjectionOnto Kp
  have hDadj : D.adjoint = D := (ProbabilityTheory.isSelfAdjoint_hilbertBasisDiagCLM u q).star_eq
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, mkDiagonalCovOp_def]
  change (Kp.subtypeL ∘L (D ∘L P)).adjoint = Kp.subtypeL ∘L (D ∘L P)
  rw [← hPadj, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hDadj, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace Y] in
/-- If `q : ℕ → ℝ` is non-negative and bounded (`∃ M, ∀ j, 0 ≤ q j ∧ q j ≤ M`), then
`mkDiagonalCovOp A u q` satisfies `IsDiagonalizedOn (mkDiagonalCovOp A u q) A u q`. -/
theorem isDiagonalizedOn_mkDiagonalCovOp (A : X →L[ℝ] Y)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {q : ℕ → ℝ}
    (hq : ∃ M, ∀ j, 0 ≤ q j ∧ q j ≤ M) :
    IsDiagonalizedOn (mkDiagonalCovOp A u q) A u q := by
  obtain ⟨M, hM⟩ := hq
  have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ (hM j).1
  have hmem : Memℓp q ∞ := memℓp_infty_iff.mpr ⟨M, by
    rintro _ ⟨j, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hq_nn j)] using (hM j).2⟩
  refine ⟨isSelfAdjoint_mkDiagonalCovOp A u q, hq_nn, fun j ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mkDiagonalCovOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (u j),
      ProbabilityTheory.hilbertBasisDiagCLM_apply_basis u hmem j, Submodule.subtypeL_apply,
      Submodule.coe_smul_of_tower]
  · let K : Submodule ℝ X := LinearMap.ker (A : X →ₗ[ℝ] Y)
    have : Kᗮ.HasOrthogonalProjection := inferInstance
    have hpz : Kᗮ.orthogonalProjectionOnto z = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hz
    rw [mkDiagonalCovOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hpz, map_zero, map_zero]

/-- Trace-class regularity condition `∑_j q_j / λ_j^2 < ∞`, formalizing `tr(Q (A* A)⁻¹) < ∞`. -/
def SummableInvGramTrace (lam q : ℕ → ℝ) : Prop :=
  Summable (fun j ↦ q j / (lam j) ^ 2)

theorem summableInvGramTrace_def (lam q : ℕ → ℝ) :
    SummableInvGramTrace lam q = Summable (fun j ↦ q j / (lam j) ^ 2) := by rfl

@[simp]
theorem summableInvGramTrace_iff (lam q : ℕ → ℝ) :
    SummableInvGramTrace lam q ↔ Summable (fun j ↦ q j / (lam j) ^ 2) := by rfl

/-- The inverse-Gram trace `tr(Q (A* A)⁻¹) = ∑' j, q j / (lam j) ^ 2`. -/
noncomputable def invGramTrace (lam q : ℕ → ℝ) : ℝ :=
  ∑' j, q j / (lam j) ^ 2

theorem invGramTrace_def (lam q : ℕ → ℝ) :
    invGramTrace lam q = ∑' j, q j / (lam j) ^ 2 := by rfl

theorem invGramTrace_nonneg {lam q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) :
    0 ≤ invGramTrace lam q :=
  tsum_nonneg fun j ↦ div_nonneg (hq j) (sq_nonneg _)

/-- If `lam` is positive and antitone (`lam j ≤ lam 0`), `q ≥ 0`, and
`SummableInvGramTrace lam q`, then `q` itself is summable (hence bounded and trace-class). -/
theorem summable_q_of_summableInvGramTrace {lam q : ℕ → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hlam_anti : Antitone lam) (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q) :
    Summable q := by
  refine Summable.of_nonneg_of_le hq (fun j ↦ ?_) (htr.mul_left ((lam 0) ^ 2))
  have hle : (lam j) ^ 2 ≤ (lam 0) ^ 2 :=
    pow_le_pow_left₀ (hlam_pos j).le (hlam_anti (Nat.zero_le j)) 2
  have hlam_ne : (lam j) ^ 2 ≠ 0 := pow_ne_zero 2 (hlam_pos j).ne'
  calc q j = (lam j) ^ 2 * (q j / (lam j) ^ 2) := (mul_div_cancel₀ (q j) hlam_ne).symm
    _ ≤ (lam 0) ^ 2 * (q j / (lam j) ^ 2) :=
      mul_le_mul_of_nonneg_right hle (div_nonneg (hq j) (sq_nonneg _))

/-- Quantitative trace comparison `∑' j, q j ≤ (lam 0) ^ 2 * invGramTrace lam q`. -/
theorem tsum_q_le_mul_invGramTrace {lam q : ℕ → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hlam_anti : Antitone lam) (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q) :
    (∑' j, q j) ≤ (lam 0) ^ 2 * invGramTrace lam q := by
  have hq_sum := summable_q_of_summableInvGramTrace hlam_pos hlam_anti hq htr
  rw [invGramTrace_def, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) hq_sum (htr.mul_left ((lam 0) ^ 2))
  have hle : (lam j) ^ 2 ≤ (lam 0) ^ 2 :=
    pow_le_pow_left₀ (hlam_pos j).le (hlam_anti (Nat.zero_le j)) 2
  have hlam_ne : (lam j) ^ 2 ≠ 0 := pow_ne_zero 2 (hlam_pos j).ne'
  calc q j = (lam j) ^ 2 * (q j / (lam j) ^ 2) := (mul_div_cancel₀ (q j) hlam_ne).symm
    _ ≤ (lam 0) ^ 2 * (q j / (lam j) ^ 2) :=
      mul_le_mul_of_nonneg_right hle (div_nonneg (hq j) (sq_nonneg _))

end CommutingCovariance

end Papers.arxiv_2201_09411
