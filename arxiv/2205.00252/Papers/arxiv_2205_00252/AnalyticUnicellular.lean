module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sneh Lata, Sushant Pokhriyal, Dinesh Singh,
   "Invariant subspaces of powers of some unicellular operators", arXiv:2205.00252 (v1),
   https://arxiv.org/abs/2205.00252. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.ClassicalVolterra
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Papers.arxiv_2205_00252.InfiniteDimLattice
public import Papers.arxiv_2205_00252.WeightedShift
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.Complex.RationalApproximation
import PaperLib.Topology.JordanCurve.Enclosure
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Normed.Algebra.Resolvent
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Connected.LocallyPathConnected
import TauCeti.Topology.ConnectedComponents

/-!
# Analytic Functions of Quasinilpotent Unicellular Operators

This module formalizes Section 4 of Lata–Pokhriyal–Singh
(`arXiv:2205.00252v1`) under standard Lean axioms, proving Radjavi–Rosenthal Theorem 2.14
(`Theorem 4.3`) and Corollary 4.4 together with the polynomial specializations, Volterra
non-necessity remarks, and quasinilpotent forward weighted shift bounds.

## Main declarations

- `Papers.arxiv_2205_00252.fullSpectrum`: the polynomially convex hull
  $\eta(\sigma(A)) = \mathrm{filledHull}(\sigma(A))$ of a bounded linear operator `A`.
- `Papers.arxiv_2205_00252.holomorphicEval`: evaluation `f(A)` via the holomorphic functional
  calculus on an open neighborhood of $\sigma(A)$.
- `Papers.arxiv_2205_00252.latOp_holomorphicEval_eq` (Theorem 4.3): if `f` is holomorphic and
  injective on an open neighborhood `U` of `fullSpectrum A`, then
  `SubspaceLattice.latOp {A} = SubspaceLattice.latOp {f(A)}`.
- `Papers.arxiv_2205_00252.isUnicellular_holomorphicEval_of_isQuasinilpotent` (Corollary 4.4):
  if `A` is quasinilpotent and unicellular and `f` is holomorphic on an open neighborhood of `0`
  with `deriv f 0 ≠ 0`, then `f(A)` is unicellular.
- `Papers.arxiv_2205_00252.isUnicellular_aeval_special_polys`,
  `Papers.arxiv_2205_00252.isUnicellular_holomorphicEval_div_one_add`,
  `Papers.arxiv_2205_00252.isQuasinilpotent_volterra_and_deriv_pow_zero`: unicellularity of
  $A(I+A)^{m-1}$ ($m \ge 1$), $\sum_{i=1}^n A^i$ ($n \ge 1$), $\sum_{i=1}^n i^m A^i$ ($n \ge 1$),
  $A + A^2$, and $A(I+A)^{-1}$ ($m = 0$) for quasinilpotent unicellular $A$, plus Volterra
  quasinilpotency and zero-derivative properties.
- `Papers.arxiv_2205_00252.isQuasinilpotent_forwardWeightedShift_of_tendsto_zero`,
  `Papers.arxiv_2205_00252.not_isUnicellular_forwardWeightedShift_pow`: quasinilpotency when
  `w n → 0`, non-unicellularity of `T ^ l` for `2 ≤ l`, and `donoghueWeight` / geometric-weight
  bounds.

## Source correspondence

Corresponds to `main.tex` (`\label{sec 4}`, lines 1035–1068):
- Section 4 remark on powers (`T^2`, `T^3`): `not_isUnicellular_forwardWeightedShift_pow`.
- Theorem 4.3 (`\label{thm 4.3}`, citing Radjavi–Rosenthal Thm 2.14): `latOp_holomorphicEval_eq`,
  `isUnicellular_holomorphicEval_iff`.
- Corollary 4.4: `latOp_holomorphicEval_eq_of_isQuasinilpotent`,
  `isUnicellular_holomorphicEval_of_isQuasinilpotent`.
- Section 4 polynomial applications (lines 1044, 1061):
  `isUnicellular_aeval_special_polys`, `isUnicellular_holomorphicEval_div_one_add`,
  `not_isUnicellular_aeval_zero_sum_counterexample`.
- Section 4 Volterra closing remark (lines 1063–1068):
  `isQuasinilpotent_volterra_and_deriv_pow_zero`, `not_isUnicellular_one` (proving
  quasinilpotency of $V$, $\sigma(V) = \{0\}$, and $(z^n)'(0) = 0$ for $n \ge 2$; Gohberg–Krein's
  external unicellularity theorem for $V$ and $V^n$ is outside scope).

## Formalization Notes

- At `main.tex` line 1061 (`\N = \{0, 1, 2, \dots\}`), the paper writes $g(z) = \sum_{i=1}^n z^i$
  and $h(z) = \sum_{i=1}^n i^m z^i$ for $n \in \mathbb{N}$ and $f(z) = z(1+z)^{m-1}$ for
  $m \in \mathbb{N}$. For $n = 0$, the empty sums vanish identically with derivative $0$ at $0$
  and fail Corollary 4.4 ($0$ is not unicellular when $\dim H \ge 2$). Requiring $1 \le n$ repairs
  the polynomial sums, and $1 \le m$ makes $z(1+z)^{m-1}$ a polynomial (while $z/(1+z)$ for
  $m = 0$ is still holomorphic near $0$ with derivative $1$, formalized separately in
  `isUnicellular_holomorphicEval_div_one_add`). See `README.md#formalization-notes`.
-/

public section

open Complex Filter Function Set TopologicalSpace Topology
open scoped InnerProductSpace InnerProduct BigOperators Interval ENNReal

namespace Papers.arxiv_2205_00252

/-! ### 1. Full Spectrum and Holomorphic Calculus Wrapper -/

section FullSpectrumAndEval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The full spectrum $\eta(\sigma(A))$ of a bounded linear operator `A : H →L[ℂ] H`, defined as
the polynomially convex filled hull `TauCeti.filledHull (spectrum ℂ A)`. -/
noncomputable def fullSpectrum (A : H →L[ℂ] H) : Set ℂ :=
  TauCeti.filledHull (spectrum ℂ A)

lemma fullSpectrum_def (A : H →L[ℂ] H) :
    fullSpectrum A = TauCeti.filledHull (spectrum ℂ A) := by rfl

/-- The spectrum of `A` is contained in its full spectrum. -/
theorem subset_fullSpectrum (A : H →L[ℂ] H) : spectrum ℂ A ⊆ fullSpectrum A :=
  TauCeti.subset_filledHull

@[simp] theorem filledHull_fullSpectrum (A : H →L[ℂ] H) :
    TauCeti.filledHull (fullSpectrum A) = fullSpectrum A :=
  TauCeti.filledHull_filledHull (spectrum ℂ A)

section CompleteFullSpec

variable [CompleteSpace H]

/-- The full spectrum of any bounded linear operator on a complete Hilbert space is compact. -/
theorem isCompact_fullSpectrum (A : H →L[ℂ] H) : IsCompact (fullSpectrum A) := by
  have hcomp : IsCompact (spectrum ℂ A) := spectrum.isCompact A
  have hclosed : IsClosed (fullSpectrum A) := hcomp.isClosed.isClosed_filledHull
  have hbdd : Bornology.IsBounded (fullSpectrum A) :=
    TauCeti.isBounded_filledHull.mpr hcomp.isBounded
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma rank_real_complex_gt_one : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]; norm_num

private lemma not_isBounded_compl_closedBall (R : ℝ) :
    ¬ Bornology.IsBounded (Metric.closedBall (0 : ℂ) R)ᶜ := by
  intro hbdd
  obtain ⟨M, hM⟩ := hbdd.subset_ball (0 : ℂ)
  have hmem : ((|R| + |M| + 1 : ℝ) : ℂ) ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R, abs_nonneg M]
  have hlt : ‖((|R| + |M| + 1 : ℝ) : ℂ)‖ < M := by simpa using hM hmem
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hlt
  linarith [le_abs_self M, abs_nonneg R]

private lemma isConnected_compl_closedBall_complex (R : ℝ) :
    IsConnected (Metric.closedBall (0 : ℂ) R)ᶜ :=
  (TauCeti.isPathConnected_compl_closedBall rank_real_complex_gt_one 0 R).isConnected

/-- If `A` is quasinilpotent, its full spectrum is contained in `{0}`. -/
theorem fullSpectrum_subset_singleton_zero_of_isQuasinilpotent {A : H →L[ℂ] H}
    (hA : IsQuasinilpotent A) : fullSpectrum A ⊆ {(0 : ℂ)} := by
  have hspec : spectrum ℂ A ⊆ {(0 : ℂ)} :=
    isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp hA
  have hfill0 : TauCeti.filledHull ({(0 : ℂ)} : Set ℂ) = {(0 : ℂ)} := by
    refine TauCeti.filledHull_eq_self ?_ ?_
    · simpa only [Metric.closedBall_zero] using
        (isConnected_compl_closedBall_complex 0).isPreconnected
    · simpa only [Metric.closedBall_zero] using not_isBounded_compl_closedBall 0
  exact (TauCeti.filledHull_mono hspec).trans_eq hfill0

/-- On a nontrivial complete Hilbert space, the full spectrum of a quasinilpotent operator `A` is
`{0}`. -/
theorem fullSpectrum_eq_singleton_zero_of_isQuasinilpotent [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsQuasinilpotent A) : fullSpectrum A = {(0 : ℂ)} := by
  refine Set.Subset.antisymm (fullSpectrum_subset_singleton_zero_of_isQuasinilpotent hA) ?_
  obtain ⟨z, hz⟩ := spectrum.nonempty A
  have hz0 : z = 0 := by
    simpa using (isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp hA) hz
  exact Set.singleton_subset_iff.mpr (subset_fullSpectrum A (hz0 ▸ hz))

/-- Holomorphic functional calculus `f(A)` evaluated on an open neighborhood `U` of `spectrum ℂ A`.
-/
noncomputable def holomorphicEval (A : H →L[ℂ] H) (U : Set ℂ) (hU : IsOpen U)
    (hspec : spectrum ℂ A ⊆ U) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) : H →L[ℂ] H :=
  TauCeti.holomorphicCalculusOn A ⟨U, hU⟩ hspec
    (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf)

lemma holomorphicEval_def (A : H →L[ℂ] H) (U : Set ℂ) (hU : IsOpen U)
    (hspec : spectrum ℂ A ⊆ U) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) :
    holomorphicEval A U hU hspec f hf =
      TauCeti.holomorphicCalculusOn A ⟨U, hU⟩ hspec
        (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf) := by rfl

/-- Domain restriction invariance for `holomorphicEval`. -/
theorem holomorphicEval_eq_of_subset (A : H →L[ℂ] H) {U V : Set ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (hVU : V ⊆ U) (hspecV : spectrum ℂ A ⊆ V) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U) :
    holomorphicEval A V hV hspecV f (hf.mono hVU) =
      holomorphicEval A U hU (hspecV.trans hVU) f hf := by
  rw [holomorphicEval_def, holomorphicEval_def,
    ← TauCeti.HolomorphicFunctions.restrict_of (V := ⟨V, hV⟩) (U := ⟨U, hU⟩) hVU f hf]
  exact TauCeti.holomorphicCalculusOn_restrict A hspecV hVU _

@[simp] theorem holomorphicEval_polynomial (A : H →L[ℂ] H) (U : Set ℂ) (hU : IsOpen U)
    (hspec : spectrum ℂ A ⊆ U) (p : Polynomial ℂ) :
    holomorphicEval A U hU hspec (fun z ↦ p.eval z) p.differentiable.differentiableOn =
      Polynomial.aeval A p := by
  rw [holomorphicEval_def]
  exact TauCeti.holomorphicCalculusOn_polynomial A ⟨U, hU⟩ hspec p

@[simp] theorem holomorphicEval_id (A : H →L[ℂ] H) (U : Set ℂ) (hU : IsOpen U)
    (hspec : spectrum ℂ A ⊆ U) :
    holomorphicEval A U hU hspec id differentiableOn_id = A := by
  rw [holomorphicEval_def]
  exact TauCeti.holomorphicCalculusOn_id A ⟨U, hU⟩ hspec

/-- Pointwise agreement on `U` implies equality of `holomorphicEval`. -/
theorem holomorphicEval_congr_on (A : H →L[ℂ] H) (U : Set ℂ) (hU : IsOpen U)
    (hspec : spectrum ℂ A ⊆ U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) (hfg : ∀ z ∈ U, f z = g z) :
    holomorphicEval A U hU hspec f hf = holomorphicEval A U hU hspec g hg := by
  rw [holomorphicEval_def, holomorphicEval_def]
  congr 1
  ext z
  rw [TauCeti.HolomorphicFunctions.of_apply, TauCeti.HolomorphicFunctions.of_apply]
  exact hfg z.1 z.2

end CompleteFullSpec
end FullSpectrumAndEval

/-! ### 2. Hole-Free Simply Connected Neighborhoods and Planar Topology -/

section PlanarHoleFilling

private lemma isOpen_inter_continuousOn {U V : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (hf : ContinuousOn f U) : IsOpen {z ∈ U | f z ∈ V} := by
  have hpre : IsOpen {z : U | f z.1 ∈ V} :=
    hV.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  have himg := hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp hpre
  convert himg using 1
  ext z
  simp [and_comm]

private lemma isConnected_union_balls_covering_compact {K₀ L₀ : Set ℂ} (hK₀ : IsOpen K₀)
    (hL₀ : IsCompact L₀) (hL₀conn : IsConnected L₀) (hL₀sub : L₀ ⊆ K₀) :
    ∃ W₁ : Set ℂ, IsOpen W₁ ∧ L₀ ⊆ W₁ ∧ IsConnected W₁ ∧ closure W₁ ⊆ K₀ := by
  choose r hrpos hrball using fun y (hy : y ∈ L₀) ↦
    Metric.mem_nhds_iff.mp (hK₀.mem_nhds (hL₀sub hy))
  have hrpos2 : ∀ y (hy : y ∈ L₀), 0 < r y hy / 2 := fun y hy ↦ half_pos (hrpos y hy)
  obtain ⟨s, hs⟩ := hL₀.elim_finite_subcover (fun y : L₀ ↦ Metric.ball y.1 (r y.1 y.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrpos2 x hx)⟩
  let W₁ : Set ℂ := ⋃ y ∈ s, Metric.ball y.1 (r y.1 y.2 / 2)
  have hL₀W₁ : L₀ ⊆ W₁ := fun x hx ↦ by
    obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion₂.mpr ⟨y, hys, hxy⟩
  have hW₁_open : IsOpen W₁ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hpre_ind : ∀ t : Finset L₀,
      IsPreconnected (L₀ ∪ ⋃ y ∈ t, Metric.ball y.1 (r y.1 y.2 / 2)) := by
    intro t
    induction t using Finset.induction with
    | empty => simpa using hL₀conn.isPreconnected
    | @insert y t _ iht =>
      have heq : L₀ ∪ ⋃ z ∈ insert y t, Metric.ball z.1 (r z.1 z.2 / 2) =
          (L₀ ∪ ⋃ z ∈ t, Metric.ball z.1 (r z.1 z.2 / 2)) ∪ Metric.ball y.1 (r y.1 y.2 / 2) := by
        ext w
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
        constructor
        · rintro (hw | ⟨z, rfl | hz, hw⟩)
          · exact Or.inl (Or.inl hw)
          · exact Or.inr hw
          · exact Or.inl (Or.inr ⟨z, hz, hw⟩)
        · rintro ((hw | ⟨z, hz, hw⟩) | hw)
          · exact Or.inl hw
          · exact Or.inr ⟨z, Or.inr hz, hw⟩
          · exact Or.inr ⟨y, Or.inl rfl, hw⟩
      rw [heq]
      exact iht.union y.1 (Or.inl y.2) (Metric.mem_ball_self (hrpos2 y.1 y.2))
        (convex_ball y.1 (r y.1 y.2 / 2)).isPreconnected
  have hW₁_pre : IsPreconnected W₁ := by
    have h := hpre_ind s
    rwa [Set.union_eq_right.mpr hL₀W₁] at h
  have hW₁_ne : W₁.Nonempty := hL₀conn.nonempty.mono hL₀W₁
  have hcl : closure W₁ ⊆ K₀ := by
    rw [s.closure_biUnion]
    intro z hz
    obtain ⟨y, _, hyz⟩ := Set.mem_iUnion₂.mp hz
    exact hrball y.1 y.2 (Metric.closedBall_subset_ball (by linarith [hrpos y.1 y.2])
      (Metric.closure_ball_subset_closedBall hyz))
  exact ⟨W₁, hW₁_open, hL₀W₁, ⟨hW₁_ne, hW₁_pre⟩, hcl⟩

private lemma exists_holeFree_nbhd {K U : Set ℂ} (hK : IsCompact K)
    (hKfill : TauCeti.filledHull K = K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ K₁ U₀ : Set ℂ, IsCompact K₁ ∧ TauCeti.filledHull K₁ = K₁ ∧ IsOpen U₀ ∧
      K ⊆ U₀ ∧ U₀ ⊆ interior K₁ ∧ K₁ ⊆ U ∧
      ∀ c ∈ U₀, IsOpen (connectedComponentIn U₀ c) ∧
        IsSimplyConnected (connectedComponentIn U₀ c) ∧
        TauCeti.filledHull (connectedComponentIn U₀ c) ⊆ connectedComponentIn U₀ c := by
  by_cases hKne : K.Nonempty
  · obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
    obtain ⟨R₀, hR₀⟩ := hK'.isBounded.subset_ball (0 : ℂ)
    let R : ℝ := max R₀ 1 + 1
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hK'R : K' ⊆ Metric.ball (0 : ℂ) R := fun z hz ↦ by
      have hz0 : dist z 0 < R₀ := hR₀ hz
      change dist z 0 < R
      linarith [le_max_left R₀ 1]
    let D : Set ℂ := Metric.closedBall (0 : ℂ) R \ interior K'
    have hD_comp : IsCompact D := (isCompact_closedBall 0 R).diff isOpen_interior
    let p : ℂ := ((R + 1 : ℝ) : ℂ)
    have hp_compl : p ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hDp_comp : IsCompact (D ∪ {p}) := hD_comp.union isCompact_singleton
    have hDp_sub : D ∪ {p} ⊆ Kᶜ := by
      rintro z (⟨_, hzK'⟩ | rfl)
      · exact fun hzK ↦ hzK' (hKK' hzK)
      · exact fun hzK ↦ hp_compl (Metric.ball_subset_closedBall (hK'R (interior_subset (hKK' hzK))))
    have hKc_open : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have hKc_conn : IsConnected Kᶜ := by
      rw [← hKfill]
      exact TauCeti.isConnected_compl_filledHull rank_real_complex_gt_one hK.isBounded
    obtain ⟨L₀, hL₀_comp, hL₀_pre, hDp_intL₀, hL₀_sub⟩ :=
      TauCeti.exists_isCompact_isPreconnected_between hDp_comp hKc_open hKc_conn.isPreconnected
        hDp_sub
    have hpL₀ : p ∈ L₀ := interior_subset (hDp_intL₀ (Or.inr rfl))
    obtain ⟨W₁, hW₁_open, hL₀W₁, hW₁_conn, hW₁_cl⟩ :=
      isConnected_union_balls_covering_compact hKc_open hL₀_comp ⟨⟨p, hpL₀⟩, hL₀_pre⟩ hL₀_sub
    let W : Set ℂ := (Metric.closedBall (0 : ℂ) R)ᶜ ∪ W₁
    have hW_open : IsOpen W := Metric.isClosed_closedBall.isOpen_compl.union hW₁_open
    have hW_conn : IsConnected W :=
      ⟨⟨p, Or.inl hp_compl⟩, (isConnected_compl_closedBall_complex R).isPreconnected.union p
        hp_compl (hL₀W₁ hpL₀) hW₁_conn.isPreconnected⟩
    have hW_unbdd : ¬ Bornology.IsBounded W := fun hbdd ↦
      not_isBounded_compl_closedBall R (hbdd.subset Set.subset_union_left)
    have hcl_ball : closure (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ (Metric.ball (0 : ℂ) R)ᶜ := by
      intro z hz hzb
      have hempty : ((Metric.ball (0 : ℂ) R) ∩ (Metric.closedBall (0 : ℂ) R)ᶜ).Nonempty :=
        mem_closure_iff.mp hz _ Metric.isOpen_ball hzb
      obtain ⟨w, hw1, hw2⟩ := hempty
      exact hw2 (Metric.ball_subset_closedBall hw1)
    have hclW_sub : closure W ⊆ Kᶜ := by
      rw [closure_union, Set.union_subset_iff]
      refine ⟨hcl_ball.trans ?_, hW₁_cl⟩
      intro z hzb hzK
      exact hzb (hK'R (interior_subset (hKK' hzK)))
    let K₁ : Set ℂ := Wᶜ
    let U₀ : Set ℂ := (closure W)ᶜ
    have hK₁_closed : IsClosed K₁ := hW_open.isClosed_compl
    have hK₁_sub_ball : K₁ ⊆ Metric.closedBall (0 : ℂ) R := fun _ hz ↦ by
      by_contra hzb
      exact hz (Or.inl hzb)
    have hK₁_comp : IsCompact K₁ :=
      Metric.isCompact_of_isClosed_isBounded hK₁_closed
        (Metric.isBounded_closedBall.subset hK₁_sub_ball)
    have hK₁_fill : TauCeti.filledHull K₁ = K₁ := by
      apply TauCeti.filledHull_eq_self
      · simpa only [K₁, compl_compl] using hW_conn.isPreconnected
      · simpa only [K₁, compl_compl] using hW_unbdd
    have hU₀_open : IsOpen U₀ := isClosed_closure.isOpen_compl
    have hKU₀ : K ⊆ U₀ := fun z hz hzw ↦ hclW_sub hzw hz
    have hU₀K₁ : U₀ ⊆ K₁ := Set.compl_subset_compl.mpr subset_closure
    have hU₀_intK₁ : U₀ ⊆ interior K₁ := interior_maximal hU₀K₁ hU₀_open
    have hK₁_U : K₁ ⊆ U := fun z hz ↦ by
      by_contra hnot
      have hzK' : z ∉ interior K' := fun hzin ↦ hnot (hK'U (interior_subset hzin))
      exact hz (Or.inr (hL₀W₁ (interior_subset (hDp_intL₀
        (Or.inl ⟨hK₁_sub_ball hz, hzK'⟩)))))
    refine ⟨K₁, U₀, hK₁_comp, hK₁_fill, hU₀_open, hKU₀, hU₀_intK₁, hK₁_U, fun c hc ↦ ?_⟩
    let Ω : Set ℂ := connectedComponentIn U₀ c
    have hΩ_open : IsOpen Ω := hU₀_open.connectedComponentIn
    have hΩ_conn : IsConnected Ω := isConnected_connectedComponentIn_iff.mpr hc
    have hclW_conn : IsConnected (closure W) := hW_conn.closure
    have hclW_unbdd : ¬ Bornology.IsBounded (closure W) := fun hbdd ↦
      hW_unbdd (hbdd.subset subset_closure)
    have hfillΩ : TauCeti.filledHull Ω ⊆ Ω := by
      intro x hx
      by_contra hxnot
      by_cases hxU₀ : x ∈ U₀
      · let Ω' : Set ℂ := connectedComponentIn U₀ x
        have hdisj : Disjoint Ω Ω' := by
          rw [Set.disjoint_left]
          intro z hz1 hz2
          have heq : Ω = Ω' :=
            (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
          exact hxnot (heq ▸ mem_connectedComponentIn hxU₀)
        have hΩ'_sub_compl : Ω' ⊆ Ωᶜ := hdisj.subset_compl_left
        have hclΩ'_sub_compl : closure Ω' ⊆ Ωᶜ :=
          closure_minimal hΩ'_sub_compl hΩ_open.isClosed_compl
        have hΩ'_ne : Ω'.Nonempty := ⟨x, mem_connectedComponentIn hxU₀⟩
        have hΩ'_ne_univ : Ω' ≠ Set.univ := fun huniv ↦ by
          have hp_mem : p ∈ Ω' := huniv ▸ Set.mem_univ p
          have hpU₀ : p ∈ U₀ := connectedComponentIn_subset U₀ x hp_mem
          exact hpU₀ (subset_closure (Or.inl hp_compl))
        obtain ⟨q, hq_fr⟩ : (frontier Ω').Nonempty := Set.nonempty_iff_ne_empty.mpr
          (mt frontier_eq_empty_iff.mp (not_or.mpr ⟨hΩ'_ne.ne_empty, hΩ'_ne_univ⟩))
        have hq_clΩ' : q ∈ closure Ω' := frontier_subset_closure hq_fr
        have hq_clW : q ∈ closure W := by
          simpa only [U₀, compl_compl] using
            TauCeti.frontier_connectedComponentIn_subset_compl hU₀_open x hq_fr
        have hU_pre : IsPreconnected (closure Ω' ∪ closure W) :=
          (isConnected_connectedComponentIn_iff.mpr hxU₀).closure.isPreconnected.union q
            hq_clΩ' hq_clW hclW_conn.isPreconnected
        have hU_sub : closure Ω' ∪ closure W ⊆ Ωᶜ := by
          refine Set.union_subset hclΩ'_sub_compl ?_
          intro z hz hzΩ
          exact (connectedComponentIn_subset U₀ c hzΩ) hz
        have hU_sub_comp : closure Ω' ∪ closure W ⊆ connectedComponentIn Ωᶜ x :=
          hU_pre.subset_connectedComponentIn
            (Or.inl (subset_closure (mem_connectedComponentIn hxU₀))) hU_sub
        exact hclW_unbdd ((TauCeti.mem_filledHull_iff.mp hx).subset
          (Set.subset_union_right.trans hU_sub_comp))
      · have hxclW : x ∈ closure W := by simpa [U₀] using hxU₀
        have hclW_sub_compl : closure W ⊆ Ωᶜ := fun z hz hzΩ ↦
          (connectedComponentIn_subset U₀ c hzΩ) hz
        have hsub : closure W ⊆ connectedComponentIn Ωᶜ x :=
          hclW_conn.isPreconnected.subset_connectedComponentIn hxclW hclW_sub_compl
        exact hclW_unbdd ((TauCeti.mem_filledHull_iff.mp hx).subset hsub)
    exact ⟨hΩ_open, TauCeti.isSimplyConnected_of_filledHull_subset hΩ_open hΩ_conn hfillΩ, hfillΩ⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    refine ⟨∅, ∅, isCompact_empty, TauCeti.filledHull_empty, isOpen_empty,
      Set.Subset.rfl, by simp, Set.empty_subset U, fun c hc ↦ False.elim hc⟩

private lemma filledHull_union_of_disjoint_compact {S T : Set ℂ} (hS : IsCompact S)
    (hT : IsCompact T) (hSf : TauCeti.filledHull S = S) (hTf : TauCeti.filledHull T = T)
    (hdisj : Disjoint S T) : TauCeti.filledHull (S ∪ T) = S ∪ T := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) TauCeti.subset_filledHull
  by_contra hanot
  obtain ⟨R, hR⟩ := (hS.union hT).isBounded.subset_ball (0 : ℂ)
  let b : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have hb_compl_ball : b ∈ (Metric.closedBall (0 : ℂ) (|R|))ᶜ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [abs_nonneg R]
  have hb_not_ST : b ∉ S ∪ T := fun hbST ↦ by
    have hlt : dist b 0 < R := hR hbST
    exact hb_compl_ball (hlt.le.trans (le_abs_self R))
  have hb_not_S : b ∉ TauCeti.filledHull S := by rw [hSf]; exact fun h ↦ hb_not_ST (Or.inl h)
  have hb_not_T : b ∉ TauCeti.filledHull T := by rw [hTf]; exact fun h ↦ hb_not_ST (Or.inr h)
  have hbS : b ∈ connectedComponentIn Sᶜ a := by
    have h1 := TauCeti.compl_filledHull_eq_connectedComponentIn rank_real_complex_gt_one
      hS.isBounded hb_not_S
    have ha1 : a ∈ (TauCeti.filledHull S)ᶜ := by rw [hSf]; exact fun h ↦ hanot (Or.inl h)
    rw [h1] at ha1
    have hcomp : connectedComponentIn Sᶜ a = connectedComponentIn Sᶜ b :=
      (connectedComponentIn_eq ha1).symm
    rw [hcomp]
    exact mem_connectedComponentIn fun h ↦ hb_not_ST (Or.inl h)
  have hbT : b ∈ connectedComponentIn Tᶜ a := by
    have h1 := TauCeti.compl_filledHull_eq_connectedComponentIn rank_real_complex_gt_one
      hT.isBounded hb_not_T
    have ha1 : a ∈ (TauCeti.filledHull T)ᶜ := by rw [hTf]; exact fun h ↦ hanot (Or.inr h)
    rw [h1] at ha1
    have hcomp : connectedComponentIn Tᶜ a = connectedComponentIn Tᶜ b :=
      (connectedComponentIn_eq ha1).symm
    rw [hcomp]
    exact mem_connectedComponentIn fun h ↦ hb_not_ST (Or.inr h)
  have hba : b ∈ connectedComponentIn (S ∪ T)ᶜ a :=
    TauCeti.janiszewski hS.isClosed hT.isClosed hS.isBounded hT.isBounded
      (by rw [hdisj.inter_eq]; exact isPreconnected_empty) hbS hbT
  have hcomp_eq : connectedComponentIn (S ∪ T)ᶜ a = connectedComponentIn (S ∪ T)ᶜ b :=
    connectedComponentIn_eq hba
  have hsub_unbdd : (Metric.closedBall (0 : ℂ) (|R|))ᶜ ⊆ connectedComponentIn (S ∪ T)ᶜ b := by
    refine (isConnected_compl_closedBall_complex |R|).isPreconnected.subset_connectedComponentIn
      hb_compl_ball ?_
    intro z hz hST
    exact hz ((hR hST).le.trans (le_abs_self R))
  have hbdd_comp : Bornology.IsBounded (connectedComponentIn (S ∪ T)ᶜ a) :=
    TauCeti.mem_filledHull_iff.mp ha
  exact not_isBounded_compl_closedBall |R| (hbdd_comp.subset (hcomp_eq ▸ hsub_unbdd))

private lemma exists_filledHull_compact_image_supset {K U : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hKfill : TauCeti.filledHull K = K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U) :
    ∃ L : Set ℂ, IsCompact L ∧ TauCeti.filledHull L = L ∧ f '' K ⊆ L ∧ L ⊆ f '' U := by
  obtain ⟨_, U₀, _, _, hU₀_open, hKU₀, hU₀_int, hK₁_U, hcomp⟩ :=
    exists_holeFree_nbhd hK hKfill hU hKU
  have hU₀_U : U₀ ⊆ U := hU₀_int.trans (interior_subset.trans hK₁_U)
  obtain ⟨s₀, hs₀_sub, hs₀_fin, hs₀_cov⟩ := hK.elim_finite_subcover_image
    (c := fun c : ℂ ↦ connectedComponentIn U₀ c) (fun c hc ↦ (hcomp c (hKU₀ hc)).1)
    fun z hz ↦ Set.mem_iUnion₂.mpr ⟨z, hz, mem_connectedComponentIn (hKU₀ hz)⟩
  let compSet : Set ℂ → Prop := fun Ω ↦ ∃ c ∈ s₀, Ω = connectedComponentIn U₀ c
  have hfin_comps : (Set.ofPred compSet).Finite :=
    (hs₀_fin.image (connectedComponentIn U₀)).subset
      (fun Ω ⟨c, hc, hΩ⟩ ↦ ⟨c, hc, hΩ.symm⟩)
  let F : Finset (Set ℂ) := hfin_comps.toFinset
  have hF_prop : ∀ Ω ∈ F, ∃ c ∈ U₀, Ω = connectedComponentIn U₀ c := fun Ω hΩ ↦ by
    obtain ⟨c, hc, hΩeq⟩ := hfin_comps.mem_toFinset.mp hΩ
    exact ⟨c, hKU₀ (hs₀_sub hc), hΩeq⟩
  have hF_disj : (F : Set (Set ℂ)).Pairwise Disjoint := by
    intro Ω₁ hΩ₁ Ω₂ hΩ₂ hne
    obtain ⟨c₁, _, rfl⟩ := hF_prop Ω₁ hΩ₁
    obtain ⟨c₂, _, rfl⟩ := hF_prop Ω₂ hΩ₂
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have hK_cov : K ⊆ ⋃ Ω ∈ F, Ω := fun z hz ↦ by
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hs₀_cov hz)
    exact Set.mem_iUnion₂.mpr ⟨connectedComponentIn U₀ c,
      hfin_comps.mem_toFinset.mpr ⟨c, hc, rfl⟩, hzc⟩
  let D : Set ℂ → Set ℂ := fun Ω ↦ TauCeti.filledHull (f '' (K ∩ Ω))
  have hD_prop : ∀ Ω ∈ F, IsCompact (D Ω) ∧ TauCeti.filledHull (D Ω) = D Ω ∧
      D Ω ⊆ f '' Ω ∧ Ω ⊆ U₀ := by
    intro Ω hΩ
    obtain ⟨c, hc, rfl⟩ := hF_prop Ω hΩ
    obtain ⟨hΩ_open, hΩ_sc, _⟩ := hcomp c hc
    have hΩ_sub : connectedComponentIn U₀ c ⊆ U₀ := connectedComponentIn_subset U₀ c
    have hΩU : connectedComponentIn U₀ c ⊆ U := hΩ_sub.trans hU₀_U
    have hKc_eq : K ∩ connectedComponentIn U₀ c =
        K \ ⋃ Ω' ∈ F.erase (connectedComponentIn U₀ c), Ω' := by
      ext z
      refine ⟨fun ⟨hzK, hzΩ⟩ ↦ ⟨hzK, fun hzU ↦ ?_⟩, fun ⟨hzK, hznot⟩ ↦ ⟨hzK, ?_⟩⟩
      · obtain ⟨Ω', hΩ', hzΩ'⟩ := Set.mem_iUnion₂.mp hzU
        have hne : connectedComponentIn U₀ c ≠ Ω' := (Finset.mem_erase.mp hΩ').1.symm
        exact (hF_disj hΩ (Finset.erase_subset _ _ hΩ') hne).le_bot ⟨hzΩ, hzΩ'⟩
      · obtain ⟨Ω', hΩ', hzΩ'⟩ := Set.mem_iUnion₂.mp (hK_cov hzK)
        by_cases heq : Ω' = connectedComponentIn U₀ c
        · exact heq ▸ hzΩ'
        · exact False.elim
            (hznot (Set.mem_iUnion₂.mpr ⟨Ω', Finset.mem_erase.mpr ⟨heq, hΩ'⟩, hzΩ'⟩))
    have hKc_comp : IsCompact (K ∩ connectedComponentIn U₀ c) := by
      rw [hKc_eq]
      refine hK.diff (isOpen_biUnion fun Ω' hΩ' ↦ ?_)
      obtain ⟨c', hc', rfl⟩ := hF_prop Ω' (Finset.erase_subset _ _ hΩ')
      exact (hcomp c' hc').1
    have hfKc_comp : IsCompact (f '' (K ∩ connectedComponentIn U₀ c)) :=
      hKc_comp.image_of_continuousOn (hf.continuousOn.mono (Set.inter_subset_right.trans hΩU))
    have hD_comp : IsCompact (D (connectedComponentIn U₀ c)) :=
      Metric.isCompact_of_isClosed_isBounded hfKc_comp.isClosed.isClosed_filledHull
        (TauCeti.isBounded_filledHull.mpr hfKc_comp.isBounded)
    have hD_fill : TauCeti.filledHull (D (connectedComponentIn U₀ c)) =
        D (connectedComponentIn U₀ c) := TauCeti.filledHull_filledHull _
    have hfΩ_open : IsOpen (f '' connectedComponentIn U₀ c) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩ_open (hf.mono hΩU) (hinj.mono hΩU)
    have hfΩ_sc : IsSimplyConnected (f '' connectedComponentIn U₀ c) :=
      TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hΩ_open hΩ_sc
        (hf.mono hΩU) (hinj.mono hΩU)
    have hD_sub : D (connectedComponentIn U₀ c) ⊆ f '' connectedComponentIn U₀ c :=
      (TauCeti.filledHull_mono (Set.image_mono Set.inter_subset_right)).trans
        (hfΩ_sc.filledHull_subset hfΩ_open)
    exact ⟨hD_comp, hD_fill, hD_sub, hΩ_sub⟩
  have hD_disj : (F : Set (Set ℂ)).Pairwise (Disjoint on D) := by
    intro Ω₁ hΩ₁ Ω₂ hΩ₂ hne
    obtain ⟨_, _, h1sub, h1U₀⟩ := hD_prop Ω₁ hΩ₁
    obtain ⟨_, _, h2sub, h2U₀⟩ := hD_prop Ω₂ hΩ₂
    rw [onFun, Set.disjoint_left]
    intro w hw1 hw2
    obtain ⟨z₁, hz₁, rfl⟩ := h1sub hw1
    obtain ⟨z₂, hz₂, hzeq⟩ := h2sub hw2
    have heq := hinj (hU₀_U (h1U₀ hz₁)) (hU₀_U (h2U₀ hz₂)) hzeq.symm
    exact (hF_disj hΩ₁ hΩ₂ hne).le_bot ⟨hz₁, heq ▸ hz₂⟩
  have hind : ∀ T : Finset (Set ℂ), T ⊆ F →
      IsCompact (⋃ Ω ∈ T, D Ω) ∧ TauCeti.filledHull (⋃ Ω ∈ T, D Ω) = ⋃ Ω ∈ T, D Ω := by
    intro T hTF
    induction T using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
      exact ⟨isCompact_empty, TauCeti.filledHull_empty⟩
    | @insert Ω T hΩT ih =>
      have hΩF : Ω ∈ F := hTF (Finset.mem_insert_self Ω T)
      have hTF' : T ⊆ F := fun Ω' hΩ' ↦ hTF (Finset.mem_insert_of_mem hΩ')
      obtain ⟨hT_comp, hT_fill⟩ := ih hTF'
      obtain ⟨hD_comp, hD_fill, _, _⟩ := hD_prop Ω hΩF
      have heq : (⋃ Ω' ∈ insert Ω T, D Ω') = D Ω ∪ (⋃ Ω' ∈ T, D Ω') := by
        ext w
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_union]
        constructor
        · rintro ⟨Ω', rfl | hΩ'T, hw⟩
          · exact Or.inl hw
          · exact Or.inr ⟨Ω', hΩ'T, hw⟩
        · rintro (hw | ⟨Ω', hΩ'T, hw⟩)
          · exact ⟨Ω, Or.inl rfl, hw⟩
          · exact ⟨Ω', Or.inr hΩ'T, hw⟩
      rw [heq]
      have hdisj : Disjoint (D Ω) (⋃ Ω' ∈ T, D Ω') := by
        rw [Set.disjoint_iUnion₂_right]
        intro Ω' hΩ'
        exact hD_disj hΩF (hTF' hΩ') (fun heq' ↦ hΩT (heq' ▸ hΩ'))
      exact ⟨hD_comp.union hT_comp,
        filledHull_union_of_disjoint_compact hD_comp hT_comp hD_fill hT_fill hdisj⟩
  obtain ⟨hL_comp, hL_fill⟩ := hind F Subset.rfl
  refine ⟨⋃ Ω ∈ F, D Ω, hL_comp, hL_fill, ?_, ?_⟩
  · rintro w ⟨z, hzK, rfl⟩
    obtain ⟨Ω, hΩF, hzΩ⟩ := Set.mem_iUnion₂.mp (hK_cov hzK)
    exact Set.mem_iUnion₂.mpr ⟨Ω, hΩF, TauCeti.subset_filledHull ⟨z, ⟨hzK, hzΩ⟩, rfl⟩⟩
  · intro w hw
    obtain ⟨Ω, hΩF, hwD⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨_, _, hsub, hΩU₀⟩ := hD_prop Ω hΩF
    exact Set.image_mono (hΩU₀.trans hU₀_U) (hsub hwD)

end PlanarHoleFilling

/-! ### 3. Radjavi–Rosenthal Theorem 2.14 (Theorem 4.3) and Corollary 4.4 -/

section RadjaviRosenthalAndCor

section NonCompleteRR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma mem_latOp_of_tendsto {S : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (htend : Tendsto S atTop (𝓝 T)) {M : ClosedSubmodule ℂ H}
    (hM : ∀ n, M ∈ SubspaceLattice.latOp {S n}) : M ∈ SubspaceLattice.latOp {T} := by
  rw [SubspaceLattice.mem_latOp_iff]
  intro B hB x hx
  rw [Set.mem_singleton_iff.mp hB]
  have hx_tend : Tendsto (fun n ↦ S n x) atTop (𝓝 (T x)) :=
    (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp htend
  exact M.isClosed.mem_of_tendsto hx_tend (.of_forall fun n ↦ hM n (S n) rfl x hx)

private lemma aeval_mem_latOp {A : H →L[ℂ] H} {M : ClosedSubmodule ℂ H}
    (hM : M ∈ SubspaceLattice.latOp {A}) (p : Polynomial ℂ) :
    M ∈ SubspaceLattice.latOp {Polynomial.aeval A p} := by
  rw [SubspaceLattice.mem_latOp_iff]
  intro B hB x hx
  rw [Set.mem_singleton_iff.mp hB]
  have hpow : ∀ n : ℕ, ∀ y ∈ M, (A ^ n) y ∈ M := by
    intro n y hy
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hy
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (SubspaceLattice.mem_latOp_iff.mp hM) A rfl _ ih
  clear hB
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [map_add, add_apply] using add_mem ihp ihq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply]
    exact Submodule.smul_mem _ c (hpow n x hx)

end NonCompleteRR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma aeval_of_eq_comp (U : Opens ℂ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (q : Polynomial ℂ) :
    Polynomial.aeval (TauCeti.HolomorphicFunctions.of U f hf) q =
      TauCeti.HolomorphicFunctions.of U (fun z ↦ q.eval (f z))
        (q.differentiable.differentiableOn.comp hf (Set.mapsTo_univ _ _)) := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr =>
    ext z
    simp only [map_add, Subalgebra.coe_add, ContinuousMap.add_apply,
      TauCeti.HolomorphicFunctions.of_apply, Polynomial.eval_add]
    have hp := congrArg (fun g : TauCeti.holomorphicFunctions U ↦ g.val z) ihp
    have hr := congrArg (fun g : TauCeti.holomorphicFunctions U ↦ g.val z) ihr
    simp only [TauCeti.HolomorphicFunctions.of_apply] at hp hr
    rw [hp, hr]
  | monomial n c =>
    ext z
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Subalgebra.coe_smul, ContinuousMap.coe_smul, Pi.smul_apply, Subalgebra.coe_pow,
      ContinuousMap.coe_pow, Pi.pow_apply, TauCeti.HolomorphicFunctions.of_apply, smul_eq_mul,
      Polynomial.eval_monomial]

private lemma norm_holomorphicCalculusOn_sub_le (A : H →L[ℂ] H) {U K₁ : Set ℂ} (hU : IsOpen U)
    (hspec : spectrum ℂ A ⊆ U) (hK₁_int : spectrum ℂ A ⊆ interior K₁) (hK₁U : K₁ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
      (hg : DifferentiableOn ℂ g U) (ε : ℝ), 0 ≤ ε → (∀ z ∈ K₁, ‖f z - g z‖ ≤ ε) →
        ‖holomorphicEval A U hU hspec f hf - holomorphicEval A U hU hspec g hg‖ ≤ C * ε := by
  obtain ⟨Γ, hΓ, hn, hw⟩ :=
    (spectrum.isCompact A).exists_cycle_windingNumber_eq_one isOpen_interior hK₁_int
  have hΓ_U : Γ.IsIn (U \ spectrum ℂ A) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      let hz' := TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz
      ⟨hK₁U (interior_subset hz'.1), hz'.2⟩
  have hn_U : Γ.IsNullHomologous U := hn.mono (interior_subset.trans hK₁U)
  have hres := TauCeti.Contour.Cycle.continuousOn_resolvent
    (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2)
  obtain ⟨R, hR⟩ := (TauCeti.Contour.Cycle.isCompact_trace Γ).exists_bound_of_continuousOn hres
  let L : ℝ := ∑ γ ∈ FreeAbelianGroup.support Γ,
    |(FreeAbelianGroup.coeff γ Γ : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun γ _ ↦
    mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
  let R' : ℝ := max R 0
  have hR' : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, ‖resolvent A z‖ ≤ R' := fun z hz ↦
    (hR z hz).trans (le_max_left R 0)
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  refine ⟨‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * (L * R'), by positivity, fun f g hf hg ε _ hbound ↦ ?_⟩
  rw [holomorphicEval_def, holomorphicEval_def, ← map_sub]
  have hsub := TauCeti.norm_holomorphicCalculusOn_le A ⟨U, hU⟩ hspec
    (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf - TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ g hg)
    Γ hΓ_U hn_U hw (M := ε) (R := R') (fun z hz ↦ ?_) hR'
  · refine hsub.trans_eq ?_
    dsimp [L]
    ring
  · have hz_int : z ∈ interior K₁ := (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1
    have hzU : z ∈ U := hK₁U (interior_subset hz_int)
    rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hzU⟩]
    change ‖(TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf).val ⟨z, hzU⟩ -
      (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ g hg).val ⟨z, hzU⟩‖ ≤ ε
    rw [TauCeti.HolomorphicFunctions.of_apply, TauCeti.HolomorphicFunctions.of_apply]
    exact hbound z (interior_subset hz_int)

/-- Spectral inclusion for the holomorphic functional calculus:
`spectrum ℂ (f A) ⊆ f '' spectrum ℂ A`. -/
theorem spectrum_holomorphicEval_subset_image (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hspec : spectrum ℂ A ⊆ U) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) :
    spectrum ℂ (holomorphicEval A U hU hspec f hf) ⊆ f '' spectrum ℂ A := by
  intro μ hμ
  by_contra hnot
  let V : Set ℂ := {z ∈ U | f z ≠ μ}
  have hV_open : IsOpen V := by
    have hV_eq : V = {z ∈ U | f z ∈ ({μ}ᶜ : Set ℂ)} := rfl
    rw [hV_eq]
    exact isOpen_inter_continuousOn hU isOpen_compl_singleton hf.continuousOn
  have hVU : V ⊆ U := fun _ hz ↦ hz.1
  have hspecV : spectrum ℂ A ⊆ V := fun z hz ↦ ⟨hspec hz, fun hfz ↦ hnot ⟨z, hz, hfz⟩⟩
  let g : ℂ → ℂ := fun z ↦ (f z - μ)⁻¹
  have hg : DifferentiableOn ℂ g V :=
    ((hf.mono hVU).sub (differentiableOn_const μ)).inv fun z hz ↦ sub_ne_zero.mpr hz.2
  let fV := TauCeti.HolomorphicFunctions.of ⟨V, hV_open⟩ (fun z ↦ f z - μ)
    ((hf.mono hVU).sub (differentiableOn_const μ))
  let gV := TauCeti.HolomorphicFunctions.of ⟨V, hV_open⟩ g hg
  have hprod1 : fV * gV = 1 := by
    ext z
    change fV.val z * gV.val z = 1
    simp only [fV, gV, TauCeti.HolomorphicFunctions.of_apply, g]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr z.2.2)
  have hprod2 : gV * fV = 1 := mul_comm fV gV ▸ hprod1
  let Φ := TauCeti.holomorphicCalculusOn A ⟨V, hV_open⟩ hspecV
  have hfV_eq : Φ fV = holomorphicEval A U hU hspec f hf - algebraMap ℂ (H →L[ℂ] H) μ := by
    have hsub : fV = TauCeti.HolomorphicFunctions.of ⟨V, hV_open⟩ f (hf.mono hVU) -
        algebraMap ℂ (TauCeti.holomorphicFunctions ⟨V, hV_open⟩) μ := by
      ext z
      simp only [fV, Subalgebra.coe_sub, ContinuousMap.sub_apply,
        TauCeti.HolomorphicFunctions.of_apply, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
        ContinuousMap.coe_smul, Pi.smul_apply, Subalgebra.coe_one, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
    rw [hsub, map_sub Φ, AlgHom.commutes]
    dsimp only [Φ]
    congr 1
    exact holomorphicEval_eq_of_subset A hU hV_open hVU hspecV f hf
  have hunit : IsUnit (holomorphicEval A U hU hspec f hf - algebraMap ℂ (H →L[ℂ] H) μ) :=
    ⟨⟨Φ fV, Φ gV, by rw [← map_mul, hprod1, map_one], by rw [← map_mul, hprod2, map_one]⟩,
      hfV_eq⟩
  have hunit' : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - holomorphicEval A U hU hspec f hf) := by
    simpa only [neg_sub] using hunit.neg
  exact (spectrum.notMem_iff.mpr hunit') hμ

/-- Full-spectrum inclusion when `f` is holomorphic and injective on an open set `U` containing
`fullSpectrum A`. -/
theorem fullSpectrum_holomorphicEval_subset_image (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hKU : fullSpectrum A ⊆ U) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (hinj : Set.InjOn f U) :
    fullSpectrum (holomorphicEval A U hU ((subset_fullSpectrum A).trans hKU) f hf) ⊆ f '' U := by
  obtain ⟨L, _, hL_fill, hL_sup, hLU⟩ := exists_filledHull_compact_image_supset
    (isCompact_fullSpectrum A) (filledHull_fullSpectrum A) hU hKU hf hinj
  have hspec : spectrum ℂ (holomorphicEval A U hU ((subset_fullSpectrum A).trans hKU) f hf) ⊆ L :=
    (spectrum_holomorphicEval_subset_image A hU _ f hf).trans
      ((Set.image_mono (subset_fullSpectrum A)).trans hL_sup)
  exact ((TauCeti.filledHull_mono hspec).trans_eq hL_fill).trans hLU

/-- Holomorphic functional calculus inverse identity: if `f` is holomorphic and injective on an
open neighborhood `U` of `fullSpectrum A`, and `g` is the local inverse of `f` on `f '' U`, then
`g(f(A)) = A`. -/
theorem holomorphicEval_symm_holomorphicEval_eq (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hKU : fullSpectrum A ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hinj : Set.InjOn f U) :
    let hspecA := (subset_fullSpectrum A).trans hKU
    let fA := holomorphicEval A U hU hspecA f hf
    let V := f '' U
    let hV : IsOpen V := TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf hinj
    let hspecfA : spectrum ℂ fA ⊆ V :=
      (subset_fullSpectrum fA).trans (fullSpectrum_holomorphicEval_subset_image A hU hKU f hf hinj)
    let g := (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).symm
    let hg : DifferentiableOn ℂ g V :=
      DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hf hU hinj
    holomorphicEval fA V hV hspecfA g hg = A := by
  intro hspecA fA V hV hspecfA g hg
  obtain ⟨L, hL_comp, hL_fill, hL_sup, hLV⟩ := exists_filledHull_compact_image_supset
    (isCompact_fullSpectrum A) (filledHull_fullSpectrum A) hU hKU hf hinj
  obtain ⟨L₁', U₀_L, hL₁'_comp, hL₁'_fill, _, hL_U₀, hU₀_intL₁, hL₁'_V, _⟩ :=
    exists_holeFree_nbhd hL_comp hL_fill hV hLV
  have hL_intL₁ : L ⊆ interior L₁' := hL_U₀.trans hU₀_intL₁
  have hspecfA_intL₁ : spectrum ℂ fA ⊆ interior L₁' :=
    (spectrum_holomorphicEval_subset_image A hU hspecA f hf).trans
      (((Set.image_mono (subset_fullSpectrum A)).trans hL_sup).trans hL_intL₁)
  let G₂ : Set ℂ := {z ∈ U | f z ∈ interior L₁'}
  have hG₂_open : IsOpen G₂ := isOpen_inter_continuousOn hU isOpen_interior hf.continuousOn
  have hK_G₂ : fullSpectrum A ⊆ G₂ := fun z hz ↦
    ⟨hKU hz, hL_intL₁ (hL_sup ⟨z, hz, rfl⟩)⟩
  obtain ⟨K₂, U₀_K, _, _, _, hK_U₀K, hU₀K_intK₂, hK₂_G₂, _⟩ :=
    exists_holeFree_nbhd (isCompact_fullSpectrum A) (filledHull_fullSpectrum A) hG₂_open hK_G₂
  have hK_intK₂ : fullSpectrum A ⊆ interior K₂ := hK_U₀K.trans hU₀K_intK₂
  have hK₂U : K₂ ⊆ U := fun z hz ↦ (hK₂_G₂ hz).1
  obtain ⟨C₁, hC₁_nn, hC₁_bound⟩ :=
    norm_holomorphicCalculusOn_sub_le fA hV hspecfA hspecfA_intL₁ hL₁'_V
  obtain ⟨C₂, hC₂_nn, hC₂_bound⟩ := norm_holomorphicCalculusOn_sub_le A hU hspecA
    ((subset_fullSpectrum A).trans hK_intK₂) hK₂U
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hε2 : 0 < ε / (C₁ + C₂ + 1) := by positivity
  obtain ⟨q, hq⟩ := Complex.runge_polynomial_approx hL₁'_comp hL₁'_fill hV hL₁'_V hg hε2
  let δ := ε / (C₁ + C₂ + 1)
  have h1 : ‖holomorphicEval fA V hV hspecfA g hg - Polynomial.aeval fA q‖ ≤ C₁ * δ := by
    rw [← holomorphicEval_polynomial fA V hV hspecfA q]
    exact hC₁_bound g (fun w ↦ q.eval w) hg q.differentiable.differentiableOn δ hε2.le
      fun w hw ↦ (hq w hw).le
  have h2 : ‖A - Polynomial.aeval fA q‖ ≤ C₂ * δ := by
    have hcomp_eq : Polynomial.aeval fA q =
        holomorphicEval A U hU hspecA (fun z ↦ q.eval (f z))
          (q.differentiable.differentiableOn.comp hf (Set.mapsTo_univ _ _)) := by
      rw [holomorphicEval_def]
      dsimp only [fA]
      rw [holomorphicEval_def, Polynomial.aeval_algHom_apply, aeval_of_eq_comp]
    rw [← holomorphicEval_id A U hU hspecA, hcomp_eq]
    refine hC₂_bound id (fun z ↦ q.eval (f z)) differentiableOn_id _ δ hε2.le fun z hz ↦ ?_
    have hfz_L₁' : f z ∈ L₁' := interior_subset (hK₂_G₂ hz).2
    have hgfz : g (f z) = z := by
      have hsrc : z ∈ (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).source := by
        rw [DifferentiableOn.toOpenPartialHomeomorph_source]; exact hK₂U hz
      have hleft : g (f z) = z := by
        have hl := (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).left_inv hsrc
        rwa [DifferentiableOn.toOpenPartialHomeomorph_apply] at hl
      exact hleft
    simpa only [id_eq, hgfz] using (hq (f z) hfz_L₁').le
  rw [dist_eq_norm]
  calc ‖holomorphicEval fA V hV hspecfA g hg - A‖
      = ‖(holomorphicEval fA V hV hspecfA g hg - Polynomial.aeval fA q) -
          (A - Polynomial.aeval fA q)‖ := by abel_nf
    _ ≤ ‖holomorphicEval fA V hV hspecfA g hg - Polynomial.aeval fA q‖ +
          ‖A - Polynomial.aeval fA q‖ := norm_sub_le _ _
    _ ≤ C₁ * δ + C₂ * δ := add_le_add h1 h2
    _ = (C₁ + C₂) * δ := (add_mul C₁ C₂ δ).symm
    _ ≤ (C₁ + C₂ + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε2.le
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Radjavi–Rosenthal invariant-subspace preservation theorem: if `f` is holomorphic and injective
on an open set `U` containing `fullSpectrum A`, then `Lat A = Lat (f A)`. -/
theorem latOp_holomorphicEval_eq (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hKU : fullSpectrum A ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hinj : Set.InjOn f U) :
    SubspaceLattice.latOp {A} =
      SubspaceLattice.latOp {holomorphicEval A U hU ((subset_fullSpectrum A).trans hKU) f hf} := by
  let hspecA : spectrum ℂ A ⊆ U := (subset_fullSpectrum A).trans hKU
  let fA := holomorphicEval A U hU hspecA f hf
  refine Set.Subset.antisymm ?_ ?_
  · intro M hM
    obtain ⟨K₁, U₀, hK₁_comp, hK₁_fill, _, hK_U₀, hU₀_int, hK₁_U, _⟩ :=
      exists_holeFree_nbhd (isCompact_fullSpectrum A) (filledHull_fullSpectrum A) hU hKU
    have hspec_int : spectrum ℂ A ⊆ interior K₁ :=
      (subset_fullSpectrum A).trans (hK_U₀.trans hU₀_int)
    obtain ⟨C, hC_nn, hC_bound⟩ := norm_holomorphicCalculusOn_sub_le A hU hspecA hspec_int hK₁_U
    let p : ℕ → Polynomial ℂ := fun n ↦
      (Complex.runge_polynomial_approx hK₁_comp hK₁_fill hU hK₁_U hf
        (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)).choose
    have hp_tend : Tendsto (fun n ↦ Polynomial.aeval A (p n)) atTop (𝓝 fA) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (C + 1) by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hεn : (1 : ℝ) / ((n : ℝ) + 1) < ε / (C + 1) := by
        refine lt_of_le_of_lt ?_ hN
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have hspec_p := (Complex.runge_polynomial_approx hK₁_comp hK₁_fill hU hK₁_U hf
        (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)).choose_spec
      change dist (Polynomial.aeval A (p n)) fA < ε
      rw [dist_comm, dist_eq_norm, ← holomorphicEval_polynomial A U hU hspecA (p n)]
      calc ‖fA - holomorphicEval A U hU hspecA (fun z ↦ (p n).eval z)
              (p n).differentiable.differentiableOn‖
          ≤ C * ((1 : ℝ) / ((n : ℝ) + 1)) :=
            hC_bound f (fun z ↦ (p n).eval z) hf (p n).differentiable.differentiableOn _
              (by positivity) fun z hz ↦ (hspec_p z hz).le
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hεn.le hC_nn
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact mem_latOp_of_tendsto hp_tend fun n ↦ aeval_mem_latOp hM (p n)
  · intro M hM
    let V := f '' U
    let hV : IsOpen V := TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf hinj
    let g := (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).symm
    let hg : DifferentiableOn ℂ g V :=
      DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hf hU hinj
    obtain ⟨L, hL_comp, hL_fill, hL_sup, hLV⟩ := exists_filledHull_compact_image_supset
      (isCompact_fullSpectrum A) (filledHull_fullSpectrum A) hU hKU hf hinj
    obtain ⟨L₁, U₀_L, hL₁_comp, hL₁_fill, _, hL_U₀, hU₀_intL₁, hL₁_V, _⟩ :=
      exists_holeFree_nbhd hL_comp hL_fill hV hLV
    have hL_intL₁ : L ⊆ interior L₁ := hL_U₀.trans hU₀_intL₁
    let G₂ : Set ℂ := {z ∈ U | f z ∈ interior L₁}
    have hG₂_open : IsOpen G₂ := isOpen_inter_continuousOn hU isOpen_interior hf.continuousOn
    have hK_G₂ : fullSpectrum A ⊆ G₂ := fun z hz ↦
      ⟨hKU hz, hL_intL₁ (hL_sup ⟨z, hz, rfl⟩)⟩
    obtain ⟨K₂, U₀_K, _, _, _, hK_U₀K, hU₀K_intK₂, hK₂_G₂, _⟩ :=
      exists_holeFree_nbhd (isCompact_fullSpectrum A) (filledHull_fullSpectrum A) hG₂_open hK_G₂
    have hK₂U : K₂ ⊆ U := fun z hz ↦ (hK₂_G₂ hz).1
    obtain ⟨C, hC_nn, hC_bound⟩ := norm_holomorphicCalculusOn_sub_le A hU hspecA
      ((subset_fullSpectrum A).trans (hK_U₀K.trans hU₀K_intK₂)) hK₂U
    let q : ℕ → Polynomial ℂ := fun n ↦
      (Complex.runge_polynomial_approx hL₁_comp hL₁_fill hV hL₁_V hg
        (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)).choose
    have hq_tend : Tendsto (fun n ↦ Polynomial.aeval fA (q n)) atTop (𝓝 A) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (C + 1) by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hεn : (1 : ℝ) / ((n : ℝ) + 1) < ε / (C + 1) := by
        refine lt_of_le_of_lt ?_ hN
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have hspec_q := (Complex.runge_polynomial_approx hL₁_comp hL₁_fill hV hL₁_V hg
        (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)).choose_spec
      have hcomp_eq : Polynomial.aeval fA (q n) =
          holomorphicEval A U hU hspecA (fun z ↦ (q n).eval (f z))
            ((q n).differentiable.differentiableOn.comp hf (Set.mapsTo_univ _ _)) := by
        rw [holomorphicEval_def]
        dsimp only [fA]
        rw [holomorphicEval_def, Polynomial.aeval_algHom_apply, aeval_of_eq_comp]
      change dist (Polynomial.aeval fA (q n)) A < ε
      rw [dist_comm, dist_eq_norm, ← holomorphicEval_id A U hU hspecA, hcomp_eq]
      calc ‖holomorphicEval A U hU hspecA id differentiableOn_id -
              holomorphicEval A U hU hspecA (fun z ↦ (q n).eval (f z)) _‖
          ≤ C * ((1 : ℝ) / ((n : ℝ) + 1)) := by
            refine hC_bound id (fun z ↦ (q n).eval (f z)) differentiableOn_id _ _
              (by positivity) fun z hz ↦ ?_
            have hfz_L₁ : f z ∈ L₁ := interior_subset (hK₂_G₂ hz).2
            have hgfz : g (f z) = z := by
              have hsrc : z ∈ (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).source := by
                rw [DifferentiableOn.toOpenPartialHomeomorph_source]; exact hK₂U hz
              have hl := (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).left_inv hsrc
              rwa [DifferentiableOn.toOpenPartialHomeomorph_apply] at hl
            simpa only [id_eq, hgfz] using (hspec_q (f z) hfz_L₁).le
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hεn.le hC_nn
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact mem_latOp_of_tendsto hq_tend fun n ↦ aeval_mem_latOp hM (q n)

/-- If `f` is holomorphic and injective on an open neighborhood of `fullSpectrum A`, then `f(A)` is
unicellular if and only if `A` is unicellular. -/
theorem isUnicellular_holomorphicEval_iff (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hKU : fullSpectrum A ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hinj : Set.InjOn f U) :
    IsUnicellular (holomorphicEval A U hU ((subset_fullSpectrum A).trans hKU) f hf) ↔
      IsUnicellular A := by
  rw [isUnicellular_iff, isUnicellular_iff, latOp_holomorphicEval_eq A hU hKU hf hinj]

/-- If `A` is quasinilpotent and `f` is holomorphic on an open neighborhood `U` of `0` with
`deriv f 0 ≠ 0`, then `Lat A = Lat (f A)`. -/
theorem latOp_holomorphicEval_eq_of_isQuasinilpotent {A : H →L[ℂ] H} (hA : IsQuasinilpotent A)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hderiv : deriv f 0 ≠ 0) :
    SubspaceLattice.latOp {A} =
      SubspaceLattice.latOp {(holomorphicEval A U hU
        ((isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp hA).trans
          (Set.singleton_subset_iff.mpr h0)) f hf)} := by
  have hf_at : AnalyticAt ℂ f 0 := (hf.analyticOnNhd hU) 0 h0
  obtain ⟨V, hV_nhds, hV_inj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hf_at).mpr hderiv
  obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp (Filter.inter_mem hV_nhds (hU.mem_nhds h0))
  have hKW : fullSpectrum A ⊆ W :=
    (fullSpectrum_subset_singleton_zero_of_isQuasinilpotent hA).trans
      (Set.singleton_subset_iff.mpr h0W)
  have hWU : W ⊆ U := hW_sub.trans Set.inter_subset_right
  have hW_inj : Set.InjOn f W := hV_inj.mono (hW_sub.trans Set.inter_subset_left)
  have hspecW : spectrum ℂ A ⊆ W := (subset_fullSpectrum A).trans hKW
  rw [← holomorphicEval_eq_of_subset A hU hW_open hWU hspecW f hf]
  exact latOp_holomorphicEval_eq A hW_open hKW (hf.mono hWU) hW_inj

/-- If `A` is quasinilpotent and unicellular, and `f` is holomorphic on an open neighborhood `U` of
`0` with `deriv f 0 ≠ 0`, then `f(A)` is unicellular. -/
theorem isUnicellular_holomorphicEval_of_isQuasinilpotent {A : H →L[ℂ] H}
    (hAq : IsQuasinilpotent A) (hAu : IsUnicellular A) {U : Set ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hderiv : deriv f 0 ≠ 0) :
    IsUnicellular (holomorphicEval A U hU
      ((isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp hAq).trans
        (Set.singleton_subset_iff.mpr h0)) f hf) := by
  rw [isUnicellular_iff, ← latOp_holomorphicEval_eq_of_isQuasinilpotent hAq hU h0 hf hderiv,
    ← isUnicellular_iff]
  exact hAu

/-- If `A` is quasinilpotent and unicellular and `p : Polynomial ℂ` satisfies
`p.derivative.eval 0 ≠ 0`, then `Polynomial.aeval A p` is unicellular. -/
theorem isUnicellular_aeval_of_isQuasinilpotent {A : H →L[ℂ] H} (hAq : IsQuasinilpotent A)
    (hAu : IsUnicellular A) {p : Polynomial ℂ} (hp : p.derivative.eval 0 ≠ 0) :
    IsUnicellular (Polynomial.aeval A p) := by
  have hderiv : deriv (fun z ↦ p.eval z) 0 ≠ 0 := by
    simpa only [Polynomial.deriv] using hp
  have hu := isUnicellular_holomorphicEval_of_isQuasinilpotent hAq hAu isOpen_univ (Set.mem_univ 0)
    p.differentiable.differentiableOn hderiv
  simpa only [holomorphicEval_polynomial] using hu

end RadjaviRosenthalAndCor

/-! ### 4. Polynomial Specializations, Volterra Remark, and Weighted Shift Witnesses -/

section PolynomialsVolterraAndShifts

section NonCompleteShifts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem not_isUnicellular_of_two_incomp {T : H →L[ℂ] H} {P Q : ClosedSubmodule ℂ H}
    (hP : P ∈ SubspaceLattice.latOp {T}) (hQ : Q ∈ SubspaceLattice.latOp {T})
    (hPQ : ¬ P ≤ Q) (hQP : ¬ Q ≤ P) : ¬ IsUnicellular T := by
  intro hU
  rw [isUnicellular_iff] at hU
  exact (hU hP hQ fun heq ↦ hPQ (heq ▸ le_rfl)).elim hPQ hQP

/-- On any inner product space with a countable orthonormal basis `e`, `(0 : H →L[ℂ] H)` is not
unicellular. -/
theorem not_isUnicellular_zero (e : HilbertBasis ℕ ℂ H) : ¬ IsUnicellular (0 : H →L[ℂ] H) := by
  let P : ClosedSubmodule ℂ H :=
    ⟨Submodule.span ℂ {e 0}, (Submodule.span ℂ {e 0}).isClosed_of_finiteDimensional⟩
  let Q : ClosedSubmodule ℂ H :=
    ⟨Submodule.span ℂ {e 1}, (Submodule.span ℂ {e 1}).isClosed_of_finiteDimensional⟩
  refine not_isUnicellular_of_two_incomp (P := P) (Q := Q)
    (SubspaceLattice.mem_latOp_iff.mpr fun _ hB _ _ ↦ by rw [Set.mem_singleton_iff.mp hB]; simp)
    (SubspaceLattice.mem_latOp_iff.mpr fun _ hB _ _ ↦ by rw [Set.mem_singleton_iff.mp hB]; simp)
    (fun hle ↦ ?_) (fun hle ↦ ?_)
  · have hmem : e 0 ∈ Q := hle (Submodule.subset_span (Set.mem_singleton (e 0)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have horth := congrArg (fun v ↦ ⟪e 0, v⟫_ℂ) hc
    simp only [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at horth
    norm_num at horth
  · have hmem : e 1 ∈ P := hle (Submodule.subset_span (Set.mem_singleton (e 1)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have horth := congrArg (fun v ↦ ⟪e 1, v⟫_ℂ) hc
    simp only [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at horth
    norm_num at horth

/-- On any inner product space with a countable orthonormal basis `e`, `(1 : H →L[ℂ] H)` is not
unicellular. -/
theorem not_isUnicellular_one (e : HilbertBasis ℕ ℂ H) : ¬ IsUnicellular (1 : H →L[ℂ] H) := by
  let P : ClosedSubmodule ℂ H :=
    ⟨Submodule.span ℂ {e 0}, (Submodule.span ℂ {e 0}).isClosed_of_finiteDimensional⟩
  let Q : ClosedSubmodule ℂ H :=
    ⟨Submodule.span ℂ {e 1}, (Submodule.span ℂ {e 1}).isClosed_of_finiteDimensional⟩
  refine not_isUnicellular_of_two_incomp (P := P) (Q := Q)
    (SubspaceLattice.mem_latOp_iff.mpr fun _ hB x hx ↦ by
      rw [Set.mem_singleton_iff.mp hB]; simpa using hx)
    (SubspaceLattice.mem_latOp_iff.mpr fun _ hB x hx ↦ by
      rw [Set.mem_singleton_iff.mp hB]; simpa using hx)
    (fun hle ↦ ?_) (fun hle ↦ ?_)
  · have hmem : e 0 ∈ Q := hle (Submodule.subset_span (Set.mem_singleton (e 0)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have horth := congrArg (fun v ↦ ⟪e 0, v⟫_ℂ) hc
    simp only [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at horth
    norm_num at horth
  · have hmem : e 1 ∈ P := hle (Submodule.subset_span (Set.mem_singleton (e 1)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have horth := congrArg (fun v ↦ ⟪e 1, v⟫_ℂ) hc
    simp only [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at horth
    norm_num at horth

/-- For `n = 0`, the empty operator sum `∑ i ∈ Finset.Icc 1 0, A ^ i` equals `0` and is not
unicellular on any Hilbert space with a `ℕ`-indexed orthonormal basis. -/
theorem not_isUnicellular_aeval_zero_sum_counterexample (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) :
    ¬ IsUnicellular (∑ i ∈ Finset.Icc 1 0, A ^ i) := by
  simpa using not_isUnicellular_zero e

/-- Operator-norm bound on `n`-th powers of a forward weighted shift from consecutive weight
products. -/
theorem norm_forwardWeightedShift_pow_le (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hprod : ∀ j : ℕ, weightProd w j (j + n) ≤ M) :
    ‖(forwardWeightedShift e w hw) ^ n‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  have hnorm_eq : ‖((forwardWeightedShift e w hw) ^ n) x‖ =
      ‖e.repr (((forwardWeightedShift e w hw) ^ n) x)‖ := (e.repr.norm_map _).symm
  rw [hnorm_eq]
  refine lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hM (norm_nonneg x)) fun s ↦ ?_
  have hrp : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [hrp, Real.mul_rpow hM (norm_nonneg x), mul_comm (M ^ (2 : ℝ))]
  let T := forwardWeightedShift e w hw
  have hterm : ∀ k ∈ s, ‖e.repr ((T ^ n) x) k‖ ^ (2 : ℝ) ≤
      if n ≤ k then M ^ (2 : ℝ) * ‖e.repr x (k - n)‖ ^ (2 : ℝ) else 0 := by
    intro k _
    rw [e.repr_apply_apply]
    split_ifs with hk
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk
      have hsub : k - n = j := by omega
      rw [hsub, hj, inner_basis_forwardWeightedShift_pow_add, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (weightProd_nonneg hw.nonneg j (j + n)), ← e.repr_apply_apply,
        Real.mul_rpow (weightProd_nonneg hw.nonneg j (j + n)) (norm_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.rpow_le_rpow_iff (weightProd_nonneg hw.nonneg j (j + n)) hM (by positivity)]
      exact hprod j
    · rw [inner_basis_forwardWeightedShift_pow_lt e hw (by omega), norm_zero]
      norm_num
  calc ∑ k ∈ s, ‖e.repr ((T ^ n) x) k‖ ^ (2 : ℝ)
      ≤ ∑ k ∈ s, (if n ≤ k then M ^ (2 : ℝ) * ‖e.repr x (k - n)‖ ^ (2 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ k ∈ s.filter (n ≤ ·), M ^ (2 : ℝ) * ‖e.repr x (k - n)‖ ^ (2 : ℝ) := by
        rw [Finset.sum_filter]
    _ = M ^ (2 : ℝ) * ∑ k ∈ s.filter (n ≤ ·), ‖e.repr x (k - n)‖ ^ (2 : ℝ) := by
        rw [Finset.mul_sum]
    _ = M ^ (2 : ℝ) * ∑ j ∈ (s.filter (n ≤ ·)).image (· - n), ‖e.repr x j‖ ^ (2 : ℝ) := by
        congr 1
        refine (Finset.sum_image (f := fun j ↦ ‖e.repr x j‖ ^ (2 : ℝ)) fun a ha b hb hab ↦ ?_).symm
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        omega
    _ ≤ M ^ (2 : ℝ) * ‖e.repr x‖ ^ (2 : ℝ) := by
        gcongr
        have h2 := lp.sum_rpow_le_norm_rpow (by simp : 0 < (2 : ℝ≥0∞).toReal) (e.repr x)
          ((s.filter (n ≤ ·)).image (· - n))
        simpa only [hrp] using h2
    _ = ‖x‖ ^ (2 : ℝ) * M ^ (2 : ℝ) := by rw [e.repr.norm_map, mul_comm]

end NonCompleteShifts

section CompleteShifts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For any quasinilpotent unicellular operator `A`, all four polynomial families
$A(I+A)^{m-1}$ ($m \ge 1$), $\sum_{i=1}^n A^i$ ($n \ge 1$), $\sum_{i=1}^n i^m A^i$ ($n \ge 1$),
and $A + A^2$ are unicellular. -/
theorem isUnicellular_aeval_special_polys {A : H →L[ℂ] H} (hAq : IsQuasinilpotent A)
    (hAu : IsUnicellular A) :
    (∀ m : ℕ, 1 ≤ m → IsUnicellular (A * (1 + A) ^ (m - 1))) ∧
    (∀ n : ℕ, 1 ≤ n → IsUnicellular (∑ i ∈ Finset.Icc 1 n, A ^ i)) ∧
    (∀ n m : ℕ, 1 ≤ n → IsUnicellular (∑ i ∈ Finset.Icc 1 n, ((i ^ m : ℕ) : ℂ) • A ^ i)) ∧
    IsUnicellular (A + A ^ 2) := by
  refine ⟨fun m _ ↦ ?_, fun n hn ↦ ?_, fun n m hn ↦ ?_, ?_⟩
  · let p : Polynomial ℂ := Polynomial.X * (1 + Polynomial.X) ^ (m - 1)
    have hderiv : p.derivative.eval 0 ≠ 0 := by
      simp [p, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.eval_add,
        Polynomial.eval_mul]
    simpa only [p, map_mul, map_pow, map_add, map_one, Polynomial.aeval_X] using
      isUnicellular_aeval_of_isQuasinilpotent hAq hAu hderiv
  · let p : Polynomial ℂ := ∑ i ∈ Finset.Icc 1 n, Polynomial.X ^ i
    have hderiv : p.derivative.eval 0 ≠ 0 := by
      rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
      have hev : ∀ i ∈ Finset.Icc 1 n,
          (Polynomial.derivative (Polynomial.X ^ i)).eval (0 : ℂ) = if i = 1 then 1 else 0 := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rcases eq_or_lt_of_le hi1 with rfl | hgt
        · simp
        · rw [ite_eq_right_iff.mpr fun h1 ↦ False.elim (hgt.ne' h1), Polynomial.derivative_X_pow]
          simp [Nat.sub_ne_zero_of_lt hgt]
      rw [Finset.sum_congr rfl hev, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))]
      exact one_ne_zero
    simpa only [p, map_sum, map_pow, Polynomial.aeval_X] using
      isUnicellular_aeval_of_isQuasinilpotent hAq hAu hderiv
  · let p : Polynomial ℂ :=
      ∑ i ∈ Finset.Icc 1 n, Polynomial.C ((i ^ m : ℕ) : ℂ) * Polynomial.X ^ i
    have hderiv : p.derivative.eval 0 ≠ 0 := by
      rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
      have hev : ∀ i ∈ Finset.Icc 1 n,
          (Polynomial.derivative (Polynomial.C ((i ^ m : ℕ) : ℂ) * Polynomial.X ^ i)).eval (0 : ℂ) =
            if i = 1 then 1 else 0 := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rcases eq_or_lt_of_le hi1 with rfl | hgt
        · simp
        · rw [ite_eq_right_iff.mpr fun h1 ↦ False.elim (hgt.ne' h1),
            Polynomial.derivative_C_mul_X_pow]
          simp [Nat.sub_ne_zero_of_lt hgt]
      rw [Finset.sum_congr rfl hev, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))]
      exact one_ne_zero
    have haeval : Polynomial.aeval A p = ∑ i ∈ Finset.Icc 1 n, ((i ^ m : ℕ) : ℂ) • A ^ i := by
      simp [p, Algebra.smul_def]
    simpa only [haeval] using isUnicellular_aeval_of_isQuasinilpotent hAq hAu hderiv
  · let p : Polynomial ℂ := Polynomial.X + Polynomial.X ^ 2
    have hderiv : p.derivative.eval 0 ≠ 0 := by simp [p]
    simpa only [p, map_add, map_pow, Polynomial.aeval_X] using
      isUnicellular_aeval_of_isQuasinilpotent hAq hAu hderiv

/-- Rational `m = 0` specialization of $f(z) = z (1 + z)^{m - 1}$: $z \mapsto z / (1 + z)$ is
holomorphic on `Metric.ball 0 1` with derivative `1` at `0`, so
`holomorphicEval A (Metric.ball 0 1) ...` is unicellular whenever `A` is quasinilpotent and
unicellular. -/
theorem isUnicellular_holomorphicEval_div_one_add {A : H →L[ℂ] H}
    (hAq : IsQuasinilpotent A) (hAu : IsUnicellular A) :
    let hU : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
    let hspec : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1 :=
      (isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp hAq).trans
        (Set.singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))
    let hf : DifferentiableOn ℂ (fun z : ℂ ↦ z / (1 + z)) (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_id.div ((differentiableOn_const 1).add differentiableOn_id)
        fun z hz h0 ↦ by
          have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
          have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
          rw [hz1, norm_neg, norm_one] at hz'
          exact lt_irrefl 1 hz'
    IsUnicellular (holomorphicEval A (Metric.ball (0 : ℂ) 1) hU hspec
      (fun z : ℂ ↦ z / (1 + z)) hf) := by
  intro hU hspec hf
  have hderiv : deriv (fun z : ℂ ↦ z / (1 + z)) 0 ≠ 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ z / (1 + z))
        ((1 * (1 + 0) - 0 * (0 + 1)) / (1 + 0) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℂ)).div ((hasDerivAt_const 0 (1 : ℂ)).add (hasDerivAt_id 0))
        (by norm_num)
    rw [hd.deriv]
    norm_num
  exact isUnicellular_holomorphicEval_of_isQuasinilpotent hAq hAu hU
    (Metric.mem_ball_self zero_lt_one) hf hderiv

/-- Spectral and derivative properties for the classical Volterra operator:
`MeasureTheory.volterraL2CLM ℂ` on $L^2[0, 1]$ is quasinilpotent with spectrum `{0}`, while for
`2 ≤ n` the polynomial $p(z) = z^n$ has `deriv p 0 = 0` (so the nonvanishing-derivative hypothesis
fails for $p$). -/
theorem isQuasinilpotent_volterra_and_deriv_pow_zero {n : ℕ} (hn : 2 ≤ n) :
    IsQuasinilpotent (MeasureTheory.volterraL2CLM ℂ) ∧
      spectrum ℂ (MeasureTheory.volterraL2CLM ℂ) = {0} ∧
      deriv (fun z : ℂ ↦ z ^ n) 0 = 0 := by
  refine ⟨MeasureTheory.isQuasinilpotent_volterraL2CLM ℂ,
    MeasureTheory.spectrum_volterraL2CLM ℂ, ?_⟩
  rw [show (fun z : ℂ ↦ z ^ n) = (fun z ↦ (Polynomial.X ^ n : Polynomial ℂ).eval z) by
    ext z; simp, Polynomial.deriv, Polynomial.derivative_X_pow]
  simp [Nat.sub_ne_zero_of_lt (by omega : 1 < n)]

private lemma adjoint_pow_eq (T : H →L[ℂ] H) (l : ℕ) : (T ^ l)† = T† ^ l := by
  induction l with
  | zero => simp only [pow_zero]; exact ContinuousLinearMap.adjoint_id
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ih,
      ← ContinuousLinearMap.mul_def, ← pow_succ']

/-- Non-unicellularity of powers `T ^ l` (`2 ≤ l`) for any forward weighted shift: via adjoint
duality `isUnicellular_adjoint_iff`, both `span {e 0}` and `span {e 1}` are incomparable
`(T ^ l)†`-invariant subspaces. -/
theorem not_isUnicellular_forwardWeightedShift_pow (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {l : ℕ} (hl : 2 ≤ l) :
    ¬ IsUnicellular ((forwardWeightedShift e w hw) ^ l) := by
  rw [← isUnicellular_adjoint_iff, adjoint_pow_eq]
  let P : ClosedSubmodule ℂ H :=
    ⟨Submodule.span ℂ {e 0}, (Submodule.span ℂ {e 0}).isClosed_of_finiteDimensional⟩
  let Q : ClosedSubmodule ℂ H :=
    ⟨Submodule.span ℂ {e 1}, (Submodule.span ℂ {e 1}).isClosed_of_finiteDimensional⟩
  refine not_isUnicellular_of_two_incomp (P := P) (Q := Q) ?_ ?_ ?_ ?_
  · rw [SubspaceLattice.mem_latOp_iff]
    intro B hB x hx
    rw [Set.mem_singleton_iff.mp hB]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, adjoint_forwardWeightedShift_pow_basis_of_lt e hw (by omega : 0 < l), smul_zero]
    exact P.toSubmodule.zero_mem
  · rw [SubspaceLattice.mem_latOp_iff]
    intro B hB x hx
    rw [Set.mem_singleton_iff.mp hB]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, adjoint_forwardWeightedShift_pow_basis_of_lt e hw (by omega : 1 < l), smul_zero]
    exact Q.toSubmodule.zero_mem
  · intro hle
    have hmem : e 0 ∈ Q := hle (Submodule.subset_span (Set.mem_singleton (e 0)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have horth := congrArg (fun v ↦ ⟪e 0, v⟫_ℂ) hc
    simp only [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at horth
    norm_num at horth
  · intro hle
    have hmem : e 1 ∈ P := hle (Submodule.subset_span (Set.mem_singleton (e 1)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have horth := congrArg (fun v ↦ ⟪e 1, v⟫_ℂ) hc
    simp only [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at horth
    norm_num at horth

end CompleteShifts

section NonCompleteQuasiShifts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every forward weighted shift with weights tending to `0` is quasinilpotent. -/
theorem isQuasinilpotent_forwardWeightedShift_of_tendsto_zero (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (htend : Tendsto w atTop (𝓝 0)) :
    IsQuasinilpotent (forwardWeightedShift e w hw) := by
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow, Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨B₀, _, hB₀⟩ := hw.exists_upperBound
  let B : ℝ := max B₀ 1
  have hB_ge1 : 1 ≤ B := le_max_right B₀ 1
  have hB_bound : ∀ i, w i ≤ B := fun i ↦ (hB₀ i).trans (le_max_left B₀ 1)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) ε' hε'_pos
  have hKw : ∀ i, K ≤ i → w i ≤ ε' := fun i hi ↦ by
    have hdist : dist (w i) 0 < ε' := hK i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (hw.pos i)] at hdist
    exact hdist.le
  let T := forwardWeightedShift e w hw
  have hpow_le : ∀ n : ℕ, ‖T ^ n‖ ≤ B ^ K * ε' ^ (n - K) := by
    intro n
    refine norm_forwardWeightedShift_pow_le e hw n (by positivity) fun j ↦ ?_
    let A := (Finset.Ico j (j + n)).filter (· < K)
    let C := (Finset.Ico j (j + n)).filter (K ≤ ·)
    have hsplit : Finset.Ico j (j + n) = A ∪ C := by
      ext i
      simp only [A, C, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases lt_or_ge i K with hik | hik
        · exact Or.inl ⟨hi, hik⟩
        · exact Or.inr ⟨hi, hik⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisj : Disjoint A C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_lt.mpr h2 h1
    have hA_card : A.card ≤ K := by
      refine (Finset.card_le_card fun i hi ↦ ?_).trans_eq (Finset.card_range K)
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hC_card : n - K ≤ C.card := by
      have hcard_eq : (Finset.Ico j (j + n)).card = A.card + C.card := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard_eq
      omega
    have hprodA : ∏ i ∈ A, w i ≤ B ^ K := by
      calc ∏ i ∈ A, w i ≤ ∏ _i ∈ A, B :=
            Finset.prod_le_prod₀ (fun i _ ↦ hw.nonneg i) fun i _ ↦ hB_bound i
        _ = B ^ A.card := Finset.prod_const B
        _ ≤ B ^ K := pow_le_pow_right₀ hB_ge1 hA_card
    have hprodC : ∏ i ∈ C, w i ≤ ε' ^ (n - K) := by
      calc ∏ i ∈ C, w i ≤ ∏ _i ∈ C, ε' :=
            Finset.prod_le_prod₀ (fun i _ ↦ hw.nonneg i) fun i hi ↦
              hKw i (Finset.mem_filter.mp hi).2
        _ = ε' ^ C.card := Finset.prod_const ε'
        _ ≤ ε' ^ (n - K) := pow_le_pow_of_le_one hε'_pos.le hε'_le1 hC_card
    rw [weightProd_def, hsplit, Finset.prod_union hdisj]
    exact mul_le_mul hprodA hprodC (Finset.prod_nonneg fun _ _ ↦ hw.nonneg _) (by positivity)
  have hrhs_tend : Tendsto (fun n : ℕ ↦ (B ^ K * ε' ^ (n - K)) ^ (n : ℝ)⁻¹) atTop (𝓝 ε') := by
    have hconst : Tendsto (fun n : ℕ ↦ (B ^ K) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (by positivity)).tendsto.comp hpow0
    have hexp : Tendsto (fun n : ℕ ↦ ((n - K : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      refine (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / (2 * ((K : ℝ) + 1)) by positivity)
      refine ⟨max N (K + 1), fun n hn ↦ ?_⟩
      have hnK : K + 1 ≤ n := (le_max_right N (K + 1)).trans hn
      have hnN : N ≤ n := (le_max_left N (K + 1)).trans hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((n - K : ℕ) : ℝ) = (n : ℝ) - K := Nat.cast_sub (by omega)
      rw [Real.dist_eq, hcast, sub_div, div_self hnpos.ne', sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (by positivity), div_lt_iff₀ hnpos]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) < δ / (2 * ((K : ℝ) + 1)) :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hnN)) hN
      have h2 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hlt : 1 / (2 * (n : ℝ)) < δ / (2 * ((K : ℝ) + 1)) := h2.trans_lt h1
      have hmul_lt : 1 / (2 * (n : ℝ)) * (2 * (n : ℝ) * ((K : ℝ) + 1)) <
          δ / (2 * ((K : ℝ) + 1)) * (2 * (n : ℝ) * ((K : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hlt (by positivity)
      have hlhs : 1 / (2 * (n : ℝ)) * (2 * (n : ℝ) * ((K : ℝ) + 1)) = (K : ℝ) + 1 := by
        field_simp
      have hrhs : δ / (2 * ((K : ℝ) + 1)) * (2 * (n : ℝ) * ((K : ℝ) + 1)) = δ * (n : ℝ) := by
        field_simp
      rw [hlhs, hrhs] at hmul_lt
      linarith
    have heps_tend : Tendsto (fun n : ℕ ↦ ε' ^ (((n - K : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 ε') := by
      simpa only [Function.comp_def, Real.rpow_one] using
        (Real.continuousAt_const_rpow hε'_pos.ne').tendsto.comp hexp
    have hmul := hconst.mul heps_tend
    rw [one_mul] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ε' (n - K),
      ← Real.rpow_mul hε'_pos.le, div_eq_mul_inv]
  have hev := hrhs_tend.eventually (Iio_mem_nhds hε'_lt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnorm_le : ‖T ^ n‖ ^ (n : ℝ)⁻¹ ≤ (B ^ K * ε' ^ (n - K)) ^ (n : ℝ)⁻¹ :=
    Real.rpow_le_rpow (norm_nonneg _) (hpow_le n) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hnorm_le.trans_lt (hN n ((le_max_left N 1).trans hn))

/-- Geometric weight sequence `w n = r ^ n` (`0 < r < 1`), generalizing Donoghue (`r = 1/2`) and
covering Joo's geometric weighted shift. -/
noncomputable def geomWeight (r : ℝ) : ℕ → ℝ := fun n ↦ r ^ n

lemma geomWeight_def (r : ℝ) : geomWeight r = fun n ↦ r ^ n := by rfl
@[simp] theorem geomWeight_apply (r : ℝ) (n : ℕ) : geomWeight r n = r ^ n := by rfl

/-- Recovering Donoghue's weight sequence `(1 / 2) ^ n` as `geomWeight (1 / 2)`. -/
theorem geomWeight_one_half : geomWeight (1 / 2) = donoghueWeight := by
  rw [geomWeight_def, donoghueWeight_def]

/-- Positive boundedness of geometric weights `r ^ n` for `0 < r ≤ 1`. -/
theorem isPosBoundedWeight_geomWeight {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsPosBoundedWeight (geomWeight r) := by
  rw [isPosBoundedWeight_iff]
  refine ⟨fun n ↦ pow_pos hr0 n, ⟨1, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact pow_le_one₀ hr0.le hr1

/-- Forward weighted shifts with geometric weights `r ^ n` (`0 < r < 1`) are quasinilpotent. -/
theorem isQuasinilpotent_forwardWeightedShift_geomWeight (e : HilbertBasis ℕ ℂ H) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    IsQuasinilpotent (forwardWeightedShift e (geomWeight r)
      (isPosBoundedWeight_geomWeight hr0 hr1.le)) :=
  isQuasinilpotent_forwardWeightedShift_of_tendsto_zero e
    (isPosBoundedWeight_geomWeight hr0 hr1.le) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)

/-- The Donoghue forward weighted shift with weights `(1 / 2) ^ n` is quasinilpotent. -/
theorem isQuasinilpotent_forwardWeightedShift_donoghueWeight (e : HilbertBasis ℕ ℂ H) :
    IsQuasinilpotent (forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight) :=
  isQuasinilpotent_forwardWeightedShift_of_tendsto_zero e isPosBoundedWeight_donoghueWeight
    (by
      rw [donoghueWeight_def]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end NonCompleteQuasiShifts

section JointShiftSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Geometric weight sequences `r ^ n` (`0 < r < 1`) satisfy `IsNikolskiiWeight`. -/
theorem isNikolskiiWeight_geomWeight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsNikolskiiWeight (geomWeight r) := by
  rw [isNikolskiiWeight_iff]
  refine ⟨fun n ↦ pow_pos hr0 n, fun m n hmn ↦ pow_le_pow_of_le_one hr0.le hr1.le hmn, ?_⟩
  have hgeom : Summable (fun n : ℕ ↦ (r ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
  refine hgeom.congr fun n ↦ ?_
  rw [geomWeight_apply, ← pow_mul, ← pow_mul, mul_comm 2 n]

/-- Every forward weighted shift with geometric weights `r ^ n` (`0 < r < 1`) is both
quasinilpotent and unicellular. -/
theorem isQuasinilpotent_and_isUnicellular_geomWeight (e : HilbertBasis ℕ ℂ H) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    IsQuasinilpotent (forwardWeightedShift e (geomWeight r)
      (isPosBoundedWeight_geomWeight hr0 hr1.le)) ∧
    IsUnicellular (forwardWeightedShift e (geomWeight r)
      (isPosBoundedWeight_geomWeight hr0 hr1.le)) :=
  ⟨isQuasinilpotent_forwardWeightedShift_geomWeight e hr0 hr1,
   isUnicellular_forwardWeightedShift_of_nikolskii e (isNikolskiiWeight_geomWeight hr0 hr1)⟩

/-- Joint intended-domain witness for polynomial families on geometric shifts `w_n = r^n`
(`0 < r < 1`, including Donoghue's shift `r = 1 / 2`): for every Hilbert basis
`e : HilbertBasis ℕ ℂ H` and `0 < r < 1`, the geometric forward weighted shift `T` is
quasinilpotent and unicellular and yields unicellular operators `T(I + T)^{m - 1}` (`1 ≤ m`),
`∑_{i=1}^n T^i` (`1 ≤ n`), `∑_{i=1}^n i^m T^i` (`1 ≤ n`), and `T + T^2`. -/
theorem isUnicellular_special_polys_geomWeight (e : HilbertBasis ℕ ℂ H) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    let T := forwardWeightedShift e (geomWeight r) (isPosBoundedWeight_geomWeight hr0 hr1.le)
    (∀ m : ℕ, 1 ≤ m → IsUnicellular (T * (1 + T) ^ (m - 1))) ∧
    (∀ n : ℕ, 1 ≤ n → IsUnicellular (∑ i ∈ Finset.Icc 1 n, T ^ i)) ∧
    (∀ n m : ℕ, 1 ≤ n → IsUnicellular (∑ i ∈ Finset.Icc 1 n, ((i ^ m : ℕ) : ℂ) • T ^ i)) ∧
    IsUnicellular (T + T ^ 2) := by
  intro T
  obtain ⟨hTq, hTu⟩ := isQuasinilpotent_and_isUnicellular_geomWeight e hr0 hr1
  exact isUnicellular_aeval_special_polys hTq hTu

/-- Concrete Donoghue-shift (`w_n = (1 / 2)^n`) witness for analytic preservation of
unicellularity: for every analytic `f` on an open neighborhood `U` of `0` with `deriv f 0 ≠ 0`,
`f(T)` is unicellular. -/
theorem isUnicellular_holomorphicEval_donoghueWeight (e : HilbertBasis ℕ ℂ H)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hderiv : deriv f 0 ≠ 0) :
    IsUnicellular (holomorphicEval
      (forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight) U hU
      ((isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp
        (isQuasinilpotent_forwardWeightedShift_donoghueWeight e)).trans
        (Set.singleton_subset_iff.mpr h0)) f hf) :=
  isUnicellular_holomorphicEval_of_isQuasinilpotent
    (isQuasinilpotent_forwardWeightedShift_donoghueWeight e) (isUnicellular_donoghueWeight e)
    hU h0 hf hderiv

end JointShiftSpecializations

end PolynomialsVolterraAndShifts

end Papers.arxiv_2205_00252
