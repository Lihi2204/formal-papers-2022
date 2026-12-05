module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Propagation of minima for nonlocal operators", arXiv:2208.08164 (v1),
   https://arxiv.org/abs/2208.08164v1, DOI: https://doi.org/10.1017/prm.2023.49. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08164.BoundaryCurvature
public import Papers.arxiv_2208_08164.SupersolConstructions

/-!
# Section 2 Remark Counterexample, Sharp Repair, and Unit-Ball Joint Witnesses

This module formalizes the Section 2 remark counterexample on the unbounded strip
`(-1, 1) \times \mathbb{R} \subset \mathbb{R}^2`, the sharp repaired statement under a
no-full-line hypothesis (and for bounded `\Omega`), and the intended-domain joint satisfiability
witnesses on the Euclidean unit ball `Metric.ball 0 1` for Birindelli, Galise, and Ishii
(`arXiv:2208.08164v1`). All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_08164.section2_remark_counterexample`,
  `Papers.arxiv_2208_08164.not_section2_remark`: counterexample and explicit refutation of
  the Section 2 remark after Theorem `\label{th1}` on the unbounded strip
  `\Omega = (-1, 1) \times \mathbb{R}` in `\mathbb{R}^2`.
* `Papers.arxiv_2208_08164.section2_remark_repaired`,
  `Papers.arxiv_2208_08164.section2_remark_repaired_of_isBounded`: sharp repaired Section 2
  remark excluding exterior-positive bounded lower semicontinuous supersolutions when `\Omega`
  contains no full affine line (and in particular when `\Omega` is bounded).
* `Papers.arxiv_2208_08164.satisfiesGeomEigen_unitBall`,
  `Papers.arxiv_2208_08164.unitBall_joint_witness`,
  `Papers.arxiv_2208_08164.unitBall_joint_witness_finThree`: concrete non-degenerate joint
  satisfiability witnesses on `Metric.ball 0 1` (`2 \le N`, `1 \le k \le N - 1`, `s \in (0, 1)`),
  including an unconditional `N = 3, k = 1, s = 1 / 2` instantiation.

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`):
  Section 2, unnumbered remark after Theorem `\label{th1}` (`lines 238–240`), and intended-domain
  joint instantiation across Sections 1–3.

## Formalization notes

* Section 2 remark (`main.tex`, `arXiv:2208.08164v1`, lines 238–240):
  the remark immediately following Theorem `\label{th1}` states that Theorem `\label{th1}` excludes
  bounded supersolutions `u \in LSC(\mathbb{R}^N)` of `\mathcal{I}^-_k u = 0` in `\Omega` with
  `\min_\Omega u = 0` and `u > 0` in `\mathbb{R}^N \setminus \Omega`. For general unbounded
  `\Omega`, an additional hypothesis is required: on the infinite strip
  `\Omega = (-1, 1) \times \mathbb{R} \subset \mathbb{R}^2`, the indicator of `\{x : x_0 \ne 0\}`
  satisfies all stated conditions (`section2_remark_counterexample`, `not_section2_remark`).
  Requiring `\Omega` to contain no full affine line (and in particular assuming `\Omega` is bounded)
  restores the conclusion for `1 \le k \le N` (`section2_remark_repaired`,
  `section2_remark_repaired_of_isBounded`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open MeasureTheory Metric Set
open scoped Convex InnerProductSpace Topology

section Section2Remark

/-- Section 2 remark counterexample (`main.tex`,
`arXiv:2208.08164v1`): on the unbounded strip `\Omega = (-1, 1) \times \mathbb{R} \subset
\mathbb{R}^2`, the indicator of `U = \{x : x_0 \ne 0\}` is a bounded, nonnegative, lower
semicontinuous viscosity supersolution of `\mathcal{I}^-_1 u \le 0` in `\Omega` with
`\min_\Omega u = 0` and `u > 0` everywhere on `\mathbb{R}^2 \setminus \Omega`. -/
theorem section2_remark_counterexample {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < 1}
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≠ 0}
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := U.indicator (fun _ ↦ 1)
    IsOpen Ω ∧ IsOpen U ∧ U.Nonempty ∧ LowerSemicontinuous u ∧
      Bornology.IsBounded (Set.range u) ∧ (∀ x, 0 ≤ u x) ∧
      IsTruncLaplViscositySupersol s 1 Ω u ∧ IsLeast (u '' Ω) 0 ∧ (∀ x ∉ Ω, 0 < u x) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < 1}
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≠ 0}
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := U.indicator (fun _ ↦ 1)
  have hΩ_open : IsOpen Ω := isOpen_lt (by fun_prop) continuous_const
  have hU_open : IsOpen U := isOpen_ne.preimage (by fun_prop)
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 ![1, 0], by simp [U]⟩
  have hu_lsc : LowerSemicontinuous u := hU_open.lowerSemicontinuous_indicator zero_le_one
  have hu_abs : ∀ x, |u x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ U <;> simp [u, hx]
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨x, rfl⟩; simpa using hu_abs x⟩
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hu_le1 : ∀ x, u x ≤ 1 := fun x ↦ by by_cases hx : x ∈ U <;> simp [u, hx]
  have h_sup : IsTruncLaplViscositySupersol s 1 Ω u := by
    rw [isTruncLaplViscositySupersol_iff]
    intro x₀ hx₀Ω δ hδ φ hφ hφ_eq hφ_le
    obtain ⟨M, _, _, hM⟩ := integrableOn_dirFracIntegrand_testSplice_and_bound hs
      (measurable_const.indicator hU_open.measurableSet) hu_abs hδ hφ
    have htest_le : ∀ y, testSplice u φ x₀ δ y ≤ u y := fun y ↦ by
      by_cases hy : y ∈ Metric.ball x₀ δ
      · rw [testSplice_of_mem hy]; exact hφ_le y hy
      · rw [testSplice_of_notMem hy]
    by_cases hx₀U : x₀ ∈ U
    · let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
      have hξ : Orthonormal ℝ ξ :=
        EuclideanSpace.orthonormal_single.comp (fun _ ↦ 0) (fun i j _ ↦ Subsingleton.elim i j)
      refine fracTruncLaplacian_le_zero_of_exists (fun η hη ↦ hM η hη.le) hξ ?_
      rw [Fin.sum_univ_one]
      refine dirFracOp_le_zero_of_nonpos hs fun τ _ ↦ ?_
      rw [testSplice_self hδ, hφ_eq]; dsimp only [u]; rw [Set.indicator_of_mem hx₀U]
      linarith [(htest_le (x₀ + τ • ξ 0)).trans (hu_le1 _),
        (htest_le (x₀ - τ • ξ 0)).trans (hu_le1 _)]
    · let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 1 1
      have hξ : Orthonormal ℝ ξ :=
        EuclideanSpace.orthonormal_single.comp (fun _ ↦ 1) (fun i j _ ↦ Subsingleton.elim i j)
      refine fracTruncLaplacian_le_zero_of_exists (fun η hη ↦ hM η hη.le) hξ ?_
      rw [Fin.sum_univ_one]
      refine dirFracOp_le_zero_of_nonpos hs fun τ _ ↦ ?_
      have hx₀0 : x₀ 0 = 0 := not_not.mp hx₀U
      have hp0 : x₀ + τ • ξ 0 ∉ U := by simp [U, ξ, hx₀0]
      have hm0 : x₀ - τ • ξ 0 ∉ U := by simp [U, ξ, hx₀0]
      rw [testSplice_self hδ, hφ_eq]; dsimp only [u]; rw [Set.indicator_of_notMem hx₀U]
      linarith [(htest_le (x₀ + τ • ξ 0)).trans (le_of_eq (Set.indicator_of_notMem hp0 _)),
        (htest_le (x₀ - τ • ξ 0)).trans (le_of_eq (Set.indicator_of_notMem hm0 _))]
  have hmin : IsLeast (u '' Ω) 0 :=
    ⟨⟨0, by simp [Ω], by simp [u, U]⟩, by rintro _ ⟨x, _, rfl⟩; exact hu_nn x⟩
  have hout : ∀ x ∉ Ω, 0 < u x := fun x hx ↦ by
    have hx1 : 1 ≤ |x 0| := by simpa [Ω] using hx
    have hxU : x ∈ U := fun h0 ↦ by simp [h0] at hx1; norm_num at hx1
    simp [u, hxU]
  exact ⟨hΩ_open, hU_open, hU_ne, hu_lsc, hu_bdd, hu_nn, h_sup, hmin, hout⟩

/-- Explicit unconditional refutation of the literal universal statement in the Section 2 remark
(`main.tex`, `arXiv:2208.08164v1`, lines 238–240) under all standing
and local hypotheses, for every `s ∈ (0, 1)`. -/
theorem not_section2_remark {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ¬ (∀ (N k : ℕ), 1 ≤ k → k ≤ N →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin N))), IsOpen Ω → Ω.Nonempty →
      ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ),
        LowerSemicontinuous u → Bornology.IsBounded (Set.range u) →
        (∀ x, 0 ≤ u x) → IsTruncLaplViscositySupersol s k Ω u →
        IsLeast (u '' Ω) 0 → IsOpen {x | 0 < u x} → {x | 0 < u x}.Nonempty →
        ¬ ∀ x ∉ Ω, 0 < u x) := by
  intro hall
  obtain ⟨hΩ, hU, hUne, hlsc, hbdd, hnn, hsup, hmin, hout⟩ := section2_remark_counterexample hs
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < 1}
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≠ 0}
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := U.indicator (fun _ ↦ 1)
  have hpos_eq : {x | 0 < u x} = U := by
    ext x
    by_cases hx : x ∈ U <;> simp [u, hx]
  exact hall 2 1 le_rfl (by omega) Ω hΩ ⟨0, by simp [Ω]⟩ u
    hlsc hbdd hnn hsup hmin (by rw [hpos_eq]; exact hU) (by rw [hpos_eq]; exact hUne) hout

/-- Sharp repaired Section 2 remark: if `\Omega \subseteq \mathbb{R}^N` contains no full affine
line and `1 \le k \le N`, then no bounded lower semicontinuous viscosity supersolution of
`\mathcal{I}^-_k u \le 0` in `\Omega` can satisfy both `\min_\Omega u = 0` and `u > 0` outside
`\Omega`. -/
theorem section2_remark_repaired {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_noline : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 → ∃ τ : ℝ, x + τ • ξ ∉ Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_sub : IsTruncLaplViscositySupersol s k Ω u)
    (hmin : IsLeast (u '' Ω) 0) :
    ¬ ∀ x ∉ Ω, 0 < u x := by
  intro hout
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact hmin.2 ⟨x, hx, rfl⟩
    · exact (hout x hx).le
  have hG := geomTrunc_positivitySet_of_supersol hs hkN hu_lsc hu_bdd hu_nn hu_sub hmin
  rw [satisfiesGeomTrunc_iff] at hG
  obtain ⟨x₀, hx₀Ω, hx₀U⟩ := hG.1
  obtain ⟨ξ, hξ_orth, hξ_disj⟩ := hG.2 x₀ ⟨hx₀Ω, hx₀U⟩
  let i₀ : Fin k := ⟨0, hk1⟩
  obtain ⟨τ, hτ_notΩ⟩ := hΩ_noline x₀ hx₀Ω (ξ i₀) (hξ_orth.norm_eq_one i₀)
  exact hξ_disj i₀ τ (hout _ hτ_notΩ)

/-- Bounded-domain corollary of `section2_remark_repaired`: for bounded `\Omega \subseteq
\mathbb{R}^N` and `1 \le k \le N`, no bounded lower semicontinuous viscosity supersolution of
`\mathcal{I}^-_k u \le 0` in `\Omega` can satisfy both `\min_\Omega u = 0` and `u > 0` outside
`\Omega`. -/
theorem section2_remark_repaired_of_isBounded {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuous u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_sub : IsTruncLaplViscositySupersol s k Ω u) (hmin : IsLeast (u '' Ω) 0) :
    ¬ ∀ x ∉ Ω, 0 < u x := by
  refine section2_remark_repaired hs hk1 hkN (fun x _ ξ hξ ↦ ?_) hu_lsc hu_bdd hu_sub hmin
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
  let τ : ℝ := max R 0 + ‖x‖ + 1
  refine ⟨τ, fun hmem ↦ ?_⟩
  have hnorm_le : ‖x + τ • ξ‖ ≤ R := hR _ hmem
  have htri : ‖τ • ξ‖ - ‖x‖ ≤ ‖x + τ • ξ‖ := by
    have h := norm_sub_le (x + τ • ξ) x; rw [add_sub_cancel_left] at h; linarith
  have hτ_norm : ‖τ • ξ‖ = τ := by
    rw [norm_smul, Real.norm_of_nonneg (by dsimp [τ]; positivity), hξ, mul_one]
  linarith [le_max_left R 0]

end Section2Remark

section JointSatisfiabilityWitnesses

/-- The open unit ball in `\mathbb{R}^N` (`2 \le N`) satisfies
`\mathcal{G}_{\mathbb{R}^N, B_1, k}` for every `k \le N - 1`. -/
theorem satisfiesGeomEigen_unitBall {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hkN : k ≤ N - 1) :
    SatisfiesGeomEigen k Set.univ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [satisfiesGeomEigen_iff]
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, lt_of_lt_of_le (by decide) hN⟩ 1
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one
      ⟨0, lt_of_lt_of_le (by decide) hN⟩
  have he₀_not : e₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    simp [Metric.mem_ball, he₀]
  refine ⟨⟨e₀, Set.mem_univ _, he₀_not⟩, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (Submodule.span ℝ {x})ᗮ
  have hsum := (Submodule.span ℝ {x}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx0, finrank_euclideanSpace_fin] at hsum
  have hT_dim : Module.finrank ℝ T = N - 1 := by dsimp [T]; omega
  let b := (stdOrthonormalBasis ℝ T).reindex (finCongr hT_dim)
  let ξ : Fin k → EuclideanSpace ℝ (Fin N) := fun i ↦ (b ⟨i.1, lt_of_lt_of_le i.2 hkN⟩ : _)
  have hξ_orth : Orthonormal ℝ ξ :=
    (b.orthonormal.comp (Fin.castLE hkN)
      (fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))).comp_linearIsometry
      T.subtypeₗᵢ
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range ξ)
  have hV_dim : Module.finrank ℝ V = k := by
    rw [finrank_span_eq_card hξ_orth.linearIndependent, Fintype.card_fin]
  have hV_le : V ≤ T := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (b _).2)
  refine ⟨V, hV_dim, fun v hv hmem ↦ ?_⟩
  have hxv : ⟪x, v⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hV_le hv)
  rw [Metric.mem_ball, dist_zero_right] at hmem
  have hsq : ‖x + v‖ ^ 2 < 1 ^ 2 := by nlinarith [norm_nonneg (x + v)]
  rw [norm_add_sq_real, hxv, mul_zero, add_zero] at hsq
  have : 1 ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
  have : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  linarith

/-- Intended-domain joint satisfiability witness on `Metric.ball 0 1` (`2 \le N`, `1 \le k \le
N - 1`, `s \in (0, 1)`), simultaneously instantiating the indicator and Lipschitz supersolution
constructions (`\mathcal{I}^-_k` and `\mathcal{I}_k`), `C²` boundary regularity and sharp
principal-curvature bounds, and convexity of the positivity component. -/
theorem unitBall_joint_witness {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let U : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    let Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 2
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ min (Metric.infDist x Uᶜ) 1
    LipschitzWith 1 u ∧ Bornology.IsBounded (Set.range u) ∧ (∀ x, 0 ≤ u x) ∧
      IsLeast (Set.range u) 0 ∧ IsLeast (u '' Ω) 0 ∧ {x | 0 < u x} = U ∧
      IsTruncLaplViscositySupersol s k Set.univ u ∧ IsTruncLaplViscositySupersol s k Ω u ∧
      IsFracEigenViscositySupersol s k Set.univ u ∧ IsFracEigenViscositySupersol s k Ω u ∧
      IsFracEigenViscositySupersol s (N - 1) Set.univ u ∧
      EuclideanGeometry.HasSmoothBoundaryAt 2 U e₀ ∧ IsC2EpigraphAt U e₀ ∧
      (∃ h : IsC2EpigraphAt {x | 0 < u x} e₀,
        (0 ≤ ∑ i : Fin k, principalCurvature h ⟨(N - 1) - (i.1 + 1), by omega⟩ ∧
          ∑ i : Fin k, principalCurvature h ⟨(N - 1) - (i.1 + 1), by omega⟩ = k) ∧
        (0 ≤ principalCurvature h ⟨N - 1 - k, by omega⟩ ∧
          principalCurvature h ⟨N - 1 - k, by omega⟩ = 1)) ∧
      Convex ℝ (connectedComponentIn {x | 0 < u x} 0) ∧
      (∃ u₂ : EuclideanSpace ℝ (Fin N) → ℝ,
        LowerSemicontinuous u₂ ∧ Bornology.IsBounded (Set.range u₂) ∧ (∀ x, 0 ≤ u₂ x) ∧
        IsTruncLaplViscositySupersol s k Ω u₂ ∧ IsLeast (u₂ '' Ω) 0 ∧ {x | 0 < u₂ x} = U) ∧
      (∃ u₃ : EuclideanSpace ℝ (Fin N) → ℝ,
        (∃ L : NNReal, LipschitzWith L u₃) ∧ Bornology.IsBounded (Set.range u₃) ∧
        (∀ x, 0 ≤ u₃ x) ∧ IsTruncLaplViscositySupersol s k Set.univ u₃ ∧ {x | 0 < u₃ x} = U) ∧
      (∃ u₆ : EuclideanSpace ℝ (Fin N) → ℝ,
        LowerSemicontinuous u₆ ∧ Bornology.IsBounded (Set.range u₆) ∧ (∀ x, 0 ≤ u₆ x) ∧
        IsFracEigenViscositySupersol s k Ω u₆ ∧ IsLeast (u₆ '' Ω) 0 ∧ {x | 0 < u₆ x} = U) ∧
      (∃ u₇ : EuclideanSpace ℝ (Fin N) → ℝ,
        (∃ L : NNReal, LipschitzWith L u₇) ∧ Bornology.IsBounded (Set.range u₇) ∧
        (∀ x, 0 ≤ u₇ x) ∧ IsFracEigenViscositySupersol s k Set.univ u₇ ∧
        {x | 0 < u₇ x} = U) := by
  let U : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  let Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 2
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ min (Metric.infDist x Uᶜ) 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one ⟨0, by omega⟩
  have he₀_notU : e₀ ∉ U := by simp [U, Metric.mem_ball, he₀_norm]
  have he₀_Ω : e₀ ∈ Ω := by simp [Ω, Metric.mem_ball, he₀_norm]
  have hGE_univ : SatisfiesGeomEigen k Set.univ U := satisfiesGeomEigen_unitBall hN hkN
  have hGT_univ : SatisfiesGeomTrunc k Set.univ U := hGE_univ.satisfiesGeomTrunc
  have hGE_Ω : SatisfiesGeomEigen k Ω U := by
    rw [satisfiesGeomEigen_iff]
    exact ⟨⟨e₀, he₀_Ω, he₀_notU⟩, fun x hx ↦ (satisfiesGeomEigen_iff _ _ _).mp hGE_univ |>.2 x
      ⟨Set.mem_univ _, hx.2⟩⟩
  have hGT_Ω : SatisfiesGeomTrunc k Ω U := hGE_Ω.satisfiesGeomTrunc
  obtain ⟨hu_lip, hu_bdd, hu_nn, hu_pos, hu_trunc_univ⟩ :=
    truncDist_isTruncLaplSupersol hs (by omega : k ≤ N) hU_open hGT_univ
  have hu_eigen_univ : IsFracEigenViscositySupersol s k Set.univ u :=
    truncDist_isFracEigenSupersol hs hk1 (by omega : k ≤ N) hU_open hGE_univ
  have hu_eigen_N1 : IsFracEigenViscositySupersol s (N - 1) Set.univ u :=
    truncDist_isFracEigenSupersol hs (by omega : 1 ≤ N - 1) (Nat.sub_le N 1) hU_open
      (satisfiesGeomEigen_unitBall hN le_rfl)
  have hu_trunc_Ω : IsTruncLaplViscositySupersol s k Ω u := by
    rw [isTruncLaplViscositySupersol_iff] at hu_trunc_univ ⊢
    exact fun x₀ _ ↦ hu_trunc_univ x₀ (Set.mem_univ _)
  have hu_eigen_Ω : IsFracEigenViscositySupersol s k Ω u := by
    rw [isFracEigenViscositySupersol_iff] at hu_eigen_univ ⊢
    exact fun x₀ _ ↦ hu_eigen_univ x₀ (Set.mem_univ _)
  have hue₀ : u e₀ = 0 := by
    simp [u, Metric.infDist_zero_of_mem (show e₀ ∈ Uᶜ from he₀_notU)]
  have hmin_univ : IsLeast (Set.range u) 0 := ⟨⟨e₀, hue₀⟩, fun _ ⟨x, hx⟩ ↦ hx ▸ hu_nn x⟩
  have hmin_Ω : IsLeast (u '' Ω) 0 := ⟨⟨e₀, he₀_Ω, hue₀⟩, fun _ ⟨x, _, hx⟩ ↦ hx ▸ hu_nn x⟩
  have hu_lsc : LowerSemicontinuous u := hu_lip.continuous.lowerSemicontinuous
  have hsm_U : EuclideanGeometry.HasSmoothBoundaryAt 2 U e₀ :=
    hasSmoothBoundaryAt_unitBall he₀_norm
  have hsm_pos : EuclideanGeometry.HasSmoothBoundaryAt 2 {x | 0 < u x} e₀ := hu_pos ▸ hsm_U
  have hC2_U : IsC2EpigraphAt U e₀ := isC2EpigraphAt_unitBall he₀_norm
  have hC2_pos : IsC2EpigraphAt {x | 0 < u x} e₀ :=
    isC2EpigraphAt_of_hasSmoothBoundaryAt (hu_lsc.isOpen_preimage 0) hsm_pos
  have hcurv_eq : ∀ j : Fin (N - 1), principalCurvature hC2_pos j = 1 := fun j ↦ by
    have hpc : ∀ (S : Set (EuclideanSpace ℝ (Fin N))) (hS : S = U) (h : IsC2EpigraphAt S e₀),
        principalCurvature h j = 1 := fun S hS h ↦ by
      subst hS; exact principalCurvature_unitBall he₀_norm h j
    exact hpc {x | 0 < u x} hu_pos hC2_pos
  have hsum_eq : ∑ i : Fin k, principalCurvature hC2_pos ⟨(N - 1) - (i.1 + 1), by omega⟩ = k := by
    simp [hcurv_eq]
  have hconv_comp : Convex ℝ (connectedComponentIn {x | 0 < u x} 0) := by
    rw [hu_pos,
      (convex_ball (0 : EuclideanSpace ℝ (Fin N)) 1).isPreconnected.connectedComponentIn
        (Metric.mem_ball_self zero_lt_one)]
    exact convex_ball 0 1
  exact ⟨hu_lip, hu_bdd, hu_nn, hmin_univ, hmin_Ω, hu_pos, hu_trunc_univ, hu_trunc_Ω,
    hu_eigen_univ, hu_eigen_Ω, hu_eigen_N1, hsm_U, hC2_U,
    ⟨hC2_pos,
      ⟨sum_top_principalCurvatures_nonneg_of_supersol hs hkN hu_lsc hu_bdd hu_nn hu_trunc_Ω he₀_Ω
        hsm_pos, hsum_eq⟩,
      ⟨kth_principalCurvature_nonneg_of_supersol hs hk1 hkN hu_lsc hu_bdd hu_nn hu_eigen_Ω he₀_Ω
        hsm_pos, hcurv_eq _⟩⟩,
    hconv_comp,
    exists_lsc_supersol_of_geomTrunc hs (by omega : k ≤ N) hU_open hGT_Ω,
    exists_lipschitz_supersol_of_geomTrunc hs hU_open hU_bdd hGT_univ,
    exists_lsc_supersol_of_geomEigen hs hk1 (by omega : k ≤ N) hU_open hGE_Ω,
    exists_lipschitz_supersol_of_geomEigen hs hk1 (by omega : k ≤ N) hU_open hGE_univ⟩

/-- Unconditional concrete joint witness on the Euclidean unit ball in `\mathbb{R}^3` (`N = 3`,
`k = 1`, `s = 1 / 2`) with zero input hypotheses, demonstrating non-vacuity of all operator,
geometric, boundary curvature, and convexity hypotheses simultaneously. -/
theorem unitBall_joint_witness_finThree :
    let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ min (Metric.infDist x Uᶜ) 1
    LipschitzWith 1 u ∧ Bornology.IsBounded (Set.range u) ∧ (∀ x, 0 ≤ u x) ∧
      IsLeast (Set.range u) 0 ∧ IsLeast (u '' Ω) 0 ∧ {x | 0 < u x} = U ∧
      IsTruncLaplViscositySupersol (1 / 2) 1 Set.univ u ∧
      IsTruncLaplViscositySupersol (1 / 2) 1 Ω u ∧
      IsFracEigenViscositySupersol (1 / 2) 1 Set.univ u ∧
      IsFracEigenViscositySupersol (1 / 2) 1 Ω u ∧
      IsFracEigenViscositySupersol (1 / 2) 2 Set.univ u ∧
      EuclideanGeometry.HasSmoothBoundaryAt 2 U e₀ ∧ IsC2EpigraphAt U e₀ ∧
      (∃ h : IsC2EpigraphAt {x | 0 < u x} e₀,
        (0 ≤ ∑ i : Fin 1, principalCurvature h ⟨2 - (i.1 + 1), by omega⟩ ∧
          ∑ i : Fin 1, principalCurvature h ⟨2 - (i.1 + 1), by omega⟩ = 1) ∧
        (0 ≤ principalCurvature h ⟨1, by omega⟩ ∧
          principalCurvature h ⟨1, by omega⟩ = 1)) ∧
      Convex ℝ (connectedComponentIn {x | 0 < u x} 0) := by
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ⟨h, hc1, hc2⟩, h15, _⟩ :=
    unitBall_joint_witness (N := 3) (by omega) (k := 1) le_rfl (by omega) hs
  have hc1' :
      0 ≤ ∑ i : Fin 1, principalCurvature h ⟨2 - (i.1 + 1), by omega⟩ ∧
        ∑ i : Fin 1, principalCurvature h ⟨2 - (i.1 + 1), by omega⟩ = 1 := by
    simpa using hc1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ⟨h, hc1', hc2⟩, h15⟩

end JointSatisfiabilityWitnesses

end Papers.arxiv_2208_08164

end
