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

public import Papers.arxiv_2208_08164.GeometricConditions

/-!
# Viscosity Supersolution Constructions from Geometric Positivity Conditions

This module constructs explicit nonlocal viscosity supersolutions with prescribed positivity set `U`
under the geometric conditions `G_{Ω, U, k}` (`SatisfiesGeomTrunc`) and `\mathcal{G}_{Ω, U, k}`
(`SatisfiesGeomEigen`). Specifically, it proves the indicator-function constructions for
$\mathcal{I}^-_k$ and $\mathcal{I}_k$, the remark that the indicator of the positivity set of any
bounded nonnegative lower semicontinuous viscosity supersolution of $\mathcal{I}^-_k u \le 0$ is
again a viscosity supersolution, the distance-to-complement construction `Metric.infDist · Uᶜ` for
bounded open sets (and for general open sets when $s \in (1/2, 1)$), and the truncated-distance
construction `min (Metric.infDist · Uᶜ) 1` for general open sets across all $s \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2208_08164.exists_lsc_supersol_of_geomTrunc`: existence of a bounded nonnegative
  lower semicontinuous viscosity supersolution of $\mathcal{I}^-_k u \le 0$ in $\Omega$ attaining
  `0` on $\Omega$ with positivity set $U$ under $G_{\Omega, U, k}$.
* `Papers.arxiv_2208_08164.indicator_positivitySet_isTruncLaplSupersol`: the characteristic
  function of the positivity set of a bounded nonnegative lower semicontinuous viscosity
  supersolution of $\mathcal{I}^-_k u \le 0$ in $\Omega$ is itself a viscosity supersolution.
* `Papers.arxiv_2208_08164.infDist_isTruncLaplSupersol_of_isBounded`,
  `Papers.arxiv_2208_08164.exists_lipschitz_supersol_of_geomTrunc`: Lipschitz bounded nonnegative
  entire viscosity supersolution `Metric.infDist · Uᶜ` of $\mathcal{I}^-_k u \le 0$ for bounded
  open $U$ satisfying $G_{\mathbb{R}^N, U, k}$.
* `Papers.arxiv_2208_08164.infDist_isTruncLaplSupersol_of_half_lt`,
  `Papers.arxiv_2208_08164.truncDist_isTruncLaplSupersol`: entire Lipschitz supersolutions for
  general (possibly unbounded) open $U$ satisfying $G_{\mathbb{R}^N, U, k}$, via
  `Metric.infDist · Uᶜ` when $s \in (1/2, 1)$ and via `min (Metric.infDist · Uᶜ) 1` for all
  $s \in (0, 1)$.
* `Papers.arxiv_2208_08164.exists_lsc_supersol_of_geomEigen`: existence of a bounded nonnegative
  lower semicontinuous viscosity supersolution of $\mathcal{I}_k u \le 0$ in $\Omega$ attaining
  `0` on $\Omega$ with positivity set $U$ under $\mathcal{G}_{\Omega, U, k}$.
* `Papers.arxiv_2208_08164.truncDist_isFracEigenSupersol`,
  `Papers.arxiv_2208_08164.exists_lipschitz_supersol_of_geomEigen`: entire bounded nonnegative
  Lipschitz viscosity supersolution `min (Metric.infDist · Uᶜ) 1` of $\mathcal{I}_k u \le 0$ for
  general open $U$ satisfying $\mathcal{G}_{\mathbb{R}^N, U, k}$.

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`):
  Section 2, Theorem `\label{th2}` (`exists_lsc_supersol_of_geomTrunc`),
  Remark after Theorem `\label{th2}` (`indicator_positivitySet_isTruncLaplSupersol`),
  Theorem `\label{th3}` (`infDist_isTruncLaplSupersol_of_isBounded`,
  `exists_lipschitz_supersol_of_geomTrunc`),
  Remark `\label{rmk2}` (`infDist_isTruncLaplSupersol_of_half_lt`, `truncDist_isTruncLaplSupersol`),
  and Section 3, Theorem `\label{th6}` (`exists_lsc_supersol_of_geomEigen`) and
  Theorem `\label{th7}` (`truncDist_isFracEigenSupersol`, `exists_lipschitz_supersol_of_geomEigen`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open MeasureTheory Metric Set
open scoped InnerProductSpace

section ConstructionHelpers

variable {N : ℕ}

private lemma exists_orthonormal_fin (k : ℕ) (hk : k ≤ N) :
    ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N), Orthonormal ℝ ξ := by
  let ξ : Fin k → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ)
  refine ⟨ξ, orthonormal_iff_ite.mpr fun i j ↦ ?_⟩
  simp only [ξ, EuclideanSpace.inner_single_left, PiLp.ofLp_single]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Fin.castLE hk j ≠ Fin.castLE hk i := fun h ↦
      hij (Fin.ext (by simpa using (congrArg Fin.val h).symm))
    simp [hij]

private lemma exists_submodule_finrank_eq (k : ℕ) (hk : k ≤ N) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)), Module.finrank ℝ V = k := by
  obtain ⟨ξ, hξ⟩ := exists_orthonormal_fin (N := N) k hk
  refine ⟨Submodule.span ℝ (Set.range ξ), ?_⟩
  rw [finrank_span_eq_card hξ.linearIndependent, Fintype.card_fin]

private lemma testSplice_le_self {u φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ}
    (hφ_le : ∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x) (x : EuclideanSpace ℝ (Fin N)) :
    testSplice u φ x₀ δ x ≤ u x := by
  by_cases hx : x ∈ Metric.ball x₀ δ
  · rw [testSplice_of_mem hx]; exact hφ_le x hx
  · rw [testSplice_of_notMem hx]

private lemma dirFracOp_testSplice_le_zero_of_le_at {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ)
    (hφ_eq : φ x₀ = u x₀) (hφ_le : ∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x)
    {ξ : EuclideanSpace ℝ (Fin N)}
    (hle : ∀ τ : ℝ, 0 < τ → u (x₀ + τ • ξ) ≤ u x₀ ∧ u (x₀ - τ • ξ) ≤ u x₀) :
    dirFracOp s ξ (testSplice u φ x₀ δ) x₀ ≤ 0 := by
  refine dirFracOp_le_zero_of_nonpos hs fun τ hτ ↦ ?_
  rw [testSplice_self hδ, hφ_eq]
  have h1 := (testSplice_le_self hφ_le (x₀ + τ • ξ)).trans (hle τ hτ).1
  have h2 := (testSplice_le_self hφ_le (x₀ - τ • ξ)).trans (hle τ hτ).2
  linarith

private lemma dirFracOp_testSplice_bound_of_bdd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_meas : Measurable u)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ)) :
    ∃ M : ℝ, ∀ η : EuclideanSpace ℝ (Fin N), ‖η‖ ≤ 1 →
      |dirFracOp s η (testSplice u φ x₀ δ) x₀| ≤ M := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  have hu_abs : ∀ x, |u x| ≤ B := fun x ↦
    Real.norm_eq_abs (u x) ▸ hB (u x) (Set.mem_range_self x)
  obtain ⟨M, _, _, hM⟩ :=
    integrableOn_dirFracIntegrand_testSplice_and_bound hs hu_meas hu_abs hδ hφ
  exact ⟨M, hM⟩

private lemma fracTruncLaplacian_testSplice_le_zero_of_frame {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ}
    (hδ : 0 < δ) (hφ_eq : φ x₀ = u x₀) (hφ_le : ∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x)
    {M : ℝ} (hM : ∀ η : EuclideanSpace ℝ (Fin N), ‖η‖ ≤ 1 →
      |dirFracOp s η (testSplice u φ x₀ δ) x₀| ≤ M)
    {ξ : Fin k → EuclideanSpace ℝ (Fin N)} (hξ : Orthonormal ℝ ξ)
    (hle : ∀ i : Fin k, ∀ τ : ℝ, 0 < τ → u (x₀ + τ • ξ i) ≤ u x₀ ∧ u (x₀ - τ • ξ i) ≤ u x₀) :
    fracTruncLaplacian s k (testSplice u φ x₀ δ) x₀ ≤ 0 := by
  refine fracTruncLaplacian_le_zero_of_exists (fun η hη ↦ hM η hη.le) hξ ?_
  exact Finset.sum_nonpos fun i _ ↦
    dirFracOp_testSplice_le_zero_of_le_at hs hδ hφ_eq hφ_le (hle i)

private lemma fracEigenOp_testSplice_le_zero_of_submodule {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {δ : ℝ} (hδ : 0 < δ) (hφ_eq : φ x₀ = u x₀) (hφ_le : ∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x)
    {M : ℝ} (hM : ∀ η : EuclideanSpace ℝ (Fin N), ‖η‖ ≤ 1 →
      |dirFracOp s η (testSplice u φ x₀ δ) x₀| ≤ M)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hV : Module.finrank ℝ V = k)
    (hle : ∀ η ∈ V, ∀ τ : ℝ, 0 < τ → u (x₀ + τ • η) ≤ u x₀ ∧ u (x₀ - τ • η) ≤ u x₀) :
    fracEigenOp s k (testSplice u φ x₀ δ) x₀ ≤ 0 := by
  refine fracEigenOp_le_zero_of_exists hk1 (fun η hη ↦ hM η hη.le) hV ?_
  intro η hηV _
  exact dirFracOp_testSplice_le_zero_of_le_at hs hδ hφ_eq hφ_le (hle η hηV)

private lemma fracTruncLaplacian_testSplice_le_zero_of_le_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {δ : ℝ} (hδ : 0 < δ) (hφ_eq : φ x₀ = u x₀) (hφ_le : ∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x)
    {M : ℝ} (hM : ∀ η : EuclideanSpace ℝ (Fin N), ‖η‖ ≤ 1 →
      |dirFracOp s η (testSplice u φ x₀ δ) x₀| ≤ M)
    (hu_le : ∀ x, u x ≤ 1) (hx₀ : u x₀ = 1) :
    fracTruncLaplacian s k (testSplice u φ x₀ δ) x₀ ≤ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_orthonormal_fin (N := N) k hk
  refine fracTruncLaplacian_testSplice_le_zero_of_frame hs hδ hφ_eq hφ_le hM hξ fun _ _ _ ↦ ?_
  rw [hx₀]
  exact ⟨hu_le _, hu_le _⟩

private lemma fracEigenOp_testSplice_le_zero_of_le_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {u φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ)
    (hφ_eq : φ x₀ = u x₀) (hφ_le : ∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x)
    {M : ℝ} (hM : ∀ η : EuclideanSpace ℝ (Fin N), ‖η‖ ≤ 1 →
      |dirFracOp s η (testSplice u φ x₀ δ) x₀| ≤ M)
    (hu_le : ∀ x, u x ≤ 1) (hx₀ : u x₀ = 1) :
    fracEigenOp s k (testSplice u φ x₀ δ) x₀ ≤ 0 := by
  obtain ⟨V, hV⟩ := exists_submodule_finrank_eq (N := N) k hkN
  refine fracEigenOp_testSplice_le_zero_of_submodule hs hk1 hδ hφ_eq hφ_le hM hV fun _ _ _ _ ↦ ?_
  rw [hx₀]
  exact ⟨hu_le _, hu_le _⟩

private lemma isBounded_range_of_abs_le {u : EuclideanSpace ℝ (Fin N) → ℝ} {C : ℝ}
    (hC : ∀ x, |u x| ≤ C) :
    Bornology.IsBounded (Set.range u) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa only [Real.norm_eq_abs] using hC x

private lemma indicator_one_le (U : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    U.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
  by_cases hx : x ∈ U <;> simp [hx]

private lemma indicator_one_abs_le (U : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    |U.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ U <;> simp [hx]

private lemma indicator_one_positivitySet (U : Set (EuclideanSpace ℝ (Fin N))) :
    {x | 0 < U.indicator (fun _ ↦ (1 : ℝ)) x} = U := by
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

private lemma indicator_isTruncLaplSupersol_of_forall_notMem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) {Ω U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hlines : ∀ x ∈ Ω \ U, ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
      Orthonormal ℝ ξ ∧ ∀ i : Fin k, ∀ τ : ℝ, x + τ • ξ i ∉ U) :
    IsTruncLaplViscositySupersol s k Ω (U.indicator (fun _ ↦ (1 : ℝ))) := by
  rw [isTruncLaplViscositySupersol_iff]
  intro x₀ hx₀Ω δ hδ φ hφ hφ_eq hφ_le
  let u : EuclideanSpace ℝ (Fin N) → ℝ := U.indicator (fun _ ↦ (1 : ℝ))
  have hu_meas : Measurable u := measurable_const.indicator hU.measurableSet
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    isBounded_range_of_abs_le (indicator_one_abs_le U)
  obtain ⟨M, hM⟩ := dirFracOp_testSplice_bound_of_bdd hs hu_meas hu_bdd hδ hφ
  by_cases hx₀U : x₀ ∈ U
  · exact fracTruncLaplacian_testSplice_le_zero_of_le_one hs hk hδ hφ_eq hφ_le hM
      (indicator_one_le U) (Set.indicator_of_mem hx₀U _)
  · obtain ⟨ξ, hξ, hnot⟩ := hlines x₀ ⟨hx₀Ω, hx₀U⟩
    refine fracTruncLaplacian_testSplice_le_zero_of_frame hs hδ hφ_eq hφ_le hM hξ fun i τ _ ↦ ?_
    have hp : x₀ + τ • ξ i ∉ U := hnot i τ
    have hm : x₀ - τ • ξ i ∉ U := by
      simpa only [sub_eq_add_neg, ← neg_smul] using hnot i (-τ)
    simp [hx₀U, hp, hm]

private lemma infDist_add_le_of_notMem {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ y₀ v : EuclideanSpace ℝ (Fin N)} (hy₀ : dist x₀ y₀ = Metric.infDist x₀ Uᶜ)
    (hv : y₀ + v ∉ U) :
    Metric.infDist (x₀ + v) Uᶜ ≤ Metric.infDist x₀ Uᶜ := by
  calc Metric.infDist (x₀ + v) Uᶜ
      ≤ dist (x₀ + v) (y₀ + v) := Metric.infDist_le_dist_of_mem hv
    _ = dist x₀ y₀ := dist_add_right x₀ y₀ v
    _ = Metric.infDist x₀ Uᶜ := hy₀

private lemma exists_orthonormal_infDist_le {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomTrunc k Set.univ U) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N), Orthonormal ℝ ξ ∧
      ∀ i : Fin k, ∀ τ : ℝ, Metric.infDist (x₀ + τ • ξ i) Uᶜ ≤ Metric.infDist x₀ Uᶜ := by
  rw [satisfiesGeomTrunc_iff] at hG
  obtain ⟨z, _, hzU⟩ := hG.1
  obtain ⟨y₀, hy₀_mem, hy₀_dist⟩ := hU.isClosed_compl.exists_infDist_eq_dist ⟨z, hzU⟩ x₀
  obtain ⟨ξ, hξ_orth, hξ_not⟩ := hG.2 y₀ ⟨Set.mem_univ _, hy₀_mem⟩
  exact ⟨ξ, hξ_orth, fun i τ ↦ infDist_add_le_of_notMem hy₀_dist.symm (hξ_not i τ)⟩

private lemma exists_submodule_infDist_le {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomEigen k Set.univ U) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)), Module.finrank ℝ V = k ∧
      ∀ v ∈ V, Metric.infDist (x₀ + v) Uᶜ ≤ Metric.infDist x₀ Uᶜ := by
  rw [satisfiesGeomEigen_iff] at hG
  obtain ⟨z, _, hzU⟩ := hG.1
  obtain ⟨y₀, hy₀_mem, hy₀_dist⟩ := hU.isClosed_compl.exists_infDist_eq_dist ⟨z, hzU⟩ x₀
  obtain ⟨V, hV_dim, hV_not⟩ := hG.2 y₀ ⟨Set.mem_univ _, hy₀_mem⟩
  exact ⟨V, hV_dim, fun v hv ↦ infDist_add_le_of_notMem hy₀_dist.symm (hV_not v hv)⟩

private lemma infDist_positivitySet {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) :
    {x | 0 < Metric.infDist x Uᶜ} = U := by
  ext x
  simp [← hU.isClosed_compl.notMem_iff_infDist_pos hUc]

private lemma truncDist_positivitySet {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) :
    {x | 0 < min (Metric.infDist x Uᶜ) 1} = U := by
  ext x
  simp [lt_min_iff, ← hU.isClosed_compl.notMem_iff_infDist_pos hUc]

private lemma truncDist_isBounded_range (U : Set (EuclideanSpace ℝ (Fin N))) :
    Bornology.IsBounded (Set.range (fun x ↦ min (Metric.infDist x Uᶜ) 1)) := by
  refine isBounded_range_of_abs_le (C := 1) fun x ↦ ?_
  rw [abs_of_nonneg (le_min Metric.infDist_nonneg zero_le_one)]
  exact min_le_right _ _

private lemma infDist_isBounded_range {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU_bdd : Bornology.IsBounded U) (hUc : Uᶜ.Nonempty) :
    Bornology.IsBounded (Set.range (fun x ↦ Metric.infDist x Uᶜ)) := by
  obtain ⟨y₀, hy₀⟩ := hUc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  refine isBounded_range_of_abs_le (C := max R 0 + ‖y₀‖) fun x ↦ ?_
  rw [abs_of_nonneg Metric.infDist_nonneg]
  by_cases hx : x ∈ U
  · calc Metric.infDist x Uᶜ ≤ dist x y₀ := Metric.infDist_le_dist_of_mem hy₀
      _ ≤ ‖x‖ + ‖y₀‖ := by rw [dist_eq_norm]; exact norm_sub_le x y₀
      _ ≤ max R 0 + ‖y₀‖ := add_le_add ((hR x hx).trans (le_max_left R 0)) le_rfl
  · rw [Metric.infDist_zero_of_mem hx]
    positivity

end ConstructionHelpers

section TruncLaplConstructions

variable {N : ℕ}

/-- Given an open set `U` satisfying `G_{Ω, U, k}`, the characteristic function `χ_U` is a bounded
nonnegative lower semicontinuous viscosity supersolution of `I^-_k u ≤ 0` in `Ω` attaining its
minimum `0` on `Ω` with positivity set `U`. -/
theorem exists_lsc_supersol_of_geomTrunc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) {Ω U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomTrunc k Ω U) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      LowerSemicontinuous u ∧ Bornology.IsBounded (Set.range u) ∧ (∀ x, 0 ≤ u x) ∧
      IsTruncLaplViscositySupersol s k Ω u ∧ IsLeast (u '' Ω) 0 ∧ {x | 0 < u x} = U := by
  rw [satisfiesGeomTrunc_iff] at hG
  refine ⟨U.indicator (fun _ ↦ (1 : ℝ)), hU.lowerSemicontinuous_indicator zero_le_one,
    isBounded_range_of_abs_le (indicator_one_abs_le U),
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    indicator_isTruncLaplSupersol_of_forall_notMem hs hk hU hG.2, ?_,
    indicator_one_positivitySet U⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀Ω, hx₀U⟩ := hG.1
    exact ⟨x₀, hx₀Ω, Set.indicator_of_notMem hx₀U _⟩
  · rintro _ ⟨x, _, rfl⟩
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- If `u` is bounded, nonnegative, lower semicontinuous, and a viscosity supersolution of
`I^-_k u ≤ 0` in `Ω`, then the characteristic function of its positivity set `{x | 0 < u x}` is
again a viscosity supersolution of `I^-_k ≤ 0` in `Ω`. -/
theorem indicator_positivitySet_isTruncLaplSupersol {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_sub : IsTruncLaplViscositySupersol s k Ω u) :
    IsTruncLaplViscositySupersol s k Ω ({x | 0 < u x}.indicator (fun _ ↦ (1 : ℝ))) := by
  have hU : IsOpen {x | 0 < u x} := hu_lsc.isOpen_preimage 0
  refine indicator_isTruncLaplSupersol_of_forall_notMem hs hk hU fun x₀ hx₀ ↦ ?_
  have hx₀_eq : u x₀ = 0 := le_antisymm (not_lt.mp hx₀.2) (hu_nn x₀)
  exact exists_orthonormal_notMem_positivitySet_at hs hk hu_lsc hu_bdd hu_nn hu_sub hx₀.1 hx₀_eq

/-- For a bounded open set `U` satisfying `G_{ℝ^N, U, k}`, `Metric.infDist · Uᶜ` is an entire
viscosity supersolution of `I^-_k u ≤ 0` for every `s ∈ (0, 1)`. -/
theorem infDist_isTruncLaplSupersol_of_isBounded {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hG : SatisfiesGeomTrunc k Set.univ U) :
    IsTruncLaplViscositySupersol s k Set.univ (fun x ↦ Metric.infDist x Uᶜ) := by
  rw [isTruncLaplViscositySupersol_iff]
  intro x₀ _ δ hδ φ hφ hφ_eq hφ_le
  obtain ⟨z, _, hzU⟩ := ((satisfiesGeomTrunc_iff _ _ _).mp hG).1
  have hu_bdd : Bornology.IsBounded (Set.range (fun x ↦ Metric.infDist x Uᶜ)) :=
    infDist_isBounded_range hU_bdd ⟨z, hzU⟩
  obtain ⟨M, hM⟩ :=
    dirFracOp_testSplice_bound_of_bdd hs (Metric.continuous_infDist_pt Uᶜ).measurable hu_bdd hδ hφ
  obtain ⟨ξ, hξ, hle⟩ := exists_orthonormal_infDist_le hU hG x₀
  refine fracTruncLaplacian_testSplice_le_zero_of_frame hs hδ hφ_eq hφ_le hM hξ fun i τ _ ↦ ?_
  exact ⟨hle i τ, by simpa only [sub_eq_add_neg, ← neg_smul] using hle i (-τ)⟩

/-- Given a bounded open set `U` satisfying `G_{ℝ^N, U, k}`, there exists a nonnegative bounded
globally Lipschitz viscosity supersolution of `I^-_k u ≤ 0` in `ℝ^N` with positivity set `U`. -/
theorem exists_lipschitz_supersol_of_geomTrunc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hG : SatisfiesGeomTrunc k Set.univ U) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      (∃ L : NNReal, LipschitzWith L u) ∧ Bornology.IsBounded (Set.range u) ∧
      (∀ x, 0 ≤ u x) ∧ IsTruncLaplViscositySupersol s k Set.univ u ∧ {x | 0 < u x} = U := by
  obtain ⟨z, _, hzU⟩ := ((satisfiesGeomTrunc_iff _ _ _).mp hG).1
  exact ⟨fun x ↦ Metric.infDist x Uᶜ, ⟨1, Metric.lipschitz_infDist_pt Uᶜ⟩,
    infDist_isBounded_range hU_bdd ⟨z, hzU⟩, fun _ ↦ Metric.infDist_nonneg,
    infDist_isTruncLaplSupersol_of_isBounded hs hU hU_bdd hG,
    infDist_positivitySet hU ⟨z, hzU⟩⟩

/-- For any open set `U` (possibly unbounded) satisfying `G_{ℝ^N, U, k}` and `s ∈ (1/2, 1)`, the
distance function `Metric.infDist · Uᶜ` is `1`-Lipschitz, nonnegative, has positivity set `U`, and
is an entire viscosity supersolution of `I^-_k u ≤ 0`. -/
theorem infDist_isTruncLaplSupersol_of_half_lt {s : ℝ} (hs : s ∈ Ioo ((1 : ℝ) / 2) 1)
    {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hG : SatisfiesGeomTrunc k Set.univ U) :
    LipschitzWith 1 (fun x ↦ Metric.infDist x Uᶜ) ∧
      (∀ x, 0 ≤ Metric.infDist x Uᶜ) ∧
      {x | 0 < Metric.infDist x Uᶜ} = U ∧
      IsTruncLaplViscositySupersol s k Set.univ (fun x ↦ Metric.infDist x Uᶜ) := by
  obtain ⟨z, _, hzU⟩ := ((satisfiesGeomTrunc_iff _ _ _).mp hG).1
  refine ⟨Metric.lipschitz_infDist_pt Uᶜ, fun _ ↦ Metric.infDist_nonneg,
    infDist_positivitySet hU ⟨z, hzU⟩, ?_⟩
  rw [isTruncLaplViscositySupersol_iff]
  intro x₀ _ δ hδ φ hφ hφ_eq hφ_le
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨M, _, _, hM⟩ := integrableOn_dirFracIntegrand_testSplice_lipschitz_and_bound hs
    (Metric.lipschitz_infDist_pt Uᶜ) hδ hφ
  obtain ⟨ξ, hξ, hle⟩ := exists_orthonormal_infDist_le hU hG x₀
  refine fracTruncLaplacian_testSplice_le_zero_of_frame hs01 hδ hφ_eq hφ_le hM hξ fun i τ _ ↦ ?_
  exact ⟨hle i τ, by simpa only [sub_eq_add_neg, ← neg_smul] using hle i (-τ)⟩

/-- For any open set `U` (possibly unbounded) satisfying `G_{ℝ^N, U, k}` and any `s ∈ (0, 1)`,
the truncated distance function `min (Metric.infDist · Uᶜ) 1` is `1`-Lipschitz, bounded,
nonnegative, has positivity set `U`, and is an entire viscosity supersolution of `I^-_k u ≤ 0`. -/
theorem truncDist_isTruncLaplSupersol {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hG : SatisfiesGeomTrunc k Set.univ U) :
    LipschitzWith 1 (fun x ↦ min (Metric.infDist x Uᶜ) 1) ∧
      Bornology.IsBounded (Set.range (fun x ↦ min (Metric.infDist x Uᶜ) 1)) ∧
      (∀ x, 0 ≤ min (Metric.infDist x Uᶜ) 1) ∧
      {x | 0 < min (Metric.infDist x Uᶜ) 1} = U ∧
      IsTruncLaplViscositySupersol s k Set.univ (fun x ↦ min (Metric.infDist x Uᶜ) 1) := by
  obtain ⟨z, _, hzU⟩ := ((satisfiesGeomTrunc_iff _ _ _).mp hG).1
  refine ⟨(Metric.lipschitz_infDist_pt Uᶜ).min_const 1, truncDist_isBounded_range U,
    fun _ ↦ le_min Metric.infDist_nonneg zero_le_one, truncDist_positivitySet hU ⟨z, hzU⟩, ?_⟩
  rw [isTruncLaplViscositySupersol_iff]
  intro x₀ _ δ hδ φ hφ hφ_eq hφ_le
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ min (Metric.infDist x Uᶜ) 1
  have hu_meas : Measurable u := ((Metric.continuous_infDist_pt Uᶜ).min continuous_const).measurable
  obtain ⟨M, hM⟩ :=
    dirFracOp_testSplice_bound_of_bdd hs hu_meas (truncDist_isBounded_range U) hδ hφ
  by_cases h1 : 1 ≤ Metric.infDist x₀ Uᶜ
  · exact fracTruncLaplacian_testSplice_le_zero_of_le_one hs hk hδ hφ_eq hφ_le hM
      (fun _ ↦ min_le_right _ _) (min_eq_right h1)
  · obtain ⟨ξ, hξ, hle⟩ := exists_orthonormal_infDist_le hU hG x₀
    refine fracTruncLaplacian_testSplice_le_zero_of_frame hs hδ hφ_eq hφ_le hM hξ fun i τ _ ↦ ?_
    exact ⟨min_le_min_right 1 (hle i τ),
      min_le_min_right 1 (by simpa only [sub_eq_add_neg, ← neg_smul] using hle i (-τ))⟩

end TruncLaplConstructions

section FracEigenConstructions

variable {N : ℕ}

/-- Given an open set `U` satisfying `\mathcal{G}_{Ω, U, k}`, the characteristic function `χ_U`
is a bounded nonnegative lower semicontinuous viscosity supersolution of `I_k u ≤ 0` in `Ω`
attaining its minimum `0` on `Ω` with positivity set `U`. -/
theorem exists_lsc_supersol_of_geomEigen {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {Ω U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) (hG : SatisfiesGeomEigen k Ω U) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      LowerSemicontinuous u ∧ Bornology.IsBounded (Set.range u) ∧ (∀ x, 0 ≤ u x) ∧
      IsFracEigenViscositySupersol s k Ω u ∧ IsLeast (u '' Ω) 0 ∧ {x | 0 < u x} = U := by
  rw [satisfiesGeomEigen_iff] at hG
  let u : EuclideanSpace ℝ (Fin N) → ℝ := U.indicator (fun _ ↦ (1 : ℝ))
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    isBounded_range_of_abs_le (indicator_one_abs_le U)
  have hu_sup : IsFracEigenViscositySupersol s k Ω u := by
    rw [isFracEigenViscositySupersol_iff]
    intro x₀ hx₀Ω δ hδ φ hφ hφ_eq hφ_le
    have hu_meas : Measurable u := measurable_const.indicator hU.measurableSet
    obtain ⟨M, hM⟩ := dirFracOp_testSplice_bound_of_bdd hs hu_meas hu_bdd hδ hφ
    by_cases hx₀U : x₀ ∈ U
    · exact fracEigenOp_testSplice_le_zero_of_le_one hs hk1 hkN hδ hφ_eq hφ_le hM
        (indicator_one_le U) (Set.indicator_of_mem hx₀U _)
    · obtain ⟨V, hV, hnot⟩ := hG.2 x₀ ⟨hx₀Ω, hx₀U⟩
      refine fracEigenOp_testSplice_le_zero_of_submodule hs hk1 hδ hφ_eq hφ_le hM hV
        fun η hη τ _ ↦ ?_
      have hp : x₀ + τ • η ∉ U := hnot (τ • η) (V.smul_mem τ hη)
      have hm : x₀ - τ • η ∉ U := by
        simpa only [sub_eq_add_neg] using hnot (-(τ • η)) (V.neg_mem (V.smul_mem τ hη))
      simp [u, hx₀U, hp, hm]
  refine ⟨u, hU.lowerSemicontinuous_indicator zero_le_one, hu_bdd,
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, hu_sup, ?_,
    indicator_one_positivitySet U⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀Ω, hx₀U⟩ := hG.1
    exact ⟨x₀, hx₀Ω, Set.indicator_of_notMem hx₀U _⟩
  · rintro _ ⟨x, _, rfl⟩
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- For any open set `U` (possibly unbounded) satisfying `\mathcal{G}_{ℝ^N, U, k}` and any
`s ∈ (0, 1)`, the truncated distance function `min (Metric.infDist · Uᶜ) 1` is an entire
viscosity supersolution of `I_k u ≤ 0`. -/
theorem truncDist_isFracEigenSupersol {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hG : SatisfiesGeomEigen k Set.univ U) :
    IsFracEigenViscositySupersol s k Set.univ (fun x ↦ min (Metric.infDist x Uᶜ) 1) := by
  rw [isFracEigenViscositySupersol_iff]
  intro x₀ _ δ hδ φ hφ hφ_eq hφ_le
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ min (Metric.infDist x Uᶜ) 1
  have hu_meas : Measurable u := ((Metric.continuous_infDist_pt Uᶜ).min continuous_const).measurable
  obtain ⟨M, hM⟩ :=
    dirFracOp_testSplice_bound_of_bdd hs hu_meas (truncDist_isBounded_range U) hδ hφ
  by_cases h1 : 1 ≤ Metric.infDist x₀ Uᶜ
  · exact fracEigenOp_testSplice_le_zero_of_le_one hs hk1 hkN hδ hφ_eq hφ_le hM
      (fun _ ↦ min_le_right _ _) (min_eq_right h1)
  · obtain ⟨V, hV, hle⟩ := exists_submodule_infDist_le hU hG x₀
    refine fracEigenOp_testSplice_le_zero_of_submodule hs hk1 hδ hφ_eq hφ_le hM hV
      fun η hη τ _ ↦ ?_
    exact ⟨min_le_min_right 1 (hle (τ • η) (V.smul_mem τ hη)), min_le_min_right 1
      (by simpa only [sub_eq_add_neg] using hle (-(τ • η)) (V.neg_mem (V.smul_mem τ hη)))⟩

/-- Given any open set `U` (possibly unbounded) satisfying `\mathcal{G}_{ℝ^N, U, k}`, there
exists a nonnegative bounded globally Lipschitz viscosity supersolution of `I_k u ≤ 0` in `ℝ^N`
with positivity set `U`. -/
theorem exists_lipschitz_supersol_of_geomEigen {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hG : SatisfiesGeomEigen k Set.univ U) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      (∃ L : NNReal, LipschitzWith L u) ∧ Bornology.IsBounded (Set.range u) ∧
      (∀ x, 0 ≤ u x) ∧ IsFracEigenViscositySupersol s k Set.univ u ∧ {x | 0 < u x} = U := by
  obtain ⟨z, _, hzU⟩ := ((satisfiesGeomEigen_iff _ _ _).mp hG).1
  exact ⟨fun x ↦ min (Metric.infDist x Uᶜ) 1,
    ⟨1, (Metric.lipschitz_infDist_pt Uᶜ).min_const 1⟩,
    truncDist_isBounded_range U, fun _ ↦ le_min Metric.infDist_nonneg zero_le_one,
    truncDist_isFracEigenSupersol hs hk1 hkN hU hG, truncDist_positivitySet hU ⟨z, hzU⟩⟩

end FracEigenConstructions

end Papers.arxiv_2208_08164
