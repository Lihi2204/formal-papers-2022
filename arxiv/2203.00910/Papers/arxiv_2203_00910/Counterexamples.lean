module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00910.Defs
public import Papers.arxiv_2203_00910.PlanarAlgorithms
public import Papers.arxiv_2203_00910.CutoffComparison
public import Papers.arxiv_2203_00910.EmptyBarycenter

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2203_00910.PlanarGeometry

/-!
# Shared-Carrier Counterexamples Backing Formalization Repairs

This module collects compiled counterexamples on the shared carriers of `arXiv:2203.00910v1`,
justifying each hypothesis clarification and statement repair documented in
`Papers/arxiv_2203_00910/README.md` (`## Formalization Notes`):

* `counterexample_sphere_inter_lInf_infinite`: in the 2D real normed plane `ℝ × ℝ` (with the
  $\ell_\infty$ max norm, which is not strictly convex), two distinct points $a_1 = (-1, 0)$ and
  $a_2 = (1, 0)$ satisfy $d(a_1, a_2) \le 2 \cdot 1$, yet the intersection of their unit spheres
  is infinite (explaining the `[StrictConvexSpace ℝ E]` hypothesis in Algorithms 1–3 / Theorems
  6, 9, and 20).
* `counterexample_drezner_no_valid_pair`: in `EuclideanSpace ℝ (Fin 2)` with
  $\mathcal{A} = \{(0, 0), (3, 0)\}$ and $q = C = 1$, no distinct pair satisfies
  $d(a_i, a_j)^q \le 2^q C$, while $\mathcal{Z}_C^*(\mathcal{A}) = 1$ (explaining the single-point
  initialization `(a₁, cutoffObj q C A a₁)` in `dreznerAlgo` and `improvedDreznerAlgo`).
* `counterexample_theorem20_solves_empty_not_cutoff`: on the same planar Euclidean instance with
  $\alpha = 1/3$ and an exact classical subset-barycenter solver, Algorithm 3 computes
  $\mathcal{Z}_{C,\alpha}^*(\mathcal{A}) = 2/3 \ne 1 = \mathcal{Z}_C^*(\mathcal{A})$ (backing the
  Theorem 20 target-problem repair from `\eqref{cutoff}` to `\eqref{empty}`).
* `counterexample_algo3_raw_init_large_alpha`: on the same planar Euclidean instance with
  $\alpha = 4/5 > (n - 1)/n = 1/2$, verbatim initialization `ξ* ← ∅, Z* ← n α C`
  (`emptyImprovedDreznerAlgoRaw`) returns objective $8/5 \ne 1 = \mathcal{Z}_{C,\alpha}^*$ and
  barycenter $\emptyset \notin \mathcal{X}_{C,\alpha}^*$ (backing `emptyImprovedDreznerAlgo` across
  all $\alpha \ge 0$ and the sharp `α ≤ (n - 1) / n` regime in
  `emptyImprovedDreznerAlgoRaw_correct_and_solverCalls_le`).
* `counterexample_remark_lemma26_diam_two_mul_cutoff`: for $\mathcal{A} = \{0, 1/2\} \subseteq
  \mathbb{R}$, $q = 2$, $C = 1/4$, and $\alpha = 1/2$, $2 C \le \mathrm{diam}(\mathcal{A})$ (in
  fact $\mathrm{diam}(\mathcal{A}) = 2 C = 1/2$) and $\alpha \le 1/|\mathcal{A}|$, yet
  $\emptyset \notin \mathcal{X}_{C,\alpha}^*(\mathcal{A})$ (backing the repaired diameter bound
  $2 C^{1/q}$ in the post-Lemma 26 Remark).
* `counterexample_lemma27_eps_gt_half_cutoff`: for any metric space $X$, $q > 0$, $C > 0$, and
  $\varepsilon > C/2$, no finite set $\mathcal{A} \subseteq X$ with $|\mathcal{A}| > 1$ can satisfy
  $\mathrm{mpd}(\mathcal{A}) = C/2 + \varepsilon$ (backing the upper bound $\varepsilon \le C/2$ in
  Lemma 27).
-/

public section

namespace Papers.arxiv_2203_00910

/-! ### 1. Infinite Sphere Intersection Without Strict Convexity (`ℝ × ℝ`, $\ell_\infty$ Norm) -/

/-- Counterexample for Algorithms 1–3: in the 2D real normed space `ℝ × ℝ` (equipped with the
non-strictly
convex $\ell_\infty$ norm), the distinct points $a_1 = (-1, 0)$ and $a_2 = (1, 0)$ satisfy
$d(a_1, a_2) \le 2$, yet the intersection of the unit spheres around $a_1$ and $a_2$ is infinite
(not finite of cardinality at most $2$). -/
theorem counterexample_sphere_inter_lInf_infinite :
    let a₁ : ℝ × ℝ := (-1, 0)
    let a₂ : ℝ × ℝ := (1, 0)
    Module.finrank ℝ (ℝ × ℝ) = 2 ∧
      a₁ ≠ a₂ ∧
      dist a₁ a₂ ≤ 2 * (1 : ℝ) ∧
      (Metric.sphere a₁ 1 ∩ Metric.sphere a₂ 1).Infinite ∧
      ¬ (Metric.sphere a₁ 1 ∩ Metric.sphere a₂ 1).Finite := by
  intro a₁ a₂
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hne : a₁ ≠ a₂ := by
    intro h
    have h1 : (-1 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h1
  have hdist : dist a₁ a₂ ≤ 2 * (1 : ℝ) := by
    rw [Prod.dist_eq]
    dsimp [a₁, a₂]
    rw [Real.dist_eq, Real.dist_eq]
    norm_num
  let pts : ℕ → ℝ × ℝ := fun n ↦ (0, 1 / ((n : ℝ) + 1))
  have hpts_inj : Function.Injective pts := by
    intro m n h
    have hy : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Prod.snd h
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hm.ne' hn.ne'] at hy
    have hmn : (m : ℝ) = n := by linarith
    exact_mod_cast hmn
  have hpts_mem : ∀ n : ℕ, pts n ∈ Metric.sphere a₁ 1 ∩ Metric.sphere a₂ 1 := by
    intro n
    set yn : ℝ := 1 / ((n : ℝ) + 1)
    have hyn_pos : 0 < yn := by positivity
    have hyn_le : yn ≤ 1 :=
      div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, Prod.dist_eq]
      dsimp [pts, a₁]
      rw [Real.dist_eq, Real.dist_eq]
      have h1 : |(0 : ℝ) - (-1)| = 1 := by norm_num
      have h2 : |yn - 0| = yn := by rw [sub_zero, abs_of_pos hyn_pos]
      rw [h1, h2, max_eq_left hyn_le]
    · rw [Metric.mem_sphere, Prod.dist_eq]
      dsimp [pts, a₂]
      rw [Real.dist_eq, Real.dist_eq]
      have h1 : |(0 : ℝ) - 1| = 1 := by norm_num
      have h2 : |yn - 0| = yn := by rw [sub_zero, abs_of_pos hyn_pos]
      rw [h1, h2, max_eq_left hyn_le]
  have hinf : (Metric.sphere a₁ 1 ∩ Metric.sphere a₂ 1).Infinite :=
    Set.infinite_of_injective_forall_mem hpts_inj hpts_mem
  exact ⟨hdim, hne, hdist, hinf, hinf⟩

/-! ### 2. Shared Planar Euclidean Instance $\mathcal{A} = \{(0, 0), (3, 0)\}$ for Algorithms 1–3 -/

private lemma dist_l2Pair_zero_snd (x₁ x₂ : ℝ) :
    dist (l2Pair x₁ 0) (l2Pair x₂ 0) = |x₁ - x₂| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : (l2Pair x₁ 0 - l2Pair x₂ 0) 0 = x₁ - x₂ := by simp [l2Pair_def]
  have h1 : (l2Pair x₁ 0 - l2Pair x₂ 0) 1 = 0 := by simp [l2Pair_def]
  rw [h0, h1]
  simp [Real.sqrt_sq_eq_abs]

private lemma farPair_props :
    let a₁ : EuclideanSpace ℝ (Fin 2) := l2Pair 0 0
    let a₂ : EuclideanSpace ℝ (Fin 2) := l2Pair 3 0
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂}
    a₁ ≠ a₂ ∧
      A.card = 2 ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ (1 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) * 1)) ∧
      cutoffObj 1 1 A a₁ = 1 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), 1 ≤ cutoffObj 1 1 A z) ∧
      cutoffOptVal 1 1 A = 1 := by
  intro a₁ a₂ A
  have hd12 : dist a₁ a₂ = 3 := by
    dsimp [a₁, a₂]
    rw [dist_l2Pair_zero_snd]
    norm_num
  have hne : a₁ ≠ a₂ := fun h ↦ by
    have h0 : dist a₁ a₂ = 0 := dist_eq_zero.mpr h
    linarith
  have hcard : A.card = 2 := Finset.card_pair hne
  have hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ (1 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) * 1) := by
    intro x hx y hy hxy
    have hx' : x = a₁ ∨ x = a₂ := by simpa [A] using hx
    have hy' : y = a₁ ∨ y = a₂ := by simpa [A] using hy
    have hdxy : dist x y = 3 := by
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hxy
      · exact hd12
      · rw [dist_comm]; exact hd12
      · exact absurd rfl hxy
    rw [hdxy, Real.rpow_one, Real.rpow_one]
    norm_num
  have hobj_a1 : cutoffObj 1 1 A a₁ = 1 := by
    rw [cutoffObj_def]
    dsimp [A]
    rw [Finset.sum_pair hne, dist_self, hd12]
    norm_num
  have hlb_all : ∀ z : EuclideanSpace ℝ (Fin 2), 1 ≤ cutoffObj 1 1 A z := by
    intro z
    rw [cutoffObj_def]
    dsimp [A]
    rw [Finset.sum_pair hne, Real.rpow_one, Real.rpow_one]
    by_cases hz1 : 1 ≤ dist z a₁
    · have h1 : min (dist z a₁) 1 = 1 := min_eq_right hz1
      have h2 : 0 ≤ min (dist z a₂) 1 := le_min dist_nonneg zero_le_one
      linarith
    · push Not at hz1
      have htri : dist a₁ a₂ ≤ dist a₁ z + dist z a₂ := dist_triangle a₁ z a₂
      rw [dist_comm a₁ z, hd12] at htri
      have hz2 : 1 ≤ dist z a₂ := by linarith
      have h1 : 0 ≤ min (dist z a₁) 1 := le_min dist_nonneg zero_le_one
      have h2 : min (dist z a₂) 1 = 1 := min_eq_right hz2
      linarith
  have hopt : cutoffOptVal 1 1 A = 1 := by
    refine le_antisymm ?_ ?_
    · calc cutoffOptVal 1 1 A ≤ cutoffObj 1 1 A a₁ := cutoffOptVal_le_cutoffObj zero_le_one 1 A a₁
        _ = 1 := hobj_a1
    · refine le_csInf ⟨cutoffObj 1 1 A a₁, a₁, rfl⟩ ?_
      rintro _ ⟨z, rfl⟩
      exact hlb_all z
  exact ⟨hne, hcard, hno, hobj_a1, hlb_all, hopt⟩

private noncomputable def centroidSolve (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  (B.card : ℝ)⁻¹ • ∑ b ∈ B, b

private lemma centroidSolve_mem_optSol_of_sub_farPair :
    let a₁ : EuclideanSpace ℝ (Fin 2) := l2Pair 0 0
    let a₂ : EuclideanSpace ℝ (Fin 2) := l2Pair 3 0
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂}
    ∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B.Nonempty → B ⊆ A →
      centroidSolve B ∈ optSol 1 B := by
  intro a₁ a₂ A B hB_ne hB_sub
  obtain ⟨hne, _, _, _, _, _⟩ := farPair_props
  have hcases : B = {a₁} ∨ B = {a₂} ∨ B = {a₁, a₂} := by
    have h1 : a₁ ∈ B ∨ a₁ ∉ B := em _
    have h2 : a₂ ∈ B ∨ a₂ ∉ B := em _
    rcases h1 with ha1 | ha1 <;> rcases h2 with ha2 | ha2
    · right; right
      refine Finset.Subset.antisymm hB_sub fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha1
      · rw [Finset.mem_singleton.mp hx']; exact ha2
    · left
      refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr ha1)
      rcases Finset.mem_insert.mp (hB_sub hx) with rfl | hx'
      · exact Finset.mem_singleton_self a₁
      · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) ha2
    · right; left
      refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr ha2)
      rcases Finset.mem_insert.mp (hB_sub hx) with rfl | hx'
      · exact absurd hx ha1
      · exact hx'
    · obtain ⟨x, hx⟩ := hB_ne
      rcases Finset.mem_insert.mp (hB_sub hx) with rfl | hx'
      · exact absurd hx ha1
      · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) ha2
  rcases hcases with rfl | rfl | rfl
  · rw [mem_optSol_iff]
    intro x
    have hc : centroidSolve {a₁} = a₁ := by simp [centroidSolve]
    rw [hc, barycenterObj_def, barycenterObj_def]
    simp
  · rw [mem_optSol_iff]
    intro x
    have hc : centroidSolve {a₂} = a₂ := by simp [centroidSolve]
    rw [hc, barycenterObj_def, barycenterObj_def]
    simp
  · have hne' : a₁ ≠ a₂ := hne
    have hc : centroidSolve {a₁, a₂} = (2 : ℝ)⁻¹ • (a₁ + a₂) := by
      dsimp [centroidSolve]
      rw [Finset.card_pair hne', Finset.sum_pair hne']
      norm_num
    rw [hc]
    exact (midpoint_mem_optSol_pair_piLp (p := 2) le_rfl a₁ a₂).2

/-- Counterexample for Algorithms 1 and 2:
on $\mathcal{A} = \{(0, 0), (3, 0)\} \subseteq \mathbb{R}^2$ with $q = 1$ and $C = 1$, no distinct
pair in $\mathcal{A}$ satisfies $d(a_i, a_j)^q \le 2^q C$ (so the inner loop performs zero updates),
while $\mathcal{Z}_C^*(\mathcal{A}) = 1$ (attained at any $a \in \mathcal{A}$). -/
theorem counterexample_drezner_no_valid_pair :
    let a₁ : EuclideanSpace ℝ (Fin 2) := l2Pair 0 0
    let a₂ : EuclideanSpace ℝ (Fin 2) := l2Pair 3 0
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂}
    A.card = 2 ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ (1 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) * 1)) ∧
      cutoffOptVal 1 1 A = 1 ∧
      cutoffOptVal 1 1 A ≠ 0 := by
  intro a₁ a₂ A
  obtain ⟨_, hcard, hno, _, _, hopt⟩ := farPair_props
  exact ⟨hcard, hno, hopt, by rw [hopt]; norm_num⟩

/-- Counterexample for the verbatim `\eqref{cutoff}` target in Theorem 20: on $\mathcal{A} =
\{(0, 0), (3, 0)\} \subseteq \mathbb{R}^2$ with
$q = 1$, $C = 1$, $\alpha = 1/3$, and an exact classical subset-barycenter solver, Algorithm 3
(`emptyImprovedDreznerAlgo` and `emptyImprovedDreznerAlgoRaw`) computes
$\mathcal{Z}_{C,\alpha}^*(\mathcal{A}) = 2/3 \ne 1 = \mathcal{Z}_C^*(\mathcal{A})$, solving
`\eqref{empty}` rather than `\eqref{cutoff}`. -/
theorem counterexample_theorem20_solves_empty_not_cutoff :
    let a₁ : EuclideanSpace ℝ (Fin 2) := l2Pair 0 0
    let a₂ : EuclideanSpace ℝ (Fin 2) := l2Pair 3 0
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂}
    let hA : A.Nonempty := ⟨a₁, by simp [A]⟩
    ∃ solveClassic : Finset (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2),
      (∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B.Nonempty → B ⊆ A →
        solveClassic B ∈ optSol 1 B) ∧
      (emptyImprovedDreznerAlgo 1 1 (1 / 3) hA solveClassic).objVal =
        emptyOptVal 1 1 (1 / 3) A ∧
      (emptyImprovedDreznerAlgoRaw 1 1 (1 / 3) A solveClassic).objVal =
        emptyOptVal 1 1 (1 / 3) A ∧
      (emptyImprovedDreznerAlgo 1 1 (1 / 3) hA solveClassic).objVal ≠ cutoffOptVal 1 1 A ∧
      (emptyImprovedDreznerAlgoRaw 1 1 (1 / 3) A solveClassic).objVal ≠ cutoffOptVal 1 1 A := by
  intro a₁ a₂ A hA
  obtain ⟨_, hcard, _, _, hlb_all, hopt_cut⟩ := farPair_props
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simp [finrank_euclideanSpace]
  have hcardA : A.card = 2 := hcard
  have hgp : InGeneralSpherePosition ((1 : ℝ) ^ (1 / (1 : ℝ))) A :=
    inGeneralSpherePosition_of_card_le_two _ hcardA.le
  have hopt_emp : emptyOptVal 1 1 (1 / 3) A = 2 / 3 := by
    have hnone : emptyObj 1 1 (1 / 3) A none = 2 / 3 := by
      rw [emptyObj_none, hcard]
      norm_num
    refine le_antisymm ?_ ?_
    · calc emptyOptVal 1 1 (1 / 3) A ≤ emptyObj 1 1 (1 / 3) A none :=
            emptyOptVal_le_emptyObj zero_le_one (by norm_num) 1 A none
        _ = 2 / 3 := hnone
    · refine le_csInf ⟨emptyObj 1 1 (1 / 3) A none, none, rfl⟩ ?_
      rintro _ ⟨z, rfl⟩
      dsimp only
      cases z with
      | none => linarith
      | some x =>
        rw [emptyObj_some]
        linarith [hlb_all x]
  refine ⟨centroidSolve, centroidSolve_mem_optSol_of_sub_farPair, ?_⟩
  have h1 := (emptyImprovedDreznerAlgo_correct_and_solverCalls_le hdim zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hA hgp centroidSolve
    centroidSolve_mem_optSol_of_sub_farPair).2.1
  have h2 := (emptyImprovedDreznerAlgoRaw_correct_and_solverCalls_le hdim zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hA (by rw [hcard]; norm_num) hgp centroidSolve
    centroidSolve_mem_optSol_of_sub_farPair).2.1
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, hopt_emp, hopt_cut]; norm_num
  · rw [h2, hopt_emp, hopt_cut]; norm_num

/-- Counterexample for verbatim Algorithm 3 initialization (`emptyImprovedDreznerAlgoRaw`) when
$\alpha > \frac{n - 1}{n}$: on $\mathcal{A} = \{(0, 0), (3, 0)\} \subseteq \mathbb{R}^2$ with
$q = 1$, $C = 1$, and $\alpha = 4/5 > 1/2$, `emptyImprovedDreznerAlgoRaw` returns $\emptyset$ with
cost $8/5 > 1 = \mathcal{Z}_{C,\alpha}^*(\mathcal{A})$, so its output is not in
$\mathcal{X}_{C,\alpha}^*(\mathcal{A})$. -/
theorem counterexample_algo3_raw_init_large_alpha :
    let a₁ : EuclideanSpace ℝ (Fin 2) := l2Pair 0 0
    let a₂ : EuclideanSpace ℝ (Fin 2) := l2Pair 3 0
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂}
    ∃ solveClassic : Finset (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2),
      (∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B.Nonempty → B ⊆ A →
        solveClassic B ∈ optSol 1 B) ∧
      ((A.card : ℝ) - 1) / A.card < (4 / 5 : ℝ) ∧
      (emptyImprovedDreznerAlgoRaw 1 1 (4 / 5) A solveClassic).barycenter ∉
        emptyOptSol 1 1 (4 / 5) A ∧
      (emptyImprovedDreznerAlgoRaw 1 1 (4 / 5) A solveClassic).objVal ≠
        emptyOptVal 1 1 (4 / 5) A := by
  intro a₁ a₂ A
  obtain ⟨_, hcard, hno, hobj_a1, hlb_all, _⟩ := farPair_props
  refine ⟨centroidSolve, centroidSolve_mem_optSol_of_sub_farPair, by rw [hcard]; norm_num, ?_⟩
  have hraw := emptyImprovedDreznerAlgoRaw_eq_of_no_pair (α := 4 / 5) centroidSolve hno
  have hbary : (emptyImprovedDreznerAlgoRaw 1 1 (4 / 5) A centroidSolve).barycenter = none := by
    rw [hraw]
  have hval : (emptyImprovedDreznerAlgoRaw 1 1 (4 / 5) A centroidSolve).objVal = 8 / 5 := by
    rw [hraw, hcard]
    norm_num
  have hsome_val : emptyObj 1 1 (4 / 5) A (some a₁) = 1 := by
    rw [emptyObj_some, hobj_a1]
  have hnone_val : emptyObj 1 1 (4 / 5) A none = 8 / 5 := by
    rw [emptyObj_none, hcard]
    norm_num
  have hnot_opt :
      (emptyImprovedDreznerAlgoRaw 1 1 (4 / 5) A centroidSolve).barycenter ∉
        emptyOptSol 1 1 (4 / 5) A := by
    rw [hbary, mem_emptyOptSol_iff]
    intro h
    have hle := h (some a₁)
    rw [hnone_val, hsome_val] at hle
    norm_num at hle
  have hopt_emp : emptyOptVal 1 1 (4 / 5) A = 1 := by
    refine le_antisymm ?_ ?_
    · calc emptyOptVal 1 1 (4 / 5) A ≤ emptyObj 1 1 (4 / 5) A (some a₁) :=
            emptyOptVal_le_emptyObj zero_le_one (by norm_num) 1 A (some a₁)
        _ = 1 := hsome_val
    · refine le_csInf ⟨emptyObj 1 1 (4 / 5) A (some a₁), some a₁, rfl⟩ ?_
      rintro _ ⟨z, rfl⟩
      dsimp only
      cases z with
      | none => rw [hnone_val]; norm_num
      | some x => rw [emptyObj_some]; exact hlb_all x
  exact ⟨hnot_opt, by rw [hval, hopt_emp]; norm_num⟩

/-! ### 3. Post-Lemma 26 Remark Diameter Exponent and Lemma 27 $\varepsilon \le C/2$ Bound -/

/-- Counterexample for the unexponentiated $\mathrm{diam}(\mathcal{A}) \ge 2 C$ hypothesis in the
Remark after Lemma 26 (`MSS_Location_problems.tex:L1049-1051`): for
$\mathcal{A} = \{0, 1/2\} \subseteq \mathbb{R}$, $q = 2$, $C = 1/4$, and $\alpha = 1/2$, we have
$\mathrm{diam}(\mathcal{A}) = 1/2 = 2 C$ (in particular $2 C \le \mathrm{diam}(\mathcal{A})$) and
$\alpha \le 1/|\mathcal{A}|$, yet $\emptyset \notin \mathcal{X}_{C,\alpha}^*(\mathcal{A})$
because $f_{C,\alpha}(1/4, \mathcal{A}) = 1/8 < 1/4 = f_{C,\alpha}(\emptyset, \mathcal{A})$. -/
theorem counterexample_remark_lemma26_diam_two_mul_cutoff :
    let A : Finset ℝ := {0, 1 / 2}
    let q : ℝ := 2
    let C : ℝ := 1 / 4
    let α : ℝ := 1 / 2
    2 * C ≤ Metric.diam (A : Set ℝ) ∧
      α ≤ 1 / (A.card : ℝ) ∧
      none ∉ emptyOptSol q C α A := by
  intro A q C α
  have hne : (0 : ℝ) ≠ 1 / 2 := by norm_num
  have hcard : A.card = 2 := Finset.card_pair hne
  have hdiam : 2 * C ≤ Metric.diam (A : Set ℝ) := by
    have h0_mem : (0 : ℝ) ∈ A := by simp [A]
    have hhalf_mem : (1 / 2 : ℝ) ∈ A := by simp [A]
    have hdist : dist (0 : ℝ) (1 / 2) = 2 * C := by
      rw [Real.dist_eq]
      norm_num [C]
    rw [← hdist]
    exact dist_le_diam_coe h0_mem hhalf_mem
  have hα_le : α ≤ 1 / (A.card : ℝ) := by
    rw [hcard]; norm_num [α]
  have hmid : emptyObj q C α A (some (1 / 4)) = 1 / 8 := by
    rw [emptyObj_some, cutoffObj_def]
    dsimp [A, q, C]
    rw [Finset.sum_pair hne]
    have hd1 : dist (1 / 4 : ℝ) 0 ^ (2 : ℝ) = 1 / 16 := by
      rw [Real.dist_eq]; norm_num
    have hd2 : dist (1 / 4 : ℝ) (1 / 2) ^ (2 : ℝ) = 1 / 16 := by
      rw [Real.dist_eq, show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4) by ring, abs_neg]
      norm_num
    rw [hd1, hd2]
    norm_num
  have hnone : emptyObj q C α A none = 1 / 4 := by
    rw [emptyObj_none, hcard]
    norm_num [α, C]
  have hnot_opt : none ∉ emptyOptSol q C α A := by
    rw [mem_emptyOptSol_iff]
    intro h
    have hle := h (some (1 / 4))
    rw [hnone, hmid] at hle
    norm_num at hle
  exact ⟨hdiam, hα_le, hnot_opt⟩

/-- Counterexample for Lemma 27 when $\varepsilon > C/2$: in any
metric space $X$, since $\mathrm{mpd}(\mathcal{A}) \le C$ for every finite set $\mathcal{A}$ with
$|\mathcal{A}| > 1$ (Lemma 23), no instance can satisfy
$\mathrm{mpd}(\mathcal{A}) = C/2 + \varepsilon$ when $\varepsilon > C/2$. -/
theorem counterexample_lemma27_eps_gt_half_cutoff {X : Type*} [MetricSpace X]
    {q C ε : ℝ} (hq : 0 < q) (hC : 0 < C) (hε : C / 2 < ε) :
    ¬ ∃ A : Finset X, 1 < A.card ∧ mpd q C A = C / 2 + ε := by
  rintro ⟨A, hcard, hmpd⟩
  have hub : mpd q C A ≤ C := (mpd_bounds hq hC.le hcard).1.2
  linarith

end Papers.arxiv_2203_00910
