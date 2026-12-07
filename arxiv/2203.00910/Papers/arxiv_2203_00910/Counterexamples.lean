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

public import Papers.arxiv_2203_00910.PlanarAlgorithms
public import Papers.arxiv_2203_00910.CutoffComparison
public import Papers.arxiv_2203_00910.EmptyBarycenter

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2203_00910.Defs
import Papers.arxiv_2203_00910.PlanarGeometry

/-!
# Shared-Carrier Counterexamples Backing Formalization Repairs

This module collects compiled counterexamples on the shared carriers of `arXiv:2203.00910v1`,
justifying each hypothesis clarification and statement repair documented in
`Papers/arxiv_2203_00910/README.md` (`## Formalization Notes`):

* `counterexample_sphere_inter_lInf_infinite`: in the 2D real normed plane `ℝ × ℝ` (with the
  $\ell_\infty$ max norm, which is not strictly convex), two distinct points $a_1 = (-1, 0)$ and
  $a_2 = (1, 0)$ satisfy $d(a_1, a_2) \le 2 \cdot 1$, yet the intersection of their unit spheres
  is infinite (explaining `[StrictConvexSpace ℝ E]` in Algorithms 1–3 / Theorems 6, 9, and 20).
* `counterexample_sphere_inter_l1_infinite`: in the 2D real normed plane
  `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (with the $\ell_1$ Manhattan norm, explicitly mentioned in the
  manuscript proof of Theorem 6), two distinct points $a_1 = (0, 0)$ and $a_2 = (1, 1)$ satisfy
  $d(a_1, a_2) \le 2 \cdot 1$, yet the intersection of their unit spheres is infinite.
* `counterexample_drezner_no_valid_pair` & `counterexample_drezner_raw_no_valid_pair`: in
  `EuclideanSpace ℝ (Fin 2)` with $\mathcal{A} = \{(0, 0), (3, 0)\}$ and $q = C = 1$, no distinct
  pair satisfies $d(a_i, a_j)^q \le 2^q C$, so verbatim $\infty$-initialized Algorithm 1
  (`dreznerAlgoRaw`) returns `objVal = ⊤` while $\mathcal{Z}_C^*(\mathcal{A}) = 1$ (explaining
  the single-point initialization `(a₁, cutoffObj q C A a₁)` in `dreznerAlgo` and
  `improvedDreznerAlgo`).
* `counterexample_drezner_non_general_position`: in `EuclideanSpace ℝ (Fin 2)` with $q = 2$,
  $C = 1$, and a 10-point rational configuration $\mathcal{A}$ violating
  `InGeneralSpherePosition 1 A`, `dreznerAlgo` fails to find $\mathcal{Z}_C^*(\mathcal{A})$ for
  every exact classical solver `solveClassic`, proving `InGeneralSpherePosition` is necessary for
  Algorithm 1's four-subset test.
* `counterexample_theorem20_solves_empty_not_cutoff`: on the two-point planar Euclidean instance
  with $\alpha = 1/3$ and an exact classical subset-barycenter solver, Algorithm 3 computes
  $\mathcal{Z}_{C,\alpha}^*(\mathcal{A}) = 2/3 \ne 1 = \mathcal{Z}_C^*(\mathcal{A})$ (backing the
  Theorem 20 target-problem repair from $(\mathrm{Bar}_C(\mathcal{A}))$ to
  $(\mathrm{Bar}_{C,\alpha}(\mathcal{A}))$).
* `counterexample_algo3_raw_init_large_alpha`: on the two-point planar Euclidean instance with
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

/-! ### 1. Infinite Sphere Intersections Without Strict Convexity ($\ell_\infty$ and $\ell_1$) -/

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

private lemma dist_l1Pair (x₁ y₁ x₂ y₂ : ℝ) :
    dist (l1Pair x₁ y₁) (l1Pair x₂ y₂) = |x₁ - x₂| + |y₁ - y₂| := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  rfl

private lemma l1Pair_fst (x y : ℝ) : (l1Pair x y) 0 = x := rfl

/-- Counterexample for Algorithms 1–3 in the $\ell_1$ plane (`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`):
the distinct points $a_1 = (0, 0)$ and $a_2 = (1, 1)$ satisfy $d(a_1, a_2) = 2 \le 2$, yet their
unit spheres intersect in the infinite segment $\{(t, 1 - t) \mid t \in [0, 1]\}$. -/
theorem counterexample_sphere_inter_l1_infinite :
    let a₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := l1Pair 0 0
    let a₂ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := l1Pair 1 1
    Module.finrank ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) = 2 ∧
      a₁ ≠ a₂ ∧
      dist a₁ a₂ ≤ 2 * (1 : ℝ) ∧
      (Metric.sphere a₁ 1 ∩ Metric.sphere a₂ 1).Infinite ∧
      ¬ (Metric.sphere a₁ 1 ∩ Metric.sphere a₂ 1).Finite := by
  intro a₁ a₂
  have hdim : Module.finrank ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_fin_fun]
  have hne : a₁ ≠ a₂ := by
    intro h
    have h0 : a₁ 0 = a₂ 0 := congrArg (fun p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ p 0) h
    dsimp only [a₁, a₂] at h0
    rw [l1Pair_fst, l1Pair_fst] at h0
    norm_num at h0
  have hdist : dist a₁ a₂ ≤ 2 * (1 : ℝ) := by
    dsimp [a₁, a₂]
    rw [dist_l1Pair]
    norm_num
  let pts : ℕ → PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
    fun n ↦ l1Pair (1 / ((n : ℝ) + 1)) (1 - 1 / ((n : ℝ) + 1))
  have hpts_inj : Function.Injective pts := by
    intro m n h
    have hx : pts m 0 = pts n 0 := congrArg (fun p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ p 0) h
    dsimp only [pts] at hx
    rw [l1Pair_fst, l1Pair_fst] at hx
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hm.ne' hn.ne'] at hx
    have hmn : (m : ℝ) = n := by linarith
    exact_mod_cast hmn
  have hpts_mem : ∀ n : ℕ, pts n ∈ Metric.sphere a₁ 1 ∩ Metric.sphere a₂ 1 := by
    intro n
    set tn : ℝ := 1 / ((n : ℝ) + 1)
    have htn_pos : 0 < tn := by positivity
    have htn_le : tn ≤ 1 :=
      div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere]
      dsimp [pts, a₁]
      rw [dist_l1Pair, sub_zero, sub_zero, abs_of_pos htn_pos, abs_of_nonneg (by linarith)]
      ring
    · rw [Metric.mem_sphere]
      dsimp [pts, a₂]
      rw [dist_l1Pair, abs_of_nonpos (by linarith), show 1 - tn - 1 = -tn by ring, abs_neg,
        abs_of_pos htn_pos]
      ring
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
    · rw [cutoffOptVal_def]
      refine le_csInf ⟨cutoffObj 1 1 A a₁, a₁, rfl⟩ ?_
      rintro _ ⟨z, rfl⟩
      exact hlb_all z
  exact ⟨hne, hcard, hno, hobj_a1, hlb_all, hopt⟩

private noncomputable def centroidSolve (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  (B.card : ℝ)⁻¹ • ∑ b ∈ B, b

private lemma centroidSolve_apply (B : Finset (EuclideanSpace ℝ (Fin 2))) (j : Fin 2) :
    (centroidSolve B) j = (B.card : ℝ)⁻¹ * ∑ b ∈ B, b j := by
  dsimp [centroidSolve]
  rw [WithLp.ofLp_sum, Finset.sum_apply]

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

/-- Counterexample for verbatim $\infty$-initialized Algorithm 1 (`dreznerAlgoRaw`): on
$\mathcal{A} = \{(0, 0), (3, 0)\} \subseteq \mathbb{R}^2$ with $q = 1$ and $C = 1$, no distinct
pair satisfies $d(a_i, a_j)^q \le 2^q C$, so `dreznerAlgoRaw` returns `objVal = ⊤` ($\infty$)
rather than `(cutoffOptVal 1 1 A : WithTop ℝ) = 1`. -/
theorem counterexample_drezner_raw_no_valid_pair :
    let a₁ : EuclideanSpace ℝ (Fin 2) := l2Pair 0 0
    let a₂ : EuclideanSpace ℝ (Fin 2) := l2Pair 3 0
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂}
    let hA : A.Nonempty := ⟨a₁, by simp [A]⟩
    ∃ solveClassic : Finset (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2),
      (∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B.Nonempty → B ⊆ A →
        solveClassic B ∈ optSol 1 B) ∧
      (dreznerAlgoRaw 1 1 hA solveClassic).objVal = ⊤ ∧
      (dreznerAlgoRaw 1 1 hA solveClassic).objVal ≠ (cutoffOptVal 1 1 A : WithTop ℝ) := by
  intro a₁ a₂ A hA
  obtain ⟨_, _, hno, _, _, hopt⟩ := farPair_props
  refine ⟨centroidSolve, centroidSolve_mem_optSol_of_sub_farPair, ?_⟩
  have hraw := dreznerAlgoRaw_eq_of_no_pair hA centroidSolve hno
  have hval : (dreznerAlgoRaw 1 1 hA centroidSolve).objVal = ⊤ := by rw [hraw]
  refine ⟨hval, ?_⟩
  rw [hval, hopt]
  exact WithTop.top_ne_coe

/-- Counterexample for the verbatim $(\mathrm{Bar}_C(\mathcal{A}))$ target in Theorem 20: on
$\mathcal{A} = \{(0, 0), (3, 0)\} \subseteq \mathbb{R}^2$ with
$q = 1$, $C = 1$, $\alpha = 1/3$, and an exact classical subset-barycenter solver, Algorithm 3
(`emptyImprovedDreznerAlgo` and `emptyImprovedDreznerAlgoRaw`) computes
$\mathcal{Z}_{C,\alpha}^*(\mathcal{A}) = 2/3 \ne 1 = \mathcal{Z}_C^*(\mathcal{A})$, solving
$(\mathrm{Bar}_{C,\alpha}(\mathcal{A}))$ rather than $(\mathrm{Bar}_C(\mathcal{A}))$. -/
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
    · rw [emptyOptVal_def]
      refine le_csInf ⟨emptyObj 1 1 (1 / 3) A none, none, rfl⟩ ?_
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
    · rw [emptyOptVal_def]
      refine le_csInf ⟨emptyObj 1 1 (4 / 5) A (some a₁), some a₁, rfl⟩ ?_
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

/-! ### 4. Necessity of `InGeneralSpherePosition` in Algorithms 1–3 (`EuclideanSpace ℝ (Fin 2)`) -/

private lemma l2Pair_fst (x y : ℝ) : l2Pair x y 0 = x := rfl
private lemma l2Pair_snd (x y : ℝ) : l2Pair x y 1 = y := rfl

private lemma l2Pair_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    x = l2Pair (x 0) (x 1) := by
  ext i
  fin_cases i <;> rfl

private lemma dist_sq_l2Pair (x₁ y₁ x₂ y₂ : ℝ) :
    dist (l2Pair x₁ y₁) (l2Pair x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    PiLp.sub_apply, PiLp.sub_apply, l2Pair_fst, l2Pair_fst, l2Pair_snd, l2Pair_snd]

/-- Ten-point rational configuration in $\mathbb{R}^2$ failing `InGeneralSpherePosition 1`. -/
noncomputable def gpPt : Fin 10 → EuclideanSpace ℝ (Fin 2)
  | 0 => l2Pair 0 (4 / 5)
  | 1 => l2Pair 0 (-4 / 5)
  | 2 => l2Pair (1 / 20) 0
  | 3 => l2Pair (-1 / 20) 0
  | 4 => l2Pair (8 / 5) 0
  | 5 => l2Pair (7 / 5) (3 / 5)
  | 6 => l2Pair (7 / 5) (-3 / 5)
  | 7 => l2Pair (-8 / 5) 0
  | 8 => l2Pair (-7 / 5) (3 / 5)
  | 9 => l2Pair (-7 / 5) (-3 / 5)

private lemma gpPt_inj : Function.Injective gpPt := by
  intro i j h
  have hx : (gpPt i) 0 = (gpPt j) 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have hy : (gpPt i) 1 = (gpPt j) 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  fin_cases i <;> fin_cases j <;>
    simp only [gpPt, l2Pair_fst, l2Pair_snd] at hx hy <;>
    first | rfl | (exfalso; linarith)

/-- Finite 10-point demand set $\mathcal{A} \subseteq \mathbb{R}^2$ demonstrating necessity of
`InGeneralSpherePosition` in Algorithm 1. -/
noncomputable def gpA : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image gpPt

/-- Nonemptiness of the 10-point configuration `gpA`. -/
lemma gpA_nonempty : gpA.Nonempty := ⟨gpPt 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

private lemma mem_gpA_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ gpA ↔ ∃ i : Fin 10, gpPt i = x :=
  by simp [gpA]

private lemma gpA_cutoffObj_l2Pair (u v : ℝ) :
    cutoffObj 2 1 gpA (l2Pair u v) =
      min (u ^ 2 + (v - 4 / 5) ^ 2) 1 +
      min (u ^ 2 + (v + 4 / 5) ^ 2) 1 +
      min ((u - 1 / 20) ^ 2 + v ^ 2) 1 +
      min ((u + 1 / 20) ^ 2 + v ^ 2) 1 +
      min ((u - 8 / 5) ^ 2 + v ^ 2) 1 +
      min ((u - 7 / 5) ^ 2 + (v - 3 / 5) ^ 2) 1 +
      min ((u - 7 / 5) ^ 2 + (v + 3 / 5) ^ 2) 1 +
      min ((u + 8 / 5) ^ 2 + v ^ 2) 1 +
      min ((u + 7 / 5) ^ 2 + (v - 3 / 5) ^ 2) 1 +
      min ((u + 7 / 5) ^ 2 + (v + 3 / 5) ^ 2) 1 := by
  rw [cutoffObj_def, gpA, Finset.sum_image (fun i _ j _ h ↦ gpPt_inj h)]
  simp only [Real.rpow_two]
  have hsum : ∀ f : Fin 10 → ℝ, ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    intro f; simp [Fin.sum_univ_succ]; ring
  rw [hsum]
  simp only [gpPt, dist_sq_l2Pair]
  ring_nf

private lemma gpA_cutoffObj_origin : cutoffObj 2 1 gpA (l2Pair 0 0) = 1457 / 200 := by
  rw [gpA_cutoffObj_l2Pair]
  norm_num

private lemma gpA_cutoffObj_symm_x (u v : ℝ) :
    cutoffObj 2 1 gpA (l2Pair (-u) v) = cutoffObj 2 1 gpA (l2Pair u v) := by
  rw [gpA_cutoffObj_l2Pair, gpA_cutoffObj_l2Pair]
  have s : ∀ a b : ℝ, (-a - b) ^ 2 = (a + b) ^ 2 ∧ (-a + b) ^ 2 = (a - b) ^ 2 := fun a b ↦
    ⟨by ring, by ring⟩
  simp only [neg_sq, (s u (1 / 20)).1, (s u (1 / 20)).2, (s u (8 / 5)).1, (s u (8 / 5)).2,
    (s u (7 / 5)).1, (s u (7 / 5)).2]
  ring

private lemma gpA_cutoffObj_symm_y (u v : ℝ) :
    cutoffObj 2 1 gpA (l2Pair u (-v)) = cutoffObj 2 1 gpA (l2Pair u v) := by
  rw [gpA_cutoffObj_l2Pair, gpA_cutoffObj_l2Pair]
  have s : ∀ a b : ℝ, (-a - b) ^ 2 = (a + b) ^ 2 ∧ (-a + b) ^ 2 = (a - b) ^ 2 := fun a b ↦
    ⟨by ring, by ring⟩
  simp only [neg_sq, (s v (4 / 5)).1, (s v (4 / 5)).2, (s v (3 / 5)).1, (s v (3 / 5)).2]
  ring

private lemma gpA_not_inGeneralSpherePosition :
    ¬ InGeneralSpherePosition (1 : ℝ) gpA := by
  intro hgp
  let c : EuclideanSpace ℝ (Fin 2) := l2Pair (3 / 5) 0
  have hmem : ∀ i : Fin 10, i = 0 ∨ i = 1 ∨ i = 4 →
      gpPt i ∈ (gpA : Set _) ∩ Metric.sphere c 1 := by
    intro i hi
    refine ⟨mem_gpA_iff.mpr ⟨i, rfl⟩, Metric.mem_sphere.mpr ?_⟩
    have hsq : dist (gpPt i) c ^ 2 = 1 := by
      rcases hi with rfl | rfl | rfl <;>
        · simp [gpPt, c, dist_sq_l2Pair]; norm_num
    nlinarith only [hsq, dist_nonneg (x := gpPt i) (y := c)]
  have hsub : (({gpPt 0, gpPt 1, gpPt 4} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) ⊆
      (gpA : Set _) ∩ Metric.sphere c 1 := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmem 0 (Or.inl rfl)
    · exact hmem 1 (Or.inr (Or.inl rfl))
    · exact hmem 4 (Or.inr (Or.inr rfl))
  have h01 : gpPt 0 ≠ gpPt 1 := gpPt_inj.ne (by decide)
  have h04 : gpPt 0 ≠ gpPt 4 := gpPt_inj.ne (by decide)
  have h14 : gpPt 1 ≠ gpPt 4 := gpPt_inj.ne (by decide)
  have hcard : ({gpPt 0, gpPt 1, gpPt 4} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h04]), Finset.card_pair h14]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hcard] at hle
  have hgp_c := hgp c
  omega

private lemma min_one_add_min_one_ge' {a b k : ℝ} (hk1 : k ≤ 2)
    (ha : k - 1 ≤ a) (hb : k - 1 ≤ b) (hab : k ≤ a + b) :
    k ≤ min a 1 + min b 1 := by
  by_cases h1 : 1 ≤ a <;> by_cases h2 : 1 ≤ b
  · rw [min_eq_right h1, min_eq_right h2]; linarith
  · rw [min_eq_right h1]; linarith [le_min hb (by linarith : k - 1 ≤ 1)]
  · rw [min_eq_right h2]; linarith [le_min ha (by linarith : k - 1 ≤ 1)]
  · rw [min_eq_left (le_of_not_ge h1), min_eq_left (le_of_not_ge h2)]; exact hab

private lemma gpA_lower_of_x_ge_aux (u v : ℝ) (hu : 19 / 100 ≤ u) (hv : 0 ≤ v) :
    (1459 / 200 : ℝ) ≤ cutoffObj 2 1 gpA (l2Pair u v) := by
  rw [gpA_cutoffObj_l2Pair]
  have h7 : 1 ≤ (u + 8 / 5) ^ 2 + v ^ 2 := by nlinarith only [hu, sq_nonneg v]
  have h8 : 1 ≤ (u + 7 / 5) ^ 2 + (v - 3 / 5) ^ 2 := by
    nlinarith only [hu, sq_nonneg (v - 3 / 5)]
  have h9 : 1 ≤ (u + 7 / 5) ^ 2 + (v + 3 / 5) ^ 2 := by nlinarith only [hu, hv]
  rw [min_eq_right h7, min_eq_right h8, min_eq_right h9]
  rcases le_or_gt u (2 / 5) with hu1 | hu1
  · have h4 : 1 ≤ (u - 8 / 5) ^ 2 + v ^ 2 := by nlinarith only [hu1, sq_nonneg v]
    have h5 : 1 ≤ (u - 7 / 5) ^ 2 + (v - 3 / 5) ^ 2 := by
      nlinarith only [hu1, sq_nonneg (v - 3 / 5)]
    have h6 : 1 ≤ (u - 7 / 5) ^ 2 + (v + 3 / 5) ^ 2 := by nlinarith only [hu1, hv]
    rw [min_eq_right h4, min_eq_right h5, min_eq_right h6]
    rcases le_or_gt v (3 / 10) with hv1 | hv1
    · have h01 : (12861 / 10000 : ℝ) ≤
          min (u ^ 2 + (v - 4 / 5) ^ 2) 1 + min (u ^ 2 + (v + 4 / 5) ^ 2) 1 :=
        min_one_add_min_one_ge' (by norm_num) (by nlinarith only [hu, hv1])
          (by nlinarith only [hu, hv]) (by nlinarith only [hu, sq_nonneg v])
      have h2m : (196 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
        le_min (by nlinarith only [hu, sq_nonneg v]) (by norm_num)
      have h3m : (576 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
        le_min (by nlinarith only [hu, sq_nonneg v]) (by norm_num)
      linarith
    · have ht1 : 1 ≤ u ^ 2 + (v + 4 / 5) ^ 2 := by nlinarith only [hv1, sq_nonneg u]
      rw [min_eq_right ht1]
      rcases le_or_gt v (3 / 5) with hv2 | hv2
      · have h0m : (761 / 10000 : ℝ) ≤ min (u ^ 2 + (v - 4 / 5) ^ 2) 1 :=
          le_min (by nlinarith only [hu, hv2]) (by norm_num)
        have h2m : (1096 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu, hv1]) (by norm_num)
        have h3m : (1476 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu, hv1]) (by norm_num)
        linarith
      · have h0m : (0 : ℝ) ≤ min (u ^ 2 + (v - 4 / 5) ^ 2) 1 :=
          le_min (by positivity) (by norm_num)
        have h2m : (3796 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu, hv2]) (by norm_num)
        have h3m : (4176 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu, hv2]) (by norm_num)
        linarith
  · rcases le_or_gt u (3 / 5) with hu2 | hu2
    · have h4 : 1 ≤ (u - 8 / 5) ^ 2 + v ^ 2 := by nlinarith only [hu2, sq_nonneg v]
      rw [min_eq_right h4]
      rcases le_or_gt v (2 / 5) with hv1 | hv1
      · have h01 : (132 / 100 : ℝ) ≤
            min (u ^ 2 + (v - 4 / 5) ^ 2) 1 + min (u ^ 2 + (v + 4 / 5) ^ 2) 1 :=
          min_one_add_min_one_ge' (by norm_num) (by nlinarith only [hu1, hv1])
            (by nlinarith only [hu1, hv]) (by nlinarith only [hu1, sq_nonneg v])
        have h56 : (168 / 100 : ℝ) ≤
            min ((u - 7 / 5) ^ 2 + (v - 3 / 5) ^ 2) 1 +
              min ((u - 7 / 5) ^ 2 + (v + 3 / 5) ^ 2) 1 :=
          min_one_add_min_one_ge' (by norm_num) (by nlinarith only [hu2, hv1])
            (by nlinarith only [hu2, hv]) (by nlinarith only [hu2, sq_nonneg v])
        have h2m : (1225 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu1, sq_nonneg v]) (by norm_num)
        have h3m : (2025 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu1, sq_nonneg v]) (by norm_num)
        linarith
      · have ht1 : 1 ≤ u ^ 2 + (v + 4 / 5) ^ 2 := by nlinarith only [hv1, sq_nonneg u]
        have ht6 : 1 ≤ (u - 7 / 5) ^ 2 + (v + 3 / 5) ^ 2 := by
          nlinarith only [hv1, sq_nonneg (u - 7 / 5)]
        rw [min_eq_right ht1, min_eq_right ht6]
        have h0m : (16 / 100 : ℝ) ≤ min (u ^ 2 + (v - 4 / 5) ^ 2) 1 :=
          le_min (by nlinarith only [hu1, sq_nonneg (v - 4 / 5)]) (by norm_num)
        have h5m : (64 / 100 : ℝ) ≤ min ((u - 7 / 5) ^ 2 + (v - 3 / 5) ^ 2) 1 :=
          le_min (by nlinarith only [hu2, sq_nonneg (v - 3 / 5)]) (by norm_num)
        have h2m : (2825 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu1, hv1]) (by norm_num)
        have h3m : (3625 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu1, hv1]) (by norm_num)
        linarith
    · rcases le_or_gt u (4 / 5) with hu3 | hu3
      · have h4m : (64 / 100 : ℝ) ≤ min ((u - 8 / 5) ^ 2 + v ^ 2) 1 :=
          le_min (by nlinarith only [hu3, sq_nonneg v]) (by norm_num)
        have h56 : (136 / 100 : ℝ) ≤
            min ((u - 7 / 5) ^ 2 + (v - 3 / 5) ^ 2) 1 +
              min ((u - 7 / 5) ^ 2 + (v + 3 / 5) ^ 2) 1 :=
          min_one_add_min_one_ge' (by norm_num) (by nlinarith only [hu3, sq_nonneg (v - 3 / 5)])
            (by nlinarith only [hu3, hv]) (by nlinarith only [hu3, sq_nonneg v])
        rcases le_or_gt v (3 / 10) with hv1 | hv1
        · have h01 : (161 / 100 : ℝ) ≤
              min (u ^ 2 + (v - 4 / 5) ^ 2) 1 + min (u ^ 2 + (v + 4 / 5) ^ 2) 1 :=
            min_one_add_min_one_ge' (by norm_num) (by nlinarith only [hu2, hv1])
              (by nlinarith only [hu2, hv]) (by nlinarith only [hu2, sq_nonneg v])
          have h2m : (3025 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
            le_min (by nlinarith only [hu2, sq_nonneg v]) (by norm_num)
          have h3m : (4225 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
            le_min (by nlinarith only [hu2, sq_nonneg v]) (by norm_num)
          linarith
        · have ht1 : 1 ≤ u ^ 2 + (v + 4 / 5) ^ 2 := by nlinarith only [hv1, sq_nonneg u]
          rw [min_eq_right ht1]
          rcases le_or_gt v (2 / 5) with hv2 | hv2
          · have h0m : (52 / 100 : ℝ) ≤ min (u ^ 2 + (v - 4 / 5) ^ 2) 1 :=
              le_min (by nlinarith only [hu2, hv2]) (by norm_num)
            have h2m : (3925 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
              le_min (by nlinarith only [hu2, hv1]) (by norm_num)
            have h3m : (5125 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
              le_min (by nlinarith only [hu2, hv1]) (by norm_num)
            linarith
          · have h0m : (36 / 100 : ℝ) ≤ min (u ^ 2 + (v - 4 / 5) ^ 2) 1 :=
              le_min (by nlinarith only [hu2, sq_nonneg (v - 4 / 5)]) (by norm_num)
            have h2m : (4625 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
              le_min (by nlinarith only [hu2, hv2]) (by norm_num)
            have h3m : (5825 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
              le_min (by nlinarith only [hu2, hv2]) (by norm_num)
            linarith
      · rcases le_or_gt u (21 / 20) with hu4 | hu4
        · have h4m : (3025 / 10000 : ℝ) ≤ min ((u - 8 / 5) ^ 2 + v ^ 2) 1 :=
            le_min (by nlinarith only [hu4, sq_nonneg v]) (by norm_num)
          have h56 : (965 / 1000 : ℝ) ≤
              min ((u - 7 / 5) ^ 2 + (v - 3 / 5) ^ 2) 1 +
                min ((u - 7 / 5) ^ 2 + (v + 3 / 5) ^ 2) 1 :=
            min_one_add_min_one_ge' (by norm_num)
              (by linarith [sq_nonneg (u - 7 / 5), sq_nonneg (v - 3 / 5)])
              (by linarith [sq_nonneg (u - 7 / 5), sq_nonneg (v + 3 / 5)])
              (by nlinarith only [hu4, sq_nonneg v])
          rcases le_or_gt v (2 / 5) with hv1 | hv1
          · have h01 : (180 / 100 : ℝ) ≤
                min (u ^ 2 + (v - 4 / 5) ^ 2) 1 + min (u ^ 2 + (v + 4 / 5) ^ 2) 1 :=
              min_one_add_min_one_ge' (by norm_num) (by nlinarith only [hu3, hv1])
                (by nlinarith only [hu3, hv]) (by nlinarith only [hu3, sq_nonneg v])
            have h2m : (5625 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
              le_min (by nlinarith only [hu3, sq_nonneg v]) (by norm_num)
            have h3m : (7225 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
              le_min (by nlinarith only [hu3, sq_nonneg v]) (by norm_num)
            linarith
          · have ht1 : 1 ≤ u ^ 2 + (v + 4 / 5) ^ 2 := by nlinarith only [hv1, sq_nonneg u]
            rw [min_eq_right ht1]
            have h0m : (64 / 100 : ℝ) ≤ min (u ^ 2 + (v - 4 / 5) ^ 2) 1 :=
              le_min (by nlinarith only [hu3, sq_nonneg (v - 4 / 5)]) (by norm_num)
            have h2m : (7225 / 10000 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v ^ 2) 1 :=
              le_min (by nlinarith only [hu3, hv1]) (by norm_num)
            have h3m : (8825 / 10000 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v ^ 2) 1 :=
              le_min (by nlinarith only [hu3, hv1]) (by norm_num)
            linarith
        · have h0 : 1 ≤ u ^ 2 + (v - 4 / 5) ^ 2 := by
            nlinarith only [hu4, sq_nonneg (v - 4 / 5)]
          have h1 : 1 ≤ u ^ 2 + (v + 4 / 5) ^ 2 := by
            nlinarith only [hu4, sq_nonneg (v + 4 / 5)]
          have h2 : 1 ≤ (u - 1 / 20) ^ 2 + v ^ 2 := by nlinarith only [hu4, sq_nonneg v]
          have h3 : 1 ≤ (u + 1 / 20) ^ 2 + v ^ 2 := by nlinarith only [hu4, sq_nonneg v]
          have h4m : (0 : ℝ) ≤ min ((u - 8 / 5) ^ 2 + v ^ 2) 1 :=
            le_min (by positivity) (by norm_num)
          have h56 : (72 / 100 : ℝ) ≤
              min ((u - 7 / 5) ^ 2 + (v - 3 / 5) ^ 2) 1 +
                min ((u - 7 / 5) ^ 2 + (v + 3 / 5) ^ 2) 1 :=
            min_one_add_min_one_ge' (by norm_num)
              (by linarith [sq_nonneg (u - 7 / 5), sq_nonneg (v - 3 / 5)])
              (by linarith [sq_nonneg (u - 7 / 5), sq_nonneg (v + 3 / 5)])
              (by nlinarith only [sq_nonneg (u - 7 / 5), sq_nonneg v])
          rw [min_eq_right h0, min_eq_right h1, min_eq_right h2, min_eq_right h3]
          linarith

private lemma gpA_lower_of_abs_x (u v : ℝ) (hu : 19 / 100 ≤ |u|) :
    (1459 / 200 : ℝ) ≤ cutoffObj 2 1 gpA (l2Pair u v) := by
  have hsymm_v : ∀ u' v' : ℝ, 19 / 100 ≤ u' →
      (1459 / 200 : ℝ) ≤ cutoffObj 2 1 gpA (l2Pair u' v') := by
    intro u' v' hu'
    rcases le_total 0 v' with hv' | hv'
    · exact gpA_lower_of_x_ge_aux u' v' hu' hv'
    · rw [← gpA_cutoffObj_symm_y]
      exact gpA_lower_of_x_ge_aux u' (-v') hu' (neg_nonneg.mpr hv')
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu; exact hsymm_v u v hu
  · rw [abs_of_nonpos hu0] at hu; rw [← gpA_cutoffObj_symm_x]; exact hsymm_v (-u) v hu

private lemma gpA_lower_of_abs_y (u v : ℝ) (hu : |u| ≤ 1 / 20) (hv : 13 / 50 ≤ |v|) :
    (1459 / 200 : ℝ) ≤ cutoffObj 2 1 gpA (l2Pair u v) := by
  have haux : ∀ v' : ℝ, 13 / 50 ≤ v' →
      (1459 / 200 : ℝ) ≤ cutoffObj 2 1 gpA (l2Pair u v') := by
    intro v' hv'
    rw [gpA_cutoffObj_l2Pair]
    obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
    have h4 : 1 ≤ (u - 8 / 5) ^ 2 + v' ^ 2 := by nlinarith only [hu_hi, sq_nonneg v']
    have h5 : 1 ≤ (u - 7 / 5) ^ 2 + (v' - 3 / 5) ^ 2 := by
      nlinarith only [hu_hi, sq_nonneg (v' - 3 / 5)]
    have h6 : 1 ≤ (u - 7 / 5) ^ 2 + (v' + 3 / 5) ^ 2 := by
      nlinarith only [hu_hi, sq_nonneg (v' + 3 / 5)]
    have h7 : 1 ≤ (u + 8 / 5) ^ 2 + v' ^ 2 := by nlinarith only [hu_lo, sq_nonneg v']
    have h8 : 1 ≤ (u + 7 / 5) ^ 2 + (v' - 3 / 5) ^ 2 := by
      nlinarith only [hu_lo, sq_nonneg (v' - 3 / 5)]
    have h9 : 1 ≤ (u + 7 / 5) ^ 2 + (v' + 3 / 5) ^ 2 := by
      nlinarith only [hu_lo, sq_nonneg (v' + 3 / 5)]
    have h1 : 1 ≤ u ^ 2 + (v' + 4 / 5) ^ 2 := by nlinarith only [hv', sq_nonneg u]
    rw [min_eq_right h1, min_eq_right h4, min_eq_right h5, min_eq_right h6,
      min_eq_right h7, min_eq_right h8, min_eq_right h9]
    rcases le_or_gt v' (2 / 5) with hv1 | hv1
    · have h0m : (16 / 100 : ℝ) ≤ min (u ^ 2 + (v' - 4 / 5) ^ 2) 1 :=
        le_min (by nlinarith only [hv1, sq_nonneg u]) (by norm_num)
      have h2m : (169 / 2500 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v' ^ 2) 1 :=
        le_min (by nlinarith only [hv', sq_nonneg (u - 1 / 20)]) (by norm_num)
      have h3m : (169 / 2500 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v' ^ 2) 1 :=
        le_min (by nlinarith only [hv', sq_nonneg (u + 1 / 20)]) (by norm_num)
      linarith
    · have h0m : (0 : ℝ) ≤ min (u ^ 2 + (v' - 4 / 5) ^ 2) 1 :=
        le_min (by positivity) (by norm_num)
      have h2m : (16 / 100 : ℝ) ≤ min ((u - 1 / 20) ^ 2 + v' ^ 2) 1 :=
        le_min (by nlinarith only [hv1, sq_nonneg (u - 1 / 20)]) (by norm_num)
      have h3m : (16 / 100 : ℝ) ≤ min ((u + 1 / 20) ^ 2 + v' ^ 2) 1 :=
        le_min (by nlinarith only [hv1, sq_nonneg (u + 1 / 20)]) (by norm_num)
      linarith
  rcases le_total 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0] at hv; exact haux v hv
  · rw [abs_of_nonpos hv0] at hv; rw [← gpA_cutoffObj_symm_y]; exact haux (-v) hv

private lemma gpA_lower_mem (i : Fin 10) :
    (1459 / 200 : ℝ) ≤ cutoffObj 2 1 gpA (gpPt i) := by
  fin_cases i
  · exact gpA_lower_of_abs_y 0 (4 / 5) (by norm_num) (by norm_num)
  · exact gpA_lower_of_abs_y 0 (-4 / 5) (by norm_num) (by norm_num)
  · dsimp [gpPt]; rw [gpA_cutoffObj_l2Pair]; norm_num
  · dsimp [gpPt]; rw [gpA_cutoffObj_l2Pair]; norm_num
  · exact gpA_lower_of_abs_x (8 / 5) 0 (by norm_num)
  · exact gpA_lower_of_abs_x (7 / 5) (3 / 5) (by norm_num)
  · exact gpA_lower_of_abs_x (7 / 5) (-3 / 5) (by norm_num)
  · exact gpA_lower_of_abs_x (-8 / 5) 0 (by norm_num)
  · exact gpA_lower_of_abs_x (-7 / 5) (3 / 5) (by norm_num)
  · exact gpA_lower_of_abs_x (-7 / 5) (-3 / 5) (by norm_num)

private lemma mem_activePts_gpA_iff (c : EuclideanSpace ℝ (Fin 2)) (i : Fin 10) :
    gpPt i ∈ activePts 2 1 gpA c ↔
      (c 0 - gpPt i 0) ^ 2 + (c 1 - gpPt i 1) ^ 2 ≤ 1 := by
  rw [mem_activePts_iff, mem_gpA_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨⟨i, rfl⟩, ?_⟩⟩
  · rw [l2Pair_eq_coords c, l2Pair_eq_coords (gpPt i), Real.rpow_two, dist_sq_l2Pair] at h
    exact h
  · rw [l2Pair_eq_coords c, l2Pair_eq_coords (gpPt i), Real.rpow_two, dist_sq_l2Pair]
    exact h

private lemma lt_one_mem_of_fourCand {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {c p₁ p₂ x : EuclideanSpace ℝ (Fin 2)}
    (hc : c ∈ Metric.sphere p₁ 1 ∩ Metric.sphere p₂ 1)
    {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hT : T ∈ fourCandSubsets S p₁ p₂) (hxS : x ∈ S) (hdist : dist c x < 1) : x ∈ T := by
  have hxp1 : x ≠ p₁ := fun h ↦ absurd (h ▸ Metric.mem_sphere.mp hc.1) hdist.ne
  have hxp2 : x ≠ p₂ := fun h ↦ absurd (h ▸ Metric.mem_sphere.mp hc.2) hdist.ne
  classical
  rw [mem_fourCandSubsets_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact hxS
  · exact Finset.mem_erase.mpr ⟨hxp1, hxS⟩
  · exact Finset.mem_erase.mpr ⟨hxp2, hxS⟩
  · exact Finset.mem_erase.mpr ⟨hxp2, Finset.mem_erase.mpr ⟨hxp1, hxS⟩⟩

private lemma fourCand_subset_active {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hT : T ∈ fourCandSubsets S p₁ p₂) : T ⊆ S := by
  classical
  rw [mem_fourCandSubsets_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact Finset.Subset.rfl
  · exact Finset.erase_subset _ _
  · exact Finset.erase_subset _ _
  · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

private lemma fourCand_diff_subset {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)} {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hT : T ∈ fourCandSubsets S p₁ p₂) (hxS : x ∈ S) (hxT : x ∉ T) : x = p₁ ∨ x = p₂ := by
  classical
  rw [mem_fourCandSubsets_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact absurd hxS hxT
  · exact Or.inl (by_contra fun h ↦ hxT (Finset.mem_erase.mpr ⟨h, hxS⟩))
  · exact Or.inr (by_contra fun h ↦ hxT (Finset.mem_erase.mpr ⟨h, hxS⟩))
  · by_cases h1 : x = p₁
    · exact Or.inl h1
    · exact Or.inr (by_contra fun h2 ↦
        hxT (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hxS⟩⟩))

private lemma gpA_not_01 {p₁ p₂ c : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ gpA) (hp₂ : p₂ ∈ gpA) (hp_ne : p₁ ≠ p₂)
    (hc : c ∈ Metric.sphere p₁ 1 ∩ Metric.sphere p₂ 1)
    {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hTS : T ⊆ activePts 2 1 gpA c)
    (hnot_35 : ¬ (c 0 = 3 / 5 ∧ c 1 = 0)) (hnot_m35 : ¬ (c 0 = -3 / 5 ∧ c 1 = 0))
    (h0T : gpPt 0 ∈ T) (h1T : gpPt 1 ∈ T) : False := by
  have hs0 := (mem_activePts_gpA_iff c 0).mp (hTS h0T)
  have hs1 := (mem_activePts_gpA_iff c 1).mp (hTS h1T)
  simp only [gpPt, l2Pair_fst, l2Pair_snd, sub_zero] at hs0 hs1
  have hs_sum : (c 0) ^ 2 + (c 1) ^ 2 ≤ 9 / 25 := by linarith
  have hno_outer : ∀ i : Fin 10, (i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) →
      gpPt i ∉ activePts 2 1 gpA c := by
    intro i hi hiS
    have hsi := (mem_activePts_gpA_iff c i).mp hiS
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [gpPt, l2Pair_fst, l2Pair_snd, sub_zero] at hsi
      exact hnot_35 ⟨by nlinarith only [hs0, hs1, hsi], by nlinarith only [hs0, hs1, hsi]⟩
    · simp only [gpPt, l2Pair_fst, l2Pair_snd] at hsi
      exact hnot_35 ⟨by nlinarith only [hs0, hs1, hsi], by nlinarith only [hs0, hs1, hsi]⟩
    · simp only [gpPt, l2Pair_fst, l2Pair_snd] at hsi
      exact hnot_35 ⟨by nlinarith only [hs0, hs1, hsi], by nlinarith only [hs0, hs1, hsi]⟩
    · simp only [gpPt, l2Pair_fst, l2Pair_snd, sub_zero] at hsi
      exact hnot_m35 ⟨by nlinarith only [hs0, hs1, hsi], by nlinarith only [hs0, hs1, hsi]⟩
    · simp only [gpPt, l2Pair_fst, l2Pair_snd] at hsi
      exact hnot_m35 ⟨by nlinarith only [hs0, hs1, hsi], by nlinarith only [hs0, hs1, hsi]⟩
    · simp only [gpPt, l2Pair_fst, l2Pair_snd] at hsi
      exact hnot_m35 ⟨by nlinarith only [hs0, hs1, hsi], by nlinarith only [hs0, hs1, hsi]⟩
  have hsp_mem : ∀ p : EuclideanSpace ℝ (Fin 2), c ∈ Metric.sphere p 1 →
      p ∈ gpA → p = gpPt 0 ∨ p = gpPt 1 := by
    intro p hcp hpA
    obtain ⟨i, rfl⟩ := mem_gpA_iff.mp hpA
    have hd_sq : (c 0 - gpPt i 0) ^ 2 + (c 1 - gpPt i 1) ^ 2 = 1 := by
      have hd := Metric.mem_sphere.mp hcp
      have heq := dist_sq_l2Pair (c 0) (c 1) (gpPt i 0) (gpPt i 1)
      rw [← l2Pair_eq_coords c, ← l2Pair_eq_coords (gpPt i), hd, one_pow] at heq
      exact heq.symm
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; simp only [gpPt, l2Pair_fst, l2Pair_snd, sub_zero] at hd_sq
      nlinarith only [hs_sum, hd_sq, sq_nonneg (c 0)]
    · exfalso; simp only [gpPt, l2Pair_fst, l2Pair_snd, sub_zero] at hd_sq
      nlinarith only [hs_sum, hd_sq, sq_nonneg (c 0)]
    · exact absurd ((mem_activePts_gpA_iff c 4).mpr hd_sq.le) (hno_outer 4 (by tauto))
    · exact absurd ((mem_activePts_gpA_iff c 5).mpr hd_sq.le) (hno_outer 5 (by tauto))
    · exact absurd ((mem_activePts_gpA_iff c 6).mpr hd_sq.le) (hno_outer 6 (by tauto))
    · exact absurd ((mem_activePts_gpA_iff c 7).mpr hd_sq.le) (hno_outer 7 (by tauto))
    · exact absurd ((mem_activePts_gpA_iff c 8).mpr hd_sq.le) (hno_outer 8 (by tauto))
    · exact absurd ((mem_activePts_gpA_iff c 9).mpr hd_sq.le) (hno_outer 9 (by tauto))
  have hs_sphere : ∀ {i : Fin 10}, c ∈ Metric.sphere (gpPt i) 1 →
      (c 0 - gpPt i 0) ^ 2 + (c 1 - gpPt i 1) ^ 2 = 1 := by
    intro i hci
    have heq := dist_sq_l2Pair (c 0) (c 1) (gpPt i 0) (gpPt i 1)
    rw [← l2Pair_eq_coords c, ← l2Pair_eq_coords (gpPt i), Metric.mem_sphere.mp hci, one_pow] at heq
    exact heq.symm
  rcases hsp_mem p₁ hc.1 hp₁ with rfl | rfl <;>
    rcases hsp_mem p₂ hc.2 hp₂ with rfl | rfl
  · exact absurd rfl hp_ne
  · have hc0 := hs_sphere hc.1
    have hc1 := hs_sphere hc.2
    simp only [gpPt, l2Pair_fst, l2Pair_snd, sub_zero] at hc0 hc1
    have hcy0 : c 1 = 0 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq (c 0) (3 / 5) (by rw [hcy0] at hc0; linarith) with h35 | hm35
    · exact hnot_35 ⟨h35, hcy0⟩
    · exact hnot_m35 ⟨by linarith, hcy0⟩
  · have hc0 := hs_sphere hc.2
    have hc1 := hs_sphere hc.1
    simp only [gpPt, l2Pair_fst, l2Pair_snd, sub_zero] at hc0 hc1
    have hcy0 : c 1 = 0 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq (c 0) (3 / 5) (by rw [hcy0] at hc0; linarith) with h35 | hm35
    · exact hnot_35 ⟨h35, hcy0⟩
    · exact hnot_m35 ⟨by linarith, hcy0⟩
  · exact absurd rfl hp_ne

private lemma gpA_not_23 {p₁ p₂ c : EuclideanSpace ℝ (Fin 2)}
    (hc : c ∈ Metric.sphere p₁ 1 ∩ Metric.sphere p₂ 1)
    {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hT : T ∈ fourCandSubsets (activePts 2 1 gpA c) p₁ p₂)
    (hTS : T ⊆ activePts 2 1 gpA c)
    (hnot_35 : ¬ (c 0 = 3 / 5 ∧ c 1 = 0)) (hnot_m35 : ¬ (c 0 = -3 / 5 ∧ c 1 = 0))
    (hTR : ¬ ∃ r ∈ T, r = gpPt 4 ∨ r = gpPt 5 ∨ r = gpPt 6)
    (hTL : ¬ ∃ l ∈ T, l = gpPt 7 ∨ l = gpPt 8 ∨ l = gpPt 9)
    (h0T : gpPt 0 ∉ T) (h1T : gpPt 1 ∉ T) (h2T : gpPt 2 ∈ T) (h3T : gpPt 3 ∈ T) : False := by
  have hs2 := (mem_activePts_gpA_iff c 2).mp (hTS h2T)
  have hs3 := (mem_activePts_gpA_iff c 3).mp (hTS h3T)
  simp only [gpPt, l2Pair_fst, l2Pair_snd, sub_zero] at hs2 hs3
  have hlt1_not : ∀ i : Fin 10, (i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9) → ¬ ((c 0 - gpPt i 0) ^ 2 + (c 1 - gpPt i 1) ^ 2 < 1) := by
    intro i hi hlt
    have hiS : gpPt i ∈ activePts 2 1 gpA c := (mem_activePts_gpA_iff c i).mpr hlt.le
    have hdist : dist c (gpPt i) < 1 := by
      by_contra hge
      push Not at hge
      have heq := dist_sq_l2Pair (c 0) (c 1) (gpPt i 0) (gpPt i 1)
      rw [← l2Pair_eq_coords c, ← l2Pair_eq_coords (gpPt i)] at heq
      nlinarith only [hge, heq, hlt]
    have hiT := lt_one_mem_of_fourCand hc hT hiS hdist
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0T hiT
    · exact h1T hiT
    · exact hTR ⟨_, hiT, Or.inl rfl⟩
    · exact hTR ⟨_, hiT, Or.inr (Or.inl rfl)⟩
    · exact hTR ⟨_, hiT, Or.inr (Or.inr rfl)⟩
    · exact hTL ⟨_, hiT, Or.inl rfl⟩
    · exact hTL ⟨_, hiT, Or.inr (Or.inl rfl)⟩
    · exact hTL ⟨_, hiT, Or.inr (Or.inr rfl)⟩
  have hge0 : 1 ≤ (c 0) ^ 2 + (c 1 - 4 / 5) ^ 2 := by
    by_contra hlt; push Not at hlt
    exact hlt1_not 0 (Or.inl rfl) (by simp only [gpPt, l2Pair_fst, l2Pair_snd]; linarith)
  have hge1 : 1 ≤ (c 0) ^ 2 + (c 1 + 4 / 5) ^ 2 := by
    by_contra hlt; push Not at hlt
    exact hlt1_not 1 (Or.inr (Or.inl rfl)) (by simp only [gpPt, l2Pair_fst, l2Pair_snd]; linarith)
  have quad_arc : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y < 2 / 5 → 3 / 5 < x → x ≤ 19 / 20 →
      1 ≤ x ^ 2 + (y - 4 / 5) ^ 2 → (x - 8 / 5) ^ 2 + y ^ 2 < 1 := by
    intro x y hx0 hy0 hy hx_gt hx_le hcirc
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · nlinarith only [hx_gt, hx_le]
    · have hq : (3 / 5 + 3 / 4 * y) ^ 2 ≤ x ^ 2 := by nlinarith only [hcirc, hy0, hy]
      have hxl : 3 / 5 + 3 / 4 * y ≤ x := by nlinarith only [hq, hx0, hy0]
      nlinarith only [hxl, hx_le, hy_pos, hy]
  rcases le_total 0 (c 0) with hcx0 | hcx0 <;> rcases le_total 0 (c 1) with hcy0 | hcy0
  · have hcy_ub : c 1 < 2 / 5 := by nlinarith only [hs3, hge0, hcx0]
    have hcx_ge : 3 / 5 < c 0 := by
      by_contra hle; push Not at hle
      exact hnot_35 ⟨by nlinarith only [hle, hge0, hcy0, hcx0, hcy_ub],
        by nlinarith only [hle, hge0, hcy0, hcx0, hcy_ub]⟩
    have hcx_le : c 0 ≤ 19 / 20 := by nlinarith only [hs3, sq_nonneg (c 1)]
    have h4_lt := quad_arc (c 0) (c 1) hcx0 hcy0 hcy_ub hcx_ge hcx_le hge0
    exact hlt1_not 4 (by tauto) (by simp only [gpPt, l2Pair_fst, l2Pair_snd]; linarith)
  · have hcy_lb : -2 / 5 < c 1 := by nlinarith only [hs3, hge1, hcx0]
    have hcx_ge : 3 / 5 < c 0 := by
      by_contra hle; push Not at hle
      exact hnot_35 ⟨by nlinarith only [hle, hge1, hcy0, hcx0, hcy_lb],
        by nlinarith only [hle, hge1, hcy0, hcx0, hcy_lb]⟩
    have hcx_le : c 0 ≤ 19 / 20 := by nlinarith only [hs3, sq_nonneg (c 1)]
    have h4_lt := quad_arc (c 0) (-c 1) hcx0 (neg_nonneg.mpr hcy0) (by linarith) hcx_ge hcx_le
      (by linarith only [hge1, show (-c 1 - 4 / 5) ^ 2 = (c 1 + 4 / 5) ^ 2 by ring])
    have h4_lt' : (c 0 - 8 / 5) ^ 2 + (c 1) ^ 2 < 1 := by linarith only [h4_lt, neg_sq (c 1)]
    exact hlt1_not 4 (by tauto) (by simp only [gpPt, l2Pair_fst, l2Pair_snd]; linarith)
  · have hcy_ub : c 1 < 2 / 5 := by nlinarith only [hs2, hge0, hcx0]
    have hcx_le : c 0 < -3 / 5 := by
      by_contra hle; push Not at hle
      exact hnot_m35 ⟨by nlinarith only [hle, hge0, hcy0, hcx0, hcy_ub],
        by nlinarith only [hle, hge0, hcy0, hcx0, hcy_ub]⟩
    have hcx_ge : -19 / 20 ≤ c 0 := by nlinarith only [hs2, sq_nonneg (c 1)]
    have h7_lt := quad_arc (-c 0) (c 1) (neg_nonneg.mpr hcx0) hcy0 hcy_ub (by linarith)
      (by linarith) (by linarith only [hge0, neg_sq (c 0)])
    have h7_lt' : (c 0 + 8 / 5) ^ 2 + (c 1) ^ 2 < 1 := by
      linarith only [h7_lt, show (-c 0 - 8 / 5) ^ 2 = (c 0 + 8 / 5) ^ 2 by ring]
    exact hlt1_not 7 (by tauto) (by simp only [gpPt, l2Pair_fst, l2Pair_snd]; linarith)
  · have hcy_lb : -2 / 5 < c 1 := by nlinarith only [hs2, hge1, hcx0]
    have hcx_le : c 0 < -3 / 5 := by
      by_contra hle; push Not at hle
      exact hnot_m35 ⟨by nlinarith only [hle, hge1, hcy0, hcx0, hcy_lb],
        by nlinarith only [hle, hge1, hcy0, hcx0, hcy_lb]⟩
    have hcx_ge : -19 / 20 ≤ c 0 := by nlinarith only [hs2, sq_nonneg (c 1)]
    have h7_lt := quad_arc (-c 0) (-c 1) (neg_nonneg.mpr hcx0) (neg_nonneg.mpr hcy0)
      (by linarith) (by linarith) (by linarith)
      (by linarith only [hge1, neg_sq (c 0), show (-c 1 - 4 / 5) ^ 2 = (c 1 + 4 / 5) ^ 2 by ring])
    have h7_lt' : (c 0 + 8 / 5) ^ 2 + (c 1) ^ 2 < 1 := by
      linarith only [h7_lt, neg_sq (c 1), show (-c 0 - 8 / 5) ^ 2 = (c 0 + 8 / 5) ^ 2 by ring]
    exact hlt1_not 7 (by tauto) (by simp only [gpPt, l2Pair_fst, l2Pair_snd]; linarith)

private lemma gpA_cand_lower {p₁ p₂ c : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ gpA) (hp₂ : p₂ ∈ gpA) (hp_ne : p₁ ≠ p₂)
    (hc : c ∈ Metric.sphere p₁ 1 ∩ Metric.sphere p₂ 1)
    {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hT : T ∈ fourCandSubsets (activePts 2 1 gpA c) p₁ p₂) (hT_ne : T.Nonempty) :
    (1459 / 200 : ℝ) ≤ cutoffObj 2 1 gpA (centroidSolve T) := by
  set S := activePts 2 1 gpA c
  have hTS : T ⊆ S := fourCand_subset_active hT
  have hTA : T ⊆ gpA := hTS.trans (activePts_subset 2 1 gpA c)
  have isR_mem : ∀ x : EuclideanSpace ℝ (Fin 2),
      (x = gpPt 4 ∨ x = gpPt 5 ∨ x = gpPt 6) → 7 / 5 ≤ x 0 := by
    rintro x (rfl | rfl | rfl) <;> simp [gpPt, l2Pair_fst]; norm_num
  have isL_mem : ∀ x : EuclideanSpace ℝ (Fin 2),
      (x = gpPt 7 ∨ x = gpPt 8 ∨ x = gpPt 9) → x 0 ≤ -7 / 5 := by
    rintro x (rfl | rfl | rfl) <;> simp [gpPt, l2Pair_fst]; norm_num
  have hRL_disj : ∀ r ∈ S, ∀ l ∈ S,
      (r = gpPt 4 ∨ r = gpPt 5 ∨ r = gpPt 6) →
      (l = gpPt 7 ∨ l = gpPt 8 ∨ l = gpPt 9) → False := by
    intro r hr l hl hrr hll
    have hcr : dist c r ≤ 1 := by
      have hsq := (mem_activePts_iff.mp hr).2
      rw [Real.rpow_two] at hsq
      nlinarith only [hsq, dist_nonneg (x := c) (y := r)]
    have hcl : dist c l ≤ 1 := by
      have hsq := (mem_activePts_iff.mp hl).2
      rw [Real.rpow_two] at hsq
      nlinarith only [hsq, dist_nonneg (x := c) (y := l)]
    have hrl : dist r l ≤ 2 :=
      (dist_triangle r c l).trans (by rw [dist_comm r c]; linarith)
    have hr0 : 7 / 5 ≤ r 0 := isR_mem r hrr
    have hl0 : l 0 ≤ -7 / 5 := isL_mem l hll
    have hdist_sq : (r 0 - l 0) ^ 2 ≤ dist r l ^ 2 := by
      have heq := dist_sq_l2Pair (r 0) (r 1) (l 0) (l 1)
      rw [← l2Pair_eq_coords r, ← l2Pair_eq_coords l] at heq
      nlinarith only [heq, sq_nonneg (r 1 - l 1)]
    nlinarith only [hdist_sq, hrl, hr0, hl0, dist_nonneg (x := r) (y := l)]
  by_cases hTR : ∃ r ∈ T, r = gpPt 4 ∨ r = gpPt 5 ∨ r = gpPt 6
  · obtain ⟨r, hrT, hrr⟩ := hTR
    have hT_noL : ∀ x ∈ T, ¬ (x = gpPt 7 ∨ x = gpPt 8 ∨ x = gpPt 9) := fun x hxT hxl ↦
      hRL_disj r (hTS hrT) x (hTS hxT) hrr hxl
    have hT_sub7 : T ⊆ {gpPt 0, gpPt 1, gpPt 2, gpPt 3, gpPt 4, gpPt 5, gpPt 6} := by
      intro x hxT
      obtain ⟨i, rfl⟩ := mem_gpA_iff.mp (hTA hxT)
      fin_cases i
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · exact absurd (Or.inl rfl) (hT_noL _ hxT)
      · exact absurd (Or.inr (Or.inl rfl)) (hT_noL _ hxT)
      · exact absurd (Or.inr (Or.inr rfl)) (hT_noL _ hxT)
    have hcard_le : T.card ≤ 7 := by
      refine (Finset.card_le_card hT_sub7).trans ?_
      have c1 := Finset.card_insert_le (gpPt 0) {gpPt 1, gpPt 2, gpPt 3, gpPt 4, gpPt 5, gpPt 6}
      have c2 := Finset.card_insert_le (gpPt 1) {gpPt 2, gpPt 3, gpPt 4, gpPt 5, gpPt 6}
      have c3 := Finset.card_insert_le (gpPt 2) {gpPt 3, gpPt 4, gpPt 5, gpPt 6}
      have c4 := Finset.card_insert_le (gpPt 3) {gpPt 4, gpPt 5, gpPt 6}
      have c5 := Finset.card_insert_le (gpPt 4) {gpPt 5, gpPt 6}
      have c6 := Finset.card_insert_le (gpPt 5) {gpPt 6}
      simp only [Finset.card_singleton] at c6
      omega
    have hsum_nonneg : ∀ x ∈ T.erase (gpPt 3), 0 ≤ x 0 := by
      intro x hx
      obtain ⟨hx_ne, hxT⟩ := Finset.mem_erase.mp hx
      obtain ⟨i, rfl⟩ := mem_gpA_iff.mp (hTA hxT)
      fin_cases i <;> first
        | exact absurd rfl hx_ne
        | exact absurd (Or.inl rfl) (hT_noL _ hxT)
        | exact absurd (Or.inr (Or.inl rfl)) (hT_noL _ hxT)
        | exact absurd (Or.inr (Or.inr rfl)) (hT_noL _ hxT)
        | (simp only [gpPt, l2Pair_fst]; norm_num)
    have hr_er : r ∈ T.erase (gpPt 3) := Finset.mem_erase.mpr ⟨by
      rintro rfl; rcases hrr with h | h | h <;> exact absurd (gpPt_inj h) (by decide), hrT⟩
    have hsum_er : 7 / 5 ≤ ∑ x ∈ T.erase (gpPt 3), x 0 :=
      (isR_mem r hrr).trans (Finset.single_le_sum hsum_nonneg hr_er)
    have hsum_T : 27 / 20 ≤ ∑ x ∈ T, x 0 := by
      by_cases h3 : gpPt 3 ∈ T
      · rw [← Finset.add_sum_erase T (fun x ↦ x 0) h3]
        have h30 : (gpPt 3) 0 = -1 / 20 := by rw [gpPt, l2Pair_fst]
        linarith
      · rw [Finset.erase_eq_of_notMem h3] at hsum_er; linarith
    have hc_pos : (0 : ℝ) < T.card := by exact_mod_cast hT_ne.card_pos
    have hcx_ge : 19 / 100 ≤ (centroidSolve T) 0 := by
      rw [centroidSolve_apply, ← div_eq_inv_mul, le_div_iff₀ hc_pos]
      have hcard_r : (T.card : ℝ) ≤ 7 := by exact_mod_cast hcard_le
      nlinarith only [hsum_T, hcard_r]
    rw [l2Pair_eq_coords (centroidSolve T)]
    exact gpA_lower_of_abs_x _ _ (le_trans hcx_ge (le_abs_self _))
  · by_cases hTL : ∃ l ∈ T, l = gpPt 7 ∨ l = gpPt 8 ∨ l = gpPt 9
    · obtain ⟨l, hlT, hll⟩ := hTL
      have hT_noR : ∀ x ∈ T, ¬ (x = gpPt 4 ∨ x = gpPt 5 ∨ x = gpPt 6) := fun x hxT hxr ↦
        hTR ⟨x, hxT, hxr⟩
      have hT_sub7 : T ⊆ {gpPt 0, gpPt 1, gpPt 2, gpPt 3, gpPt 7, gpPt 8, gpPt 9} := by
        intro x hxT
        obtain ⟨i, rfl⟩ := mem_gpA_iff.mp (hTA hxT)
        fin_cases i
        · simp
        · simp
        · simp
        · simp
        · exact absurd (Or.inl rfl) (hT_noR _ hxT)
        · exact absurd (Or.inr (Or.inl rfl)) (hT_noR _ hxT)
        · exact absurd (Or.inr (Or.inr rfl)) (hT_noR _ hxT)
        · simp
        · simp
        · simp
      have hcard_le : T.card ≤ 7 := by
        refine (Finset.card_le_card hT_sub7).trans ?_
        have c1 := Finset.card_insert_le (gpPt 0) {gpPt 1, gpPt 2, gpPt 3, gpPt 7, gpPt 8, gpPt 9}
        have c2 := Finset.card_insert_le (gpPt 1) {gpPt 2, gpPt 3, gpPt 7, gpPt 8, gpPt 9}
        have c3 := Finset.card_insert_le (gpPt 2) {gpPt 3, gpPt 7, gpPt 8, gpPt 9}
        have c4 := Finset.card_insert_le (gpPt 3) {gpPt 7, gpPt 8, gpPt 9}
        have c5 := Finset.card_insert_le (gpPt 7) {gpPt 8, gpPt 9}
        have c6 := Finset.card_insert_le (gpPt 8) {gpPt 9}
        simp only [Finset.card_singleton] at c6
        omega
      have hsum_nonpos : ∀ x ∈ T.erase (gpPt 2), x 0 ≤ 0 := by
        intro x hx
        obtain ⟨hx_ne, hxT⟩ := Finset.mem_erase.mp hx
        obtain ⟨i, rfl⟩ := mem_gpA_iff.mp (hTA hxT)
        fin_cases i <;> first
          | exact absurd rfl hx_ne
          | exact absurd (Or.inl rfl) (hT_noR _ hxT)
          | exact absurd (Or.inr (Or.inl rfl)) (hT_noR _ hxT)
          | exact absurd (Or.inr (Or.inr rfl)) (hT_noR _ hxT)
          | (simp only [gpPt, l2Pair_fst]; norm_num)
      have hl_er : l ∈ T.erase (gpPt 2) := Finset.mem_erase.mpr ⟨by
        rintro rfl; rcases hll with h | h | h <;> exact absurd (gpPt_inj h) (by decide), hlT⟩
      have hsum_er : ∑ x ∈ T.erase (gpPt 2), x 0 ≤ -7 / 5 := by
        have hneg := Finset.single_le_sum (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0)
          (fun x hx ↦ neg_nonneg.mpr (hsum_nonpos x hx)) hl_er
        simp only [Finset.sum_neg_distrib] at hneg
        linarith [isL_mem l hll]
      have hsum_T : ∑ x ∈ T, x 0 ≤ -27 / 20 := by
        by_cases h2 : gpPt 2 ∈ T
        · rw [← Finset.add_sum_erase T (fun x ↦ x 0) h2]
          have h20 : (gpPt 2) 0 = 1 / 20 := by rw [gpPt, l2Pair_fst]
          linarith
        · rw [Finset.erase_eq_of_notMem h2] at hsum_er; linarith
      have hc_pos : (0 : ℝ) < T.card := by exact_mod_cast hT_ne.card_pos
      have hcx_le : (centroidSolve T) 0 ≤ -19 / 100 := by
        rw [centroidSolve_apply, ← div_eq_inv_mul, div_le_iff₀ hc_pos]
        have hcard_r : (T.card : ℝ) ≤ 7 := by exact_mod_cast hcard_le
        nlinarith only [hsum_T, hcard_r]
      rw [l2Pair_eq_coords (centroidSolve T)]
      exact gpA_lower_of_abs_x _ _ (le_trans (by linarith) (neg_le_abs _))
    · have hT_subI : T ⊆ {gpPt 0, gpPt 1, gpPt 2, gpPt 3} := by
        intro x hxT
        obtain ⟨i, rfl⟩ := mem_gpA_iff.mp (hTA hxT)
        fin_cases i
        · simp
        · simp
        · simp
        · simp
        · exact absurd ⟨_, hxT, Or.inl rfl⟩ hTR
        · exact absurd ⟨_, hxT, Or.inr (Or.inl rfl)⟩ hTR
        · exact absurd ⟨_, hxT, Or.inr (Or.inr rfl)⟩ hTR
        · exact absurd ⟨_, hxT, Or.inl rfl⟩ hTL
        · exact absurd ⟨_, hxT, Or.inr (Or.inl rfl)⟩ hTL
        · exact absurd ⟨_, hxT, Or.inr (Or.inr rfl)⟩ hTL
      have hnot_pair : ∀ i j k : Fin 10, i ≠ j → i ≠ k → j ≠ k →
          (gpPt i = p₁ ∨ gpPt i = p₂) → (gpPt j = p₁ ∨ gpPt j = p₂) →
          (gpPt k = p₁ ∨ gpPt k = p₂) → False := by
        intro i j k hij hik hjk hi hj hk
        have hcard : ({gpPt i, gpPt j, gpPt k} : Finset _).card ≤ ({p₁, p₂} : Finset _).card :=
          Finset.card_le_card fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl <;> assumption
        have h3 : ({gpPt i, gpPt j, gpPt k} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [gpPt_inj.ne hij, gpPt_inj.ne hik]),
            Finset.card_pair (gpPt_inj.ne hjk)]
        have h2 := Finset.card_le_two (a := p₁) (b := p₂)
        omega
      have hnot_35 : ¬ (c 0 = 3 / 5 ∧ c 1 = 0) := by
        rintro ⟨hcx, hcy⟩
        have hS4 : gpPt 4 ∈ S := (mem_activePts_gpA_iff c 4).mpr (by
          rw [hcx, hcy]; simp only [gpPt, l2Pair_fst, l2Pair_snd]; norm_num)
        have hS5 : gpPt 5 ∈ S := (mem_activePts_gpA_iff c 5).mpr (by
          rw [hcx, hcy]; simp only [gpPt, l2Pair_fst, l2Pair_snd]; norm_num)
        have hS6 : gpPt 6 ∈ S := (mem_activePts_gpA_iff c 6).mpr (by
          rw [hcx, hcy]; simp only [gpPt, l2Pair_fst, l2Pair_snd]; norm_num)
        exact hnot_pair 4 5 6 (by decide) (by decide) (by decide)
          (fourCand_diff_subset hT hS4 fun h ↦ hTR ⟨_, h, Or.inl rfl⟩)
          (fourCand_diff_subset hT hS5 fun h ↦ hTR ⟨_, h, Or.inr (Or.inl rfl)⟩)
          (fourCand_diff_subset hT hS6 fun h ↦ hTR ⟨_, h, Or.inr (Or.inr rfl)⟩)
      have hnot_m35 : ¬ (c 0 = -3 / 5 ∧ c 1 = 0) := by
        rintro ⟨hcx, hcy⟩
        have hS7 : gpPt 7 ∈ S := (mem_activePts_gpA_iff c 7).mpr (by
          rw [hcx, hcy]; simp only [gpPt, l2Pair_fst, l2Pair_snd]; norm_num)
        have hS8 : gpPt 8 ∈ S := (mem_activePts_gpA_iff c 8).mpr (by
          rw [hcx, hcy]; simp only [gpPt, l2Pair_fst, l2Pair_snd]; norm_num)
        have hS9 : gpPt 9 ∈ S := (mem_activePts_gpA_iff c 9).mpr (by
          rw [hcx, hcy]; simp only [gpPt, l2Pair_fst, l2Pair_snd]; norm_num)
        exact hnot_pair 7 8 9 (by decide) (by decide) (by decide)
          (fourCand_diff_subset hT hS7 fun h ↦ hTL ⟨_, h, Or.inl rfl⟩)
          (fourCand_diff_subset hT hS8 fun h ↦ hTL ⟨_, h, Or.inr (Or.inl rfl)⟩)
          (fourCand_diff_subset hT hS9 fun h ↦ hTL ⟨_, h, Or.inr (Or.inr rfl)⟩)
      have hc_pos : (0 : ℝ) < T.card := by exact_mod_cast hT_ne.card_pos
      have hcx_abs : |(centroidSolve T) 0| ≤ 1 / 20 := by
        have hmem_x : ∀ x ∈ T, (-1 / 20 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 20 := by
          intro x hxT
          have hm := hT_subI hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;>
            simp [gpPt, l2Pair_fst] <;> norm_num
        have hsum_lo : ∑ _x ∈ T, (-1 / 20 : ℝ) ≤ ∑ x ∈ T, x 0 :=
          Finset.sum_le_sum fun x hx ↦ (hmem_x x hx).1
        have hsum_hi : ∑ x ∈ T, x 0 ≤ ∑ _x ∈ T, (1 / 20 : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ (hmem_x x hx).2
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum_lo hsum_hi
        rw [centroidSolve_apply, ← div_eq_inv_mul]
        exact abs_le.mpr ⟨(le_div_iff₀ hc_pos).mpr (by linarith),
          (div_le_iff₀ hc_pos).mpr (by linarith)⟩
      by_cases h0 : gpPt 0 ∈ T
      · have h1 : gpPt 1 ∉ T := fun h ↦
          gpA_not_01 hp₁ hp₂ hp_ne hc hTS hnot_35 hnot_m35 h0 h
        have hsub3 : T ⊆ {gpPt 0, gpPt 2, gpPt 3} := by
          intro x hxT
          have hm := hT_subI hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hxT h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hcard3 : T.card ≤ 3 := by
          refine (Finset.card_le_card hsub3).trans ?_
          have c1 := Finset.card_insert_le (gpPt 0) {gpPt 2, gpPt 3}
          have c2 := Finset.card_insert_le (gpPt 2) {gpPt 3}
          simp only [Finset.card_singleton] at c2
          omega
        have hy_nn : ∀ x ∈ T.erase (gpPt 0), 0 ≤ x 1 := by
          intro x hx
          obtain ⟨hxne, hxT⟩ := Finset.mem_erase.mp hx
          have hm := hsub3 hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact absurd rfl hxne
          · simp [gpPt, l2Pair_snd]
          · simp [gpPt, l2Pair_snd]
        have hsum_y : 4 / 5 ≤ ∑ x ∈ T, x 1 := by
          rw [← Finset.add_sum_erase T (fun x ↦ x 1) h0]
          have hy0 : (gpPt 0) 1 = 4 / 5 := by simp [gpPt, l2Pair_snd]
          have hrest : 0 ≤ ∑ x ∈ T.erase (gpPt 0), x 1 := Finset.sum_nonneg hy_nn
          linarith
        have hcy_ge : 13 / 50 ≤ (centroidSolve T) 1 := by
          rw [centroidSolve_apply, ← div_eq_inv_mul, le_div_iff₀ hc_pos]
          have hcard_r : (T.card : ℝ) ≤ 3 := by exact_mod_cast hcard3
          nlinarith only [hsum_y, hcard_r]
        rw [l2Pair_eq_coords (centroidSolve T)]
        exact gpA_lower_of_abs_y _ _ hcx_abs (le_trans hcy_ge (le_abs_self _))
      · by_cases h1 : gpPt 1 ∈ T
        · have hsub3 : T ⊆ {gpPt 1, gpPt 2, gpPt 3} := by
            intro x hxT
            have hm := hT_subI hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl
            · exact absurd hxT h0
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have hcard3 : T.card ≤ 3 := by
            refine (Finset.card_le_card hsub3).trans ?_
            have c1 := Finset.card_insert_le (gpPt 1) {gpPt 2, gpPt 3}
            have c2 := Finset.card_insert_le (gpPt 2) {gpPt 3}
            simp only [Finset.card_singleton] at c2
            omega
          have hy_np : ∀ x ∈ T.erase (gpPt 1), x 1 ≤ 0 := by
            intro x hx
            obtain ⟨hxne, hxT⟩ := Finset.mem_erase.mp hx
            have hm := hsub3 hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact absurd rfl hxne
            · simp [gpPt, l2Pair_snd]
            · simp [gpPt, l2Pair_snd]
          have hsum_y : ∑ x ∈ T, x 1 ≤ -4 / 5 := by
            rw [← Finset.add_sum_erase T (fun x ↦ x 1) h1]
            have hy1 : (gpPt 1) 1 = -4 / 5 := by simp [gpPt, l2Pair_snd]
            have hrest : ∑ x ∈ T.erase (gpPt 1), x 1 ≤ 0 := Finset.sum_nonpos hy_np
            linarith
          have hcy_le : (centroidSolve T) 1 ≤ -13 / 50 := by
            rw [centroidSolve_apply, ← div_eq_inv_mul, div_le_iff₀ hc_pos]
            have hcard_r : (T.card : ℝ) ≤ 3 := by exact_mod_cast hcard3
            nlinarith only [hsum_y, hcard_r]
          rw [l2Pair_eq_coords (centroidSolve T)]
          exact gpA_lower_of_abs_y _ _ hcx_abs (le_trans (by linarith) (neg_le_abs _))
        · by_cases h2 : gpPt 2 ∈ T
          · have h3 : gpPt 3 ∉ T := fun h ↦
              gpA_not_23 hc hT hTS hnot_35 hnot_m35 hTR hTL h0 h1 h2 h
            have hTeq : T = {gpPt 2} := by
              ext x; simp only [Finset.mem_singleton]
              refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h2⟩
              have hm := hT_subI hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact absurd hx h0
              · exact absurd hx h1
              · rfl
              · exact absurd hx h3
            have hcs : centroidSolve T = gpPt 2 := by rw [hTeq]; simp [centroidSolve]
            rw [hcs]; exact gpA_lower_mem 2
          · obtain ⟨x, hx⟩ := hT_ne
            have h3 : gpPt 3 ∈ T := by
              have hm := hT_subI hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact absurd hx h0
              · exact absurd hx h1
              · exact absurd hx h2
              · exact hx
            have hTeq : T = {gpPt 3} := by
              ext y; simp only [Finset.mem_singleton]
              refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h3⟩
              have hm := hT_subI hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact absurd hy h0
              · exact absurd hy h1
              · exact absurd hy h2
              · rfl
            have hcs : centroidSolve T = gpPt 3 := by rw [hTeq]; simp [centroidSolve]
            rw [hcs]; exact gpA_lower_mem 3

/-- Counterexample showing `InGeneralSpherePosition` is necessary in Algorithm 1 / Theorem 6
(`PlanarAlgorithms.dreznerAlgo_correct_and_solverCalls_le`): on the 10-point rational Euclidean
configuration `gpA ⊆ EuclideanSpace ℝ (Fin 2)` with $q = 2$ and $C = 1$, five points lie on
`Metric.sphere (l2Pair (3 / 5) 0) 1` (so `¬ InGeneralSpherePosition 1 gpA`), and for every exact
classical subset-barycenter solver `solveClassic`, `dreznerAlgo 2 1 hA solveClassic` outputs
`objVal ≥ 1459 / 200 > 1457 / 200 ≥ cutoffOptVal 2 1 gpA` and `barycenter ∉ cutoffOptSol 2 1 gpA`.
-/
theorem counterexample_drezner_non_general_position :
    let A := gpA
    let hA : A.Nonempty := gpA_nonempty
    A.card = 10 ∧
      ¬ InGeneralSpherePosition ((1 : ℝ) ^ (1 / (2 : ℝ))) A ∧
      cutoffOptVal 2 1 A ≤ 1457 / 200 ∧
      ∀ solveClassic : Finset (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2),
        (∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B.Nonempty → B ⊆ A →
          solveClassic B ∈ optSol 2 B) →
        (1459 / 200 : ℝ) ≤ (dreznerAlgo 2 1 hA solveClassic).objVal ∧
        (dreznerAlgo 2 1 hA solveClassic).objVal ≠ cutoffOptVal 2 1 A ∧
        (dreznerAlgo 2 1 hA solveClassic).barycenter ∉ cutoffOptSol 2 1 A := by
  intro A hA
  have hcard : A.card = 10 := by
    dsimp [A, gpA]
    rw [Finset.card_image_of_injective _ gpPt_inj, Finset.card_fin]
  have hgp : ¬ InGeneralSpherePosition ((1 : ℝ) ^ (1 / (2 : ℝ))) A := by
    simpa [A] using gpA_not_inGeneralSpherePosition
  have hopt_le : cutoffOptVal 2 1 A ≤ 1457 / 200 := by
    calc cutoffOptVal 2 1 A ≤ cutoffObj 2 1 A (l2Pair 0 0) :=
          cutoffOptVal_le_cutoffObj zero_le_one 2 A (l2Pair 0 0)
      _ = 1457 / 200 := gpA_cutoffObj_origin
  refine ⟨hcard, hgp, hopt_le, fun solveClassic hsolve ↦ ?_⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simp [finrank_euclideanSpace]
  have hinv := dreznerAlgo_barycenter_mem_of_invariant hdim zero_lt_one hA solveClassic
    (fun x ↦ (1459 / 200 : ℝ) ≤ cutoffObj 2 1 gpA x)
    (fun a ha ↦ by obtain ⟨i, rfl⟩ := mem_gpA_iff.mp ha; exact gpA_lower_mem i)
    (fun {ai aj c T} hai haj hne hc hT hT_ne ↦ by
      have hT_sub : T ⊆ gpA := (fourCand_subset_active hT).trans (activePts_subset 2 1 gpA c)
      have h1 := hsolve T hT_ne hT_sub
      rw [(centroid_mem_optSol_sq_and_convexHull hT_ne).1, Set.mem_singleton_iff] at h1
      rw [h1]
      exact gpA_cand_lower hai haj hne (by simpa using hc) hT hT_ne)
  have hobj_eq : (dreznerAlgo 2 1 hA solveClassic).objVal =
      cutoffObj 2 1 A (dreznerAlgo 2 1 hA solveClassic).barycenter := hinv.1
  have hobj_lb : (1459 / 200 : ℝ) ≤ (dreznerAlgo 2 1 hA solveClassic).objVal := by
    rw [hobj_eq]; exact hinv.2
  have hne : (dreznerAlgo 2 1 hA solveClassic).objVal ≠ cutoffOptVal 2 1 A := by linarith
  have hnot_sol : (dreznerAlgo 2 1 hA solveClassic).barycenter ∉ cutoffOptSol 2 1 A := by
    intro hmem
    have hval := (mem_cutoffOptSol_iff_eq_cutoffOptVal zero_le_one 2 A _).mp hmem
    linarith
  exact ⟨hobj_lb, hne, hnot_sol⟩

end Papers.arxiv_2203_00910
