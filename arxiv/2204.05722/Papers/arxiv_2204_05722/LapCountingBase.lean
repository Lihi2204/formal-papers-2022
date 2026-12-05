module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05722.MinMax

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Lap-Number Recursion `(ln-main)` and Binary Boundary Defects

Formalizes the lap-number recursion `(ln-main)` and intrinsic binary boundary defects
$\alpha_\nu^i, \beta_\nu^i \in \{0, 1\}$ for Amigó and Giménez, *"A simplified algorithm for the
topological entropy of multimodal maps"*, `arXiv:2204.05722v1`:

- Lap-number recursion `(ln-main)`: `ncard_critPts_eq`, `lapNumber_iterate_eq`,
  `lapNumber_iterate_zero`, `lapNumber_iterate_one`, `lapNumber_iterate_succ`, and
  `lapNumber_iterate_monotone`.
- Intrinsic binary boundary defects `leftBoundaryDefect` and `rightBoundaryDefect`, their
  `[0, 1]` bounds, strict-monotonicity evaluation rules, vanishing under `IsBoundaryAnchored`,
  and a non-vacuity witness realizing value `1` (`exists_boundaryDefects_eq_one`).

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:455-458` (`ln-main`): `lapNumber_iterate_eq`,
  `lapNumber_iterate_one`, `lapNumber_iterate_succ`, `lapNumber_iterate_monotone`.
- `SIMPLIFIEDALGOarXiv2022.tex:526-535` (`sinu2`): `leftBoundaryDefect`, `rightBoundaryDefect`,
  `leftBoundaryDefect_le_one`, `rightBoundaryDefect_le_one`,
  `leftBoundaryDefect_eq_zero_of_isBoundaryAnchored`,
  `rightBoundaryDefect_eq_zero_of_isBoundaryAnchored`.

## Formalization Notes

None for these results.
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### Lap-Number Recursion `(ln-main)` -/

section LapNumberRecursion

variable {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}

private lemma ncard_biUnion_finset {ι : Type*} (t : Finset ι) {s : ι → Set ℝ}
    (hs : ∀ x ∈ t, (s x).Finite) (hd : (t : Set ι).PairwiseDisjoint s) :
    (⋃ x ∈ t, s x).ncard = ∑ x ∈ t, (s x).ncard := by
  change (⋃ x ∈ (t : Set ι), s x).ncard = ∑ x ∈ t, (s x).ncard
  rw [Set.Finite.ncard_biUnion t.finite_toSet hs hd]
  exact finsum_mem_coe_finset (fun x ↦ (s x).ncard) t

/-- Cardinality of `critPts f a b c n` equals the cumulative sum of `sumTransversal` over
`μ < n`. -/
theorem ncard_critPts_eq (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    (critPts f a b c n).ncard = ∑ μ ∈ Finset.range n, sumTransversal f a b c μ := by
  classical
  let T : Finset (ℕ × Fin l) := Finset.range n ×ˢ Finset.univ
  have hU : critPts f a b c n = ⋃ p ∈ T, transversalPts f a b c p.2 p.1 := by
    ext x
    simp only [critPts_eq_biUnion_transversalPts, mem_iUnion, exists_prop,
      Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true, T]
    exact ⟨fun ⟨μ, hμ, k, hx⟩ ↦ ⟨(μ, k), hμ, hx⟩, fun ⟨⟨μ, k⟩, hμ, hx⟩ ↦ ⟨μ, hμ, k, hx⟩⟩
  rw [hU, ncard_biUnion_finset T (fun p _ ↦ hf.finite_transversalPts p.2 p.1)
    ((transversalPts_pairwiseDisjoint hf).subset (subset_univ _)), Finset.sum_product]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [sumTransversal_def, transversalCount_def]

/-- Exact lap-number formula for iterates $f^n$: $\ell(f^n) = 1 + \sum_{\mu=0}^{n-1} s_\mu$
(valid for all $n \ge 0$). -/
theorem lapNumber_iterate_eq (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    Dynamics.lapNumber (f^[n]) a b = 1 + ∑ μ ∈ Finset.range n, sumTransversal f a b c μ := by
  rw [hf.lapNumber_iterate_eq_one_add_ncard_critPts n, ncard_critPts_eq hf n]

/-- At $n = 0$, the identity map $f^0$ on $[a, b]$ has lap number $1$. -/
theorem lapNumber_iterate_zero (hf : IsMultimodal f a b l c posShape) :
    Dynamics.lapNumber (f^[0]) a b = 1 := by
  rw [lapNumber_iterate_eq hf 0, Finset.range_zero, Finset.sum_empty, add_zero]

/-- At $n = 1$, an $l$-modal map has lap number $1 + l$. -/
theorem lapNumber_iterate_one (hf : IsMultimodal f a b l c posShape) :
    Dynamics.lapNumber (f^[1]) a b = 1 + l := by
  rw [lapNumber_iterate_eq hf 1, Finset.sum_range_one, sumTransversal_zero hf]

/-- One-step lap-number recursion: $\ell(f^{n+1}) = \ell(f^n) + s_n$. -/
theorem lapNumber_iterate_succ (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    Dynamics.lapNumber (f^[n + 1]) a b =
      Dynamics.lapNumber (f^[n]) a b + sumTransversal f a b c n := by
  rw [lapNumber_iterate_eq hf (n + 1), Finset.sum_range_succ, ← add_assoc,
    ← lapNumber_iterate_eq hf n]

/-- Monotonicity of lap numbers under iteration: $m \le n \implies \ell(f^m) \le \ell(f^n)$. -/
theorem lapNumber_iterate_monotone (hf : IsMultimodal f a b l c posShape) {m n : ℕ}
    (hmn : m ≤ n) :
    Dynamics.lapNumber (f^[m]) a b ≤ Dynamics.lapNumber (f^[n]) a b := by
  rw [lapNumber_iterate_eq hf m, lapNumber_iterate_eq hf n]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) 1

end LapNumberRecursion

/-! ### Binary Boundary Defects $\alpha_\nu^i$ and $\beta_\nu^i$ -/

section BoundaryDefects

/-- Left boundary defect $\alpha_\nu^i \in \{0, 1\}$ for $f^\nu$ relative to the critical value
$c_i$: equal to `1` when $f^\nu$ is strictly increasing near $a$ with $c_i \le f^\nu(a)$ or
strictly decreasing near $a$ with $f^\nu(a) \le c_i$, and `0` otherwise. -/
noncomputable def leftBoundaryDefect (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) : ℕ := by
  classical
  exact
    if ∃ v ∈ Ioc a b, StrictMonoOn (f^[ν]) (Icc a v) then
      if c i ≤ f^[ν] a then 1 else 0
    else if ∃ v ∈ Ioc a b, StrictAntiOn (f^[ν]) (Icc a v) then
      if f^[ν] a ≤ c i then 1 else 0
    else 0

/-- Definitional expansion of `leftBoundaryDefect`. -/
theorem leftBoundaryDefect_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) :
    leftBoundaryDefect f a b c i ν = by
      classical
      exact
        if ∃ v ∈ Ioc a b, StrictMonoOn (f^[ν]) (Icc a v) then
          if c i ≤ f^[ν] a then 1 else 0
        else if ∃ v ∈ Ioc a b, StrictAntiOn (f^[ν]) (Icc a v) then
          if f^[ν] a ≤ c i then 1 else 0
        else 0 := by
  unfold leftBoundaryDefect; rfl

/-- Right boundary defect $\beta_\nu^i \in \{0, 1\}$ for $f^\nu$ relative to the critical value
$c_i$: equal to `1` when $f^\nu$ is strictly increasing near $b$ with $f^\nu(b) \le c_i$ or
strictly decreasing near $b$ with $c_i \le f^\nu(b)$, and `0` otherwise. -/
noncomputable def rightBoundaryDefect (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) : ℕ := by
  classical
  exact
    if ∃ u ∈ Ico a b, StrictMonoOn (f^[ν]) (Icc u b) then
      if f^[ν] b ≤ c i then 1 else 0
    else if ∃ u ∈ Ico a b, StrictAntiOn (f^[ν]) (Icc u b) then
      if c i ≤ f^[ν] b then 1 else 0
    else 0

/-- Definitional expansion of `rightBoundaryDefect`. -/
theorem rightBoundaryDefect_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) :
    rightBoundaryDefect f a b c i ν = by
      classical
      exact
        if ∃ u ∈ Ico a b, StrictMonoOn (f^[ν]) (Icc u b) then
          if f^[ν] b ≤ c i then 1 else 0
        else if ∃ u ∈ Ico a b, StrictAntiOn (f^[ν]) (Icc u b) then
          if c i ≤ f^[ν] b then 1 else 0
        else 0 := by
  unfold rightBoundaryDefect; rfl

/-- The left boundary defect $\alpha_\nu^i$ is binary ($\le 1$). -/
theorem leftBoundaryDefect_le_one (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) : leftBoundaryDefect f a b c i ν ≤ 1 := by
  classical
  rw [leftBoundaryDefect_def]
  split_ifs <;> omega

/-- The right boundary defect $\beta_\nu^i$ is binary ($\le 1$). -/
theorem rightBoundaryDefect_le_one (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (i : Fin l) (ν : ℕ) : rightBoundaryDefect f a b c i ν ≤ 1 := by
  classical
  rw [rightBoundaryDefect_def]
  split_ifs <;> omega

private lemma not_exists_strictAntiOn_right_of_strictMonoOn {g : ℝ → ℝ} {a b v : ℝ}
    (hv : v ∈ Ioc a b) (hmono : StrictMonoOn g (Icc a v)) :
    ¬ ∃ v' ∈ Ioc a b, StrictAntiOn g (Icc a v') := by
  rintro ⟨v', hv', hanti⟩
  have ham : a < min v v' := lt_min hv.1 hv'.1
  have h1 := hmono ⟨le_rfl, hv.1.le⟩ ⟨ham.le, min_le_left _ _⟩ ham
  have h2 := hanti ⟨le_rfl, hv'.1.le⟩ ⟨ham.le, min_le_right _ _⟩ ham
  linarith

private lemma not_exists_strictMonoOn_left_of_strictAntiOn {g : ℝ → ℝ} {a b u : ℝ}
    (hu : u ∈ Ico a b) (hanti : StrictAntiOn g (Icc u b)) :
    ¬ ∃ u' ∈ Ico a b, StrictMonoOn g (Icc u' b) := by
  rintro ⟨u', hu', hmono⟩
  have hmb : max u u' < b := max_lt hu.2 hu'.2
  have h1 := hanti ⟨le_max_left _ _, hmb.le⟩ ⟨hu.2.le, le_rfl⟩ hmb
  have h2 := hmono ⟨le_max_right _ _, hmb.le⟩ ⟨hu'.2.le, le_rfl⟩ hmb
  linarith

/-- Evaluation of `leftBoundaryDefect` when $f^\nu$ is strictly increasing on `[a, v]`. -/
theorem leftBoundaryDefect_eq_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} {l : ℕ}
    {c : Fin l → ℝ} (i : Fin l) (ν : ℕ) {v : ℝ} (hv : v ∈ Ioc a b)
    (hmono : StrictMonoOn (f^[ν]) (Icc a v)) :
    leftBoundaryDefect f a b c i ν = if c i ≤ f^[ν] a then 1 else 0 := by
  classical
  rw [leftBoundaryDefect_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨v, hv, hmono⟩ h]

/-- Evaluation of `leftBoundaryDefect` when $f^\nu$ is strictly decreasing on `[a, v]`. -/
theorem leftBoundaryDefect_eq_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} {l : ℕ}
    {c : Fin l → ℝ} (i : Fin l) (ν : ℕ) {v : ℝ} (hv : v ∈ Ioc a b)
    (hanti : StrictAntiOn (f^[ν]) (Icc a v)) :
    leftBoundaryDefect f a b c i ν = if f^[ν] a ≤ c i then 1 else 0 := by
  classical
  have hno : ¬ ∃ v' ∈ Ioc a b, StrictMonoOn (f^[ν]) (Icc a v') :=
    fun ⟨v', hv', hm⟩ ↦ not_exists_strictAntiOn_right_of_strictMonoOn hv' hm ⟨v, hv, hanti⟩
  rw [leftBoundaryDefect_def, ite_eq_right_iff.mpr fun h ↦ absurd h hno,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨v, hv, hanti⟩ h]

/-- Evaluation of `rightBoundaryDefect` when $f^\nu$ is strictly increasing on `[u, b]`. -/
theorem rightBoundaryDefect_eq_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} {l : ℕ}
    {c : Fin l → ℝ} (i : Fin l) (ν : ℕ) {u : ℝ} (hu : u ∈ Ico a b)
    (hmono : StrictMonoOn (f^[ν]) (Icc u b)) :
    rightBoundaryDefect f a b c i ν = if f^[ν] b ≤ c i then 1 else 0 := by
  classical
  rw [rightBoundaryDefect_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, hu, hmono⟩ h]

/-- Evaluation of `rightBoundaryDefect` when $f^\nu$ is strictly decreasing on `[u, b]`. -/
theorem rightBoundaryDefect_eq_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} {l : ℕ}
    {c : Fin l → ℝ} (i : Fin l) (ν : ℕ) {u : ℝ} (hu : u ∈ Ico a b)
    (hanti : StrictAntiOn (f^[ν]) (Icc u b)) :
    rightBoundaryDefect f a b c i ν = if c i ≤ f^[ν] b then 1 else 0 := by
  classical
  have hno : ¬ ∃ u' ∈ Ico a b, StrictMonoOn (f^[ν]) (Icc u' b) :=
    not_exists_strictMonoOn_left_of_strictAntiOn hu hanti
  rw [rightBoundaryDefect_def, ite_eq_right_iff.mpr fun h ↦ absurd h hno,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, hu, hanti⟩ h]

private lemma iterate_boundary_mem {f : ℝ → ℝ} {a b : ℝ}
    (hba : IsBoundaryAnchored f a b) (ν : ℕ) :
    f^[ν] a ∈ ({a, b} : Set ℝ) ∧ f^[ν] b ∈ ({a, b} : Set ℝ) := by
  rw [isBoundaryAnchored_def] at hba
  induction ν with
  | zero => exact ⟨mem_insert _ _, mem_insert_of_mem _ (mem_singleton _)⟩
  | succ ν ih =>
    refine ⟨?_, ?_⟩ <;> rw [Function.iterate_succ_apply']
    · rcases ih.1 with h | h <;> [rw [h]; (rw [mem_singleton_iff] at h; rw [h])] <;>
        [exact hba.1; exact hba.2]
    · rcases ih.2 with h | h <;> [rw [h]; (rw [mem_singleton_iff] at h; rw [h])] <;>
        [exact hba.1; exact hba.2]

/-- When $f$ is boundary-anchored, every left boundary defect $\alpha_\nu^i$ vanishes. -/
theorem leftBoundaryDefect_eq_zero_of_isBoundaryAnchored
    {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b)
    (i : Fin l) (ν : ℕ) : leftBoundaryDefect f a b c i ν = 0 := by
  classical
  have hanc := (iterate_boundary_mem hba ν).1
  have hci := hf.hc_mem i
  rw [leftBoundaryDefect_def]
  split_ifs with hm _ ha _
  · obtain ⟨v, hv, hm⟩ := hm
    have hlt := hm ⟨le_rfl, hv.1.le⟩ ⟨hv.1.le, le_rfl⟩ hv.1
    have hvb := (hf.mapsTo_iterate ν (Ioc_subset_Icc_self hv)).2
    rcases hanc with h | h
    · linarith [hci.1]
    · rw [mem_singleton_iff] at h; linarith
  · rfl
  · obtain ⟨v, hv, ha⟩ := ha
    have hlt := ha ⟨le_rfl, hv.1.le⟩ ⟨hv.1.le, le_rfl⟩ hv.1
    have hva := (hf.mapsTo_iterate ν (Ioc_subset_Icc_self hv)).1
    rcases hanc with h | h
    · linarith
    · rw [mem_singleton_iff] at h; linarith [hci.2]
  · rfl
  · rfl

/-- When $f$ is boundary-anchored, every right boundary defect $\beta_\nu^i$ vanishes. -/
theorem rightBoundaryDefect_eq_zero_of_isBoundaryAnchored
    {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b)
    (i : Fin l) (ν : ℕ) : rightBoundaryDefect f a b c i ν = 0 := by
  classical
  have hanc := (iterate_boundary_mem hba ν).2
  have hci := hf.hc_mem i
  rw [rightBoundaryDefect_def]
  split_ifs with hm _ ha _
  · obtain ⟨u, hu, hm⟩ := hm
    have hlt := hm ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
    have hua := (hf.mapsTo_iterate ν (Ico_subset_Icc_self hu)).1
    rcases hanc with h | h
    · linarith
    · rw [mem_singleton_iff] at h; linarith [hci.2]
  · rfl
  · obtain ⟨u, hu, ha⟩ := ha
    have hlt := ha ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
    have hub := (hf.mapsTo_iterate ν (Ico_subset_Icc_self hu)).2
    rcases hanc with h | h
    · linarith [hci.1]
    · rw [mem_singleton_iff] at h; linarith
  · rfl
  · rfl

/-- Non-vacuity witness: there exists a non-boundary-anchored unimodal map for which both
`leftBoundaryDefect` and `rightBoundaryDefect` equal `1`. -/
theorem exists_boundaryDefects_eq_one :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (l : ℕ) (c : Fin l → ℝ) (posShape : Bool) (i : Fin l),
      IsMultimodal f a b l c posShape ∧
        leftBoundaryDefect f a b c i 1 = 1 ∧ rightBoundaryDefect f a b c i 1 = 1 := by
  let f : ℝ → ℝ := fun x ↦ 1 - (1 / 2) * |2 * x - 1|
  let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have hbp1 : bp (0 : ℝ) 1 c 1 = 1 / 2 := bp_succ_eq_c 0 1 c (j := 0) Nat.one_pos
  have hbp2 : bp (0 : ℝ) 1 c 2 = 1 := bp_last 0 1 c
  have hmono0 : StrictMonoOn f (Icc 0 (1 / 2)) := fun x hx y hy hxy ↦ by
    have hx' : |2 * x - 1| = -(2 * x - 1) := abs_of_nonpos (by linarith [hx.2])
    have hy' : |2 * y - 1| = -(2 * y - 1) := abs_of_nonpos (by linarith [hy.2])
    dsimp only [f]; rw [hx', hy']; linarith
  have hanti1 : StrictAntiOn f (Icc (1 / 2) 1) := fun x hx y hy hxy ↦ by
    have hx' : |2 * x - 1| = 2 * x - 1 := abs_of_nonneg (by linarith [hx.1])
    have hy' : |2 * y - 1| = 2 * y - 1 := abs_of_nonneg (by linarith [hy.1])
    dsimp only [f]; rw [hx', hy']; linarith
  have hf : IsMultimodal f 0 1 1 c true := by
    refine ⟨Nat.one_pos, zero_lt_one, fun i j h ↦ by omega,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, fun j ↦ ?_⟩
    · exact continuousOn_const.sub (continuousOn_const.mul
        ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).abs)
    · intro x hx
      have h_abs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h_nonneg : 0 ≤ 1 - (1 / 2) * |2 * x - 1| := by linarith
      exact ⟨h_nonneg, sub_le_self 1 (mul_nonneg (by norm_num) (abs_nonneg _))⟩
    · fin_cases j
      · split_ifs with hcond
        · change StrictMonoOn f (Icc (bp 0 1 c 0) (bp 0 1 c 1))
          rwa [hbp0, hbp1]
        · exfalso; revert hcond; decide
      · split_ifs with hcond
        · exfalso; revert hcond; decide
        · change StrictAntiOn f (Icc (bp 0 1 c 1) (bp 0 1 c 2))
          rwa [hbp1, hbp2]
  refine ⟨f, 0, 1, 1, c, true, 0, hf, ?_, ?_⟩
  · rw [leftBoundaryDefect_eq_of_strictMonoOn (v := 1 / 2) 0 1 ⟨by norm_num, by norm_num⟩
      (by simpa using hmono0)]
    norm_num [f, c]
  · rw [rightBoundaryDefect_eq_of_strictAntiOn (u := 1 / 2) 0 1 ⟨by norm_num, by norm_num⟩
      (by simpa using hanti1)]
    norm_num [f, c]

end BoundaryDefects

end Papers.arxiv_2204_05722
