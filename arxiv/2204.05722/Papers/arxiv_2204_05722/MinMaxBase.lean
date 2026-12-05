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

public import Papers.arxiv_2204_05722.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1, Min-Max Transition Rules, and Recursive Equivalence

Formalizes Section 2 of Amigó and Giménez, *"A simplified algorithm for the topological entropy
of multimodal maps"*, `arXiv:2204.05722v1`:

- Iterate regularity and non-degeneracy (`IsMultimodal.exists_ne_on_Icc`) and mutual exclusivity
  of local minima and local maxima (`IsMultimodal.not_isLocalMinOn_and_isLocalMaxOn`,
  `IsMultimodal.isLocalMaxOn_iff_not_isLocalMinOn_of_extr`).
- Theorem 1 (`SIMPLIFIEDALGOarXiv2022.tex:249-300`), in uniform shape-parameterized form
  (`isLocalExtr_iterate_succ_crit`, `isLocalExtr_iterate_succ_lapInterval`) and explicit
  positive/negative shape forms (`theorem1_posShape`, `theorem1_negShape`).
- Transition tables `(transition)` (`L367`), `(transition2)` (`L385`), initial min-max bases
  `(initial)` (`L405`), and recursive equivalence (`minMaxSeq_eq_minMaxRecSym`).

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:249-300`: Theorem 1 (`theorem1_part_a_posShape`,
  `theorem1_part_b_posShape`, `theorem1_part_c_posShape`, `theorem1_posShape`, and negative-shape
  counterparts).
- `SIMPLIFIEDALGOarXiv2022.tex:354-408`: Transition tables `(transition)`, `(transition2)`, and
  initial min-max symbols `(initial)` (`minMaxTransitionBase`, `minMaxInitBase`, `minMaxRecSym`,
  `minMaxSeq_one_base`, `minMaxSeq_succ_base`, `minMaxSeq_eq_minMaxRecSym`).

## Formalization Notes

None for these results.
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### Iterate Regularity and Non-Degeneracy of Extrema -/

namespace IsMultimodal

variable {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}

/-- Every iterate $f^n$ maps $[a, b]$ into itself. -/
theorem mapsTo_iterate (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    MapsTo (f^[n]) (Icc a b) (Icc a b) :=
  hf.hf_maps.iterate n

/-- Every iterate $f^n$ is continuous on $[a, b]$. -/
theorem continuousOn_iterate (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    ContinuousOn (f^[n]) (Icc a b) := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hf.hf_cont.comp ih (hf.mapsTo_iterate n)

/-- Every iterate $f^n$ maps `𝓝[Icc a b] x` into `𝓝[Icc a b] (f^[n] x)`. -/
theorem tendsto_iterate_nhdsWithin_Icc (hf : IsMultimodal f a b l c posShape) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    Tendsto (f^[n]) (𝓝[Icc a b] x) (𝓝[Icc a b] (f^[n] x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((hf.continuousOn_iterate n).continuousWithinAt hx)
    (eventually_nhdsWithin_of_forall fun _ hy ↦ hf.mapsTo_iterate n hy)

private lemma exists_strict_subinterval_in_lap (hf : IsMultimodal f a b l c posShape)
    {u v : ℝ} (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    ∃ v' : ℝ, u < v' ∧ v' ≤ v ∧
      (StrictMonoOn f (Icc u v') ∨ StrictAntiOn f (Icc u v')) := by
  obtain ⟨j, hj_mem, -⟩ :=
    hf.bp_isIntervalSubdivision.existsUnique_mem_Ico ⟨hau, huv.trans_le hvb⟩
  refine ⟨min v (bp a b c j.succ), lt_min huv hj_mem.2, min_le_left _ _, ?_⟩
  have hsub : Icc u (min v (bp a b c j.succ)) ⊆ Icc (bp a b c j.castSucc) (bp a b c j.succ) :=
    fun _ hx ↦ ⟨hj_mem.1.trans hx.1, hx.2.trans (min_le_right _ _)⟩
  rcases hf.strictMonoOn_or_strictAntiOn_lap j with ⟨_, hmono⟩ | ⟨_, hanti⟩
  · exact Or.inl (hmono.mono hsub)
  · exact Or.inr (hanti.mono hsub)

/-- Every iterate $f^n$ of a multimodal map is non-constant on every non-degenerate subinterval
$[u, v] \subseteq [a, b]$. -/
theorem exists_ne_on_Icc (hf : IsMultimodal f a b l c posShape) (n : ℕ)
    {u v : ℝ} (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    ∃ x ∈ Icc u v, ∃ y ∈ Icc u v, f^[n] x ≠ f^[n] y := by
  induction n generalizing u v with
  | zero => exact ⟨u, ⟨le_rfl, huv.le⟩, v, ⟨huv.le, le_rfl⟩, huv.ne⟩
  | succ n ih =>
    obtain ⟨v', huv', hv'v, hdir⟩ := hf.exists_strict_subinterval_in_lap hau huv hvb
    have hsub : Icc u v' ⊆ Icc a b :=
      fun _ hx ↦ ⟨hau.trans hx.1, hx.2.trans (hv'v.trans hvb)⟩
    have hu_mem : u ∈ Icc a b := hsub ⟨le_rfl, huv'.le⟩
    have hv'_mem : v' ∈ Icc a b := hsub ⟨huv'.le, le_rfl⟩
    have hcont : ContinuousOn f (Icc u v') := hf.hf_cont.mono hsub
    have hne : f u ≠ f v' :=
      hdir.elim (fun hm ↦ (hm ⟨le_rfl, huv'.le⟩ ⟨huv'.le, le_rfl⟩ huv').ne)
        (fun ha ↦ (ha ⟨le_rfl, huv'.le⟩ ⟨huv'.le, le_rfl⟩ huv').ne')
    let u₁ := min (f u) (f v')
    let v₁ := max (f u) (f v')
    have hu₁_ge : a ≤ u₁ := le_min (hf.hf_maps hu_mem).1 (hf.hf_maps hv'_mem).1
    have hu₁v₁ : u₁ < v₁ := min_lt_max.mpr hne
    have hv₁_le : v₁ ≤ b := max_le (hf.hf_maps hu_mem).2 (hf.hf_maps hv'_mem).2
    obtain ⟨y₁, hy₁, y₂, hy₂, hneq⟩ := ih hu₁_ge hu₁v₁ hv₁_le
    have himg : Icc u₁ v₁ ⊆ f '' Icc u v' := by
      rcases le_total (f u) (f v') with hle | hle
      · rw [show u₁ = f u from min_eq_left hle, show v₁ = f v' from max_eq_right hle]
        exact intermediate_value_Icc huv'.le hcont
      · rw [show u₁ = f v' from min_eq_right hle, show v₁ = f u from max_eq_left hle]
        exact intermediate_value_Icc' huv'.le hcont
    obtain ⟨x₁, hx₁, rfl⟩ := himg hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := himg hy₂
    exact ⟨x₁, ⟨hx₁.1, hx₁.2.trans hv'v⟩, x₂, ⟨hx₂.1, hx₂.2.trans hv'v⟩, by
      simpa only [Function.iterate_succ_apply] using hneq⟩

/-- No point $x \in [a, b]$ can simultaneously be a local minimum and a local maximum of $f^n$ on
$[a, b]$. -/
theorem not_isLocalMinOn_and_isLocalMaxOn (hf : IsMultimodal f a b l c posShape) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ¬ (IsLocalMinOn (f^[n]) (Icc a b) x ∧ IsLocalMaxOn (f^[n]) (Icc a b) x) := by
  rintro ⟨hmin, hmax⟩
  have hev : ∀ᶠ y in 𝓝[Icc a b] x, f^[n] y = f^[n] x :=
    (hmin.and hmax).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h2 h1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hball⟩ := hev
  have hconst_on : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b →
      Icc u v ⊆ Metric.ball x δ → False := by
    intro u v hau huv hvb hsub
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hf.exists_ne_on_Icc n hau huv hvb
    have h1 := hball (hsub hy₁) ⟨hau.trans hy₁.1, hy₁.2.trans hvb⟩
    have h2 := hball (hsub hy₂) ⟨hau.trans hy₂.1, hy₂.2.trans hvb⟩
    exact hne (h1.trans h2.symm)
  rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
  · let u := max a (x - δ / 2)
    have hu_lt : u < x := max_lt (hxb_eq ▸ hf.hab) (by linarith)
    refine hconst_on (le_max_left _ _) hu_lt hx.2 fun y hy ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : x - δ / 2 ≤ y := (le_max_right _ _).trans hy.1
    constructor <;> linarith [hy.2]
  · let v := min b (x + δ / 2)
    have hx_lt : x < v := lt_min hxb (by linarith)
    refine hconst_on hx.1 hx_lt (min_le_left _ _) fun y hy ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h2 : y ≤ x + δ / 2 := hy.2.trans (min_le_right _ _)
    constructor <;> linarith [hy.1]

/-- At any local extremum $x \in [a, b]$ of $f^n$, being a local maximum is equivalent to not
being a local minimum. -/
theorem isLocalMaxOn_iff_not_isLocalMinOn_of_extr (hf : IsMultimodal f a b l c posShape) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b)
    (hextr : IsLocalMinOn (f^[n]) (Icc a b) x ∨ IsLocalMaxOn (f^[n]) (Icc a b) x) :
    IsLocalMaxOn (f^[n]) (Icc a b) x ↔ ¬ IsLocalMinOn (f^[n]) (Icc a b) x :=
  ⟨fun hmax hmin ↦ hf.not_isLocalMinOn_and_isLocalMaxOn n hx ⟨hmin, hmax⟩,
    fun hnmin ↦ hextr.resolve_left hnmin⟩

end IsMultimodal

/-! ### Theorem 1: Propagation of Local Extrema under Iteration -/

section Theorem1

variable {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}

/-- Uniform critical-point case of Theorem 1 (valid for all $n \ge 0$): if $f^n(x) = c_k$, then
$f^{n+1}$ has a local maximum at $x$ when `posShape == decide (Even k.1)` and a local minimum
otherwise. -/
theorem isLocalExtr_iterate_succ_crit (hf : IsMultimodal f a b l c posShape) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) (k : Fin l) (hxc : f^[n] x = c k) :
    if posShape == decide (Even k.1) then IsLocalMaxOn (f^[n + 1]) (Icc a b) x
    else IsLocalMinOn (f^[n + 1]) (Icc a b) x := by
  have htend : Tendsto (f^[n]) (𝓝[Icc a b] x) (𝓝[Icc a b] (c k)) :=
    hxc ▸ hf.tendsto_iterate_nhdsWithin_Icc n hx
  rcases hf.isLocalExtr_c k with ⟨hpos, _, hmax⟩ | ⟨hneg, _, hmin⟩
  · simp only [hpos, ↓reduceIte]
    rw [IsLocalMaxOn, IsMaxFilter]
    have hcomp := htend.eventually hmax
    simpa only [Function.iterate_succ_apply', hxc] using hcomp
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    rw [IsLocalMinOn, IsMinFilter]
    have hcomp := htend.eventually hmin
    simpa only [Function.iterate_succ_apply', hxc] using hcomp

/-- Uniform lap-interval case of Theorem 1 (valid for all $n \ge 0$): if $f^n(x) \in I_j$ and
$f^n$ has a local extremum at $x$, then $f^{n+1}$ preserves the extremum type when
`posShape == decide (Even j.1)` and reverses it otherwise. -/
theorem isLocalExtr_iterate_succ_lapInterval (hf : IsMultimodal f a b l c posShape) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) (j : Fin (l + 1)) (hxj : f^[n] x ∈ lapInterval a b c j) :
    (IsLocalMinOn (f^[n]) (Icc a b) x →
      if posShape == decide (Even j.1) then IsLocalMinOn (f^[n + 1]) (Icc a b) x
      else IsLocalMaxOn (f^[n + 1]) (Icc a b) x) ∧
    (IsLocalMaxOn (f^[n]) (Icc a b) x →
      if posShape == decide (Even j.1) then IsLocalMaxOn (f^[n + 1]) (Icc a b) x
      else IsLocalMinOn (f^[n + 1]) (Icc a b) x) := by
  have htend : Tendsto (f^[n]) (𝓝[Icc a b] x) (𝓝[Icc a b] (f^[n] x)) :=
    hf.tendsto_iterate_nhdsWithin_Icc n hx
  have hmem_nhds : ∀ᶠ y in 𝓝[Icc a b] x, f^[n] y ∈ lapInterval a b c j :=
    htend (hf.lapInterval_mem_nhdsWithin_Icc j hxj)
  constructor
  · intro hmin
    cases hdir : (posShape == decide (Even j.1))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hanti := hf.strictAntiOn_lapInterval hdir
      rw [IsLocalMaxOn, IsMaxFilter]
      exact (hmin.and hmem_nhds).mono fun y ⟨hxy, hyj⟩ ↦ by
        simpa only [Function.iterate_succ_apply'] using hanti.antitoneOn hxj hyj hxy
    · simp only [↓reduceIte]
      have hmono := hf.strictMonoOn_lapInterval hdir
      rw [IsLocalMinOn, IsMinFilter]
      exact (hmin.and hmem_nhds).mono fun y ⟨hxy, hyj⟩ ↦ by
        simpa only [Function.iterate_succ_apply'] using hmono.monotoneOn hxj hyj hxy
  · intro hmax
    cases hdir : (posShape == decide (Even j.1))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hanti := hf.strictAntiOn_lapInterval hdir
      rw [IsLocalMinOn, IsMinFilter]
      exact (hmax.and hmem_nhds).mono fun y ⟨hyx, hyj⟩ ↦ by
        simpa only [Function.iterate_succ_apply'] using hanti.antitoneOn hyj hxj hyx
    · simp only [↓reduceIte]
      have hmono := hf.strictMonoOn_lapInterval hdir
      rw [IsLocalMaxOn, IsMaxFilter]
      exact (hmax.and hmem_nhds).mono fun y ⟨hyx, hyj⟩ ↦ by
        simpa only [Function.iterate_succ_apply'] using hmono.monotoneOn hyj hxj hyx

/-- Any interior point whose $\mu$-th iterate hits a critical point for $\mu < n$ is a local
extremum (minimum or maximum) of $f^n$ on $[a, b]$. -/
theorem IsMultimodal.isLocalExtr_iterate_of_hit (hf : IsMultimodal f a b l c posShape)
    {x : ℝ} (hx : x ∈ Ioo a b) {μ n : ℕ} (hμ : μ < n) {k : Fin l} (hxc : f^[μ] x = c k) :
    IsLocalMinOn (f^[n]) (Icc a b) x ∨ IsLocalMaxOn (f^[n]) (Icc a b) x := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = μ + 1 + d := ⟨n - (μ + 1), by omega⟩
  clear hμ
  induction d with
  | zero =>
    have h := isLocalExtr_iterate_succ_crit hf μ (Ioo_subset_Icc_self hx) k hxc
    cases hcond : (posShape == decide (Even k.1))
    · left; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; exact h
    · right; simp only [hcond, ↓reduceIte] at h; exact h
  | succ d ih =>
    have hm : f^[μ + 1 + d] x ∈ Icc a b :=
      hf.mapsTo_iterate (μ + 1 + d) (Ioo_subset_Icc_self hx)
    rcases hf.mem_lapInterval_or_eq_c hm with ⟨k', hk', -⟩ | ⟨j, hj, -⟩
    · have h := isLocalExtr_iterate_succ_crit hf (μ + 1 + d) (Ioo_subset_Icc_self hx) k' hk'
      cases hcond : (posShape == decide (Even k'.1))
      · left; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; exact h
      · right; simp only [hcond, ↓reduceIte] at h; exact h
    · have h := isLocalExtr_iterate_succ_lapInterval hf (μ + 1 + d) (Ioo_subset_Icc_self hx) j hj
      rcases ih with hmin | hmax
      · have h1 := h.1 hmin
        cases hcond : (posShape == decide (Even j.1))
        · right; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
        · left; simp only [hcond, ↓reduceIte] at h1; exact h1
      · have h2 := h.2 hmax
        cases hcond : (posShape == decide (Even j.1))
        · left; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h2; exact h2
        · right; simp only [hcond, ↓reduceIte] at h2; exact h2

/-- Every critical point $c_i$ is a local minimum or local maximum of $f^n$ on $[a, b]$ for all
$n \ge 1$. -/
theorem IsMultimodal.isLocalExtr_iterate_c (hf : IsMultimodal f a b l c posShape) (i : Fin l)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLocalMinOn (f^[n]) (Icc a b) (c i) ∨ IsLocalMaxOn (f^[n]) (Icc a b) (c i) :=
  hf.isLocalExtr_iterate_of_hit (hf.hc_mem i) (μ := 0) hn (k := i) (by simp)

/-- At every critical point $c_i$ and iterate $n \ge 1$, the min-max base equals `.max`
if and only if $f^n$ has a local maximum at $c_i$. -/
theorem minMaxSeq_base_eq_max_iff_isLocalMaxOn (hf : IsMultimodal f a b l c posShape)
    (i : Fin l) {n : ℕ} (hn : 1 ≤ n) :
    (minMaxSeq f a b c i n).base = .max ↔ IsLocalMaxOn (f^[n]) (Icc a b) (c i) := by
  rw [minMaxSeq_base_eq_max_iff]
  exact (hf.isLocalMaxOn_iff_not_isLocalMinOn_of_extr n
    (Ioo_subset_Icc_self (hf.hc_mem i)) (hf.isLocalExtr_iterate_c i hn)).symm

/-- Theorem 1(a), positive shape: if $f^n(x) = c_k$, then $f^{n+1}$ has a local
maximum at $x$ when `Even k.1` (paper's $c_{\mathrm{odd}}$) and a local minimum when `Odd k.1`
(paper's $c_{\mathrm{even}}$). -/
theorem theorem1_part_a_posShape (hf : IsMultimodal f a b l c true) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (∀ k : Fin l, Even k.1 → f^[n] x = c k → IsLocalMaxOn (f^[n + 1]) (Icc a b) x) ∧
      (∀ k : Fin l, Odd k.1 → f^[n] x = c k → IsLocalMinOn (f^[n + 1]) (Icc a b) x) := by
  refine ⟨fun k hk hxc ↦ ?_, fun k hk hxc ↦ ?_⟩
  · simpa [hk] using isLocalExtr_iterate_succ_crit hf n hx k hxc
  · simpa [Nat.not_even_iff_odd.mpr hk] using isLocalExtr_iterate_succ_crit hf n hx k hxc

/-- Theorem 1(a), negative shape: if $f^n(x) = c_k$, then $f^{n+1}$ has a local
minimum at $x$ when `Even k.1` and a local maximum when `Odd k.1`. -/
theorem theorem1_part_a_negShape (hf : IsMultimodal f a b l c false) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (∀ k : Fin l, Even k.1 → f^[n] x = c k → IsLocalMinOn (f^[n + 1]) (Icc a b) x) ∧
      (∀ k : Fin l, Odd k.1 → f^[n] x = c k → IsLocalMaxOn (f^[n + 1]) (Icc a b) x) := by
  refine ⟨fun k hk hxc ↦ ?_, fun k hk hxc ↦ ?_⟩
  · simpa [hk] using isLocalExtr_iterate_succ_crit hf n hx k hxc
  · simpa [Nat.not_even_iff_odd.mpr hk] using isLocalExtr_iterate_succ_crit hf n hx k hxc

/-- Theorem 1(b), positive shape: if $f^n$ has a local minimum at $x$, then $f^{n+1}$
has a local minimum at $x$ when $f^n(x) \in I_j$ with `Even j.1` and a local maximum when
`Odd j.1`. -/
theorem theorem1_part_b_posShape (hf : IsMultimodal f a b l c true) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) (hmin : IsLocalMinOn (f^[n]) (Icc a b) x) :
    (∀ j : Fin (l + 1), Even j.1 → f^[n] x ∈ lapInterval a b c j →
        IsLocalMinOn (f^[n + 1]) (Icc a b) x) ∧
      (∀ j : Fin (l + 1), Odd j.1 → f^[n] x ∈ lapInterval a b c j →
        IsLocalMaxOn (f^[n + 1]) (Icc a b) x) := by
  refine ⟨fun j hj hxj ↦ ?_, fun j hj hxj ↦ ?_⟩
  · simpa [hj] using (isLocalExtr_iterate_succ_lapInterval hf n hx j hxj).1 hmin
  · simpa [Nat.not_even_iff_odd.mpr hj] using
      (isLocalExtr_iterate_succ_lapInterval hf n hx j hxj).1 hmin

/-- Theorem 1(b), negative shape: if $f^n$ has a local minimum at $x$, then $f^{n+1}$
has a local maximum at $x$ when $f^n(x) \in I_j$ with `Even j.1` and a local minimum when
`Odd j.1`. -/
theorem theorem1_part_b_negShape (hf : IsMultimodal f a b l c false) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) (hmin : IsLocalMinOn (f^[n]) (Icc a b) x) :
    (∀ j : Fin (l + 1), Even j.1 → f^[n] x ∈ lapInterval a b c j →
        IsLocalMaxOn (f^[n + 1]) (Icc a b) x) ∧
      (∀ j : Fin (l + 1), Odd j.1 → f^[n] x ∈ lapInterval a b c j →
        IsLocalMinOn (f^[n + 1]) (Icc a b) x) := by
  refine ⟨fun j hj hxj ↦ ?_, fun j hj hxj ↦ ?_⟩
  · simpa [hj] using (isLocalExtr_iterate_succ_lapInterval hf n hx j hxj).1 hmin
  · simpa [Nat.not_even_iff_odd.mpr hj] using
      (isLocalExtr_iterate_succ_lapInterval hf n hx j hxj).1 hmin

/-- Theorem 1(c), positive shape: if $f^n$ has a local maximum at $x$, then $f^{n+1}$
has a local maximum at $x$ when $f^n(x) \in I_j$ with `Even j.1` and a local minimum when
`Odd j.1`. -/
theorem theorem1_part_c_posShape (hf : IsMultimodal f a b l c true) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) (hmax : IsLocalMaxOn (f^[n]) (Icc a b) x) :
    (∀ j : Fin (l + 1), Even j.1 → f^[n] x ∈ lapInterval a b c j →
        IsLocalMaxOn (f^[n + 1]) (Icc a b) x) ∧
      (∀ j : Fin (l + 1), Odd j.1 → f^[n] x ∈ lapInterval a b c j →
        IsLocalMinOn (f^[n + 1]) (Icc a b) x) := by
  refine ⟨fun j hj hxj ↦ ?_, fun j hj hxj ↦ ?_⟩
  · simpa [hj] using (isLocalExtr_iterate_succ_lapInterval hf n hx j hxj).2 hmax
  · simpa [Nat.not_even_iff_odd.mpr hj] using
      (isLocalExtr_iterate_succ_lapInterval hf n hx j hxj).2 hmax

/-- Theorem 1(c), negative shape: if $f^n$ has a local maximum at $x$, then $f^{n+1}$
has a local minimum at $x$ when $f^n(x) \in I_j$ with `Even j.1` and a local maximum when
`Odd j.1`. -/
theorem theorem1_part_c_negShape (hf : IsMultimodal f a b l c false) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) (hmax : IsLocalMaxOn (f^[n]) (Icc a b) x) :
    (∀ j : Fin (l + 1), Even j.1 → f^[n] x ∈ lapInterval a b c j →
        IsLocalMinOn (f^[n + 1]) (Icc a b) x) ∧
      (∀ j : Fin (l + 1), Odd j.1 → f^[n] x ∈ lapInterval a b c j →
        IsLocalMaxOn (f^[n + 1]) (Icc a b) x) := by
  refine ⟨fun j hj hxj ↦ ?_, fun j hj hxj ↦ ?_⟩
  · simpa [hj] using (isLocalExtr_iterate_succ_lapInterval hf n hx j hxj).2 hmax
  · simpa [Nat.not_even_iff_odd.mpr hj] using
      (isLocalExtr_iterate_succ_lapInterval hf n hx j hxj).2 hmax

/-- Bundled Theorem 1 (parts (a), (b), and (c)) for positive-shape multimodal maps. -/
theorem theorem1_posShape (hf : IsMultimodal f a b l c true) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ((∀ k : Fin l, Even k.1 → f^[n] x = c k → IsLocalMaxOn (f^[n + 1]) (Icc a b) x) ∧
      (∀ k : Fin l, Odd k.1 → f^[n] x = c k → IsLocalMinOn (f^[n + 1]) (Icc a b) x)) ∧
    (IsLocalMinOn (f^[n]) (Icc a b) x →
      (∀ j : Fin (l + 1), Even j.1 → f^[n] x ∈ lapInterval a b c j →
          IsLocalMinOn (f^[n + 1]) (Icc a b) x) ∧
        (∀ j : Fin (l + 1), Odd j.1 → f^[n] x ∈ lapInterval a b c j →
          IsLocalMaxOn (f^[n + 1]) (Icc a b) x)) ∧
    (IsLocalMaxOn (f^[n]) (Icc a b) x →
      (∀ j : Fin (l + 1), Even j.1 → f^[n] x ∈ lapInterval a b c j →
          IsLocalMaxOn (f^[n + 1]) (Icc a b) x) ∧
        (∀ j : Fin (l + 1), Odd j.1 → f^[n] x ∈ lapInterval a b c j →
          IsLocalMinOn (f^[n + 1]) (Icc a b) x)) :=
  ⟨theorem1_part_a_posShape hf n hx,
    fun hmin ↦ theorem1_part_b_posShape hf n hx hmin,
    fun hmax ↦ theorem1_part_c_posShape hf n hx hmax⟩

/-- Bundled Theorem 1 (parts (a), (b), and (c)) for negative-shape multimodal maps. -/
theorem theorem1_negShape (hf : IsMultimodal f a b l c false) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ((∀ k : Fin l, Even k.1 → f^[n] x = c k → IsLocalMinOn (f^[n + 1]) (Icc a b) x) ∧
      (∀ k : Fin l, Odd k.1 → f^[n] x = c k → IsLocalMaxOn (f^[n + 1]) (Icc a b) x)) ∧
    (IsLocalMinOn (f^[n]) (Icc a b) x →
      (∀ j : Fin (l + 1), Even j.1 → f^[n] x ∈ lapInterval a b c j →
          IsLocalMaxOn (f^[n + 1]) (Icc a b) x) ∧
        (∀ j : Fin (l + 1), Odd j.1 → f^[n] x ∈ lapInterval a b c j →
          IsLocalMinOn (f^[n + 1]) (Icc a b) x)) ∧
    (IsLocalMaxOn (f^[n]) (Icc a b) x →
      (∀ j : Fin (l + 1), Even j.1 → f^[n] x ∈ lapInterval a b c j →
          IsLocalMinOn (f^[n + 1]) (Icc a b) x) ∧
        (∀ j : Fin (l + 1), Odd j.1 → f^[n] x ∈ lapInterval a b c j →
          IsLocalMaxOn (f^[n + 1]) (Icc a b) x)) :=
  ⟨theorem1_part_a_negShape hf n hx,
    fun hmin ↦ theorem1_part_b_negShape hf n hx hmin,
    fun hmax ↦ theorem1_part_c_negShape hf n hx hmax⟩

end Theorem1

/-! ### Transition Rules and Recursive Characterization of Min-Max Sequences -/

section MinMaxRec

variable {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}

/-- Symbolic base transition rule from a min-max symbol $\omega_n^i$ to the base of
$\omega_{n+1}^i$, unified over positive and negative shapes. -/
def minMaxTransitionBase {l : ℕ} (posShape : Bool) (ω : MinMaxSym l) : MinMaxBase :=
  match ω.exp with
  | .crit k => if posShape == decide (Even k.1) then .max else .min
  | .interval j =>
    if posShape == decide (Even j.1) then ω.base
    else match ω.base with
      | .min => .max
      | .max => .min

/-- Definitional expansion of `minMaxTransitionBase`. -/
theorem minMaxTransitionBase_def {l : ℕ} (posShape : Bool) (ω : MinMaxSym l) :
    minMaxTransitionBase posShape ω =
      match ω.exp with
      | .crit k => if posShape == decide (Even k.1) then .max else .min
      | .interval j =>
        if posShape == decide (Even j.1) then ω.base
        else match ω.base with
          | .min => .max
          | .max => .min := by
  unfold minMaxTransitionBase; rfl

@[simp]
theorem minMaxTransitionBase_crit {l : ℕ} (posShape : Bool) (b : MinMaxBase) (k : Fin l) :
    minMaxTransitionBase posShape ⟨b, .crit k⟩ =
      if (posShape == decide (Even k.1)) = true then .max else .min := by
  unfold minMaxTransitionBase; rfl

@[simp]
theorem minMaxTransitionBase_interval_min {l : ℕ} (posShape : Bool) (j : Fin (l + 1)) :
    minMaxTransitionBase posShape ⟨.min, .interval j⟩ =
      if (posShape == decide (Even j.1)) = true then .min else .max := by
  unfold minMaxTransitionBase; rfl

@[simp]
theorem minMaxTransitionBase_interval_max {l : ℕ} (posShape : Bool) (j : Fin (l + 1)) :
    minMaxTransitionBase posShape ⟨.max, .interval j⟩ =
      if (posShape == decide (Even j.1)) = true then .max else .min := by
  unfold minMaxTransitionBase; rfl

/-- Initial min-max base of $\omega_1^i$ at critical point $c_i$ for shape `posShape`. -/
def minMaxInitBase (posShape : Bool) {l : ℕ} (i : Fin l) : MinMaxBase :=
  if posShape == decide (Even i.1) then .max else .min

/-- Definitional expansion of `minMaxInitBase`. -/
theorem minMaxInitBase_def (posShape : Bool) {l : ℕ} (i : Fin l) :
    minMaxInitBase posShape i = if posShape == decide (Even i.1) then .max else .min := by
  unfold minMaxInitBase; rfl

@[simp]
theorem minMaxInitBase_true {l : ℕ} (i : Fin l) :
    minMaxInitBase true i = if Even i.1 then .max else .min := by
  simp [minMaxInitBase_def]

@[simp]
theorem minMaxInitBase_false {l : ℕ} (i : Fin l) :
    minMaxInitBase false i = if Even i.1 then .min else .max := by
  by_cases h : Even i.1 <;> simp [minMaxInitBase_def, h]

/-- Initial base formula for $\omega_1^i$: for positive shape, $M$ on even 0-based indices
(paper's odd $i$) and $m$ on odd 0-based indices (paper's even $i$), and reversed for negative
shape. -/
theorem minMaxSeq_one_base (hf : IsMultimodal f a b l c posShape) (i : Fin l) :
    (minMaxSeq f a b c i 1).base = minMaxInitBase posShape i := by
  rw [minMaxInitBase_def]
  rcases hf.isLocalExtr_c i with ⟨hpos, _, hmax⟩ | ⟨hneg, _, hmin⟩
  · simp only [hpos, ↓reduceIte, minMaxSeq_base_eq_max_iff]
    intro hmin
    exact hf.not_isLocalMinOn_and_isLocalMaxOn 1 (Ioo_subset_Icc_self (hf.hc_mem i)) ⟨hmin, hmax⟩
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte, minMaxSeq_base_eq_min_iff]
    exact hmin

/-- One-step base transition theorem for min-max sequences (`1 ≤ n`). -/
theorem minMaxSeq_succ_base (hf : IsMultimodal f a b l c posShape) (i : Fin l)
    {n : ℕ} (hn : 1 ≤ n) :
    (minMaxSeq f a b c i (n + 1)).base =
      minMaxTransitionBase posShape (minMaxSeq f a b c i n) := by
  have hx : c i ∈ Icc a b := Ioo_subset_Icc_self (hf.hc_mem i)
  have heq : minMaxSeq f a b c i n = ⟨(minMaxSeq f a b c i n).base,
      (minMaxSeq f a b c i n).exp⟩ := rfl
  rcases hexp : (minMaxSeq f a b c i n).exp with j | k
  · have hxj : f^[n] (c i) ∈ lapInterval a b c j := by
      rw [← itinerary_eq_interval_iff hf hx n j, ← kneadingSeq_def, ← minMaxSeq_exp]
      exact hexp
    have hlap := isLocalExtr_iterate_succ_lapInterval hf n hx j hxj
    cases hbase : (minMaxSeq f a b c i n).base
    · have hmin : IsLocalMinOn (f^[n]) (Icc a b) (c i) :=
        (minMaxSeq_base_eq_min_iff f a b c i n).mp hbase
      have h1 := hlap.1 hmin
      rw [heq, hbase, hexp, minMaxTransitionBase_interval_min]
      cases hdir : (posShape == decide (Even j.1))
      · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact (minMaxSeq_base_eq_max_iff_isLocalMaxOn hf i (by omega)).mpr h1
      · simp only [hdir, ↓reduceIte] at h1 ⊢
        exact (minMaxSeq_base_eq_min_iff f a b c i (n + 1)).mpr h1
    · have hmax : IsLocalMaxOn (f^[n]) (Icc a b) (c i) :=
        (minMaxSeq_base_eq_max_iff_isLocalMaxOn hf i hn).mp hbase
      have h2 := hlap.2 hmax
      rw [heq, hbase, hexp, minMaxTransitionBase_interval_max]
      cases hdir : (posShape == decide (Even j.1))
      · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact (minMaxSeq_base_eq_min_iff f a b c i (n + 1)).mpr h2
      · simp only [hdir, ↓reduceIte] at h2 ⊢
        exact (minMaxSeq_base_eq_max_iff_isLocalMaxOn hf i (by omega)).mpr h2
  · have hxk : f^[n] (c i) = c k := by
      rw [← itinerary_eq_crit_iff hf n k, ← kneadingSeq_def, ← minMaxSeq_exp]
      exact hexp
    have hcrit := isLocalExtr_iterate_succ_crit hf n hx k hxk
    rw [heq, hexp, minMaxTransitionBase_crit]
    cases hdir : (posShape == decide (Even k.1))
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hcrit ⊢
      exact (minMaxSeq_base_eq_min_iff f a b c i (n + 1)).mpr hcrit
    · simp only [hdir, ↓reduceIte] at hcrit ⊢
      exact (minMaxSeq_base_eq_max_iff_isLocalMaxOn hf i (by omega)).mpr hcrit

/-- Explicit positive-shape transition table for min-max symbols (`1 ≤ n`), matching the four rows
of `(transition)`: $c_{\mathrm{even}} \to m$, $c_{\mathrm{odd}} \to M$,
$m^{I_{\mathrm{odd}}}/M^{I_{\mathrm{even}}} \to m$, and
$m^{I_{\mathrm{even}}}/M^{I_{\mathrm{odd}}} \to M$ (in 0-based indexing). -/
theorem minMaxSeq_transition_posShape (hf : IsMultimodal f a b l c true) (i : Fin l)
    {n : ℕ} (hn : 1 ≤ n) :
    ((∀ k : Fin l, Odd k.1 → (minMaxSeq f a b c i n).exp = .crit k →
        (minMaxSeq f a b c i (n + 1)).base = .min) ∧
      (∀ k : Fin l, Even k.1 → (minMaxSeq f a b c i n).exp = .crit k →
        (minMaxSeq f a b c i (n + 1)).base = .max)) ∧
    ((∀ j : Fin (l + 1), Even j.1 → minMaxSeq f a b c i n = ⟨.min, .interval j⟩ →
        (minMaxSeq f a b c i (n + 1)).base = .min) ∧
      (∀ j : Fin (l + 1), Odd j.1 → minMaxSeq f a b c i n = ⟨.max, .interval j⟩ →
        (minMaxSeq f a b c i (n + 1)).base = .min)) ∧
    ((∀ j : Fin (l + 1), Odd j.1 → minMaxSeq f a b c i n = ⟨.min, .interval j⟩ →
        (minMaxSeq f a b c i (n + 1)).base = .max) ∧
      (∀ j : Fin (l + 1), Even j.1 → minMaxSeq f a b c i n = ⟨.max, .interval j⟩ →
        (minMaxSeq f a b c i (n + 1)).base = .max)) := by
  have hbase := minMaxSeq_succ_base hf i hn
  refine ⟨⟨fun k hk hexp ↦ ?_, fun k hk hexp ↦ ?_⟩,
    ⟨fun j hj heq ↦ ?_, fun j hj heq ↦ ?_⟩,
    ⟨fun j hj heq ↦ ?_, fun j hj heq ↦ ?_⟩⟩
  · rw [hbase, minMaxTransitionBase_def, hexp]
    simp [Nat.not_even_iff_odd.mpr hk]
  · rw [hbase, minMaxTransitionBase_def, hexp]
    simp [hk]
  · rw [hbase, heq, minMaxTransitionBase_interval_min]
    simp [hj]
  · rw [hbase, heq, minMaxTransitionBase_interval_max]
    simp [Nat.not_even_iff_odd.mpr hj]
  · rw [hbase, heq, minMaxTransitionBase_interval_min]
    simp [Nat.not_even_iff_odd.mpr hj]
  · rw [hbase, heq, minMaxTransitionBase_interval_max]
    simp [hj]

/-- Explicit negative-shape transition table for min-max symbols (`1 ≤ n`), matching
`(transition2)`. -/
theorem minMaxSeq_transition_negShape (hf : IsMultimodal f a b l c false) (i : Fin l)
    {n : ℕ} (hn : 1 ≤ n) :
    ((∀ k : Fin l, Odd k.1 → (minMaxSeq f a b c i n).exp = .crit k →
        (minMaxSeq f a b c i (n + 1)).base = .max) ∧
      (∀ k : Fin l, Even k.1 → (minMaxSeq f a b c i n).exp = .crit k →
        (minMaxSeq f a b c i (n + 1)).base = .min)) ∧
    ((∀ j : Fin (l + 1), Even j.1 → minMaxSeq f a b c i n = ⟨.min, .interval j⟩ →
        (minMaxSeq f a b c i (n + 1)).base = .max) ∧
      (∀ j : Fin (l + 1), Odd j.1 → minMaxSeq f a b c i n = ⟨.max, .interval j⟩ →
        (minMaxSeq f a b c i (n + 1)).base = .max)) ∧
    ((∀ j : Fin (l + 1), Odd j.1 → minMaxSeq f a b c i n = ⟨.min, .interval j⟩ →
        (minMaxSeq f a b c i (n + 1)).base = .min) ∧
      (∀ j : Fin (l + 1), Even j.1 → minMaxSeq f a b c i n = ⟨.max, .interval j⟩ →
        (minMaxSeq f a b c i (n + 1)).base = .min)) := by
  have hbase := minMaxSeq_succ_base hf i hn
  refine ⟨⟨fun k hk hexp ↦ ?_, fun k hk hexp ↦ ?_⟩,
    ⟨fun j hj heq ↦ ?_, fun j hj heq ↦ ?_⟩,
    ⟨fun j hj heq ↦ ?_, fun j hj heq ↦ ?_⟩⟩
  · rw [hbase, minMaxTransitionBase_def, hexp]
    simp [Nat.not_even_iff_odd.mpr hk]
  · rw [hbase, minMaxTransitionBase_def, hexp]
    simp [hk]
  · rw [hbase, heq, minMaxTransitionBase_interval_min]
    simp [hj]
  · rw [hbase, heq, minMaxTransitionBase_interval_max]
    simp [Nat.not_even_iff_odd.mpr hj]
  · rw [hbase, heq, minMaxTransitionBase_interval_min]
    simp [Nat.not_even_iff_odd.mpr hj]
  · rw [hbase, heq, minMaxTransitionBase_interval_max]
    simp [hj]

/-- Recursive computation of min-max symbols from an itinerary sequence `γ` and shape
`posShape`, initialized at `n = 1` via `minMaxInitBase` and advanced via
`minMaxTransitionBase`. -/
def minMaxRecSym {l : ℕ} (posShape : Bool) (γ : ℕ → ItinerarySym l) (i : Fin l) :
    ℕ → MinMaxSym l
  | 0 => ⟨minMaxInitBase posShape i, γ 0⟩
  | 1 => ⟨minMaxInitBase posShape i, γ 1⟩
  | n + 2 => ⟨minMaxTransitionBase posShape (minMaxRecSym posShape γ i (n + 1)), γ (n + 2)⟩

@[simp]
theorem minMaxRecSym_zero {l : ℕ} (posShape : Bool) (γ : ℕ → ItinerarySym l) (i : Fin l) :
    minMaxRecSym posShape γ i 0 = ⟨minMaxInitBase posShape i, γ 0⟩ := by
  unfold minMaxRecSym; rfl

@[simp]
theorem minMaxRecSym_one {l : ℕ} (posShape : Bool) (γ : ℕ → ItinerarySym l) (i : Fin l) :
    minMaxRecSym posShape γ i 1 = ⟨minMaxInitBase posShape i, γ 1⟩ := by
  unfold minMaxRecSym; rfl

@[simp]
theorem minMaxRecSym_add_two {l : ℕ} (posShape : Bool) (γ : ℕ → ItinerarySym l) (i : Fin l)
    (n : ℕ) :
    minMaxRecSym posShape γ i (n + 2) =
      ⟨minMaxTransitionBase posShape (minMaxRecSym posShape γ i (n + 1)), γ (n + 2)⟩ := by
  conv_lhs => unfold minMaxRecSym

/-- Definitional expansion of `minMaxRecSym`. -/
theorem minMaxRecSym_def {l : ℕ} (posShape : Bool) (γ : ℕ → ItinerarySym l) (i : Fin l)
    (n : ℕ) :
    minMaxRecSym posShape γ i n =
      match n with
      | 0 => ⟨minMaxInitBase posShape i, γ 0⟩
      | 1 => ⟨minMaxInitBase posShape i, γ 1⟩
      | m + 2 =>
        ⟨minMaxTransitionBase posShape (minMaxRecSym posShape γ i (m + 1)), γ (m + 2)⟩ := by
  cases n with
  | zero => exact minMaxRecSym_zero posShape γ i
  | succ m =>
    cases m with
    | zero => exact minMaxRecSym_one posShape γ i
    | succ k => exact minMaxRecSym_add_two posShape γ i k

theorem minMaxRecSym_succ_of_one_le {l : ℕ} (posShape : Bool) (γ : ℕ → ItinerarySym l)
    (i : Fin l) {n : ℕ} (hn : 1 ≤ n) :
    minMaxRecSym posShape γ i (n + 1) =
      ⟨minMaxTransitionBase posShape (minMaxRecSym posShape γ i n), γ (n + 1)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact minMaxRecSym_add_two posShape γ i m

@[simp]
theorem minMaxRecSym_exp {l : ℕ} (posShape : Bool) (γ : ℕ → ItinerarySym l) (i : Fin l)
    (n : ℕ) :
    (minMaxRecSym posShape γ i n).exp = γ n := by
  cases n with
  | zero => simp
  | succ m => cases m <;> simp

/-- Recursive characterization of min-max sequences: for all `1 ≤ n`, `minMaxSeq` agrees with the
purely symbolic recursion `minMaxRecSym` applied to the kneading sequence `kneadingSeq`. -/
theorem minMaxSeq_eq_minMaxRecSym (hf : IsMultimodal f a b l c posShape) (i : Fin l)
    {n : ℕ} (hn : 1 ≤ n) :
    minMaxSeq f a b c i n = minMaxRecSym posShape (kneadingSeq f a b c i) i n := by
  induction n, hn using Nat.le_induction with
  | base =>
    ext
    · simpa using minMaxSeq_one_base hf i
    · simp
  | succ n hn ih =>
    ext
    · rw [minMaxSeq_succ_base hf i hn, ih, minMaxRecSym_succ_of_one_le _ _ _ hn]
    · simp

end MinMaxRec

end Papers.arxiv_2204_05722
