module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Freedman, Michael Starbird,
   "Shrinking Without Doing Much At All", arXiv:2209.07630 (v2),
   https://arxiv.org/abs/2209.07630, DOI: https://doi.org/10.2140/agt.2025.25.2099. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07630.Defs
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Bing Tree Benchmarks, Tail-Invariance, and `[A, ε-W]` Post-Exit Geometry

This module establishes complementary structural results for `BingTree`s and the shared
post-exit `[A, ε-W]` retrace-and-wiggle geometry from Michael Freedman and Michael Starbird,
*Shrinking Without Doing Much At All*
(`Shrinking_Without_Doing_Much.tex`, `arXiv:2209.07630v2`).

1. **Prefix and finite-cut combinatorics**: finiteness of bounded-length binary strings
   (`BingTree.finite_length_le`) and existence of a minimal failing prefix along any path
   (`BingTree.exists_first_false_prefix`).
2. **Daughter symmetry, stationary benchmark, and tail-invariance**: opposite-sign symmetry of
   daughter endpoint displacement vectors (`BingTree.daughter_displacement_symm`), the zero-clasp
   stationary tree (`BingTree.stationary`, `BingTree.not_shrinks_stationary`), and invariance of
   shrinking under conditioning on prefixes of any fixed length
   (`BingTree.shrinks_iff_forall_length_eq`).
3. **Shared `[A, ε-W]` retrace-wiggle post-exit geometry**: left/right retrace split predicates and
   middle-third intervals (`BingTree.ModeBounds`, `BingTree.middleThirdLeft`,
   `BingTree.middleThirdRight`, `BingTree.retraceWidth`, `BingTree.WiggleBound`), post-exit update
   functions (`BingTree.rawPostExitMode`, `BingTree.rawPostExitSplit`,
   `BingTree.rawPostExitWiggle`), range diameter bound
   (`BingTree.diam_range_le_retrace_add_wiggle`), and exit preservation
   (`BingTree.bullseye_exit_wiggle_le`).

## Main declarations

- `BingTree.finite_length_le`, `BingTree.exists_first_false_prefix`: bounded-length prefix cuts and
  first-failure prefix extraction on binary strings.
- `BingTree.daughter_displacement_symm`: daughter endpoint displacements from `(c σ, d σ)` to
  `(c (σ ++ [false]), d (σ ++ [false]))` and `(c (σ ++ [true]), d (σ ++ [true]))` are negatives of
  each other.
- `BingTree.stationary`, `BingTree.not_shrinks_stationary`: stationary `BingTree` with zero clasp
  displacements and proof that it does not shrink.
- `BingTree.shrinks_iff_forall_length_eq`: shrinking is invariant under conditioning on all prefix
  choices of any fixed length `k`.
- `BingTree.ModeBounds`, `BingTree.middleThirdLeft`, `BingTree.middleThirdRight`,
  `BingTree.retraceWidth`, `BingTree.rawPostExitMode`, `BingTree.rawPostExitSplit`,
  `BingTree.rawPostExitWiggle`, `BingTree.WiggleBound`: `[A, ε-W]` retrace-wiggle state primitives
  and post-exit updates.
- `BingTree.middleThird_bounds`, `BingTree.rawPostExit_bounds`,
  `BingTree.diam_range_le_retrace_add_wiggle`, `BingTree.bullseye_exit_wiggle_le`: algebraic and
  measure bounds for a northwest-quadrant bullseye exit step.

## Source correspondence

`Shrinking_Without_Doing_Much.tex`:

- Daughter displacement symmetry in the proof of Theorem 1 (line 252):
  `BingTree.daughter_displacement_symm`.
- `[A, ε-W]` decomposition and post-exit retrace-wiggle geometry in the proof of Theorem 1
  (lines 227--234, 262--311): `BingTree.ModeBounds`, `BingTree.middleThirdLeft`,
  `BingTree.middleThirdRight`, `BingTree.retraceWidth`, `BingTree.WiggleBound`,
  `BingTree.diam_range_le_retrace_add_wiggle`, `BingTree.bullseye_exit_wiggle_le`.
- Section 3 tail-event property of shrinking (lines 324--326) and zero-displacement non-shrinking
  contrast: `BingTree.shrinks_iff_forall_length_eq`, `BingTree.stationary`,
  `BingTree.not_shrinks_stationary`.
-/

@[expose] public section

namespace Papers.arxiv_2209_07630

namespace BingTree

/-! ### Prefix and Finite-Cut Combinatorics -/

private lemma finite_length_eq (k : ℕ) : {σ : List Bool | σ.length = k}.Finite := by
  refine (Set.finite_range (List.ofFn : (Fin k → Bool) → List Bool)).subset fun σ hσ ↦ ?_
  have hlen : σ.length = k := hσ
  refine ⟨fun i ↦ σ[i.1]'(hlen ▸ i.2), ?_⟩
  subst hlen
  exact List.ofFn_getElem

/-- The set of binary strings of length at most `K` is finite. -/
theorem finite_length_le (K : ℕ) : {σ : List Bool | σ.length ≤ K}.Finite := by
  refine ((Finset.range (K + 1)).finite_toSet.biUnion fun k _ ↦ finite_length_eq k).subset ?_
  intro σ hσ
  rw [Set.mem_iUnion₂]
  have hlen : σ.length ≤ K := hσ
  exact ⟨σ.length, Finset.mem_range.mpr (by omega), rfl⟩

/-- If a Boolean predicate `P` on `List Bool` holds at `[]` and fails at `δ`, then `δ` admits
a prefix `γ ++ [bit]` at which `P` first fails (`P ν = true` on every prefix `ν <+: γ`). -/
theorem exists_first_false_prefix {P : List Bool → Bool} (h0 : P [] = true) :
    ∀ δ : List Bool, P δ = false →
      ∃ γ : List Bool, ∃ bit : Bool,
        γ ++ [bit] <+: δ ∧ P (γ ++ [bit]) = false ∧
          ∀ ν : List Bool, ν <+: γ → P ν = true := by
  have aux : ∀ n : ℕ, ∀ δ : List Bool, δ.length ≤ n → P δ = false →
      ∃ γ : List Bool, ∃ bit : Bool,
        γ ++ [bit] <+: δ ∧ P (γ ++ [bit]) = false ∧
          ∀ ν : List Bool, ν <+: γ → P ν = true := by
    intro n
    induction n with
    | zero =>
        intro δ hlen h
        obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        exact absurd (h0.symm.trans h) Bool.noConfusion
    | succ n ih =>
        intro δ hlen h
        cases δ using List.reverseRecOn with
        | nil => exact absurd (h0.symm.trans h) Bool.noConfusion
        | append_singleton μ bit =>
            by_cases hex : ∃ ν : List Bool, ν <+: μ ∧ P ν = false
            · rcases hex with ⟨ν, hνμ, hν⟩
              have hνlen : ν.length ≤ n := by
                have hle := hνμ.length_le
                rw [List.length_append, List.length_singleton] at hlen
                omega
              rcases ih ν hνlen hν with ⟨γ, bit', hpre, hγb, hall⟩
              exact ⟨γ, bit', hpre.trans (hνμ.trans ⟨[bit], rfl⟩), hγb, hall⟩
            · push Not at hex
              exact ⟨μ, bit, List.prefix_rfl, h, fun ν hν ↦
                Bool.eq_true_of_not_eq_false (hex ν hν)⟩
  exact fun δ h ↦ aux δ.length δ le_rfl h

/-! ### Daughter Symmetry, Stationary Benchmark, and Tail-Invariance -/

/-- For every node `σ` in a `BingTree`, the endpoint displacement vector from `(c σ, d σ)` to the
left daughter `(c (σ ++ [false]), d (σ ++ [false]))` is the exact negative of the displacement
vector to the right daughter `(c (σ ++ [true]), d (σ ++ [true]))`. -/
theorem daughter_displacement_symm (T : BingTree) (σ : List Bool) :
    (T.c (σ ++ [false]) - T.c σ = -(T.c (σ ++ [true]) - T.c σ)) ∧
      (T.d (σ ++ [false]) - T.d σ = -(T.d (σ ++ [true]) - T.d σ)) := by
  refine ⟨?_, ?_⟩
  · rw [T.c_snoc_false, T.c_snoc_true]; ring
  · rw [T.d_snoc_false, T.d_snoc_true]; ring

/-- The stationary `BingTree` whose domain interval is `[0, 1]` and whose clasp points are
`a σ = 0` and `b σ = 1` at every binary string `σ`. -/
noncomputable def stationary : BingTree :=
  ofEndpoints (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
    rfl rfl (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
    (fun _ ↦ by ring) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by ring)

@[simp, grind =]
theorem stationary_c (σ : List Bool) : stationary.c σ = 0 := by
  change (ofEndpoints _ _ _ _ _ _ _ _ _ _ _ _ _).c σ = 0
  rw [ofEndpoints_c]

@[simp, grind =]
theorem stationary_d (σ : List Bool) : stationary.d σ = 1 := by
  change (ofEndpoints _ _ _ _ _ _ _ _ _ _ _ _ _).d σ = 1
  rw [ofEndpoints_d]

@[simp, grind =]
theorem stationary_a (σ : List Bool) : stationary.a σ = 0 := by
  change (ofEndpoints _ _ _ _ _ _ _ _ _ _ _ _ _).a σ = 0
  rw [ofEndpoints_a]

@[simp, grind =]
theorem stationary_b (σ : List Bool) : stationary.b σ = 1 := by
  change (ofEndpoints _ _ _ _ _ _ _ _ _ _ _ _ _).b σ = 1
  rw [ofEndpoints_b]

@[simp, grind =]
theorem stationary_f_coe (σ : List Bool) (x : Set.Icc (stationary.c σ) (stationary.d σ)) :
    (stationary.f σ x : ℝ) = (x : ℝ) := by
  induction σ using List.reverseRecOn with
  | nil => exact stationary.f_nil x
  | append_singleton μ bit ih =>
      have hx₀ : 0 ≤ (x : ℝ) := stationary_c _ ▸ x.2.1
      have hx₁ : (x : ℝ) ≤ 1 := stationary_d _ ▸ x.2.2
      let y : Set.Icc (stationary.c μ) (stationary.d μ) :=
        ⟨(x : ℝ), (stationary_c μ).symm ▸ hx₀, (stationary_d μ).symm ▸ hx₁⟩
      cases bit with
      | false =>
          exact (stationary.f_snoc_false_right μ x y ((stationary_c μ).symm ▸ hx₀) rfl).trans (ih y)
      | true =>
          exact (stationary.f_snoc_true_left μ x y ((stationary_d μ).symm ▸ hx₁) rfl).trans (ih y)

/-- The stationary `BingTree` with zero clasp displacements does not shrink. -/
theorem not_shrinks_stationary : ¬ stationary.Shrinks := by
  rw [shrinks_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun N ↦ ⟨List.replicate N false, by simp, ?_⟩⟩
  let σ := List.replicate N false
  let x₀ : Set.Icc (stationary.c σ) (stationary.d σ) := ⟨0, by simp⟩
  let x₁ : Set.Icc (stationary.c σ) (stationary.d σ) := ⟨1, by simp⟩
  have hbdd : Bornology.IsBounded (Set.range (stationary.f σ)) := by
    refine Metric.isBounded_iff.mpr ⟨1, fun y₁ _ y₂ _ ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [y₁.2.1, y₂.2.2], by linarith [y₁.2.2, y₂.2.1]⟩
  have hdist : dist (stationary.f σ x₀) (stationary.f σ x₁) = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, stationary_f_coe, stationary_f_coe]
    norm_num [x₀, x₁]
  linarith [Metric.dist_le_diam_of_mem hbdd (Set.mem_range_self x₀) (Set.mem_range_self x₁)]

/-- Tail-invariance of shrinking: a `BingTree` shrinks if and only if for every binary prefix `τ`
of fixed length `k`, the range diameters of `T.f (τ ++ δ)` tend to `0` as `δ.length → ∞`. -/
theorem shrinks_iff_forall_length_eq (T : BingTree) (k : ℕ) :
    T.Shrinks ↔
      ∀ τ : List Bool, τ.length = k →
        Filter.Tendsto (fun δ : List Bool ↦ Metric.diam (Set.range (T.f (τ ++ δ))))
          (Filter.comap List.length Filter.atTop) (nhds 0) := by
  rw [shrinks_iff]
  constructor
  · intro h τ hτ
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨N, fun n hn δ hδ ↦ ?_⟩)
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.diam_nonneg]
    refine hN (τ ++ δ) ?_
    rw [List.length_append, hτ, hδ]
    omega
  · intro h ε hε
    classical
    have hM : ∀ τ : List Bool, τ.length = k →
        ∃ M : ℕ, ∀ δ : List Bool, M ≤ δ.length →
          Metric.diam (Set.range (T.f (τ ++ δ))) < ε := by
      intro τ hτ
      have ht := (Metric.tendsto_nhds.mp (h τ hτ)) ε hε
      rcases Filter.eventually_atTop.mp (Filter.eventually_comap.mp ht) with ⟨M, hM'⟩
      refine ⟨M, fun δ hδ ↦ ?_⟩
      have hd := hM' δ.length hδ δ rfl
      rwa [Real.dist_0_eq_abs, abs_of_nonneg Metric.diam_nonneg] at hd
    let Mfn : List Bool → ℕ := fun τ ↦
      if hτ : τ.length = k then Classical.choose (hM τ hτ) else 0
    let Mmax : ℕ := (finite_length_eq k).toFinset.sup Mfn
    refine ⟨k + Mmax, fun σ hσ ↦ ?_⟩
    have hk_le : k ≤ σ.length := by omega
    let τ := σ.take k
    let δ := σ.drop k
    have hτ_len : τ.length = k := List.length_take_of_le hk_le
    have hδ_len : Mfn τ ≤ δ.length := by
      have hsup : Mfn τ ≤ Mmax := Finset.le_sup ((finite_length_eq k).mem_toFinset.mpr hτ_len)
      have hdrop : δ.length = σ.length - k := List.length_drop
      omega
    have hspec : ∀ δ' : List Bool, Mfn τ ≤ δ'.length →
        Metric.diam (Set.range (T.f (τ ++ δ'))) < ε := by
      dsimp only [Mfn]
      rw [dite_eq_left hτ_len]
      exact Classical.choose_spec (hM τ hτ_len)
    rw [← List.take_append_drop k σ]
    exact hspec δ hδ_len

/-! ### Shared Retrace-Wiggle Post-Exit Geometry -/

/-- Valid split-point bounds for an `[A, ε-W]` interval `[c, d]` split at `t`:
`mode = false` places the retrace interval on the left `[c, t]` (`c < t ≤ d`), while
`mode = true` places it on the right `[t, d]` (`c ≤ t < d`). -/
def ModeBounds (c d t : ℝ) (mode : Bool) : Prop :=
  if mode = false then c < t ∧ t ≤ d else c ≤ t ∧ t < d

/-- Definitional unfolding of `BingTree.ModeBounds`. -/
theorem modeBounds_def (c d t : ℝ) (mode : Bool) :
    ModeBounds c d t mode = (if mode = false then c < t ∧ t ≤ d else c ≤ t ∧ t < d) :=
  rfl

@[simp, grind =]
theorem modeBounds_false_iff (c d t : ℝ) :
    ModeBounds c d t false ↔ c < t ∧ t ≤ d := by
  simp [modeBounds_def]

@[simp, grind =]
theorem modeBounds_true_iff (c d t : ℝ) :
    ModeBounds c d t true ↔ c ≤ t ∧ t < d := by
  simp [modeBounds_def]

/-- Left endpoint of the middle third of the retrace interval `[c, t]` (for `mode = false`) or
`[t, d]` (for `mode = true`). -/
noncomputable def middleThirdLeft (c d t : ℝ) (mode : Bool) : ℝ :=
  if mode = false then c + (t - c) / 3 else t + (d - t) / 3

/-- Definitional unfolding of `BingTree.middleThirdLeft`. -/
theorem middleThirdLeft_def (c d t : ℝ) (mode : Bool) :
    middleThirdLeft c d t mode = (if mode = false then c + (t - c) / 3 else t + (d - t) / 3) :=
  rfl

@[simp, grind =]
theorem middleThirdLeft_false (c d t : ℝ) :
    middleThirdLeft c d t false = c + (t - c) / 3 := by
  simp [middleThirdLeft_def]

@[simp, grind =]
theorem middleThirdLeft_true (c d t : ℝ) :
    middleThirdLeft c d t true = t + (d - t) / 3 := by
  simp [middleThirdLeft_def]

/-- Right endpoint of the middle third of the retrace interval `[c, t]` (for `mode = false`) or
`[t, d]` (for `mode = true`). -/
noncomputable def middleThirdRight (c d t : ℝ) (mode : Bool) : ℝ :=
  if mode = false then c + 2 * (t - c) / 3 else t + 2 * (d - t) / 3

/-- Definitional unfolding of `BingTree.middleThirdRight`. -/
theorem middleThirdRight_def (c d t : ℝ) (mode : Bool) :
    middleThirdRight c d t mode =
      (if mode = false then c + 2 * (t - c) / 3 else t + 2 * (d - t) / 3) :=
  rfl

@[simp, grind =]
theorem middleThirdRight_false (c d t : ℝ) :
    middleThirdRight c d t false = c + 2 * (t - c) / 3 := by
  simp [middleThirdRight_def]

@[simp, grind =]
theorem middleThirdRight_true (c d t : ℝ) :
    middleThirdRight c d t true = t + 2 * (d - t) / 3 := by
  simp [middleThirdRight_def]

/-- Length of the retrace subinterval determined by `(c, d, t, mode)`. -/
noncomputable def retraceWidth (c d t : ℝ) (mode : Bool) : ℝ :=
  if mode = false then t - c else d - t

/-- Definitional unfolding of `BingTree.retraceWidth`. -/
theorem retraceWidth_def (c d t : ℝ) (mode : Bool) :
    retraceWidth c d t mode = (if mode = false then t - c else d - t) :=
  rfl

@[simp, grind =]
theorem retraceWidth_false (c d t : ℝ) :
    retraceWidth c d t false = t - c := by
  simp [retraceWidth_def]

@[simp, grind =]
theorem retraceWidth_true (c d t : ℝ) :
    retraceWidth c d t true = d - t := by
  simp [retraceWidth_def]

/-- Ordering and width identities for the middle-third interval `[u, v]` inside `[c, d]`. -/
theorem middleThird_bounds {c d t : ℝ} {mode : Bool} (h : ModeBounds c d t mode) :
    let u := middleThirdLeft c d t mode
    let v := middleThirdRight c d t mode
    c < u ∧ u < v ∧ v < d ∧ v - u = retraceWidth c d t mode / 3 ∧
      0 < retraceWidth c d t mode ∧ retraceWidth c d t mode ≤ d - c := by
  cases mode with
  | false =>
      rw [modeBounds_false_iff] at h
      simp only [middleThirdLeft_false, middleThirdRight_false, retraceWidth_false]
      exact ⟨by linarith, by linarith, by linarith, by ring, by linarith, by linarith⟩
  | true =>
      rw [modeBounds_true_iff] at h
      simp only [middleThirdLeft_true, middleThirdRight_true, retraceWidth_true]
      exact ⟨by linarith, by linarith, by linarith, by ring, by linarith, by linarith⟩

/-- Post-exit retrace side (`false` for left retrace, `true` for right retrace) after exiting the
northwest quadrant over `(u, v)` to `(c', d')`. -/
noncomputable def rawPostExitMode (mode : Bool) (u v c' d' : ℝ) : Bool :=
  if mode = false then if u < c' then false else true
  else if d' < v then true else false

/-- Definitional unfolding of `BingTree.rawPostExitMode`. -/
theorem rawPostExitMode_def (mode : Bool) (u v c' d' : ℝ) :
    rawPostExitMode mode u v c' d' =
      (if mode = false then if u < c' then false else true
       else if d' < v then true else false) :=
  rfl

@[simp, grind =]
theorem rawPostExitMode_false (u v c' d' : ℝ) :
    rawPostExitMode false u v c' d' = (if u < c' then false else true) := by
  simp [rawPostExitMode_def]

@[simp, grind =]
theorem rawPostExitMode_true (u v c' d' : ℝ) :
    rawPostExitMode true u v c' d' = (if d' < v then true else false) := by
  simp [rawPostExitMode_def]

/-- Post-exit split coordinate separating the shortened retrace subinterval from the bounded-wiggle
remainder after exiting the northwest quadrant over `(u, v)`. -/
noncomputable def rawPostExitSplit (mode : Bool) (u v c' d' M' m' t₀ : ℝ) : ℝ :=
  if mode = false then if u < c' then min m' t₀ else M'
  else if d' < v then max M' t₀ else m'

/-- Definitional unfolding of `BingTree.rawPostExitSplit`. -/
theorem rawPostExitSplit_def (mode : Bool) (u v c' d' M' m' t₀ : ℝ) :
    rawPostExitSplit mode u v c' d' M' m' t₀ =
      (if mode = false then if u < c' then min m' t₀ else M'
       else if d' < v then max M' t₀ else m') :=
  rfl

@[simp, grind =]
theorem rawPostExitSplit_false (u v c' d' M' m' t₀ : ℝ) :
    rawPostExitSplit false u v c' d' M' m' t₀ = (if u < c' then min m' t₀ else M') := by
  simp [rawPostExitSplit_def]

@[simp, grind =]
theorem rawPostExitSplit_true (u v c' d' M' m' t₀ : ℝ) :
    rawPostExitSplit true u v c' d' M' m' t₀ = (if d' < v then max M' t₀ else m') := by
  simp [rawPostExitSplit_def]

/-- Post-exit wiggle-length budget after exiting the northwest quadrant over `(u, v)`. -/
noncomputable def rawPostExitWiggle (mode : Bool) (u v c' d' η₀ δMax : ℝ) : ℝ :=
  if mode = false then if u < c' then η₀ + δMax else δMax
  else if d' < v then η₀ + δMax else δMax

/-- Definitional unfolding of `BingTree.rawPostExitWiggle`. -/
theorem rawPostExitWiggle_def (mode : Bool) (u v c' d' η₀ δMax : ℝ) :
    rawPostExitWiggle mode u v c' d' η₀ δMax =
      (if mode = false then if u < c' then η₀ + δMax else δMax
       else if d' < v then η₀ + δMax else δMax) :=
  rfl

@[simp, grind =]
theorem rawPostExitWiggle_false (u v c' d' η₀ δMax : ℝ) :
    rawPostExitWiggle false u v c' d' η₀ δMax = (if u < c' then η₀ + δMax else δMax) := by
  simp [rawPostExitWiggle_def]

@[simp, grind =]
theorem rawPostExitWiggle_true (u v c' d' η₀ δMax : ℝ) :
    rawPostExitWiggle true u v c' d' η₀ δMax = (if d' < v then η₀ + δMax else δMax) := by
  simp [rawPostExitWiggle_def]

/-- Algebraic post-exit invariants: `rawPostExitMode`, `rawPostExitSplit`, and
`rawPostExitWiggle` preserve `ModeBounds`, contract `retraceWidth` strictly below `2 / 3` of its
previous value, and bound the wiggle budget by `η₀ + δMax`. -/
theorem rawPostExit_bounds
    {c₀ d₀ t₀ c' d' M' m' η₀ δMax : ℝ} {mode : Bool}
    (hmode : ModeBounds c₀ d₀ t₀ mode)
    (hη₀ : 0 ≤ η₀) (hδ : 0 < δMax)
    (hM_lo₀ : c₀ ≤ M') (hM_lo' : c' ≤ M')
    (hM_hi : M' ≤ middleThirdLeft c₀ d₀ t₀ mode +
      (middleThirdRight c₀ d₀ t₀ mode - middleThirdLeft c₀ d₀ t₀ mode) / 4)
    (hm_lo : middleThirdRight c₀ d₀ t₀ mode -
      (middleThirdRight c₀ d₀ t₀ mode - middleThirdLeft c₀ d₀ t₀ mode) / 4 ≤ m')
    (hm_hi' : m' ≤ d') (hm_hi₀ : m' ≤ d₀)
    (hc'_hi : c' ≤ middleThirdLeft c₀ d₀ t₀ mode +
      (middleThirdRight c₀ d₀ t₀ mode - middleThirdLeft c₀ d₀ t₀ mode) / 4)
    (hd'_lo : middleThirdRight c₀ d₀ t₀ mode -
      (middleThirdRight c₀ d₀ t₀ mode - middleThirdLeft c₀ d₀ t₀ mode) / 4 ≤ d')
    (hexit : ¬ (c' ≤ middleThirdLeft c₀ d₀ t₀ mode ∧ middleThirdRight c₀ d₀ t₀ mode ≤ d')) :
    let u := middleThirdLeft c₀ d₀ t₀ mode
    let v := middleThirdRight c₀ d₀ t₀ mode
    let mode' := rawPostExitMode mode u v c' d'
    let t' := rawPostExitSplit mode u v c' d' M' m' t₀
    let η' := rawPostExitWiggle mode u v c' d' η₀ δMax
    ModeBounds c' d' t' mode' ∧
      retraceWidth c' d' t' mode' < (2 / 3) * retraceWidth c₀ d₀ t₀ mode ∧
      0 ≤ η' ∧ η' ≤ η₀ + δMax := by
  obtain ⟨hc₀u, huv, hvd₀, _, _, _⟩ := middleThird_bounds hmode
  cases mode with
  | false =>
      rw [modeBounds_false_iff] at hmode
      simp only [middleThirdLeft_false, middleThirdRight_false, retraceWidth_false,
        rawPostExitMode_false, rawPostExitSplit_false, rawPostExitWiggle_false] at *
      by_cases huc : c₀ + (t₀ - c₀) / 3 < c'
      · simp only [ite_eq_left huc, modeBounds_false_iff, retraceWidth_false]
        have hcm : c' < min m' t₀ := lt_min (by linarith) (by linarith)
        have hmd : min m' t₀ ≤ d' := le_trans (min_le_left _ _) hm_hi'
        have hmt₀ : min m' t₀ ≤ t₀ := min_le_right _ _
        exact ⟨⟨hcm, hmd⟩, by linarith, by linarith, le_rfl⟩
      · simp only [ite_eq_right huc, modeBounds_true_iff, retraceWidth_true]
        have hdv : d' < c₀ + 2 * (t₀ - c₀) / 3 := not_le.mp fun h ↦ hexit ⟨not_lt.mp huc, h⟩
        exact ⟨⟨hM_lo', by linarith⟩, by linarith, hδ.le, by linarith⟩
  | true =>
      rw [modeBounds_true_iff] at hmode
      simp only [middleThirdLeft_true, middleThirdRight_true, retraceWidth_true,
        rawPostExitMode_true, rawPostExitSplit_true, rawPostExitWiggle_true] at *
      by_cases hdv : d' < t₀ + 2 * (d₀ - t₀) / 3
      · simp only [ite_eq_left hdv, modeBounds_true_iff, retraceWidth_true]
        have hcM : c' ≤ max M' t₀ := le_trans hM_lo' (le_max_left _ _)
        have hMd : max M' t₀ < d' := max_lt (by linarith) (by linarith)
        have ht₀M : t₀ ≤ max M' t₀ := le_max_right _ _
        exact ⟨⟨hcM, hMd⟩, by linarith, by linarith, le_rfl⟩
      · simp only [ite_eq_right hdv, modeBounds_false_iff, retraceWidth_false]
        have huc : t₀ + (d₀ - t₀) / 3 < c' := not_le.mp fun h ↦ hexit ⟨h, not_lt.mp hdv⟩
        exact ⟨⟨by linarith, hm_hi'⟩, by linarith, hδ.le, by linarith⟩

/-- Wiggle-length bound for an `[A, ε-W]` node `(ν, t, η, mode)`: the real Lebesgue measure of
the image of the complement of the retrace interval is at most `η`. -/
def WiggleBound (T : BingTree) (ν : List Bool) (t η : ℝ) (mode : Bool) : Prop :=
  if mode = false then
    MeasureTheory.volume.real (T.imageSet ν (Set.Icc t (T.d ν))) ≤ η
  else
    MeasureTheory.volume.real (T.imageSet ν (Set.Icc (T.c ν) t)) ≤ η

/-- Definitional unfolding of `BingTree.WiggleBound`. -/
theorem wiggleBound_def (T : BingTree) (ν : List Bool) (t η : ℝ) (mode : Bool) :
    WiggleBound T ν t η mode =
      (if mode = false then
        MeasureTheory.volume.real (T.imageSet ν (Set.Icc t (T.d ν))) ≤ η
       else
        MeasureTheory.volume.real (T.imageSet ν (Set.Icc (T.c ν) t)) ≤ η) :=
  rfl

@[simp, grind =]
theorem wiggleBound_false_iff (T : BingTree) (ν : List Bool) (t η : ℝ) :
    WiggleBound T ν t η false ↔
      MeasureTheory.volume.real (T.imageSet ν (Set.Icc t (T.d ν))) ≤ η := by
  simp [wiggleBound_def]

@[simp, grind =]
theorem wiggleBound_true_iff (T : BingTree) (ν : List Bool) (t η : ℝ) :
    WiggleBound T ν t η true ↔
      MeasureTheory.volume.real (T.imageSet ν (Set.Icc (T.c ν) t)) ≤ η := by
  simp [wiggleBound_def]

/-- Any `[A, ε-W]` decomposition with `ModeBounds` and `WiggleBound` bounds the range diameter of
`T.f ν` by `retraceWidth (T.c ν) (T.d ν) t mode + η`. -/
theorem diam_range_le_retrace_add_wiggle (T : BingTree) (ν : List Bool)
    {t η : ℝ} {mode : Bool}
    (hmode : ModeBounds (T.c ν) (T.d ν) t mode)
    (hwig : WiggleBound T ν t η mode) :
    Metric.diam (Set.range (T.f ν)) ≤ retraceWidth (T.c ν) (T.d ν) t mode + η := by
  have hunion : Set.Icc (T.c ν) (T.d ν) = Set.Icc (T.c ν) t ∪ Set.Icc t (T.d ν) := by
    cases mode with
    | false =>
        rw [modeBounds_false_iff] at hmode
        exact (Set.Icc_union_Icc_eq_Icc hmode.1.le hmode.2).symm
    | true =>
        rw [modeBounds_true_iff] at hmode
        exact (Set.Icc_union_Icc_eq_Icc hmode.1 hmode.2.le).symm
  have hsub : T.imageSet ν (Set.Icc (T.c ν) (T.d ν)) =
      T.imageSet ν (Set.Icc (T.c ν) t ∪ Set.Icc t (T.d ν)) :=
    congrArg (T.imageSet ν) hunion
  have h1 := (T.diam_range_le_volume_real_imageSet ν).trans
    (hsub ▸ T.volume_real_imageSet_union_le ν (Set.Icc (T.c ν) t) (Set.Icc t (T.d ν)))
  cases mode with
  | false =>
      rw [modeBounds_false_iff] at hmode
      rw [wiggleBound_false_iff] at hwig
      rw [retraceWidth_false]
      have hre := T.volume_real_imageSet_Icc_le ν (T.c ν) t
      rw [max_eq_right (by linarith)] at hre
      linarith
  | true =>
      rw [modeBounds_true_iff] at hmode
      rw [wiggleBound_true_iff] at hwig
      rw [retraceWidth_true]
      have hre := T.volume_real_imageSet_Icc_le ν t (T.d ν)
      rw [max_eq_right (by linarith)] at hre
      linarith

/-- Post-exit `[A, ε-W]` invariant preservation across a bullseye exit from `τ` to proper
descendant `τ'`: combines `rawPostExit_bounds` with ancestor retrace agreement and wiggle bounds
over `ancestorsIco τ τ'`. -/
theorem bullseye_exit_wiggle_le
    (T : BingTree) {τ τ' : List Bool} (hpre : τ <+: τ') (hne : τ ≠ τ')
    {t₀ η₀ δMax : ℝ} {mode : Bool}
    (hmode : ModeBounds (T.c τ) (T.d τ) t₀ mode)
    (hwig : WiggleBound T τ t₀ η₀ mode)
    (hη₀ : 0 ≤ η₀) (hδ : 0 < δMax)
    (hanc : ∀ μ ∈ ancestorsIco τ τ',
      let u := middleThirdLeft (T.c τ) (T.d τ) t₀ mode
      let v := middleThirdRight (T.c τ) (T.d τ) t₀ mode
      T.c μ ≤ u ∧ v ≤ T.d μ ∧
        T.a μ - T.c μ ≤ δMax ∧ T.a μ - T.c μ ≤ (v - u) / 4 ∧
        T.d μ - T.b μ ≤ δMax ∧ T.d μ - T.b μ ≤ (v - u) / 4)
    (hexit : ¬ (T.c τ' ≤ middleThirdLeft (T.c τ) (T.d τ) t₀ mode ∧
      middleThirdRight (T.c τ) (T.d τ) t₀ mode ≤ T.d τ')) :
    let u := middleThirdLeft (T.c τ) (T.d τ) t₀ mode
    let v := middleThirdRight (T.c τ) (T.d τ) t₀ mode
    let M' := T.maxLeftClaspStrict τ τ'
    let m' := T.minRightClaspStrict τ τ'
    let mode' := rawPostExitMode mode u v (T.c τ') (T.d τ')
    let t' := rawPostExitSplit mode u v (T.c τ') (T.d τ') M' m' t₀
    let η' := rawPostExitWiggle mode u v (T.c τ') (T.d τ') η₀ δMax
    ModeBounds (T.c τ') (T.d τ') t' mode' ∧
      WiggleBound T τ' t' η' mode' ∧
      retraceWidth (T.c τ') (T.d τ') t' mode' <
        (2 / 3) * retraceWidth (T.c τ) (T.d τ) t₀ mode ∧
      0 ≤ η' ∧ η' ≤ η₀ + δMax := by
  intro u v M' m' mode' t' η'
  obtain ⟨hc₀u, huv, hvd₀, _, _, _⟩ := middleThird_bounds hmode
  obtain ⟨hM_lo₀, hM_lo', hm_hi₀, hm_hi'⟩ := T.endpoint_le_claspStrict hpre hne
  have hneIco := nonempty_ancestorsIco hpre hne
  have hM_hi : M' ≤ u + (v - u) / 4 := by
    rw [show M' = sSup (T.a '' ancestorsIco τ τ') from T.maxLeftClaspStrict_def τ τ']
    refine csSup_le (hneIco.image T.a) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨hcμ, _, _, haμ, _, _⟩ := hanc μ hμ
    linarith
  have hm_lo : v - (v - u) / 4 ≤ m' := by
    rw [show m' = sInf (T.b '' ancestorsIco τ τ') from T.minRightClaspStrict_def τ τ']
    refine le_csInf (hneIco.image T.b) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨_, hdμ, _, _, _, hbμ⟩ := hanc μ hμ
    linarith
  have hcd'_bounds : T.c τ' ≤ u + (v - u) / 4 ∧ v - (v - u) / 4 ≤ T.d τ' := by
    induction τ' using List.reverseRecOn with
    | nil => exact absurd (List.prefix_nil.mp hpre) hne
    | append_singleton σ bit _ =>
        have hmem : σ ∈ ancestorsIco τ (σ ++ [bit]) := by
          rw [ancestorsIco_snoc, mem_ancestorsIcc_iff]
          rcases hpre with ⟨δ, hδ⟩
          induction δ using List.reverseRecOn with
          | nil => rw [List.append_nil] at hδ; exact absurd hδ hne
          | append_singleton δ₀ b' _ =>
              rw [← List.append_assoc] at hδ
              exact ⟨⟨δ₀, List.append_inj_left' hδ rfl⟩, List.prefix_rfl⟩
        obtain ⟨hcσ, hdσ, _, haσ, _, hbσ⟩ := hanc σ hmem
        cases bit with
        | false =>
            rw [T.c_snoc_false, T.d_snoc_false]
            exact ⟨by linarith [T.c_le_a σ], by linarith⟩
        | true =>
            rw [T.c_snoc_true, T.d_snoc_true]
            exact ⟨by linarith, by linarith [T.b_le_d σ]⟩
  obtain ⟨hmode', hret, hη'_lo, hη'_hi⟩ := rawPostExit_bounds hmode hη₀ hδ
    hM_lo₀ hM_lo' hM_hi hm_lo hm_hi' hm_hi₀ hcd'_bounds.1 hcd'_bounds.2 hexit
  obtain ⟨_, hwigL_raw, hwigR_raw⟩ := T.strict_retrace_and_wiggle_bounds hpre hne
  have hwigL : MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.c τ') M')) ≤ δMax := by
    refine hwigL_raw.trans (csSup_le (hneIco.image _) ?_)
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr (T.c_le_a μ))]
    exact (hanc μ hμ).2.2.1
  have hwigR : MeasureTheory.volume.real (T.imageSet τ' (Set.Icc m' (T.d τ'))) ≤ δMax := by
    refine hwigR_raw.trans (csSup_le (hneIco.image _) ?_)
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr (T.b_le_d μ))]
    exact (hanc μ hμ).2.2.2.2.1
  refine ⟨hmode', ?_, hret, hη'_lo, hη'_hi⟩
  cases mode with
  | false =>
      rw [modeBounds_false_iff] at hmode
      rw [wiggleBound_false_iff] at hwig
      dsimp only [mode', t', η']
      rw [rawPostExitMode_false, rawPostExitSplit_false, rawPostExitWiggle_false]
      by_cases huc : u < T.c τ'
      · rw [ite_eq_left huc, ite_eq_left huc, ite_eq_left huc, wiggleBound_false_iff]
        rcases le_total m' t₀ with hmt | htm
        · rw [min_eq_left hmt]; linarith
        · rw [min_eq_right htm]
          have hMt₀ : M' ≤ t₀ := by
            have hv_eq : v = middleThirdRight (T.c τ) (T.d τ) t₀ false := rfl
            rw [middleThirdRight_false] at hv_eq; linarith
          have himg : T.imageSet τ' (Set.Icc t₀ m') = T.imageSet τ (Set.Icc t₀ m') := by
            rw [(Set.inter_eq_left.mpr (Set.Icc_subset_Icc_left hMt₀)).symm]
            exact T.imageSet_eq_on_strict_retrace hpre hne (Set.Icc t₀ m')
          have hvol_mid : MeasureTheory.volume.real (T.imageSet τ' (Set.Icc t₀ m')) ≤ η₀ := by
            rw [himg]
            exact (T.volume_real_imageSet_mono τ (Set.Icc_subset_Icc_right hm_hi₀)).trans hwig
          have hvol_u := T.volume_real_imageSet_union_le τ' (Set.Icc t₀ m') (Set.Icc m' (T.d τ'))
          rw [Set.Icc_union_Icc_eq_Icc htm hm_hi'] at hvol_u
          linarith
      · rw [ite_eq_right huc, ite_eq_right huc, ite_eq_right huc, wiggleBound_true_iff]
        exact hwigL
  | true =>
      rw [modeBounds_true_iff] at hmode
      rw [wiggleBound_true_iff] at hwig
      dsimp only [mode', t', η']
      rw [rawPostExitMode_true, rawPostExitSplit_true, rawPostExitWiggle_true]
      by_cases hdv : T.d τ' < v
      · rw [ite_eq_left hdv, ite_eq_left hdv, ite_eq_left hdv, wiggleBound_true_iff]
        rcases le_total t₀ M' with htM | hMt
        · rw [max_eq_left htM]; linarith
        · rw [max_eq_right hMt]
          have ht₀m : t₀ ≤ m' := by
            have hu_eq : u = middleThirdLeft (T.c τ) (T.d τ) t₀ true := rfl
            rw [middleThirdLeft_true] at hu_eq; linarith
          have himg : T.imageSet τ' (Set.Icc M' t₀) = T.imageSet τ (Set.Icc M' t₀) := by
            rw [(Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right ht₀m)).symm]
            exact T.imageSet_eq_on_strict_retrace hpre hne (Set.Icc M' t₀)
          have hvol_mid : MeasureTheory.volume.real (T.imageSet τ' (Set.Icc M' t₀)) ≤ η₀ := by
            rw [himg]
            exact (T.volume_real_imageSet_mono τ (Set.Icc_subset_Icc_left hM_lo₀)).trans hwig
          have hvol_u := T.volume_real_imageSet_union_le τ' (Set.Icc (T.c τ') M') (Set.Icc M' t₀)
          rw [Set.Icc_union_Icc_eq_Icc hM_lo' hMt] at hvol_u
          linarith
      · rw [ite_eq_right hdv, ite_eq_right hdv, ite_eq_right hdv, wiggleBound_false_iff]
        exact hwigR

end BingTree

end Papers.arxiv_2209_07630

end
