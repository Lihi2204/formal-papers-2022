module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Censor, "Superiorization: The
   asymmetric roles of feasibility-seeking and objective function reduction", arXiv:2212.14724,
   https://arxiv.org/abs/2212.14724. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SuperiorizationProximity
public import Papers.arxiv_2212_14724.WeakSuperiorization

/-!
# Strong Superiorization, Proximity-Target Curves, and the Guarantee Problem

Formalization of Subsection 4.2, Subsection 5.2, and Section 6 of Yair Censor, *Superiorization: The
asymmetric roles of feasibility-seeking and objective function reduction* (`arXiv:2212.14724`):

1. **Strong superiorization (`Subsection 4.2`)**: `ε`-compatibility, `ε`-outputs (`Definition 2`),
   strong perturbation resilience (`Definition 3`), nonascending directions (`Definition 4`),
   general backtracking `Algorithm 3`, `Theorem 2` (`\label{theorem4.5-1}`) both in its bounded
   perturbation part and its repaired `ε'`-output part under strong perturbation resilience, and
   a compiling counterexample showing that strong perturbation resilience of `𝒜` cannot be omitted.
2. **Proximity-target curves (`Subsection 5.2`)**: monotone-proximity finite sequences
   (`Definition 5`), unique piecewise-linear proximity-target curves (`Definition 6`), the
   better-targeted comparison relation (`Definition 7`), functional equivalence, order properties,
   and 2D Euclidean examples (strict dominance, curve crossing, and non-transitivity).
3. **The guarantee problem of the superiorization methodology (`Section 6`)**: interlaced
   basic–auxiliary processes (`eq:interlaced`, `eq:superiorized-general`), convergence under
   bounded perturbation resilience, the guarantee problem (`Definition 8`), and 2D Euclidean
   witnesses illustrating both global objective reduction and sharpness of the guarantee problem.

## Main declarations

- **Strong superiorization**: `IsEpsCompatible`, `IsEpsOutput`, `epsOutput`, `epsOutput_unique`,
  `IsStronglyPerturbationResilient`, `IsNonascending`, `isNonascending_zero`,
  `IsAlgorithm3Sequence`, `theorem4_5_1_part1_bounded_perturbations`, `theorem4_5_1_repaired`,
  `theorem4_5_1_unrepaired_counterexample`.
- **Proximity-target curves**: `IsMonotoneProximity`, `proximityTargetCurve`,
  `proximityTargetCurve_unique`, `proximityTargetCurve_graph_fn`, `IsBetterTargeted`,
  `isBetterTargeted_iff_curve_fn_le`, `isBetterTargeted_refl`,
  `isBetterTargeted_antisymm_on_overlap`, `isBetterTargeted_trans_of_overlap_subset`,
  `proximity_target_fin2_witness`.
- **Guarantee problem**: `interlacedDirection`, `interlacedOrbit`,
  `interlacedOrbit_isBoundedPerturbed`, `interlacedOrbit_converges`,
  `SatisfiesGuaranteeProblem`, `guarantee_problem_fin2_witness`.

## Source correspondence

Compiled source `guarantee-sm-review-301222.tex`
(`arXiv:2212.14724`):
- Subsection 4.2 (`\label{sect:strongSM}`, `\label{def:epsilon-output}`, `\label{def:nonascend}`,
  `\label{alg_super}`, `\label{theorem4.5-1}`): `IsEpsCompatible` through
  `theorem4_5_1_unrepaired_counterexample`.
- Subsection 5.2 (`\label{sec:proximity-target-curve}`, `\label{def:comparison}`):
  `IsMonotoneProximity` through `proximity_target_fin2_witness`.
- Section 6 (`\label{sect:frame-1}`, `\label{eq:interlaced}`, `\label{eq:superiorized-general}`):
  `interlacedDirection` through `guarantee_problem_fin2_witness`.

## Formalization notes

- **Subsection 4.2, Theorem 2 (`\label{theorem4.5-1}`, line 804)**: The second sentence omits the
  standing strong perturbation resilience assumption on `𝒜` from Definition 3 (line 714) and
  [hgdc12, pp. 5537–5538]. Formalized in repaired form as `theorem4_5_1_repaired`, with compiling
  counterexample `theorem4_5_1_unrepaired_counterexample` documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2212_14724

open Optimization Filter Finset Set
open scoped BigOperators InnerProductSpace Topology

/-! ### Subsection 4.2: Strong Superiorization and Algorithm 3 -/

section StrongSuperiorization

/-- A point `x` is `ε`-compatible for `Θ` with respect to domain `Λ` and proximity function `prox`
if `x ∈ Λ` and `prox x ≤ ε` (Subsection 4.2). -/
abbrev IsEpsCompatible {X : Type*} (Λ : Set X) (prox : X → ℝ) (ε : ℝ) (x : X) : Prop :=
  Optimization.IsEpsCompatible Λ prox ε x

/-- `x K` is the `ε`-output `O(Θ, ε, {x^k})` of `x : ℕ → X` with respect to `prox` if
`prox (x K) ≤ ε` and `prox (x k) > ε` for all `0 ≤ k < K` (`Definition 2`). -/
abbrev IsEpsOutput {X : Type*} (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) (K : ℕ) : Prop :=
  Optimization.IsEpsOutputIndex prox ε x K

/-- Canonical `ε`-output `O(Θ, ε, {x^k})` of a sequence `x : ℕ → X` (`Definition 2`). -/
noncomputable abbrev epsOutput {X : Type*} (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) : X :=
  Optimization.epsOutput prox ε x

/-- Uniqueness of the `ε`-output of a sequence (`Definition 2`). -/
theorem epsOutput_unique {X : Type*} {prox : X → ℝ} {ε : ℝ} {x : ℕ → X} {K₁ K₂ : ℕ}
    (h₁ : IsEpsOutput prox ε x K₁) (h₂ : IsEpsOutput prox ε x K₂) :
    x K₁ = x K₂ := by
  rw [h₁.unique h₂]

/-- Strong perturbation resilience (`Definition 3`) of an algorithmic operator `A` with respect to
`(Λ, prox)`. -/
abbrev IsStronglyPerturbationResilient {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (Λ : Set X) (prox : X → ℝ) (A : X → X) : Prop :=
  Optimization.IsStronglyPerturbationResilient Λ prox A

/-- Nonascending direction `d` for `φ` at `y` (`Definition 4`): `‖d‖ ≤ 1` and there exists `δ > 0`
such that `φ (y + t • d) ≤ φ y` for all `t ∈ [0, δ]`. -/
abbrev IsNonascending {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → ℝ) (y d : X) : Prop :=
  Optimization.IsNonascending φ y d

/-- The zero vector `0` is always nonascending for any `φ` at any `y` (Subsection 4.2). -/
theorem isNonascending_zero_paper {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → ℝ) (y : X) :
    IsNonascending φ y 0 :=
  Optimization.isNonascending_zero φ y

/-- Relational specification of `Algorithm 3` (`\label{alg_super}`), the general superiorized
version of a basic algorithm `A`. -/
abbrev IsAlgorithm3Sequence {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X → X) (φ : X → ℝ) (η : ℕ → ℝ) (N : ℕ) (y : ℕ → X) : Prop :=
  Optimization.IsAlg3Sequence A φ η N y

/-- **Theorem 2, Part 1** (`\label{theorem4.5-1}`, first sentence): every sequence `{y^k}`
generated by `Algorithm 3` satisfies the bounded-perturbation recursion
`y (k + 1) = A (y k + β k • v k)` with `β k ≥ 0`, `Summable β`, and `{v k}` bounded. -/
theorem theorem4_5_1_part1_bounded_perturbations
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → X} {φ : X → ℝ} {η : ℕ → ℝ} {N : ℕ} {y : ℕ → X}
    (halg : IsAlgorithm3Sequence A φ η N y) :
    IsBoundedPerturbedSeq A y :=
  halg.isBoundedPerturbedSeq

/-- **Theorem 2, Part 2 (repaired)** (`\label{theorem4.5-1}`, second sentence): when the basic
algorithm `A` is strongly perturbation resilient with respect to `(Λ, prox)` (`Definition 3`),
`y 0 ∈ Λ`, and for a given `ε > 0` the `ε`-output of `A` exists for every `x₀ ∈ Λ`, every sequence
`{y^k}` generated by `Algorithm 3` admits an `ε'`-output for every `ε' > ε`. -/
theorem theorem4_5_1_repaired
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ : Set X} {prox : X → ℝ} {A : X → X} {φ : X → ℝ} {η : ℕ → ℝ} {N : ℕ} {y : ℕ → X}
    (hspr : IsStronglyPerturbationResilient Λ prox A)
    (halg : IsAlgorithm3Sequence A φ η N y)
    (hy₀ : y 0 ∈ Λ)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hbasic : ∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀))
    {ε' : ℝ} (hε' : ε < ε') :
    HasEpsOutput prox ε' y :=
  halg.hasEpsOutput_of_isStronglyPerturbationResilient hspr hy₀ hε_pos hbasic hε'

private noncomputable def errataCounterexOp (x : ℝ) : ℝ :=
  @ite ℝ (x = 1 ∨ 10 < x) (Classical.propDecidable _) 10 0

private lemma errataCounterexOp_def (x : ℝ) :
    errataCounterexOp x = @ite ℝ (x = 1 ∨ 10 < x) (Classical.propDecidable _) 10 0 :=
  rfl

private lemma errataCounterexOp_unperturbed_hits_zero (x₀ : ℝ) :
    errataCounterexOp^[1] x₀ = 0 ∨ errataCounterexOp^[2] x₀ = 0 := by
  by_cases h : x₀ = 1 ∨ 10 < x₀
  · right
    rw [Function.iterate_succ_apply', Function.iterate_one, errataCounterexOp_def x₀,
      ite_eq_left h, errataCounterexOp_def 10, ite_eq_right]
    norm_num
  · left
    rw [Function.iterate_one, errataCounterexOp_def x₀, ite_eq_right h]

/-- **Counterexample to unamended Theorem 2** (`\label{theorem4.5-1}`, line 804): on `Λ = ℝ`
(`EuclideanSpace ℝ (Fin 1)` up to isometric coordinate identification, here stated directly on `ℝ`)
with `C = {{0}}`, `prox x = |x|`, `φ x = -x`, and `A x = if x = 1 ∨ 10 < x then 10 else 0`,
every unperturbed orbit `x^{k+1} = A(x^k)` from every `x₀ ∈ Λ` admits a `(1 / 2)`-output
(`ε = 1/2`), yet `Algorithm 3` initialized at `y₀ = -3` with `N = 1` and `η ℓ = 4 * (2⁻¹) ^ ℓ`
generates `y = (-3, 10, 10, ...)`, which has no `2`-output (`ε' = 2 > 1/2`). -/
theorem theorem4_5_1_unrepaired_counterexample :
    ∃ (Λ : Set ℝ) (prox : ℝ → ℝ) (A : ℝ → ℝ) (φ : ℝ → ℝ) (η : ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ)
      (ε ε' : ℝ),
      (∀ x, A x ∈ Λ) ∧
      (∀ x ∈ Λ, 0 ≤ prox x) ∧
      0 < ε ∧ ε < ε' ∧
      (∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀)) ∧
      IsAlgorithm3Sequence A φ η N y ∧
      y 0 ∈ Λ ∧
      ¬ HasEpsOutput prox ε' y := by
  let prox : ℝ → ℝ := fun x ↦ |x|
  let φ : ℝ → ℝ := fun x ↦ -x
  let η : ℕ → ℝ := fun ℓ ↦ 4 * (2⁻¹ : ℝ) ^ ℓ
  let y : ℕ → ℝ := fun k ↦ if k = 0 then -3 else 10
  let yInner : ℕ → ℕ → ℝ := fun k n ↦ if n = 0 then y k else y k + η k
  refine ⟨Set.univ, prox, errataCounterexOp, φ, η, 1, y, 1 / 2, 2,
    fun _ ↦ trivial, fun x _ ↦ abs_nonneg x, by norm_num, by norm_num, ?_, ?_, trivial, ?_⟩
  · intro x₀ _
    rw [hasEpsOutput_iff_exists_le]
    rcases errataCounterexOp_unperturbed_hits_zero x₀ with h1 | h2
    · rw [Function.iterate_one] at h1
      exact ⟨1, by simp [prox, h1]⟩
    · exact ⟨2, by simp [prox, h2]⟩
  · have hη_pos : ∀ ℓ, 0 < η ℓ := fun _ ↦ by positivity
    have hη_sum : Summable η :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
    refine ⟨one_pos, hη_pos, hη_sum, yInner, (fun _ _ ↦ (1 : ℝ)), (fun k _ ↦ k),
      fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
    · intro k n hn
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      refine ⟨by norm_num, 1, one_pos, fun t ht ↦ ?_⟩
      simp only [φ, smul_eq_mul, mul_one]
      linarith [ht.1]
    · intro k n hn
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      refine ⟨by simp [yInner], ?_⟩
      simp only [yInner, one_ne_zero, ↓reduceIte, zero_add, φ]
      have hη_nn : 0 ≤ η k := (hη_pos k).le
      linarith
    · intro k₁ n₁ k₂ n₂ hn₁ hn₂ hlex
      obtain rfl : n₁ = 0 := Nat.lt_one_iff.mp hn₁
      obtain rfl : n₂ = 0 := Nat.lt_one_iff.mp hn₂
      rcases hlex with hlt | ⟨_, hlt⟩
      · exact hlt
      · omega
    · intro k
      rcases k with _ | k
      · simp only [y, yInner, ↓reduceIte, one_ne_zero, zero_add, errataCounterexOp_def]
        have h1 : (-3 : ℝ) + η 0 = 1 := by simp [η]; norm_num
        rw [ite_eq_left (Or.inl h1)]
      · simp only [y, yInner, Nat.succ_ne_zero, ↓reduceIte, one_ne_zero, errataCounterexOp_def]
        have hgt : (10 : ℝ) < 10 + η (k + 1) := by linarith [hη_pos (k + 1)]
        rw [ite_eq_left (Or.inr hgt)]
  · intro hout
    rcases hasEpsOutput_iff_exists_le.mp hout with ⟨_ | k, hk⟩ <;>
      { simp only [y, prox, Nat.succ_ne_zero, ↓reduceIte] at hk; norm_num at hk }

end StrongSuperiorization

/-! ### Subsection 5.2: Proximity-Target Curves -/

section ProximityTargetCurves

/-- Monotone proximity of a finite sequence `x` on the index window `[K_lo, K_hi]` (`Definition 5`):
`K_lo < K_hi` and `prox (x (k - 1)) > prox (x k)` for all `K_lo < k ≤ K_hi`. -/
abbrev IsMonotoneProximity {X : Type*} (prox : X → ℝ) (x : ℕ → X) (K_lo K_hi : ℕ) : Prop :=
  Optimization.IsMonotoneProximity prox x K_lo K_hi

/-- Piecewise-linear proximity-target curve `P ⊆ ℝ × ℝ` associated with a finite sequence
`x` on `[K_lo, K_hi]` (`Definition 6`). -/
abbrev proximityTargetCurve {X : Type*} (prox : X → ℝ) (φ : X → ℝ) (x : ℕ → X)
    (K_lo K_hi : ℕ) : Set (ℝ × ℝ) :=
  Optimization.proximityTargetCurve prox φ x K_lo K_hi

/-- Canonical piecewise-linear graph function `γ_U : ℝ → ℝ` parameterizing `proximityTargetCurve`
on `[prox (x K_hi), prox (x K_lo)]`. -/
noncomputable abbrev proximityTargetCurve_graph_fn {X : Type*} (prox : X → ℝ) (φ : X → ℝ)
    (x : ℕ → X) (K_lo K_hi : ℕ) : ℝ → ℝ :=
  Optimization.proximityTargetFunction prox φ x K_lo K_hi

/-- Existence and uniqueness of the proximity-target curve (`Definition 6`): for every
`h ∈ [prox (x K_hi), prox (x K_lo)]`, there exists a unique `v ∈ ℝ` with
`(h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi`. -/
theorem proximityTargetCurve_unique {X : Type*} {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X}
    {K_lo K_hi : ℕ} (hm : IsMonotoneProximity prox x K_lo K_hi)
    {h : ℝ} (hh : h ∈ Set.Icc (prox (x K_hi)) (prox (x K_lo))) :
    ∃! v : ℝ, (h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi :=
  Optimization.existsUnique_mem_proximityTargetCurve hm hh

/-- Better-targeted ordering `R ⪯_{PT} S` between two monotone-proximity sequences (`Definition 7`,
`\label{def:comparison}`). -/
abbrev IsBetterTargeted {X : Type*} (prox : X → ℝ) (φ : X → ℝ)
    (x : ℕ → X) (K_lo K_hi : ℕ) (y : ℕ → X) (L_lo L_hi : ℕ) : Prop :=
  Optimization.IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi

/-- Characterization of `IsBetterTargeted` in terms of pointwise inequality of the piecewise-linear
proximity-target curve functions on `[max (prox (x K_hi)) (prox (y L_hi)), min ...]`. -/
theorem isBetterTargeted_iff_curve_fn_le {X : Type*} {prox : X → ℝ} {φ : X → ℝ}
    {x y : ℕ → X} {K_lo K_hi L_lo L_hi : ℕ}
    (hmx : IsMonotoneProximity prox x K_lo K_hi)
    (hmy : IsMonotoneProximity prox y L_lo L_hi) :
    IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi ↔
      max (prox (x K_hi)) (prox (y L_hi)) ≤ min (prox (x K_lo)) (prox (y L_lo)) ∧
        ∀ h ∈ Set.Icc (max (prox (x K_hi)) (prox (y L_hi)))
            (min (prox (x K_lo)) (prox (y L_lo))),
          proximityTargetCurve_graph_fn prox φ x K_lo K_hi h ≤
            proximityTargetCurve_graph_fn prox φ y L_lo L_hi h :=
  Optimization.isBetterTargeted_iff_proximityTargetFunction_le hmx hmy

/-- Reflexivity of `IsBetterTargeted` on any monotone-proximity sequence. -/
theorem isBetterTargeted_refl_paper {X : Type*} {prox : X → ℝ} {φ : X → ℝ}
    {x : ℕ → X} {K_lo K_hi : ℕ} (hm : IsMonotoneProximity prox x K_lo K_hi) :
    IsBetterTargeted prox φ x K_lo K_hi x K_lo K_hi :=
  Optimization.isBetterTargeted_refl hm

/-- Overlap antisymmetry of `IsBetterTargeted`: mutual dominance forces equality of the
proximity-target curve functions across the shared proximity interval. -/
theorem isBetterTargeted_antisymm_on_overlap {X : Type*} {prox : X → ℝ} {φ : X → ℝ}
    {x y : ℕ → X} {K_lo K_hi L_lo L_hi : ℕ}
    (hmx : IsMonotoneProximity prox x K_lo K_hi)
    (hmy : IsMonotoneProximity prox y L_lo L_hi)
    (hxy : IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi)
    (hyx : IsBetterTargeted prox φ y L_lo L_hi x K_lo K_hi)
    {h : ℝ} (hh : h ∈ Set.Icc (max (prox (x K_hi)) (prox (y L_hi)))
        (min (prox (x K_lo)) (prox (y L_lo)))) :
    proximityTargetCurve_graph_fn prox φ x K_lo K_hi h =
      proximityTargetCurve_graph_fn prox φ y L_lo L_hi h :=
  hxy.eq_on_overlap hmx hmy hyx hh

/-- Transitivity of `IsBetterTargeted` when the outer overlap interval is covered by the proximity
range of the intermediate sequence. -/
theorem isBetterTargeted_trans_of_overlap_subset {X : Type*} {prox : X → ℝ} {φ : X → ℝ}
    {x y z : ℕ → X} {K_lo K_hi L_lo L_hi M_lo M_hi : ℕ}
    (hmx : IsMonotoneProximity prox x K_lo K_hi)
    (hmy : IsMonotoneProximity prox y L_lo L_hi)
    (hmz : IsMonotoneProximity prox z M_lo M_hi)
    (hxy : IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi)
    (hyz : IsBetterTargeted prox φ y L_lo L_hi z M_lo M_hi)
    (htu : max (prox (x K_hi)) (prox (z M_hi)) ≤ min (prox (x K_lo)) (prox (z M_lo)))
    (hcov : Set.Icc (max (prox (x K_hi)) (prox (z M_hi)))
        (min (prox (x K_lo)) (prox (z M_lo))) ⊆
      Set.Icc (prox (y L_hi)) (prox (y L_lo))) :
    IsBetterTargeted prox φ x K_lo K_hi z M_lo M_hi :=
  hxy.trans_of_overlap_subset hmx hmy hmz hyz htu hcov

/-- Concrete witness for proximity-target curve comparisons (`Definition 7`): demonstrating both
strictly better-targeted dominance and curve crossing (incomparability). -/
theorem proximity_target_fin2_witness :
    (∃ (prox φ : ℝ → ℝ) (x y : ℕ → ℝ) (K_lo K_hi L_lo L_hi : ℕ),
      IsMonotoneProximity prox x K_lo K_hi ∧ IsMonotoneProximity prox y L_lo L_hi ∧
      IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi ∧
      ¬ IsBetterTargeted prox φ y L_lo L_hi x K_lo K_hi) ∧
    (∃ (prox φ : ℝ → ℝ) (x y : ℕ → ℝ) (K_lo K_hi L_lo L_hi : ℕ),
      IsMonotoneProximity prox x K_lo K_hi ∧ IsMonotoneProximity prox y L_lo L_hi ∧
      ¬ IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi ∧
      ¬ IsBetterTargeted prox φ y L_lo L_hi x K_lo K_hi) :=
  Optimization.exists_isBetterTargeted_and_incomparable

end ProximityTargetCurves

/-! ### Section 6: The Superiorization Methodology Guarantee Problem -/

section GuaranteeProblem

/-- Normalized interlaced direction `v^k` induced by an auxiliary operator `B` at `y`
(`Section 6`, Eq. (17)). -/
noncomputable abbrev interlacedDirection {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → X) (y : X) : X :=
  Optimization.interlacedDirection B y

/-- Interlaced superiorized process `y^{k+1} = A(y^k + β_k v^k)` driven by basic operator `A` and
auxiliary operator `B` (`Section 6`, Eq. (18)). -/
noncomputable abbrev interlacedOrbit {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : X → X) (β : ℕ → ℝ) (y₀ : X) : ℕ → X :=
  Optimization.interlacedOrbit A B β y₀

/-- Every interlaced orbit with `β k ≥ 0` and `Summable β` is a boundedly perturbed sequence for
the basic operator `A` (`Section 6`). -/
theorem interlacedOrbit_isBoundedPerturbed
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : X → X) {β : ℕ → ℝ} (y₀ : X)
    (hβ_nonneg : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) :
    IsBoundedPerturbedSeq A (interlacedOrbit A B β y₀) :=
  Optimization.isBoundedPerturbedSeq_interlacedOrbit y₀ hβ_nonneg hβ_sum

private lemma interlacedOrbit_eq_perturbedIter
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : X → X) (β : ℕ → ℝ) (y₀ : X) (k : ℕ) :
    interlacedOrbit A B β y₀ k =
      perturbedIter A β (fun j ↦ interlacedDirection B (interlacedOrbit A B β y₀ j)) y₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Optimization.interlacedOrbit A B β y₀ (k + 1) = _
    rw [Optimization.interlacedOrbit_succ, perturbedIter_succ, ← ih]

/-- When the basic operator `A` is bounded-perturbation resilient with respect to `S`, every
interlaced orbit `interlacedOrbit A B β y₀` with `β k ≥ 0` and `Summable β` converges in norm to a
point `y^* ∈ S` (`Section 6`). -/
theorem interlacedOrbit_converges
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {A B : X → X} {β : ℕ → ℝ} (y₀ : X)
    (hbasic : ∀ x₀ : X, ∃ xStar ∈ S, Tendsto (fun k ↦ A^[k] x₀) atTop (𝓝 xStar))
    (hbpr : IsBoundedPerturbationResilient S A)
    (hβ_nonneg : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) :
    ∃ yStar ∈ S, Tendsto (interlacedOrbit A B β y₀) atTop (𝓝 yStar) := by
  obtain ⟨yStar, hyStar, hlim⟩ :=
    hbpr hbasic
      (β := β) (v := fun k ↦ interlacedDirection B (interlacedOrbit A B β y₀ k))
      ⟨hβ_nonneg, hβ_sum, (Metric.isBounded_iff_subset_closedBall (0 : X)).mpr
        ⟨1, by rintro _ ⟨k, rfl⟩; simpa using norm_interlacedDirection_le_one B _⟩⟩ y₀
  exact ⟨yStar, hyStar, hlim.congr fun k ↦ (interlacedOrbit_eq_perturbedIter A B β y₀ k).symm⟩

/-- The guarantee problem predicate (`Definition 8`, Section 6): from initialization `y₀`, the
unperturbed basic algorithm `A` converges to `x^* ∈ S`, the superiorized sequence `y` converges to
`y^* ∈ S`, and `φ y^* ≤ φ x^*`. -/
abbrev SatisfiesGuaranteeProblem {X : Type*} [TopologicalSpace X]
    (S : Set X) (φ : X → ℝ) (A : X → X) (y₀ : X) (y : ℕ → X) : Prop :=
  Optimization.SatisfiesSuperiorizationGuarantee S φ A y₀ y

private noncomputable def obliqueProjFin2 (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0 - 2 * u 1, 0]

private noncomputable def gradStepFin2 (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0 - 1, u 1 - 1]

private lemma norm_sub_gradStepFin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖gradStepFin2 u - u‖ = Real.sqrt 2 := by
  have hsq : ‖gradStepFin2 u - u‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖(u 0 - 1) - u 0‖ ^ 2 + ‖(u 1 - 1) - u 1‖ ^ 2 = 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hnn : 0 ≤ ‖gradStepFin2 u - u‖ := norm_nonneg _
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private lemma interlacedDirection_gradStepFin2 (u : EuclideanSpace ℝ (Fin 2)) :
    interlacedDirection gradStepFin2 u =
      WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
  have hne : ‖gradStepFin2 u - u‖ ≠ 0 := by
    rw [norm_sub_gradStepFin2]
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  change (if ‖gradStepFin2 u - u‖ ≠ 0 then
      ‖gradStepFin2 u - u‖⁻¹ • (gradStepFin2 u - u) else 0) =
    WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  rw [ite_eq_left hne, norm_sub_gradStepFin2]
  ext i
  fin_cases i
  · change (Real.sqrt 2)⁻¹ * ((u 0 - 1) - u 0) = -(Real.sqrt 2)⁻¹
    ring
  · change (Real.sqrt 2)⁻¹ * ((u 1 - 1) - u 1) = -(Real.sqrt 2)⁻¹
    ring

private noncomputable def decayStep (k : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ (k + 1)

private lemma norm_withLp_fin2_sub (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![b, 0]‖ =
      |a - b| := by
  have hsq :
      ‖(WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![b, 0]‖ ^ 2 =
        |a - b| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖a - b‖ ^ 2 + ‖(0 : ℝ) - 0‖ ^ 2 = |a - b| ^ 2
    rw [Real.norm_eq_abs, sub_self, norm_zero]
    ring
  nlinarith [norm_nonneg
      ((WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![b, 0]),
    abs_nonneg (a - b)]

private def xAxisFin2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 1 = 0}

private lemma obliqueProjFin2_unpert_tendsto (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ xStar ∈ xAxisFin2,
      Tendsto (fun k ↦ obliqueProjFin2^[k] x₀) atTop (𝓝 xStar) := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀ 0 - 2 * x₀ 1, 0]
  refine ⟨xStar, rfl, ?_⟩
  have hiter : ∀ k : ℕ, obliqueProjFin2^[k + 1] x₀ = xStar := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext j
      fin_cases j
      · change (x₀ 0 - 2 * x₀ 1) - 2 * 0 = x₀ 0 - 2 * x₀ 1
        ring
      · rfl
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]
    exact (hiter m).symm)

private lemma obliqueProjFin2_bpr :
    IsBoundedPerturbationResilient xAxisFin2 obliqueProjFin2 := by
  intro _ γ v ⟨hγ_nn, hγ_sum, hv_bdd⟩ y₀
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hv_bdd
  let c : ℕ → ℝ := fun k ↦ γ k * (v k 0 - 2 * v k 1)
  have hc_sum : Summable c := by
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg (v 0)) (hM (v 0) (mem_range_self 0))
    refine Summable.of_norm_bounded (g := fun k ↦ (3 * M) * γ k)
      (hγ_sum.mul_left (3 * M)) fun k ↦ ?_
    have hvk : ‖v k‖ ≤ M := hM (v k) (mem_range_self k)
    have h0 : |v k 0| ≤ M := by
      calc |v k 0| = ‖v k 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v k‖ := PiLp.norm_apply_le (v k) 0
        _ ≤ M := hvk
    have h1 : |v k 1| ≤ M := by
      calc |v k 1| = ‖v k 1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v k‖ := PiLp.norm_apply_le (v k) 1
        _ ≤ M := hvk
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hγ_nn k)]
    have hlin : |v k 0 - 2 * v k 1| ≤ 3 * M := by
      calc |v k 0 - 2 * v k 1| ≤ |v k 0| + |2 * v k 1| := abs_sub _ _
        _ = |v k 0| + 2 * |v k 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ M + 2 * M := by linarith
        _ = 3 * M := by ring
    calc γ k * |v k 0 - 2 * v k 1| ≤ γ k * (3 * M) :=
          mul_le_mul_of_nonneg_left hlin (hγ_nn k)
      _ = (3 * M) * γ k := mul_comm _ _
  refine ⟨WithLp.toLp 2 ![y₀ 0 - 2 * y₀ 1 + ∑' k, c k, 0], rfl, ?_⟩
  have horbit : ∀ k : ℕ,
      perturbedIter obliqueProjFin2 γ v y₀ (k + 1) =
        WithLp.toLp 2 ![y₀ 0 - 2 * y₀ 1 + ∑ j ∈ Finset.range (k + 1), c j, 0] := by
    intro k
    induction k with
    | zero =>
      rw [perturbedIter_succ, perturbedIter_zero]
      ext j
      fin_cases j
      · simp [obliqueProjFin2, c]
        ring
      · rfl
    | succ k ih =>
      rw [perturbedIter_succ, ih]
      ext j
      fin_cases j
      · simp [obliqueProjFin2, Finset.sum_range_succ, c]
        ring
      · rfl
  have hsum_lim : Tendsto
      (fun k : ℕ ↦ y₀ 0 - 2 * y₀ 1 + ∑ j ∈ Finset.range (k + 1), c j) atTop
      (𝓝 (y₀ 0 - 2 * y₀ 1 + ∑' j, c j)) :=
    tendsto_const_nhds.add ((hc_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_atTop] at hsum_lim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hsum_lim ε hε
  refine ⟨K + 1, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show K + 1 + k = (K + k) + 1 by omega, horbit (K + k), dist_eq_norm,
    norm_withLp_fin2_sub]
  have hdist := hK (K + k) (Nat.le_add_right K k)
  rwa [Real.dist_eq] at hdist

private lemma obliqueProjFin2_interlaced_tendsto :
    Tendsto (interlacedOrbit obliqueProjFin2 gradStepFin2 decayStep 0) atTop
      (𝓝 (WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0])) := by
  have hy_eq : ∀ k : ℕ,
      interlacedOrbit obliqueProjFin2 gradStepFin2 decayStep 0 k =
        WithLp.toLp 2 ![(1 - (2⁻¹ : ℝ) ^ k) * (Real.sqrt 2)⁻¹, 0] := by
    intro k
    induction k with
    | zero =>
      ext j
      fin_cases j <;> simp [interlacedOrbit_zero]
    | succ k ih =>
      have ih' : Optimization.interlacedOrbit obliqueProjFin2 gradStepFin2 decayStep 0 k =
          WithLp.toLp 2 ![(1 - (2⁻¹ : ℝ) ^ k) * (Real.sqrt 2)⁻¹, 0] := ih
      change Optimization.interlacedOrbit obliqueProjFin2 gradStepFin2 decayStep 0 (k + 1) = _
      rw [Optimization.interlacedOrbit_succ, ih']
      have hdir : Optimization.interlacedDirection gradStepFin2
          (WithLp.toLp 2 ![(1 - (2⁻¹ : ℝ) ^ k) * (Real.sqrt 2)⁻¹, 0]) =
          WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] :=
        interlacedDirection_gradStepFin2 _
      rw [hdir]
      ext j
      fin_cases j
      · simp [obliqueProjFin2, decayStep, pow_succ]
        ring
      · rfl
  let yLim : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_y : ∀ k : ℕ,
      ‖interlacedOrbit obliqueProjFin2 gradStepFin2 decayStep 0 k - yLim‖ =
        (2⁻¹ : ℝ) ^ k * (Real.sqrt 2)⁻¹ := fun k ↦ by
    rw [hy_eq k, norm_withLp_fin2_sub,
      show (1 - (2⁻¹ : ℝ) ^ k) * (Real.sqrt 2)⁻¹ - (Real.sqrt 2)⁻¹ =
        -((2⁻¹ : ℝ) ^ k * (Real.sqrt 2)⁻¹) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
  have h0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k * (Real.sqrt 2)⁻¹) atTop
      (𝓝 (0 * (Real.sqrt 2)⁻¹)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at h0
  exact h0.congr fun k ↦ (hnorm_y k).symm

private lemma guarantee_problem_fin2_positive :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (y₀ : EuclideanSpace ℝ (Fin 2)) (y : ℕ → EuclideanSpace ℝ (Fin 2)),
      SatisfiesGuaranteeProblem S φ A y₀ y := by
  obtain ⟨_, _, ⟨yB, _, _, _, _, _, xStar, hxStar, yStar, hyStar, hxLim, hyLim, hlt⟩⟩ :=
    weak_superiorization_fin2_witness
  exact ⟨feasibleSet strictFejerConstraintFin2, strictFejerObjFin2,
    stringAvgProj strictFejerConstraintFin2 (kaczmarzIndexSet 2) (kaczmarzWeight 2),
    WithLp.toLp 2 ![(2 : ℝ), 0], yB, xStar, hxStar, yStar, hyStar, hxLim, hyLim, hlt.le⟩

private lemma guarantee_problem_fin2_negative :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (β : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)),
      S.Nonempty ∧
      (∀ x₀, ∃ xStar ∈ S, Tendsto (fun k ↦ A^[k] x₀) atTop (𝓝 xStar)) ∧
      Optimization.IsBoundedPerturbationResilient S A ∧
      (∀ k, 0 ≤ β k) ∧ Summable β ∧
      ¬ ∃ xStar ∈ S, ∃ yStar ∈ S,
        Tendsto (fun k ↦ A^[k] y₀) atTop (𝓝 xStar) ∧
        Tendsto (Optimization.interlacedOrbit A B β y₀) atTop (𝓝 yStar) ∧
        φ yStar ≤ φ xStar := by
  have hβ_nn : ∀ k, 0 ≤ decayStep k := fun _ ↦ by unfold decayStep; positivity
  have hβ_sum : Summable decayStep := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
    refine hgeom.congr fun k ↦ ?_
    unfold decayStep
    rw [pow_succ']
    ring
  refine ⟨xAxisFin2, fun u ↦ u 0 + u 1, obliqueProjFin2, gradStepFin2, decayStep, 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, rfl⟩
  · exact obliqueProjFin2_unpert_tendsto
  · exact obliqueProjFin2_bpr
  · exact hβ_nn
  · exact hβ_sum
  · intro hguar
    obtain ⟨xStar, hxStar, yStar, hyStar, hxLim, hyLim, hφ_le⟩ := hguar
    have hxStar_eq : xStar = 0 := by
      have hx0 :
          Tendsto (fun k ↦ obliqueProjFin2^[k] (0 : EuclideanSpace ℝ (Fin 2))) atTop (𝓝 0) := by
        have hfix : ∀ k : ℕ, obliqueProjFin2^[k] (0 : EuclideanSpace ℝ (Fin 2)) = 0 := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih]
            ext j
            fin_cases j <;> norm_num [obliqueProjFin2]
        exact tendsto_const_nhds.congr fun k ↦ (hfix k).symm
      exact tendsto_nhds_unique hxLim hx0
    have hyStar_eq : yStar = WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0] :=
      tendsto_nhds_unique hyLim obliqueProjFin2_interlaced_tendsto
    rw [hxStar_eq, hyStar_eq] at hφ_le
    change (Real.sqrt 2)⁻¹ + 0 ≤ (0 : ℝ) + 0 at hφ_le
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    linarith

/-- Concrete 2D Euclidean sharpness witness for the guarantee problem (`Definition 8`, Section 6):
1. **Positive case**: from `weak_superiorization_fin2_witness`, superiorized DSAP satisfies
   `SatisfiesGuaranteeProblem` with strict improvement `φ y^* = 1 < 2 = φ x^*`.
2. **Sharpness (negative case)**: on `EuclideanSpace ℝ (Fin 2)` with `S = ℝ × {0}` (not a
   singleton), the oblique projection `A(u₀, u₁) = (u₀ - 2 u₁, 0)` converges globally to `S` and
   is bounded-perturbation resilient with respect to `S`, while `B(u) = u - ∇φ(u)` for
   `φ(u₀, u₁) = u₀ + u₁` gives strict descent directions everywhere; yet from `y₀ = (0, 0)` with
   `β_k = (2⁻¹) ^ (k + 1)`, the unperturbed limit is `x^* = (0, 0)` whereas the interlaced
   orbit converges to `y^* = ((Real.sqrt 2)⁻¹, 0) ∈ S` with
   `φ y^* = (Real.sqrt 2)⁻¹ > 0 = φ x^*`. -/
theorem guarantee_problem_fin2_witness :
    (∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (y₀ : EuclideanSpace ℝ (Fin 2)) (y : ℕ → EuclideanSpace ℝ (Fin 2)),
      SatisfiesGuaranteeProblem S φ A y₀ y) ∧
    (∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (β : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)),
      S.Nonempty ∧
      (∀ x₀, ∃ xStar ∈ S, Tendsto (fun k ↦ A^[k] x₀) atTop (𝓝 xStar)) ∧
      Optimization.IsBoundedPerturbationResilient S A ∧
      (∀ k, 0 ≤ β k) ∧ Summable β ∧
      ¬ ∃ xStar ∈ S, ∃ yStar ∈ S,
        Tendsto (fun k ↦ A^[k] y₀) atTop (𝓝 xStar) ∧
        Tendsto (Optimization.interlacedOrbit A B β y₀) atTop (𝓝 yStar) ∧
        φ yStar ≤ φ xStar) :=
  ⟨guarantee_problem_fin2_positive, guarantee_problem_fin2_negative⟩

end GuaranteeProblem

end Papers.arxiv_2212_14724
