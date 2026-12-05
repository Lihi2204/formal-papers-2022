module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musavvir Ali, Ehtesham Akhter,
   "w-Invexity and Optimality Problem", arXiv:2208.10080 (2022-08-22),
   https://arxiv.org/abs/2208.10080. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2208_10080.Defs

/-!
# Examples and Separations for w-Invexity

Concrete examples, counterexamples, sharp repairs, and separation witnesses for $w$-invex sets
and $w$-preinvex, $w$-strictly preinvex, and $w$-prequasi-invex functions on `ℝ`,
`EuclideanSpace ℝ (Fin n)`, and general real normed spaces:

1. **$w$-invex sets beyond invex sets**: nonnegative rays and half-spaces on `ℝ` and
   `EuclideanSpace ℝ (Fin n)` that are $w$-invex yet not invex.
2. **$w$-strict preinvexity vs. $w$-preinvexity**: counterexample to the unconditional inclusion
   (discontinuous $\eta$ on the diagonal), sharp boundary/diagonal repair, topological continuity
   repair on open domains (and `Set.univ`), and continuous non-converse witnesses.
3. **$w$-preinvexity beyond preinvexity**: separation against both the same bifunction $\eta$ and
   every bifunction $\eta'$ on `ℝ` and `EuclideanSpace ℝ (Fin n)`.
4. **Affine, odd-power, and piecewise examples**: positive $w$-preinvexity on `ℝ`, refutations
   and repairs for the affine $+6$ sign discrepancy, odd-power $w$-prequasi-invexity separating
   from $w$-preinvexity, a simultaneous non-constant witness separating $w$-preinvexity from both
   $w$-strict preinvexity and preinvexity, and a discontinuous piecewise $w$-prequasi-invex map.

## Main declarations

* `Papers.arxiv_2208_10080.example32W`, `Papers.arxiv_2208_10080.example32Eta`,
  `Papers.arxiv_2208_10080.isWInvex_example32`,
  `Papers.arxiv_2208_10080.not_isInvex_example32`,
  `Papers.arxiv_2208_10080.exists_isWInvex_not_isInvex`,
  `Papers.arxiv_2208_10080.example32EuclideanSet`,
  `Papers.arxiv_2208_10080.example32EuclideanW`,
  `Papers.arxiv_2208_10080.example32EuclideanEta`,
  `Papers.arxiv_2208_10080.isWInvex_example32_euclidean`,
  `Papers.arxiv_2208_10080.not_isInvex_example32_euclidean`,
  `Papers.arxiv_2208_10080.exists_isWInvex_not_isInvex_euclidean`.
* `Papers.arxiv_2208_10080.exists_isWStrictPreinvexOn_not_isWPreinvexOn`,
  `Papers.arxiv_2208_10080.exists_isWStrictPreinvexOn_not_isWPreinvexOn_euclidean`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_boundary`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_continuous_of_isOpen`,
  `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_continuous`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWStrictPreinvexOn`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWStrictPreinvexOn_euclidean`.
* `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isPreinvexOn_same_eta`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isPreinvexOn_same_eta_euclidean`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isPreinvexOn_any_eta`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isPreinvexOn_any_eta_euclidean`.
* `Papers.arxiv_2208_10080.example34H`, `Papers.arxiv_2208_10080.example34W`,
  `Papers.arxiv_2208_10080.example34Eta`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_example34`.
* `Papers.arxiv_2208_10080.example35H`, `Papers.arxiv_2208_10080.example35W`,
  `Papers.arxiv_2208_10080.example35Eta`,
  `Papers.arxiv_2208_10080.not_isWPreinvexOn_example35`,
  `Papers.arxiv_2208_10080.not_isWStrictPreinvexOn_example35`,
  `Papers.arxiv_2208_10080.not_isPreinvexOn_example35`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_example35_repaired`,
  `Papers.arxiv_2208_10080.example37Repaired_witness`.
* `Papers.arxiv_2208_10080.example36H`, `Papers.arxiv_2208_10080.example36W`,
  `Papers.arxiv_2208_10080.example36Eta`,
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_example36`,
  `Papers.arxiv_2208_10080.not_isWPreinvexOn_example36`,
  `Papers.arxiv_2208_10080.exists_isWPrequasiInvexOn_not_isWPreinvexOn`.
* `Papers.arxiv_2208_10080.example38H`, `Papers.arxiv_2208_10080.example38W`,
  `Papers.arxiv_2208_10080.example38Eta`,
  `Papers.arxiv_2208_10080.isWInvex_example38`,
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_example38`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.10080`):

* Section 3, Remark 3.1 & Example 3.2: `Papers.arxiv_2208_10080.example32W`,
  `Papers.arxiv_2208_10080.example32Eta`, `Papers.arxiv_2208_10080.isWInvex_example32`,
  `Papers.arxiv_2208_10080.not_isInvex_example32`,
  `Papers.arxiv_2208_10080.exists_isWInvex_not_isInvex`, and the Euclidean lifts
  `Papers.arxiv_2208_10080.isWInvex_example32_euclidean`,
  `Papers.arxiv_2208_10080.not_isInvex_example32_euclidean`.
* Section 3, Remark 3.2: counterexamples
  `Papers.arxiv_2208_10080.exists_isWStrictPreinvexOn_not_isWPreinvexOn` and
  `Papers.arxiv_2208_10080.exists_isWStrictPreinvexOn_not_isWPreinvexOn_euclidean`; sharp boundary
  repair `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_boundary`; continuity
  repair `Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_continuous`; non-converse
  witnesses `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWStrictPreinvexOn` and
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isWStrictPreinvexOn_euclidean`.
* Section 3, Remark 3.3:
  `Papers.arxiv_2208_10080.exists_isWPrequasiInvexOn_not_isWPreinvexOn` (derived from
  Example 3.6; the forward implication `IsWPreinvexOn.isWPrequasiInvexOn` lives in
  `Papers/arxiv_2208_10080/Properties.lean`).
* Section 3, Remark 3.4:
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isPreinvexOn_same_eta`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isPreinvexOn_same_eta_euclidean`,
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isPreinvexOn_any_eta`, and
  `Papers.arxiv_2208_10080.exists_isWPreinvexOn_not_isPreinvexOn_any_eta_euclidean`.
* Section 3, Example 3.4: `Papers.arxiv_2208_10080.example34H`,
  `Papers.arxiv_2208_10080.example34W`, `Papers.arxiv_2208_10080.example34Eta`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_example34`.
* Section 3, Examples 3.5 and 3.7: `Papers.arxiv_2208_10080.example35H`,
  `Papers.arxiv_2208_10080.example35W`, `Papers.arxiv_2208_10080.example35Eta`,
  `Papers.arxiv_2208_10080.not_isWPreinvexOn_example35`,
  `Papers.arxiv_2208_10080.not_isWStrictPreinvexOn_example35`,
  `Papers.arxiv_2208_10080.not_isPreinvexOn_example35`,
  `Papers.arxiv_2208_10080.isWPreinvexOn_example35_repaired`,
  `Papers.arxiv_2208_10080.example37Repaired_witness`.
* Section 3, Example 3.6: `Papers.arxiv_2208_10080.example36H`,
  `Papers.arxiv_2208_10080.example36W`, `Papers.arxiv_2208_10080.example36Eta`,
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_example36`,
  `Papers.arxiv_2208_10080.not_isWPreinvexOn_example36`.
* Section 3, Example 3.8: `Papers.arxiv_2208_10080.example38H`,
  `Papers.arxiv_2208_10080.example38W`, `Papers.arxiv_2208_10080.example38Eta`,
  `Papers.arxiv_2208_10080.isWInvex_example38`,
  `Papers.arxiv_2208_10080.isWPrequasiInvexOn_example38`.

## Formalization Notes

* Section 3, Remark 3.2 states unconditionally that every $w$-strictly preinvex function is
  $w$-preinvex. Because `IsWStrictPreinvexOn` omits `δ = 0`, `δ = 1`, and the diagonal
  `z₁ = z₂`, the literal implication fails (for instance when `w = id`, `h z = ‖z‖ ^ 2`, and
  `η z₁ z₂ = if z₁ = z₂ then e₀ else z₁ - z₂`, proved in
  `Papers.arxiv_2208_10080.exists_isWStrictPreinvexOn_not_isWPreinvexOn`). Sharp repairs hold
  under explicit boundary/diagonal hypotheses
  (`Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_boundary`) or continuity on an
  open set / `Set.univ`
  (`Papers.arxiv_2208_10080.IsWStrictPreinvexOn.isWPreinvexOn_of_continuous`).
* Section 3, Examples 3.5 and 3.7 define `h z = z + k`, `w z = z + 6`, and
  `η z₁ z₂ = z₁ - z₂ + 6`, giving `h (w z₂ + δ * η z₁ (w z₂)) = δ * h z₁ + (1 - δ) * h z₂ + 6`,
  which exceeds `δ * h z₁ + (1 - δ) * h z₂` by `6 > 0` everywhere (and similarly fails
  preinvexity w.r.t. `η` at `z₁ = z₂ = 0, δ = 1`). We formalize these refutations alongside the
  repaired affine witness (`w z = z - 6`, `η z₁ z₂ = z₁ - z₂ - 6`) and a simultaneous non-constant
  witness `h z = max 0 (|z| - 1)` with `w z = 0`, `η z₁ z₂ = z₁ - 2 * z₂`
  (`Papers.arxiv_2208_10080.example37Repaired_witness`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2208_10080

/-! ### 1. Non-Invex w-Invex Sets -/

section NonInvexWInvexSet

/-- The shift map `z ↦ z + 2` on `ℝ`. -/
def example32W (z : ℝ) : ℝ :=
  z + 2

/-- Definitional unfolding of `example32W`. -/
theorem example32W_def (z : ℝ) : example32W z = z + 2 :=
  rfl

/-- Evaluation formula for `example32W`. -/
@[simp, grind =]
theorem example32W_apply (z : ℝ) : example32W z = z + 2 :=
  rfl

/-- The bifunction `(z₁, z₂) ↦ z₁ * (z₂ - 2)` on `ℝ`. -/
def example32Eta (z₁ z₂ : ℝ) : ℝ :=
  z₁ * (z₂ - 2)

/-- Definitional unfolding of `example32Eta`. -/
theorem example32Eta_def (z₁ z₂ : ℝ) : example32Eta z₁ z₂ = z₁ * (z₂ - 2) :=
  rfl

/-- Evaluation formula for `example32Eta`. -/
@[simp, grind =]
theorem example32Eta_apply (z₁ z₂ : ℝ) : example32Eta z₁ z₂ = z₁ * (z₂ - 2) :=
  rfl

/-- The nonnegative ray `[0, ∞)` is `example32W`-invex with respect to `example32Eta`. -/
theorem isWInvex_example32 : IsWInvex example32W example32Eta (Set.Ici (0 : ℝ)) := by
  rw [isWInvex_iff]
  intro z₂ hz₂
  rw [isWInvexAt_iff]
  intro z₁ hz₁ δ hδ0 _
  change 0 ≤ example32W z₂ + δ * example32Eta z₁ (example32W z₂)
  rw [example32W_apply, example32Eta_apply]
  have hz₂_nonneg : 0 ≤ z₂ := hz₂
  have hz₁_nonneg : 0 ≤ z₁ := hz₁
  nlinarith [mul_nonneg hz₁_nonneg hz₂_nonneg]

/-- The nonnegative ray `[0, ∞)` is not invex with respect to `example32Eta`. -/
theorem not_isInvex_example32 : ¬ IsInvex ℝ example32Eta (Set.Ici (0 : ℝ)) := by
  intro hinv
  rw [isInvex_iff] at hinv
  have hmem := hinv (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    (show (1 : ℝ) ∈ Ici 0 from zero_le_one) (show (0 : ℝ) ≤ 1 from zero_le_one) le_rfl
  change 0 ≤ (0 : ℝ) + 1 * example32Eta 1 0 at hmem
  rw [example32Eta_apply] at hmem
  norm_num at hmem

/-- There exists a nonempty subset of `ℝ` that is `w`-invex for suitable `(w, η)` while failing
invexity with respect to `η`. -/
theorem exists_isWInvex_not_isInvex :
    ∃ (X : Set ℝ) (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ),
      X.Nonempty ∧ IsWInvex w η X ∧ ¬ IsInvex ℝ η X :=
  ⟨Set.Ici 0, example32W, example32Eta, ⟨0, le_rfl⟩, isWInvex_example32, not_isInvex_example32⟩

/-- The nonnegative first-coordinate half-space `{z : EuclideanSpace ℝ (Fin n) | 0 ≤ z 0}`. -/
def example32EuclideanSet (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | 0 ≤ z 0}

/-- Definitional unfolding of `example32EuclideanSet`. -/
theorem example32EuclideanSet_def (n : ℕ) [NeZero n] :
    example32EuclideanSet n = {z : EuclideanSpace ℝ (Fin n) | 0 ≤ z 0} :=
  rfl

/-- Membership characterization for `example32EuclideanSet`. -/
@[simp, grind =]
theorem mem_example32EuclideanSet_iff {n : ℕ} [NeZero n] {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ example32EuclideanSet n ↔ 0 ≤ z 0 :=
  Iff.rfl

/-- The first-coordinate shift `z ↦ z + EuclideanSpace.single 0 2` on `EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def example32EuclideanW {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  z + EuclideanSpace.single (0 : Fin n) (2 : ℝ)

/-- Definitional unfolding of `example32EuclideanW`. -/
theorem example32EuclideanW_def {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    example32EuclideanW z = z + EuclideanSpace.single (0 : Fin n) (2 : ℝ) :=
  rfl

/-- Evaluation formula for `example32EuclideanW`. -/
@[simp, grind =]
theorem example32EuclideanW_apply {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    example32EuclideanW z = z + EuclideanSpace.single (0 : Fin n) (2 : ℝ) :=
  rfl

/-- The lifted bifunction `(z₁, z₂) ↦ EuclideanSpace.single 0 (z₁ 0 * (z₂ 0 - 2))` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def example32EuclideanEta {n : ℕ} [NeZero n]
    (z₁ z₂ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (z₁ 0 * (z₂ 0 - 2))

/-- Definitional unfolding of `example32EuclideanEta`. -/
theorem example32EuclideanEta_def {n : ℕ} [NeZero n] (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    example32EuclideanEta z₁ z₂ = EuclideanSpace.single (0 : Fin n) (z₁ 0 * (z₂ 0 - 2)) :=
  rfl

/-- Evaluation formula for `example32EuclideanEta`. -/
@[simp, grind =]
theorem example32EuclideanEta_apply {n : ℕ} [NeZero n] (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    example32EuclideanEta z₁ z₂ = EuclideanSpace.single (0 : Fin n) (z₁ 0 * (z₂ 0 - 2)) :=
  rfl

/-- The half-space `example32EuclideanSet n` is `example32EuclideanW`-invex with respect to
`example32EuclideanEta` for every `n ≠ 0`. -/
theorem isWInvex_example32_euclidean {n : ℕ} [NeZero n] :
    IsWInvex example32EuclideanW example32EuclideanEta (example32EuclideanSet n) := by
  rw [isWInvex_iff]
  intro z₂ hz₂ z₁ hz₁ δ hδ0 _
  rw [mem_example32EuclideanSet_iff] at hz₁ hz₂ ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, example32EuclideanW_apply,
    example32EuclideanEta_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
  nlinarith [mul_nonneg hz₁ hz₂]

/-- The half-space `example32EuclideanSet n` is not invex with respect to `example32EuclideanEta`
for any `n ≠ 0`. -/
theorem not_isInvex_example32_euclidean {n : ℕ} [NeZero n] :
    ¬ IsInvex ℝ example32EuclideanEta (example32EuclideanSet n) := by
  intro hinv
  rw [isInvex_iff] at hinv
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ example32EuclideanSet n := by
    rw [mem_example32EuclideanSet_iff]
    exact le_rfl
  have h1 : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ example32EuclideanSet n := by
    rw [mem_example32EuclideanSet_iff, EuclideanSpace.single, PiLp.single_apply]
    simp only [↓reduceIte, zero_le_one]
  have hmem := hinv h0 h1 zero_le_one le_rfl
  rw [mem_example32EuclideanSet_iff] at hmem
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, example32EuclideanEta_apply,
    EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, PiLp.zero_apply] at hmem
  norm_num at hmem

/-- For every `n ≠ 0`, there exists a nonempty subset of `EuclideanSpace ℝ (Fin n)` that is
`w`-invex yet not invex with respect to `η`. -/
theorem exists_isWInvex_not_isInvex_euclidean {n : ℕ} [NeZero n] :
    ∃ (X : Set (EuclideanSpace ℝ (Fin n)))
      (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      X.Nonempty ∧ IsWInvex w η X ∧ ¬ IsInvex ℝ η X :=
  ⟨example32EuclideanSet n, example32EuclideanW, example32EuclideanEta,
    ⟨0, by rw [mem_example32EuclideanSet_iff]; simp⟩,
    isWInvex_example32_euclidean, not_isInvex_example32_euclidean⟩

end NonInvexWInvexSet

/-! ### 2. Strict vs. Non-Strict w-Preinvexity: Counterexamples, Repairs, and Non-Converse -/

section StrictPreinvexityComparison

private lemma norm_sq_convex_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₁ z₂ : E) (δ : ℝ) :
    ‖(1 - δ) • z₂ + δ • z₁‖ ^ 2 + δ * (1 - δ) * ‖z₁ - z₂‖ ^ 2 =
      δ * ‖z₁‖ ^ 2 + (1 - δ) * ‖z₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    real_inner_comm z₂ z₁]
  simp only [conj_trivial]
  ring

private lemma exists_isWStrictPreinvexOn_not_isWPreinvexOn_of_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e₀ : E) (he₀ : ‖e₀‖ = 1) :
    ∃ (w : E → E) (η : E → E → E) (h : E → ℝ),
      IsWStrictPreinvexOn w η Set.univ h ∧ ¬ IsWPreinvexOn w η Set.univ h := by
  classical
  let w : E → E := id
  let η : E → E → E := fun z₁ z₂ ↦ if z₁ = z₂ then e₀ else z₁ - z₂
  let h : E → ℝ := fun z ↦ ‖z‖ ^ 2
  refine ⟨w, η, h, ?_, ?_⟩
  · rw [isWStrictPreinvexOn_iff]
    refine ⟨isWInvex_univ w η, fun z₁ _ z₂ _ hne δ hδ0 hδ1 ↦ ?_⟩
    have hη : η z₁ (w z₂) = z₁ - z₂ := by simp only [η, w, id_eq, hne, ↓reduceIte]
    have hpt : w z₂ + δ • η z₁ (w z₂) = (1 - δ) • z₂ + δ • z₁ := by
      rw [hη]
      dsimp only [w, id_eq]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm_pos : 0 < ‖z₁ - z₂‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hcoeff_pos : 0 < δ * (1 - δ) := mul_pos hδ0 (sub_pos.mpr hδ1)
    have hid := norm_sq_convex_identity z₁ z₂ δ
    dsimp only [h]
    rw [hpt]
    linarith [mul_pos hcoeff_pos hnorm_pos]
  · intro hh
    rw [isWPreinvexOn_iff] at hh
    have h0 := hh.2 (mem_univ (0 : E)) (mem_univ (0 : E)) zero_le_one le_rfl
    have hη0 : η (0 : E) (w 0) = e₀ := by simp only [η, w, id_eq, ↓reduceIte]
    dsimp only [w, id_eq, h] at h0 hη0
    rw [hη0, zero_add, one_smul, he₀] at h0
    norm_num at h0

/-- Without continuity or diagonal/boundary hypotheses, a `w`-strictly preinvex function on `ℝ`
need not be `w`-preinvex (taking `w = id`, `h z = z ^ 2`, and `η z₁ z₂ = 1` on `z₁ = z₂`). -/
theorem exists_isWStrictPreinvexOn_not_isWPreinvexOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
      IsWStrictPreinvexOn w η Set.univ h ∧ ¬ IsWPreinvexOn w η Set.univ h :=
  exists_isWStrictPreinvexOn_not_isWPreinvexOn_of_unit (1 : ℝ) norm_one

/-- For every `n ≠ 0`, there exist `w`, `η`, and `h` on `EuclideanSpace ℝ (Fin n)` such that `h`
is `w`-strictly preinvex on `Set.univ` yet fails to be `w`-preinvex. -/
theorem exists_isWStrictPreinvexOn_not_isWPreinvexOn_euclidean {n : ℕ} [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ),
      IsWStrictPreinvexOn w η Set.univ h ∧ ¬ IsWPreinvexOn w η Set.univ h :=
  exists_isWStrictPreinvexOn_not_isWPreinvexOn_of_unit
    (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    (by simp [EuclideanSpace.single, PiLp.norm_single])

/-- Sharp repaired boundary/diagonal form: a `w`-strictly preinvex function satisfying the
endpoint inequalities at `δ = 0` and `δ = 1` and the diagonal inequality (`z₁ = z₂`) is
`w`-preinvex. -/
theorem IsWStrictPreinvexOn.isWPreinvexOn_of_boundary
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsWStrictPreinvexOn w η X h)
    (hw : ∀ z ∈ X, h (w z) ≤ h z)
    (h1 : ∀ z₁ ∈ X, ∀ z₂ ∈ X, h (w z₂ + η z₁ (w z₂)) ≤ h z₁)
    (hdiag : ∀ z ∈ X, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, h (w z + δ • η z (w z)) ≤ h z) :
    IsWPreinvexOn w η X h := by
  rw [isWStrictPreinvexOn_iff] at hh
  rw [isWPreinvexOn_iff]
  refine ⟨hh.1, fun z₁ hz₁ z₂ hz₂ δ hδ0 hδ1 ↦ ?_⟩
  rcases eq_or_lt_of_le hδ0 with rfl | hδ0'
  · simpa only [zero_smul, add_zero, zero_mul, sub_zero, one_mul, zero_add] using hw z₂ hz₂
  · rcases eq_or_lt_of_le hδ1 with rfl | hδ1'
    · simpa only [one_smul, one_mul, sub_self, zero_mul, add_zero] using h1 z₁ hz₁ z₂ hz₂
    · by_cases hEq : z₁ = z₂
      · subst hEq
        simpa only [← add_mul, add_sub_cancel, one_mul] using hdiag z₁ hz₁ δ ⟨hδ0', hδ1'⟩
      · exact (hh.2 hz₁ hz₂ hEq hδ0' hδ1').le

/-- Continuity repair on open sets: in a nontrivial real normed space, every `w`-strictly preinvex
function on an open set `X` is `w`-preinvex when `h` and `η` are continuous. -/
theorem IsWStrictPreinvexOn.isWPreinvexOn_of_continuous_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {w : E → E} {η : E → E → E} {X : Set E} {h : E → ℝ}
    (hh : IsWStrictPreinvexOn w η X h) (hX : IsOpen X)
    (hhc : Continuous h) (hη : Continuous (Function.uncurry η)) :
    IsWPreinvexOn w η X h := by
  rw [isWStrictPreinvexOn_iff] at hh
  have hoff : ∀ ⦃z₁⦄, z₁ ∈ X → ∀ ⦃z₂⦄, z₂ ∈ X → z₁ ≠ z₂ → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 →
      h (w z₂ + δ • η z₁ (w z₂)) ≤ δ * h z₁ + (1 - δ) * h z₂ := by
    intro z₁ hz₁ z₂ hz₂ hne δ hδ0 hδ1
    have hcl : δ ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨hδ0, hδ1⟩
    have : NeBot (𝓝[Ioo (0 : ℝ) 1] δ) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hLHS : Tendsto (fun t : ℝ ↦ h (w z₂ + t • η z₁ (w z₂)))
        (𝓝[Ioo (0 : ℝ) 1] δ) (𝓝 (h (w z₂ + δ • η z₁ (w z₂)))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (hhc.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
    have hRHS : Tendsto (fun t : ℝ ↦ t * h z₁ + (1 - t) * h z₂)
        (𝓝[Ioo (0 : ℝ) 1] δ) (𝓝 (δ * h z₁ + (1 - δ) * h z₂)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const))).continuousAt
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hh.2 hz₁ hz₂ hne ht.1 ht.2).le
  rw [isWPreinvexOn_iff]
  refine ⟨hh.1, fun z₁ hz₁ z₂ hz₂ δ hδ0 hδ1 ↦ ?_⟩
  by_cases hne : z₁ = z₂
  · subst hne
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by positivity
    have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hz_tend : Tendsto (fun k : ℕ ↦ z₁ + seq k • v) atTop (𝓝 z₁) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := z₁)).add (hseq_tend.smul (tendsto_const_nhds (x := v)))
    have hmem_ev : ∀ᶠ k in atTop, z₁ + seq k • v ∈ X :=
      hz_tend.eventually (hX.mem_nhds hz₁)
    have hη_cont : Continuous (fun z : E ↦ η z (w z₁)) :=
      hη.comp (continuous_id.prodMk continuous_const)
    have hLHS : Tendsto (fun k : ℕ ↦ h (w z₁ + δ • η (z₁ + seq k • v) (w z₁)))
        atTop (𝓝 (h (w z₁ + δ • η z₁ (w z₁)))) :=
      (hhc.comp (continuous_const.add
        (continuous_const.smul hη_cont))).continuousAt.tendsto.comp hz_tend
    have hRHS : Tendsto (fun k : ℕ ↦ δ * h (z₁ + seq k • v) + (1 - δ) * h z₁)
        atTop (𝓝 (δ * h z₁ + (1 - δ) * h z₁)) :=
      ((continuous_const.mul hhc).add continuous_const).continuousAt.tendsto.comp hz_tend
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hmem_ev] with k hk
    have hne_k : z₁ + seq k • v ≠ z₁ := by
      intro heq
      have h0 : seq k • v = 0 := add_left_cancel (by simpa only [add_zero] using heq)
      rcases smul_eq_zero.mp h0 with hs0 | hv0
      · exact (hseq_pos k).ne' hs0
      · exact hv hv0
    exact hoff hk hz₁ hne_k hδ0 hδ1
  · exact hoff hz₁ hz₂ hne hδ0 hδ1

/-- Continuity repair on `Set.univ`: in a nontrivial real normed space, every `w`-strictly
preinvex function on `Set.univ` is `w`-preinvex when `h` and `η` are continuous. -/
theorem IsWStrictPreinvexOn.isWPreinvexOn_of_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {w : E → E} {η : E → E → E} {h : E → ℝ}
    (hh : IsWStrictPreinvexOn w η Set.univ h)
    (hhc : Continuous h) (hη : Continuous (Function.uncurry η)) :
    IsWPreinvexOn w η Set.univ h :=
  hh.isWPreinvexOn_of_continuous_of_isOpen isOpen_univ hhc hη

private lemma exists_isWPreinvexOn_not_isWStrictPreinvexOn_of_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e₀ : E) (he₀ : ‖e₀‖ = 1) :
    ∃ (w : E → E) (η : E → E → E) (h : E → ℝ),
      Continuous h ∧ IsWPreinvexOn w η Set.univ h ∧ ¬ IsWStrictPreinvexOn w η Set.univ h := by
  let w : E → E := id
  let η : E → E → E := (· - ·)
  let h : E → ℝ := norm
  refine ⟨w, η, h, continuous_norm, isWPreinvexOn_id_sub_iff_convexOn.mpr convexOn_univ_norm, ?_⟩
  intro hstrict
  rw [isWStrictPreinvexOn_iff] at hstrict
  have hne : e₀ ≠ (2 : ℝ) • e₀ := by
    intro heq
    have hnorm := congr_arg norm heq
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀] at hnorm
    linarith
  have hlt := hstrict.2 (mem_univ e₀) (mem_univ ((2 : ℝ) • e₀)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpt : w ((2 : ℝ) • e₀) + (1 / 2 : ℝ) • η e₀ (w ((2 : ℝ) • e₀)) = (3 / 2 : ℝ) • e₀ := by
    dsimp [w, η]
    module
  dsimp [h] at hlt
  rw [hpt, norm_smul, norm_smul, he₀, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hlt
  linarith

/-- Non-converse witness on `ℝ`: there exists a continuous `w`-preinvex function on `Set.univ`
that is not `w`-strictly preinvex (`z ↦ |z|`, `w = id`, `η = (· - ·)`). -/
theorem exists_isWPreinvexOn_not_isWStrictPreinvexOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
      Continuous h ∧ IsWPreinvexOn w η Set.univ h ∧ ¬ IsWStrictPreinvexOn w η Set.univ h :=
  exists_isWPreinvexOn_not_isWStrictPreinvexOn_of_unit (1 : ℝ) norm_one

/-- Non-converse witness on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`): there exists a continuous
`w`-preinvex function on `Set.univ` that is not `w`-strictly preinvex. -/
theorem exists_isWPreinvexOn_not_isWStrictPreinvexOn_euclidean {n : ℕ} [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ),
      Continuous h ∧ IsWPreinvexOn w η Set.univ h ∧ ¬ IsWStrictPreinvexOn w η Set.univ h :=
  exists_isWPreinvexOn_not_isWStrictPreinvexOn_of_unit
    (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    (by simp [EuclideanSpace.single, PiLp.norm_single])

end StrictPreinvexityComparison

/-! ### 3. w-Preinvexity Beyond Preinvexity -/

section PreinvexitySeparation

private lemma exists_isWPreinvexOn_not_isPreinvexOn_same_eta_of_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e₀ : E) (he₀ : ‖e₀‖ = 1) :
    ∃ (w : E → E) (η : E → E → E) (h : E → ℝ),
      IsWPreinvexOn w η Set.univ h ∧ ¬ IsPreinvexOn ℝ η Set.univ h := by
  let w : E → E := fun _ ↦ 0
  let η : E → E → E := fun z₁ z₂ ↦ z₁ - (2 : ℝ) • z₂
  let h : E → ℝ := fun z ↦ ‖z‖ ^ 2
  refine ⟨w, η, h, ?_, ?_⟩
  · rw [isWPreinvexOn_iff]
    refine ⟨isWInvex_univ w η, fun z₁ _ z₂ _ δ hδ0 hδ1 ↦ ?_⟩
    have hpt : w z₂ + δ • η z₁ (w z₂) = δ • z₁ := by
      simp [w, η]
    dsimp [h]
    rw [hpt, norm_smul, Real.norm_of_nonneg hδ0, mul_pow]
    have hsq_le : δ ^ 2 * ‖z₁‖ ^ 2 ≤ δ * ‖z₁‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hrem : 0 ≤ (1 - δ) * ‖z₂‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hδ1) (sq_nonneg _)
    linarith
  · intro hpre
    have hle := hpre.le_sub_mul_add_mul (mem_univ e₀) (mem_univ (0 : E)) zero_le_one le_rfl
    have hpt : e₀ + (1 : ℝ) • η 0 e₀ = -e₀ := by
      dsimp [η]
      module
    dsimp [h] at hle
    rw [hpt, norm_neg, norm_zero, he₀] at hle
    norm_num at hle

/-- Separation with respect to the same bifunction `η` on `ℝ`: `z ↦ z ^ 2` is `0`-preinvex with
respect to `η z₁ z₂ = z₁ - 2 * z₂`, yet not preinvex with respect to `η`. -/
theorem exists_isWPreinvexOn_not_isPreinvexOn_same_eta :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
      IsWPreinvexOn w η Set.univ h ∧ ¬ IsPreinvexOn ℝ η Set.univ h :=
  exists_isWPreinvexOn_not_isPreinvexOn_same_eta_of_unit (1 : ℝ) norm_one

/-- Separation with respect to the same bifunction `η` on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`). -/
theorem exists_isWPreinvexOn_not_isPreinvexOn_same_eta_euclidean {n : ℕ} [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ),
      IsWPreinvexOn w η Set.univ h ∧ ¬ IsPreinvexOn ℝ η Set.univ h :=
  exists_isWPreinvexOn_not_isPreinvexOn_same_eta_of_unit
    (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    (by simp [EuclideanSpace.single, PiLp.norm_single])

private lemma exists_isWPreinvexOn_not_isPreinvexOn_any_eta_of_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e₀ : E) (he₀ : ‖e₀‖ = 1) :
    ∃ (w : E → E) (η : E → E → E) (h : E → ℝ),
      IsWPreinvexOn w η Set.univ h ∧ ∀ η' : E → E → E, ¬ IsPreinvexOn ℝ η' Set.univ h := by
  let w : E → E := fun _ ↦ 0
  let η : E → E → E := fun _ _ ↦ 0
  let h : E → ℝ := fun z ↦ min (‖z‖ ^ 2) (‖z - (2 : ℝ) • e₀‖ ^ 2 + 1)
  refine ⟨w, η, h, ?_, ?_⟩
  · rw [isWPreinvexOn_iff]
    refine ⟨isWInvex_univ w η, fun z₁ _ z₂ _ δ hδ0 hδ1 ↦ ?_⟩
    have hpt : w z₂ + δ • η z₁ (w z₂) = 0 := by simp only [w, η, smul_zero, add_zero]
    have h0_eq : h 0 = 0 := by
      dsimp only [h]
      rw [norm_zero, zero_pow two_ne_zero, zero_sub, norm_neg, norm_smul, he₀]
      norm_num
    have h_nonneg : ∀ z : E, 0 ≤ h z := fun z ↦ le_min (sq_nonneg _) (by positivity)
    rw [hpt, h0_eq]
    exact add_nonneg (mul_nonneg hδ0 (h_nonneg z₁)) (mul_nonneg (sub_nonneg.mpr hδ1) (h_nonneg z₂))
  · intro η' hpre
    let x : E := (2 : ℝ) • e₀
    let d : E := η' 0 x
    let δ : ℝ := min 1 (1 / (4 * (‖d‖ + 1)))
    have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hpre_pt := hpre.le_sub_mul_add_mul (mem_univ x) (mem_univ (0 : E)) hδ0.le hδ1
    have hx_val : h x = 1 := by
      dsimp only [h, x]
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul, he₀,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h0_val : h 0 = 0 := by
      dsimp only [h]
      rw [norm_zero, zero_pow two_ne_zero, zero_sub, norm_neg, norm_smul, he₀]
      norm_num
    have hsmall : ‖(x + δ • d) - x‖ < 1 / 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
      have hδ_le : δ ≤ 1 / (4 * (‖d‖ + 1)) := min_le_right _ _
      have hprod : δ * ‖d‖ ≤ (1 / (4 * (‖d‖ + 1))) * ‖d‖ :=
        mul_le_mul_of_nonneg_right hδ_le (norm_nonneg d)
      have hbound : (1 / (4 * (‖d‖ + 1))) * ‖d‖ < 1 / 2 := by
        have hpos : 0 < ‖d‖ + 1 := by positivity
        rw [one_div, mul_comm, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hprod.trans_lt hbound
    have hnorm_x : ‖x‖ = 2 := by
      dsimp [x]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀]
      norm_num
    have hnorm_gt : 3 / 2 < ‖x + δ • d‖ := by
      linarith [norm_sub_norm_le x (x + δ • d), norm_sub_rev x (x + δ • d)]
    have hmin_ge : 1 ≤ h (x + δ • d) := by
      dsimp [h]
      refine le_min ?_ (by linarith [sq_nonneg ‖x + δ • d - (2 : ℝ) • e₀‖])
      have hsq : (3 / 2 : ℝ) ^ 2 < ‖x + δ • d‖ ^ 2 := by nlinarith
      linarith
    rw [hx_val, h0_val] at hpre_pt
    linarith

/-- Strong separation on `ℝ`: there exists a continuous function on `ℝ` that is `w`-preinvex
with respect to `(w = 0, η = 0)` yet not preinvex with respect to any bifunction `η'`. -/
theorem exists_isWPreinvexOn_not_isPreinvexOn_any_eta :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
      IsWPreinvexOn w η Set.univ h ∧ ∀ η' : ℝ → ℝ → ℝ, ¬ IsPreinvexOn ℝ η' Set.univ h :=
  exists_isWPreinvexOn_not_isPreinvexOn_any_eta_of_unit (1 : ℝ) norm_one

/-- Strong separation on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`): there exists a function that is
`w`-preinvex with respect to `(w = 0, η = 0)` yet not preinvex with respect to any `η'`. -/
theorem exists_isWPreinvexOn_not_isPreinvexOn_any_eta_euclidean {n : ℕ} [NeZero n] :
    ∃ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ),
      IsWPreinvexOn w η Set.univ h ∧
        ∀ η' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ¬ IsPreinvexOn ℝ η' Set.univ h :=
  exists_isWPreinvexOn_not_isPreinvexOn_any_eta_of_unit
    (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    (by simp [EuclideanSpace.single, PiLp.norm_single])

end PreinvexitySeparation

/-! ### 4. Affine w-Preinvex Example -/

section Example34

/-- The affine function `z ↦ z + k` on `ℝ`. -/
def example34H (k z : ℝ) : ℝ :=
  z + k

/-- Definitional unfolding of `example34H`. -/
theorem example34H_def (k z : ℝ) : example34H k z = z + k :=
  rfl

/-- Evaluation formula for `example34H`. -/
@[simp, grind =]
theorem example34H_apply (k z : ℝ) : example34H k z = z + k :=
  rfl

/-- The shift map `z ↦ z - 7` on `ℝ`. -/
def example34W (z : ℝ) : ℝ :=
  z - 7

/-- Definitional unfolding of `example34W`. -/
theorem example34W_def (z : ℝ) : example34W z = z - 7 :=
  rfl

/-- Evaluation formula for `example34W`. -/
@[simp, grind =]
theorem example34W_apply (z : ℝ) : example34W z = z - 7 :=
  rfl

/-- The bifunction `(z₁, z₂) ↦ z₁ - z₂ - 6` on `ℝ`. -/
def example34Eta (z₁ z₂ : ℝ) : ℝ :=
  z₁ - z₂ - 6

/-- Definitional unfolding of `example34Eta`. -/
theorem example34Eta_def (z₁ z₂ : ℝ) : example34Eta z₁ z₂ = z₁ - z₂ - 6 :=
  rfl

/-- Evaluation formula for `example34Eta`. -/
@[simp, grind =]
theorem example34Eta_apply (z₁ z₂ : ℝ) : example34Eta z₁ z₂ = z₁ - z₂ - 6 :=
  rfl

/-- For every `k : ℝ`, `z ↦ z + k` is `example34W`-preinvex on `Set.univ` with respect to
`example34Eta`. -/
theorem isWPreinvexOn_example34 (k : ℝ) :
    IsWPreinvexOn example34W example34Eta Set.univ (example34H k) := by
  rw [isWPreinvexOn_iff]
  refine ⟨isWInvex_univ example34W example34Eta, fun z₁ _ z₂ _ δ _ hδ1 ↦ ?_⟩
  change example34H k (example34W z₂ + δ * example34Eta z₁ (example34W z₂)) ≤
    δ * example34H k z₁ + (1 - δ) * example34H k z₂
  simp only [example34H_apply, example34W_apply, example34Eta_apply]
  linarith

end Example34

/-! ### 5. Affine +6 Erratum Refutations and Repairs -/

section Examples35And37

/-- The affine function `z ↦ z + k` on `ℝ`. -/
def example35H (k z : ℝ) : ℝ :=
  z + k

/-- Definitional unfolding of `example35H`. -/
theorem example35H_def (k z : ℝ) : example35H k z = z + k :=
  rfl

/-- Evaluation formula for `example35H`. -/
@[simp, grind =]
theorem example35H_apply (k z : ℝ) : example35H k z = z + k :=
  rfl

/-- The shift map `z ↦ z + 6` on `ℝ`. -/
def example35W (z : ℝ) : ℝ :=
  z + 6

/-- Definitional unfolding of `example35W`. -/
theorem example35W_def (z : ℝ) : example35W z = z + 6 :=
  rfl

/-- Evaluation formula for `example35W`. -/
@[simp, grind =]
theorem example35W_apply (z : ℝ) : example35W z = z + 6 :=
  rfl

/-- The bifunction `(z₁, z₂) ↦ z₁ - z₂ + 6` on `ℝ`. -/
def example35Eta (z₁ z₂ : ℝ) : ℝ :=
  z₁ - z₂ + 6

/-- Definitional unfolding of `example35Eta`. -/
theorem example35Eta_def (z₁ z₂ : ℝ) : example35Eta z₁ z₂ = z₁ - z₂ + 6 :=
  rfl

/-- Evaluation formula for `example35Eta`. -/
@[simp, grind =]
theorem example35Eta_apply (z₁ z₂ : ℝ) : example35Eta z₁ z₂ = z₁ - z₂ + 6 :=
  rfl

/-- For every `k : ℝ`, `example35H k` fails `example35W`-preinvexity on `Set.univ` with respect to
`example35Eta` (the LHS exceeds the RHS by `6` everywhere). -/
theorem not_isWPreinvexOn_example35 (k : ℝ) :
    ¬ IsWPreinvexOn example35W example35Eta Set.univ (example35H k) := by
  intro hh
  rw [isWPreinvexOn_iff] at hh
  have hle := hh.2 (mem_univ (0 : ℝ)) (mem_univ (0 : ℝ)) le_rfl zero_le_one
  change example35H k (example35W 0 + 0 * example35Eta 0 (example35W 0)) ≤
    0 * example35H k 0 + (1 - 0) * example35H k 0 at hle
  simp only [example35H_apply, example35W_apply, example35Eta_apply] at hle
  linarith

/-- For every `k : ℝ`, `example35H k` fails `example35W`-strict preinvexity on `Set.univ` with
respect to `example35Eta`. -/
theorem not_isWStrictPreinvexOn_example35 (k : ℝ) :
    ¬ IsWStrictPreinvexOn example35W example35Eta Set.univ (example35H k) := by
  intro hh
  rw [isWStrictPreinvexOn_iff] at hh
  have hlt := hh.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  change example35H k (example35W 1 + (1 / 2 : ℝ) * example35Eta 0 (example35W 1)) <
    (1 / 2 : ℝ) * example35H k 0 + (1 - 1 / 2) * example35H k 1 at hlt
  simp only [example35H_apply, example35W_apply, example35Eta_apply] at hlt
  linarith

/-- For every `k : ℝ`, `example35H k` fails preinvexity on `Set.univ` with respect to
`example35Eta`. -/
theorem not_isPreinvexOn_example35 (k : ℝ) :
    ¬ IsPreinvexOn ℝ example35Eta Set.univ (example35H k) := by
  intro hh
  have hle := hh.apply_add_mul_le (mem_univ (0 : ℝ)) (mem_univ (0 : ℝ)) zero_le_one le_rfl
  simp only [example35H_apply, example35Eta_apply] at hle
  linarith

/-- Repaired affine witness: `example35H k` is `w`-preinvex on `Set.univ` with respect to
`w z = z - 6` and `η z₁ z₂ = z₁ - z₂ - 6`. -/
theorem isWPreinvexOn_example35_repaired (k : ℝ) :
    IsWPreinvexOn (fun z : ℝ ↦ z - 6) (fun z₁ z₂ : ℝ ↦ z₁ - z₂ - 6) Set.univ (example35H k) := by
  rw [isWPreinvexOn_iff]
  refine ⟨isWInvex_univ _ _, fun z₁ _ z₂ _ δ _ _ ↦ ?_⟩
  change example35H k ((z₂ - 6) + δ * (z₁ - (z₂ - 6) - 6)) ≤
    δ * example35H k z₁ + (1 - δ) * example35H k z₂
  simp only [example35H_apply]
  linarith

/-- Simultaneous non-constant separation witness: `h z = max 0 (|z| - 1)` with `w z = 0` and
`η z₁ z₂ = z₁ - 2 * z₂` is `w`-preinvex on `Set.univ`, yet neither `w`-strictly preinvex nor
preinvex with respect to `η`. -/
theorem example37Repaired_witness :
    let h : ℝ → ℝ := fun z ↦ max 0 (|z| - 1)
    let w : ℝ → ℝ := fun _ ↦ 0
    let η : ℝ → ℝ → ℝ := fun z₁ z₂ ↦ z₁ - 2 * z₂
    IsWPreinvexOn w η Set.univ h ∧ ¬ IsWStrictPreinvexOn w η Set.univ h ∧
      ¬ IsPreinvexOn ℝ η Set.univ h := by
  intro h w η
  refine ⟨?_, ?_, ?_⟩
  · rw [isWPreinvexOn_iff]
    refine ⟨isWInvex_univ w η, fun z₁ _ z₂ _ δ hδ0 hδ1 ↦ ?_⟩
    have hpt : w z₂ + δ • η z₁ (w z₂) = δ * z₁ := by
      simp [w, η]
    rw [hpt]
    dsimp [h]
    have h1 : |δ * z₁| - 1 ≤ δ * max 0 (|z₁| - 1) := by
      rw [abs_mul, abs_of_nonneg hδ0]
      have hle : δ * |z₁| - 1 ≤ δ * (|z₁| - 1) := by linarith
      exact hle.trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) hδ0)
    have h2 : 0 ≤ δ * max 0 (|z₁| - 1) := mul_nonneg hδ0 (le_max_left 0 _)
    have h3 : 0 ≤ (1 - δ) * max 0 (|z₂| - 1) :=
      mul_nonneg (sub_nonneg.mpr hδ1) (le_max_left 0 _)
    linarith [max_le h2 h1]
  · intro hstrict
    rw [isWStrictPreinvexOn_iff] at hstrict
    have hlt := hstrict.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    dsimp [h, w, η] at hlt
    norm_num at hlt
  · intro hpre
    have hle := hpre.apply_add_mul_le (mem_univ (2 : ℝ)) (mem_univ (0 : ℝ)) zero_le_one le_rfl
    dsimp [h, η] at hle
    norm_num at hle

end Examples35And37

/-! ### 6. Odd-Power w-Prequasi-Invex Separation -/

section Example36

/-- The fifth-power function `z ↦ z ^ 5` on `ℝ`. -/
def example36H (z : ℝ) : ℝ :=
  z ^ 5

/-- Definitional unfolding of `example36H`. -/
theorem example36H_def (z : ℝ) : example36H z = z ^ 5 :=
  rfl

/-- Evaluation formula for `example36H`. -/
@[simp, grind =]
theorem example36H_apply (z : ℝ) : example36H z = z ^ 5 :=
  rfl

/-- The shift map `z ↦ z - 6` on `ℝ`. -/
def example36W (z : ℝ) : ℝ :=
  z - 6

/-- Definitional unfolding of `example36W`. -/
theorem example36W_def (z : ℝ) : example36W z = z - 6 :=
  rfl

/-- Evaluation formula for `example36W`. -/
@[simp, grind =]
theorem example36W_apply (z : ℝ) : example36W z = z - 6 :=
  rfl

/-- The bifunction `(z₁, z₂) ↦ z₁ - z₂ - 6` on `ℝ`. -/
def example36Eta (z₁ z₂ : ℝ) : ℝ :=
  z₁ - z₂ - 6

/-- Definitional unfolding of `example36Eta`. -/
theorem example36Eta_def (z₁ z₂ : ℝ) : example36Eta z₁ z₂ = z₁ - z₂ - 6 :=
  rfl

/-- Evaluation formula for `example36Eta`. -/
@[simp, grind =]
theorem example36Eta_apply (z₁ z₂ : ℝ) : example36Eta z₁ z₂ = z₁ - z₂ - 6 :=
  rfl

/-- The fifth-power function `example36H` is `example36W`-prequasi-invex on `Set.univ` with
respect to `example36Eta`. -/
theorem isWPrequasiInvexOn_example36 :
    IsWPrequasiInvexOn example36W example36Eta Set.univ example36H := by
  rw [isWPrequasiInvexOn_iff]
  refine ⟨isWInvex_univ example36W example36Eta, fun z₁ _ z₂ _ δ hδ0 hδ1 ↦ ?_⟩
  have hmono : Monotone example36H := by
    intro a b hab
    exact (by decide : Odd 5).pow_le_pow.mpr hab
  have hpt : example36W z₂ + δ • example36Eta z₁ (example36W z₂) ≤ max z₁ z₂ := by
    simp only [example36W_apply, example36Eta_apply, smul_eq_mul]
    have hconv : δ * z₁ + (1 - δ) * z₂ ≤ max z₁ z₂ := by
      have hz₁ : δ * z₁ ≤ δ * max z₁ z₂ := mul_le_mul_of_nonneg_left (le_max_left _ _) hδ0
      have hz₂ : (1 - δ) * z₂ ≤ (1 - δ) * max z₁ z₂ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hδ1)
      linarith
    linarith
  simpa only [hmono.map_max] using hmono hpt

/-- The fifth-power function `example36H` is not `example36W`-preinvex on `Set.univ` with respect
to `example36Eta`, witnessed at `z₁ = -1000`, `z₂ = 0`, `δ = 1 / 2`. -/
theorem not_isWPreinvexOn_example36 :
    ¬ IsWPreinvexOn example36W example36Eta Set.univ example36H := by
  intro hh
  rw [isWPreinvexOn_iff] at hh
  have hle := hh.2 (mem_univ (-1000 : ℝ)) (mem_univ (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  change example36H (example36W 0 + (1 / 2 : ℝ) * example36Eta (-1000) (example36W 0)) ≤
    (1 / 2 : ℝ) * example36H (-1000) + (1 - 1 / 2) * example36H 0 at hle
  simp only [example36H_apply, example36W_apply, example36Eta_apply] at hle
  norm_num at hle

/-- Separation between `w`-prequasi-invexity and `w`-preinvexity on `Set.univ`. -/
theorem exists_isWPrequasiInvexOn_not_isWPreinvexOn :
    ∃ (w : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
      IsWPrequasiInvexOn w η Set.univ h ∧ ¬ IsWPreinvexOn w η Set.univ h :=
  ⟨example36W, example36Eta, example36H, isWPrequasiInvexOn_example36, not_isWPreinvexOn_example36⟩

end Example36

/-! ### 7. Discontinuous Piecewise w-Prequasi-Invex Example -/

section Example38

/-- The piecewise function taking `11` on `(-∞, 11)` and `-11` on `[11, ∞)`. -/
noncomputable def example38H (z : ℝ) : ℝ :=
  if z < 11 then 11 else -11

/-- Definitional unfolding of `example38H`. -/
theorem example38H_def (z : ℝ) : example38H z = if z < 11 then 11 else -11 :=
  rfl

/-- Evaluation formula for `example38H`. -/
@[simp, grind =]
theorem example38H_apply (z : ℝ) : example38H z = if z < 11 then 11 else -11 :=
  rfl

/-- The shift map `z ↦ z + 11` on `ℝ`. -/
def example38W (z : ℝ) : ℝ :=
  z + 11

/-- Definitional unfolding of `example38W`. -/
theorem example38W_def (z : ℝ) : example38W z = z + 11 :=
  rfl

/-- Evaluation formula for `example38W`. -/
@[simp, grind =]
theorem example38W_apply (z : ℝ) : example38W z = z + 11 :=
  rfl

/-- The quadratic bifunction `(z₁, z₂) ↦ z₁ ^ 2 + z₂ ^ 2 + 11` on `ℝ`. -/
def example38Eta (z₁ z₂ : ℝ) : ℝ :=
  z₁ ^ 2 + z₂ ^ 2 + 11

/-- Definitional unfolding of `example38Eta`. -/
theorem example38Eta_def (z₁ z₂ : ℝ) : example38Eta z₁ z₂ = z₁ ^ 2 + z₂ ^ 2 + 11 :=
  rfl

/-- Evaluation formula for `example38Eta`. -/
@[simp, grind =]
theorem example38Eta_apply (z₁ z₂ : ℝ) : example38Eta z₁ z₂ = z₁ ^ 2 + z₂ ^ 2 + 11 :=
  rfl

private lemma example38_point_ge_eleven {z₁ z₂ δ : ℝ} (hz₂ : 0 ≤ z₂) (hδ0 : 0 ≤ δ) :
    11 ≤ example38W z₂ + δ * example38Eta z₁ (example38W z₂) := by
  simp only [example38W_apply, example38Eta_apply]
  have hη : 0 ≤ z₁ ^ 2 + (z₂ + 11) ^ 2 + 11 := by positivity
  nlinarith

/-- The nonnegative ray `[0, ∞)` is `example38W`-invex with respect to `example38Eta`. -/
theorem isWInvex_example38 : IsWInvex example38W example38Eta (Set.Ici (0 : ℝ)) := by
  rw [isWInvex_iff]
  intro z₂ hz₂
  rw [isWInvexAt_iff]
  intro z₁ _ δ hδ0 _
  change 0 ≤ example38W z₂ + δ * example38Eta z₁ (example38W z₂)
  linarith [example38_point_ge_eleven (z₁ := z₁) hz₂ hδ0]

/-- The piecewise function `example38H` is `example38W`-prequasi-invex on `[0, ∞)` with respect
to `example38Eta`. -/
theorem isWPrequasiInvexOn_example38 :
    IsWPrequasiInvexOn example38W example38Eta (Set.Ici (0 : ℝ)) example38H := by
  rw [isWPrequasiInvexOn_iff]
  refine ⟨isWInvex_example38, fun z₁ _ z₂ hz₂ δ hδ0 _ ↦ ?_⟩
  have hge := example38_point_ge_eleven (z₁ := z₁) hz₂ hδ0
  have hval : example38H (example38W z₂ + δ • example38Eta z₁ (example38W z₂)) = -11 := by
    simp only [example38H_apply, smul_eq_mul, not_lt.mpr hge, ↓reduceIte]
  have hlow : -11 ≤ example38H z₁ := by
    rw [example38H_apply]
    split_ifs <;> norm_num
  rw [hval]
  exact hlow.trans (le_max_left _ _)

end Example38

end Papers.arxiv_2208_10080
