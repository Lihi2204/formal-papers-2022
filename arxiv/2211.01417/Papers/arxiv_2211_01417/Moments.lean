module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Balister, Béla Bollobás, Robert Morris,
   Julian Sahasrabudhe, and Marius Tiba, "Erdős covering systems", arXiv:2211.01417v1
   (Acta Math. Hungar. 161 (2020), 540-549), https://arxiv.org/abs/2211.01417. Original paper
   copyright (c) 2020-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2211_01417.Distortion

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the Moments of Fiber Cover Proportions

Formalization of Section 4 (`\label{sec:moments}`) from Balister, Bollobás, Morris, Sahasrabudhe,
and Tiba, *Erdős covering systems* (`arXiv:2211.01417v1`), proved under standard Lean axioms in both
the round-dependent distortion schedule `δ : Fin n → ℝ` and the constant-parameter specialization
`fun _ ↦ δ`:

- Coordinate-subset product weights `BoxCover.nu` (`\label{def:nu}`):
  `ν(J) = ∏_{j ∈ J} ((1 - δ_j) * |S_j|)⁻¹`.
- Uniform-extension fiber identity and hyperplane measure bound (`\label{lem:AP}`,
  `\label{e:APdist}`): `Pr_k(A) ≤ ν(F(A))` for every `Q_k`-measurable hyperplane `A`.
- Pointwise fiber-cover bound, first-moment bound, pairwise compatible-intersection second-moment
  bound, arbitrary sub-collection non-parallel moment bounds, and the full powerset second-moment
  bound (`\label{lem:moments}`).
- Combinatorial powerset-union identities (`∑_{F₁, F₂ ⊆ U} ∏_{j ∈ F₁ ∪ F₂} w_j` equals
  `∏_{j ∈ U} (1 + 3 w_j)`) and the product second-moment bound (`\label{prop:moments}`,
  `\label{eq:M:bounds}`).
- Finite geometric and `max`-of-exponents double-sum bounds (`sum_sum_pow_max_le`,
  `prod_sum_sum_pow_max_le`, `sum_piFinset_prod_pow_max_le`) for block-structured collections.

## Main declarations

- `Papers.«arxiv-2211.01417».BoxCover.nu`, `nu_def`, `nu_empty`, `nu_singleton`, `nu_insert`,
  `nu_union_singleton`, `nu_erase_mul`, `nu_nonneg`, `nu_union_disjoint`, `nu_const_def`
- `BoxCover.distortionProb_hyperplane_eq_prefix`,
  `BoxCover.distortionProb_hyperplane_eq_inv_card_mul_prefixRestrict`,
  `BoxCover.distortionProb_hyperplane_le`, `BoxCover.distortionProb_hyperplane_le_const`
- `BoxCover.alphaRound_le_inv_card_mul_sum`, `BoxCover.distortionExpectation_alphaRound_le`,
  `BoxCover.distortionExpectation_alphaRound_le_of_subset`,
  `BoxCover.distortionExpectation_alphaRound_sq_le_sum_pairs`,
  `BoxCover.distortionExpectation_alphaRound_sq_le_of_subset`,
  `BoxCover.distortionExpectation_alphaRound_sq_le`
- `BoxCover.sum_union_powerset_eq_prod`, `BoxCover.sum_three_pow_mul_prod_eq_prod`,
  `BoxCover.sum_union_powerset_eq_sum_three_pow`, `BoxCover.sum_union_powerset_nu`,
  `BoxCover.distortionExpectation_alphaRound_sq_le_prod`,
  `BoxCover.distortionExpectation_alphaRound_sq_le_prod_const`
- `BoxCover.sum_pow_le`, `BoxCover.sum_sum_pow_max_eq`, `BoxCover.sum_sum_pow_max_le`,
  `BoxCover.prod_sum_sum_pow_max_le`, `BoxCover.sum_piFinset_prod_pow_le`,
  `BoxCover.sum_piFinset_prod_pow_max_le`

## Source correspondence

- `main.tex` (`arXiv:2211.01417v1`, Section 4, lines 216–296:
  `\label{def:nu}`, `\label{lem:AP}`, `\label{e:APdist}`, `\label{lem:moments}`,
  `\label{prop:moments}`, `\label{eq:M:bounds}`).
-/

public section

namespace Papers.arxiv_2211_01417

namespace BoxCover

/-! ### 1. Coordinate-Subset Weight Function `nu` -/

section NuWeight

variable {n : ℕ}

/-- Product weight `ν(J) = ∏ j ∈ J, ((1 - δ j) * |S j|)⁻¹` on coordinate subsets `J ⊆ Fin n`. -/
noncomputable def nu (S : Fin n → Type*) [∀ i, Fintype (S i)] (δ : Fin n → ℝ)
    (J : Finset (Fin n)) : ℝ :=
  ∏ j ∈ J, ((1 - δ j) * (Fintype.card (S j) : ℝ))⁻¹

/-- Definitional unfolding of `BoxCover.nu`. -/
lemma nu_def (S : Fin n → Type*) [∀ i, Fintype (S i)] (δ : Fin n → ℝ) (J : Finset (Fin n)) :
    nu S δ J = ∏ j ∈ J, ((1 - δ j) * (Fintype.card (S j) : ℝ))⁻¹ := by
  unfold nu; rfl

/-- Constant-schedule unfolding of `BoxCover.nu`. -/
lemma nu_const_def (S : Fin n → Type*) [∀ i, Fintype (S i)] (d : ℝ) (J : Finset (Fin n)) :
    nu S (fun _ ↦ d) J = ∏ j ∈ J, ((1 - d) * (Fintype.card (S j) : ℝ))⁻¹ := by
  unfold nu; rfl

/-- The weight of the empty coordinate set is `1`. -/
@[simp, grind =]
lemma nu_empty (S : Fin n → Type*) [∀ i, Fintype (S i)] (δ : Fin n → ℝ) :
    nu S δ ∅ = 1 := by
  simp [nu_def]

/-- The weight of a singleton coordinate set `{j}`. -/
@[simp, grind =]
lemma nu_singleton (S : Fin n → Type*) [∀ i, Fintype (S i)] (δ : Fin n → ℝ) (j : Fin n) :
    nu S δ {j} = ((1 - δ j) * (Fintype.card (S j) : ℝ))⁻¹ := by
  simp [nu_def]

/-- Inserting a fresh coordinate multiplies `nu` by its reciprocal factor. -/
lemma nu_insert (S : Fin n → Type*) [∀ i, Fintype (S i)] (δ : Fin n → ℝ)
    {k : Fin n} {J : Finset (Fin n)} (hk : k ∉ J) :
    nu S δ (insert k J) = ((1 - δ k) * (Fintype.card (S k) : ℝ))⁻¹ * nu S δ J := by
  rw [nu_def, nu_def, Finset.prod_insert hk]

/-- Adjoining a fresh singleton coordinate on the right multiplies `nu` by its reciprocal factor. -/
lemma nu_union_singleton (S : Fin n → Type*) [∀ i, Fintype (S i)] (δ : Fin n → ℝ)
    {k : Fin n} {J : Finset (Fin n)} (hk : k ∉ J) :
    nu S δ (J ∪ {k}) = ((1 - δ k) * (Fintype.card (S k) : ℝ))⁻¹ * nu S δ J := by
  rw [Finset.union_singleton, nu_insert S δ hk]

/-- Factoring out a member coordinate `k ∈ J` from `nu S δ J`. -/
lemma nu_erase_mul (S : Fin n → Type*) [∀ i, Fintype (S i)] (δ : Fin n → ℝ)
    {k : Fin n} {J : Finset (Fin n)} (hk : k ∈ J) :
    ((1 - δ k) * (Fintype.card (S k) : ℝ))⁻¹ * nu S δ (J.erase k) = nu S δ J := by
  rw [← nu_insert S δ (Finset.notMem_erase k J), Finset.insert_erase hk]

/-- Multiplicativity of `nu` on disjoint coordinate subsets. -/
lemma nu_union_disjoint (S : Fin n → Type*) [∀ i, Fintype (S i)] (δ : Fin n → ℝ)
    {J₁ J₂ : Finset (Fin n)} (hdisj : Disjoint J₁ J₂) :
    nu S δ (J₁ ∪ J₂) = nu S δ J₁ * nu S δ J₂ := by
  rw [nu_def, nu_def, nu_def, Finset.prod_union hdisj]

/-- Nonnegativity of `nu` whenever `δ i ≤ 1` on every coordinate. -/
lemma nu_nonneg (S : Fin n → Type*) [∀ i, Fintype (S i)] {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i ≤ 1) (J : Finset (Fin n)) :
    0 ≤ nu S δ J := by
  rw [nu_def]
  exact Finset.prod_nonneg fun j _ ↦
    inv_nonneg.mpr (mul_nonneg (sub_nonneg.mpr (hδ j)) (Nat.cast_nonneg _))

/-- Congruence of `nu` when two schedules agree on `J`. -/
lemma nu_congr_on (S : Fin n → Type*) [∀ i, Fintype (S i)] {δ₁ δ₂ : Fin n → ℝ}
    {J : Finset (Fin n)} (h : ∀ j ∈ J, δ₁ j = δ₂ j) :
    nu S δ₁ J = nu S δ₂ J := by
  rw [nu_def, nu_def]
  exact Finset.prod_congr rfl fun j hj ↦ by rw [h j hj]

end NuWeight

/-! ### 2. Hyperplane Measure Bound under `Pr_k` -/

section HyperplaneProbBound

variable {n : ℕ} {S : Fin n → Type*}

private lemma prod_tail_succ_card [∀ i, Fintype (S i)] {k : ℕ} (hk : k < n) :
    (∏ j : Fin (n - k), (Fintype.card (S ⟨k + j.1, by omega⟩) : ℝ)) =
      (Fintype.card (S ⟨k, hk⟩) : ℝ) *
        ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ) := by
  let e : Fin (n - k) ≃ Option (Fin (n - (k + 1))) :=
    { toFun j := if hj : j.1 = 0 then none else some ⟨j.1 - 1, by omega⟩
      invFun o := match o with
        | none => ⟨0, by omega⟩
        | some j => ⟨j.1 + 1, by omega⟩
      left_inv j := by
        dsimp only
        by_cases hj : j.1 = 0
        · simp [hj, Fin.ext_iff]
        · simp [hj, Fin.ext_iff]; omega
      right_inv o := by
        cases o with
        | none => simp
        | some j => simp }
  rw [← Equiv.prod_comp e.symm, Fintype.prod_option]
  have hrest : (∏ i : Fin (n - (k + 1)),
      (Fintype.card (S ⟨k + (e.symm (some i)).1, by omega⟩) : ℝ)) =
      ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ) := by
    refine Fintype.prod_congr _ _ fun j ↦ ?_
    have hidx : (⟨k + (e.symm (some j)).1, by omega⟩ : Fin n) = ⟨k + 1 + j.1, by omega⟩ :=
      Fin.ext (by simp [e]; omega)
    rw [hidx]
  change (Fintype.card (S ⟨k + (e.symm none).1, by omega⟩) : ℝ) *
      (∏ i : Fin (n - (k + 1)), (Fintype.card (S ⟨k + (e.symm (some i)).1, by omega⟩) : ℝ)) = _
  rw [hrest]
  have hidx0 : (⟨k + (e.symm none).1, by omega⟩ : Fin n) = ⟨k, hk⟩ :=
    Fin.ext (by simp [e])
  rw [hidx0]

private lemma fixedCoords_prefixRestrict_eq_erase {k : ℕ} (hk : k < n) {A : Hyperplane S}
    (hsub : A.fixedCoords ⊆ Hyperplane.prefixCoords n (k + 1)) :
    (A.prefixRestrict k).fixedCoords = A.fixedCoords.erase ⟨k, hk⟩ := by
  ext i
  simp only [Hyperplane.fixedCoords_prefixRestrict, Finset.mem_inter,
    Hyperplane.mem_prefixCoords_iff, Finset.mem_erase, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨hi, hlt⟩
    exact ⟨by omega, hi⟩
  · rintro ⟨hne, hi⟩
    have hlt1 : i.1 < k + 1 := (Hyperplane.mem_prefixCoords_iff).mp (hsub hi)
    exact ⟨hi, by omega⟩

/-- For any hyperplane `B` whose fixed coordinates lie in the first `k` coordinates, `Pr_k(B)`
equals the prefix-measure sum over points in `B.toPrefix k hk`. -/
theorem distortionProb_hyperplane_eq_prefix [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ)
    {k : ℕ} (hk : k ≤ n) {B : Hyperplane S}
    (hsub : B.fixedCoords ⊆ Hyperplane.prefixCoords n k) :
    distortionProb 𝒜 δ k hk B.toFinset =
      ∑ p ∈ Finset.univ.filter (fun p ↦ p ∈ B.toPrefix k hk),
        distortionMeasure 𝒜 δ k hk p := by
  have hfilt : B.toFinset =
      Finset.univ.filter (fun x ↦ projPrefix k hk x ∈ B.toPrefix k hk) := by
    ext x
    simp only [Hyperplane.mem_toFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Hyperplane.mem_toPrefix_iff_of_subset hk hsub x).symm
  rw [distortionProb_def, hfilt]
  exact sum_filter_distortionMeasureFull_eq_prefix hS 𝒜 δ k hk (fun p ↦ p ∈ B.toPrefix k hk)

/-- Uniform-extension fiber identity: when `A` has fixed coordinates contained in the first `k + 1`
coordinates and fixes coordinate `k`, its `Pr_k`-measure equals `|S_k|⁻¹ * Pr_k(A^{[k]})`. -/
theorem distortionProb_hyperplane_eq_inv_card_mul_prefixRestrict
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) (δ : Fin n → ℝ)
    {k : ℕ} (hk : k < n) {A : Hyperplane S}
    (hmem : ⟨k, hk⟩ ∈ A.fixedCoords)
    (hsub : A.fixedCoords ⊆ Hyperplane.prefixCoords n (k + 1)) :
    distortionProb 𝒜 δ k (Nat.le_of_lt hk) A.toFinset =
      (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
        distortionProb 𝒜 δ k (Nat.le_of_lt hk) (A.prefixRestrict k).toFinset := by
  have hs_pos : (0 : ℝ) < Fintype.card (S ⟨k, hk⟩) :=
    Nat.cast_pos.mpr (by have := hS ⟨k, hk⟩; omega)
  have htail_pos :
      0 < ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (by have := hS ⟨k + 1 + j.1, by omega⟩; omega)
  have hfilt : A.toFinset =
      Finset.univ.filter (fun x ↦ projPrefix (k + 1) hk x ∈ A.toPrefix (k + 1) hk) := by
    ext x
    simp only [Hyperplane.mem_toFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Hyperplane.mem_toPrefix_iff_of_subset hk hsub x).symm
  have hstep1 : distortionProb 𝒜 δ k (Nat.le_of_lt hk) A.toFinset =
      (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
        ∑ q : PrefixBox S (k + 1) hk,
          if q ∈ A.toPrefix (k + 1) hk then
            distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) (prefixInit hk q)
          else 0 := by
    rw [distortionProb_def, hfilt, Finset.sum_filter,
      ← Equiv.sum_comp (prefixTailEquiv S (k + 1) hk).symm
        (fun x ↦ if projPrefix (k + 1) hk x ∈ A.toPrefix (k + 1) hk then
          distortionMeasureFull 𝒜 δ k (Nat.le_of_lt hk) x else 0),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hproj1 : ∀ tail : (j : Fin (n - (k + 1))) → S ⟨k + 1 + j.1, by omega⟩,
        projPrefix (k + 1) hk ((prefixTailEquiv S (k + 1) hk).symm (q, tail)) = q := fun tail ↦
      congrArg Prod.fst ((prefixTailEquiv S (k + 1) hk).apply_symm_apply (q, tail))
    have hproj0 : ∀ tail : (j : Fin (n - (k + 1))) → S ⟨k + 1 + j.1, by omega⟩,
        projPrefix k (Nat.le_of_lt hk) ((prefixTailEquiv S (k + 1) hk).symm (q, tail)) =
          prefixInit hk q := fun tail ↦ by
      rw [← prefixInit_projPrefix hk, hproj1 tail]
    by_cases hq : q ∈ A.toPrefix (k + 1) hk
    · have hinner : (∑ tail : (j : Fin (n - (k + 1))) → S ⟨k + 1 + j.1, by omega⟩,
          if projPrefix (k + 1) hk ((prefixTailEquiv S (k + 1) hk).symm (q, tail)) ∈
              A.toPrefix (k + 1) hk then
            distortionMeasureFull 𝒜 δ k (Nat.le_of_lt hk)
              ((prefixTailEquiv S (k + 1) hk).symm (q, tail))
          else 0) =
          ∑ _ : (j : Fin (n - (k + 1))) → S ⟨k + 1 + j.1, by omega⟩,
            distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) (prefixInit hk q) /
              ((Fintype.card (S ⟨k, hk⟩) : ℝ) *
                ∏ j : Fin (n - (k + 1)), (Fintype.card (S ⟨k + 1 + j.1, by omega⟩) : ℝ)) := by
        refine Finset.sum_congr rfl fun tail _ ↦ ?_
        rw [hproj1 tail, ite_eq_left_iff.mpr fun h ↦ absurd hq h,
          distortionMeasureFull_def, hproj0 tail, prod_tail_succ_card hk]
      rw [hinner, ite_eq_left_iff.mpr fun h ↦ absurd hq h, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_pi, Nat.cast_prod]
      field_simp [hs_pos.ne', htail_pos.ne']
    · have hinner : (∑ tail : (j : Fin (n - (k + 1))) → S ⟨k + 1 + j.1, by omega⟩,
          if projPrefix (k + 1) hk ((prefixTailEquiv S (k + 1) hk).symm (q, tail)) ∈
              A.toPrefix (k + 1) hk then
            distortionMeasureFull 𝒜 δ k (Nat.le_of_lt hk)
              ((prefixTailEquiv S (k + 1) hk).symm (q, tail))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun tail _ ↦ ?_
        rw [hproj1 tail, ite_eq_right_iff.mpr fun h ↦ absurd h hq]
      rw [hinner, ite_eq_right_iff.mpr fun h ↦ absurd h hq, mul_zero]
  have hstep2 : (∑ q : PrefixBox S (k + 1) hk,
        if q ∈ A.toPrefix (k + 1) hk then
          distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) (prefixInit hk q)
        else 0) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ p ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk)),
        distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) p := by
    rw [← Equiv.sum_comp (prefixSplitEquiv S hk).symm
        (fun q ↦ if q ∈ A.toPrefix (k + 1) hk then
          distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) (prefixInit hk q) else 0),
      Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [prefixSplitEquiv_symm_apply, prefixInit_prefixSnoc]
    by_cases hp : p ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk)
    · obtain ⟨y₀, hy₀⟩ := (Hyperplane.existsUnique_snoc_mem_toPrefix_iff hk hmem p).mpr hp
      rw [ite_eq_left hp]
      rw [Finset.sum_eq_single y₀]
      · exact ite_eq_left hy₀
      · intro y _ hne
        exact ite_eq_right fun hy ↦
          hne (Hyperplane.unique_snoc_mem_toPrefix hk hmem p hy hy₀)
      · intro hnot
        exact absurd (Finset.mem_univ y₀) hnot
    · rw [ite_eq_right hp]
      refine Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun hy ↦
        hp ((Hyperplane.existsUnique_snoc_mem_toPrefix_iff hk hmem p).mp ⟨y, hy⟩)
  have hsub_rest : (A.prefixRestrict k).fixedCoords ⊆ Hyperplane.prefixCoords n k := by
    rw [Hyperplane.fixedCoords_prefixRestrict]
    exact Finset.inter_subset_right
  rw [hstep1, hstep2, ← distortionProb_hyperplane_eq_prefix hS 𝒜 δ (Nat.le_of_lt hk) hsub_rest]

/-- Hyperplane probability upper bound: if `F(A) ⊆ {0, …, k - 1}`, then
`Pr_k(A) ≤ ν(F(A)) = ∏_{j ∈ F(A)} ((1 - δ_j) * |S_j|)⁻¹`. -/
theorem distortionProb_hyperplane_le [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) :
    ∀ (k : ℕ) (hk : k ≤ n) (A : Hyperplane S),
      A.fixedCoords ⊆ Hyperplane.prefixCoords n k →
      distortionProb 𝒜 δ k hk A.toFinset ≤ nu S δ A.fixedCoords
  | 0, hk, A, hsub => by
      have hempty : A.fixedCoords = ∅ := by
        rw [Hyperplane.prefixCoords_zero] at hsub
        exact Finset.subset_empty.mp hsub
      rw [hempty, nu_empty, distortionProb_def]
      calc (∑ x ∈ A.toFinset, distortionMeasureFull 𝒜 δ 0 hk x)
          ≤ ∑ x : (i : Fin n) → S i, distortionMeasureFull 𝒜 δ 0 hk x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
              distortionMeasureFull_nonneg 𝒜 hδ 0 hk x
        _ = 1 := distortionMeasureFull_sum_eq_one hS 𝒜 hδ 0 hk
  | k + 1, hk, A, hsub => by
      have hk_lt : k < n := hk
      have ih := distortionProb_hyperplane_le hS 𝒜 hδ k (Nat.le_of_lt hk_lt)
      by_cases hmem : ⟨k, hk_lt⟩ ∈ A.fixedCoords
      · have h1δ_nn : 0 ≤ (1 - δ ⟨k, hk_lt⟩)⁻¹ :=
          inv_nonneg.mpr (sub_pos.mpr (hδ ⟨k, hk_lt⟩).2).le
        have hSk_nn : 0 ≤ (Fintype.card (S ⟨k, hk_lt⟩) : ℝ)⁻¹ :=
          inv_nonneg.mpr (Nat.cast_nonneg _)
        have hsub_rest : (A.prefixRestrict k).fixedCoords ⊆ Hyperplane.prefixCoords n k := by
          rw [Hyperplane.fixedCoords_prefixRestrict]
          exact Finset.inter_subset_right
        have hrest_le :
            distortionProb 𝒜 δ k (Nat.le_of_lt hk_lt) (A.prefixRestrict k).toFinset ≤
              nu S δ (A.fixedCoords.erase ⟨k, hk_lt⟩) := by
          rw [← fixedCoords_prefixRestrict_eq_erase hk_lt hsub]
          exact ih (A.prefixRestrict k) hsub_rest
        calc distortionProb 𝒜 δ (k + 1) hk A.toFinset
            ≤ (1 - δ ⟨k, hk_lt⟩)⁻¹ *
                distortionProb 𝒜 δ k (Nat.le_of_lt hk_lt) A.toFinset :=
              distortionProb_succ_le hS 𝒜 hδ hk_lt A.toFinset
          _ = (1 - δ ⟨k, hk_lt⟩)⁻¹ *
                ((Fintype.card (S ⟨k, hk_lt⟩) : ℝ)⁻¹ *
                  distortionProb 𝒜 δ k (Nat.le_of_lt hk_lt) (A.prefixRestrict k).toFinset) := by
              rw [distortionProb_hyperplane_eq_inv_card_mul_prefixRestrict hS 𝒜 δ hk_lt hmem hsub]
          _ ≤ (1 - δ ⟨k, hk_lt⟩)⁻¹ *
                ((Fintype.card (S ⟨k, hk_lt⟩) : ℝ)⁻¹ *
                  nu S δ (A.fixedCoords.erase ⟨k, hk_lt⟩)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrest_le hSk_nn) h1δ_nn
          _ = ((1 - δ ⟨k, hk_lt⟩) * (Fintype.card (S ⟨k, hk_lt⟩) : ℝ))⁻¹ *
                nu S δ (A.fixedCoords.erase ⟨k, hk_lt⟩) := by
              rw [mul_inv, mul_assoc]
          _ = nu S δ A.fixedCoords := nu_erase_mul S δ hmem
      · have hsub_prev : A.fixedCoords ⊆ Hyperplane.prefixCoords n k := by
          intro i hi
          rw [Hyperplane.mem_prefixCoords_iff]
          have hlt1 : i.1 < k + 1 := (Hyperplane.mem_prefixCoords_iff).mp (hsub hi)
          have hne : i.1 ≠ k := fun heq ↦ hmem ((Fin.ext heq : i = ⟨k, hk_lt⟩) ▸ hi)
          omega
        have hmeas : IsPrefixMeasurable k (Nat.le_of_lt hk_lt)
            ((A.toFinset : Finset ((i : Fin n) → S i)) : Set ((i : Fin n) → S i)) := by
          have hcoe : ((A.toFinset : Finset ((i : Fin n) → S i)) :
              Set ((i : Fin n) → S i)) = A.toSet := by
            ext x; simp
          rw [hcoe]
          exact Hyperplane.isPrefixMeasurable_of_subset (Nat.le_of_lt hk_lt) hsub_prev
        rw [distortionMeasureFull_succ_eq_of_isPrefixMeasurable hS 𝒜 hδ hk_lt hmeas]
        exact ih A hsub_prev

/-- Constant-schedule specialization of `distortionProb_hyperplane_le`. -/
theorem distortionProb_hyperplane_le_const [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (k : ℕ) (hk : k ≤ n) (A : Hyperplane S)
    (hsub : A.fixedCoords ⊆ Hyperplane.prefixCoords n k) :
    distortionProb 𝒜 (fun _ ↦ δ) k hk A.toFinset ≤
      ∏ j ∈ A.fixedCoords, ((1 - δ) * (Fintype.card (S j) : ℝ))⁻¹ :=
  distortionProb_hyperplane_le hS 𝒜 (fun _ ↦ ⟨hδ0, hδ1⟩) k hk A hsub

end HyperplaneProbBound

/-! ### 3. Pointwise, First-Moment, and Second-Moment Bounds for `alphaRound` -/

section MomentBounds

variable {n : ℕ} {S : Fin n → Type*}

/-- Decidability of hyperplane compatibility when every factor has decidable equality. -/
instance Hyperplane.instDecidableCompatible [∀ i, DecidableEq (S i)] (A B : Hyperplane S) :
    Decidable (A.Compatible B) :=
  let (i : Fin n) : Decidable (match A.coord i, B.coord i with
      | some y₁, some y₂ => y₁ = y₂
      | _, _ => True) :=
    match A.coord i, B.coord i with
    | some y₁, some y₂ => inferInstanceAs (Decidable (y₁ = y₂))
    | some _, none => isTrue trivial
    | none, _ => isTrue trivial
  decidable_of_iff (∀ i : Fin n, match A.coord i, B.coord i with
      | some y₁, some y₂ => y₁ = y₂
      | _, _ => True) (by
    constructor
    · intro h i y₁ y₂ h₁ h₂
      have hi := h i
      rw [h₁, h₂] at hi
      exact hi
    · intro h i
      cases h₁ : A.coord i with
      | none => trivial
      | some y₁ =>
        cases h₂ : B.coord i with
        | none => trivial
        | some y₂ => exact h i y₁ y₂ h₁ h₂)

/-- For a hyperplane revealed in round `k`, restricting to the first `k` coordinates erases `k`
from its set of fixed coordinates. -/
lemma fixedCoords_prefixRestrict_of_mem_roundHyperplanes {𝒜 : Finset (Hyperplane S)}
    {k : ℕ} (hk : k < n) {A : Hyperplane S} (hA : A ∈ roundHyperplanes 𝒜 k) :
    (A.prefixRestrict k).fixedCoords = A.fixedCoords.erase ⟨k, hk⟩ :=
  fixedCoords_prefixRestrict_eq_erase hk (mem_roundHyperplanes_fixedCoords_subset hA)

private lemma mem_toPrefix_interRaw_iff {B₁ B₂ : Hyperplane S} (hcomp : B₁.Compatible B₂)
    {k : ℕ} (hk : k ≤ n) (p : PrefixBox S k hk) :
    p ∈ (B₁.interRaw B₂).toPrefix k hk ↔ p ∈ B₁.toPrefix k hk ∧ p ∈ B₂.toPrefix k hk := by
  constructor
  · intro hp
    refine ⟨fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩
    · rw [Option.mem_def, Hyperplane.toPrefix_coord] at hy
      exact hp i y (by
        simp [Option.mem_def, Hyperplane.toPrefix_coord, Hyperplane.interRaw_coord, hy])
    · rw [Option.mem_def, Hyperplane.toPrefix_coord] at hy
      cases h1 : B₁.coord (Fin.castLE hk i) with
      | none =>
        exact hp i y (by
          simp [Option.mem_def, Hyperplane.toPrefix_coord, Hyperplane.interRaw_coord, h1, hy])
      | some y₁ =>
        have heq := hcomp (Fin.castLE hk i) y₁ y h1 hy
        exact (hp i y₁ (by
          simp [Option.mem_def, Hyperplane.toPrefix_coord, Hyperplane.interRaw_coord, h1])).trans
          heq
  · rintro ⟨hp₁, hp₂⟩ i y hy
    rw [Option.mem_def, Hyperplane.toPrefix_coord, Hyperplane.interRaw_coord] at hy
    cases h1 : B₁.coord (Fin.castLE hk i) with
    | none =>
      rw [h1] at hy
      have h2 : B₂.coord (Fin.castLE hk i) = some y := by simpa using hy
      exact hp₂ i y h2
    | some y₁ =>
      rw [h1] at hy
      have hy₁ : y₁ = y := by simpa using hy
      subst hy₁
      exact hp₁ i y₁ h1

private lemma not_mem_toPrefix_both_of_not_compatible {B₁ B₂ : Hyperplane S}
    {k : ℕ} (hk : k ≤ n)
    (hsub₁ : B₁.fixedCoords ⊆ Hyperplane.prefixCoords n k)
    (hnot : ¬ B₁.Compatible B₂) (p : PrefixBox S k hk) :
    ¬ (p ∈ B₁.toPrefix k hk ∧ p ∈ B₂.toPrefix k hk) := by
  rintro ⟨hp₁, hp₂⟩
  apply hnot
  intro i y₁ y₂ h₁ h₂
  rcases i with ⟨iv, hiv⟩
  have hi_mem : (⟨iv, hiv⟩ : Fin n) ∈ B₁.fixedCoords :=
    Hyperplane.mem_fixedCoords_iff.mpr (by simp [h₁])
  have hi_lt : iv < k := (Hyperplane.mem_prefixCoords_iff).mp (hsub₁ hi_mem)
  have hp1_eq : p ⟨iv, hi_lt⟩ = y₁ := hp₁ ⟨iv, hi_lt⟩ y₁ h₁
  have hp2_eq : p ⟨iv, hi_lt⟩ = y₂ := hp₂ ⟨iv, hi_lt⟩ y₂ h₂
  exact hp1_eq.symm.trans hp2_eq

/-- Pointwise union-bound inequality for the covered fiber proportion `α_k(x)`:
`α_k(x) ≤ |S_k|⁻¹ * ∑_{A ∈ 𝒜_k} 1_{x ∈ A^{[k]}}`. -/
theorem alphaRound_le_inv_card_mul_sum [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (𝒜 : Finset (Hyperplane S)) {k : ℕ} (hk : k < n)
    (x : PrefixBox S k (Nat.le_of_lt hk)) :
    alphaRound 𝒜 hk x ≤
      (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
        ∑ A ∈ roundHyperplanes 𝒜 k,
          if x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0 := by
  rw [alphaRound_def, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hcard : ((roundFiber 𝒜 hk x).card : ℝ) =
      ∑ y : S ⟨k, hk⟩, if y ∈ roundFiber 𝒜 hk x then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun y ↦ y ∈ roundFiber 𝒜 hk x) = roundFiber 𝒜 hk x := by
      ext y; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hunion : (∑ y : S ⟨k, hk⟩, if y ∈ roundFiber 𝒜 hk x then (1 : ℝ) else 0) ≤
      ∑ y : S ⟨k, hk⟩, ∑ A ∈ roundHyperplanes 𝒜 k,
        if prefixSnoc hk x y ∈ A.toPrefix (k + 1) hk then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ roundFiber 𝒜 hk x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      obtain ⟨A, hA, hxA⟩ := (mem_roundCoveredPrefix_iff hk).mp
        ((@mem_roundFiber_iff _ _ _ _ _ _ hk x y).mp hy)
      calc (1 : ℝ)
          = (if prefixSnoc hk x y ∈ A.toPrefix (k + 1) hk then (1 : ℝ) else 0) :=
            (ite_eq_left_iff.mpr fun h ↦ absurd hxA h).symm
        _ ≤ ∑ B ∈ roundHyperplanes 𝒜 k,
              if prefixSnoc hk x y ∈ B.toPrefix (k + 1) hk then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun B ↦ if prefixSnoc hk x y ∈ B.toPrefix (k + 1) hk then (1 : ℝ) else 0)
              (fun B _ ↦ by split_ifs <;> norm_num) hA
    · rw [ite_eq_right hy]
      exact Finset.sum_nonneg fun B _ ↦ by split_ifs <;> norm_num
  have hswap : (∑ y : S ⟨k, hk⟩, ∑ A ∈ roundHyperplanes 𝒜 k,
        if prefixSnoc hk x y ∈ A.toPrefix (k + 1) hk then (1 : ℝ) else 0) =
      ∑ A ∈ roundHyperplanes 𝒜 k,
        if x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hmem : ⟨k, hk⟩ ∈ A.fixedCoords := roundHyperplanes_mem_fixedCoords hk hA
    by_cases hx : x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk)
    · obtain ⟨y₀, hy₀⟩ := (Hyperplane.existsUnique_snoc_mem_toPrefix_iff hk hmem x).mpr hx
      rw [ite_eq_left hx, Finset.sum_eq_single y₀]
      · exact ite_eq_left hy₀
      · intro y _ hne
        exact ite_eq_right fun hy ↦ hne (Hyperplane.unique_snoc_mem_toPrefix hk hmem x hy hy₀)
      · intro hnot
        exact absurd (Finset.mem_univ y₀) hnot
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun hy ↦
        hx ((Hyperplane.existsUnique_snoc_mem_toPrefix_iff hk hmem x).mp ⟨y, hy⟩)
  rw [hcard, ← hswap]
  exact hunion

/-- First-moment upper bound:
`E_k[α_k(x)] ≤ |S_k|⁻¹ * ∑_{A ∈ 𝒜_k} ν(F(A) \ {k})`. -/
theorem distortionExpectation_alphaRound_le [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) :
    distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (alphaRound 𝒜 hk) ≤
      (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
        ∑ A ∈ roundHyperplanes 𝒜 k, nu S δ (A.fixedCoords.erase ⟨k, hk⟩) := by
  rw [distortionExpectation_def]
  have h1 : (∑ x : PrefixBox S k (Nat.le_of_lt hk),
        distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x * alphaRound 𝒜 hk x) ≤
      ∑ x : PrefixBox S k (Nat.le_of_lt hk),
        distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
          ((Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
            ∑ A ∈ roundHyperplanes 𝒜 k,
              if x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (alphaRound_le_inv_card_mul_sum 𝒜 hk x)
        (distortionMeasure_nonneg 𝒜 hδ k (Nat.le_of_lt hk) x)
  have h2 : (∑ x : PrefixBox S k (Nat.le_of_lt hk),
        distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
          ((Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
            ∑ A ∈ roundHyperplanes 𝒜 k,
              if x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0)) =
      (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
        ∑ A ∈ roundHyperplanes 𝒜 k,
          distortionProb 𝒜 δ k (Nat.le_of_lt hk) (A.prefixRestrict k).toFinset := by
    calc (∑ x : PrefixBox S k (Nat.le_of_lt hk),
            distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
              ((Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
                ∑ A ∈ roundHyperplanes 𝒜 k,
                  if x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0))
        = (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
            ∑ x : PrefixBox S k (Nat.le_of_lt hk), ∑ A ∈ roundHyperplanes 𝒜 k,
              distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
                (if x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum]
          ring
      _ = (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
            ∑ A ∈ roundHyperplanes 𝒜 k, ∑ x : PrefixBox S k (Nat.le_of_lt hk),
              distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
                (if x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
      _ = (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ *
            ∑ A ∈ roundHyperplanes 𝒜 k,
              distortionProb 𝒜 δ k (Nat.le_of_lt hk) (A.prefixRestrict k).toFinset := by
          congr 1
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          have hsub : (A.prefixRestrict k).fixedCoords ⊆ Hyperplane.prefixCoords n k := by
            rw [Hyperplane.fixedCoords_prefixRestrict]
            exact Finset.inter_subset_right
          rw [distortionProb_hyperplane_eq_prefix hS 𝒜 δ (Nat.le_of_lt hk) hsub,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp
  refine (h1.trans_eq h2).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsub : (A.prefixRestrict k).fixedCoords ⊆ Hyperplane.prefixCoords n k := by
    rw [Hyperplane.fixedCoords_prefixRestrict]
    exact Finset.inter_subset_right
  rw [← fixedCoords_prefixRestrict_of_mem_roundHyperplanes hk hA]
  exact distortionProb_hyperplane_le hS 𝒜 hδ k (Nat.le_of_lt hk) (A.prefixRestrict k) hsub

/-- General pairwise second-moment upper bound:
`E_k[α_k(x)^2] ≤ |S_k|⁻² * ∑_{A₁, A₂ ∈ 𝒜_k, A₁^{[k]} compat A₂^{[k]}} ν((F(A₁) ∪ F(A₂)) \ {k})`. -/
theorem distortionExpectation_alphaRound_sq_le_sum_pairs
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S)) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) :
    distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) ≤
      ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
        ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k,
          if (A₁.prefixRestrict k).Compatible (A₂.prefixRestrict k) then
            nu S δ ((A₁.fixedCoords ∪ A₂.fixedCoords).erase ⟨k, hk⟩)
          else 0 := by
  let ind (A : Hyperplane S) (x : PrefixBox S k (Nat.le_of_lt hk)) : ℝ :=
    if x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) then 1 else 0
  have hsq : ∀ x : PrefixBox S k (Nat.le_of_lt hk),
      (alphaRound 𝒜 hk x) ^ 2 ≤
        ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
          ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k, ind A₁ x * ind A₂ x := by
    intro x
    have hpt := alphaRound_le_inv_card_mul_sum 𝒜 hk x
    calc (alphaRound 𝒜 hk x) ^ 2
        ≤ ((Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ * ∑ A ∈ roundHyperplanes 𝒜 k, ind A x) ^ 2 :=
          pow_le_pow_left₀ (alphaRound_nonneg 𝒜 hk x) hpt 2
      _ = ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ * (∑ A ∈ roundHyperplanes 𝒜 k, ind A x) ^ 2 := by
          rw [mul_pow, inv_pow]
      _ = ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
            ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k, ind A₁ x * ind A₂ x := by
          congr 1
          rw [sq, Finset.sum_mul_sum]
  rw [distortionExpectation_def]
  have h1 : (∑ x : PrefixBox S k (Nat.le_of_lt hk),
        distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x * (alphaRound 𝒜 hk x) ^ 2) ≤
      ∑ x : PrefixBox S k (Nat.le_of_lt hk),
        distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
          (((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
            ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k, ind A₁ x * ind A₂ x) :=
    Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hsq x) (distortionMeasure_nonneg 𝒜 hδ k (Nat.le_of_lt hk) x)
  have h2 : (∑ x : PrefixBox S k (Nat.le_of_lt hk),
        distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
          (((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
            ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k, ind A₁ x * ind A₂ x)) =
      ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
        ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k,
          ∑ x : PrefixBox S k (Nat.le_of_lt hk),
            distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x * (ind A₁ x * ind A₂ x) := by
    calc (∑ x : PrefixBox S k (Nat.le_of_lt hk),
            distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
              (((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
                ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k, ind A₁ x * ind A₂ x))
        = ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
            ∑ x : PrefixBox S k (Nat.le_of_lt hk),
              ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k,
                distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x * (ind A₁ x * ind A₂ x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          ring
      _ = ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
            ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ x : PrefixBox S k (Nat.le_of_lt hk),
              ∑ A₂ ∈ roundHyperplanes 𝒜 k,
                distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x * (ind A₁ x * ind A₂ x) := by
          rw [Finset.sum_comm]
      _ = ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
            ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k,
              ∑ x : PrefixBox S k (Nat.le_of_lt hk),
                distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x * (ind A₁ x * ind A₂ x) := by
          congr 1
          refine Finset.sum_congr rfl fun A₁ _ ↦ Finset.sum_comm
  refine (h1.trans_eq h2).trans ?_
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun A₁ hA₁ ↦ Finset.sum_le_sum fun A₂ hA₂ ↦ ?_)
    (inv_nonneg.mpr (sq_nonneg _))
  set B₁ := A₁.prefixRestrict k
  set B₂ := A₂.prefixRestrict k
  have hsub₁ : B₁.fixedCoords ⊆ Hyperplane.prefixCoords n k := by
    rw [Hyperplane.fixedCoords_prefixRestrict]
    exact Finset.inter_subset_right
  have hsub₂ : B₂.fixedCoords ⊆ Hyperplane.prefixCoords n k := by
    rw [Hyperplane.fixedCoords_prefixRestrict]
    exact Finset.inter_subset_right
  by_cases hcomp : B₁.Compatible B₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcomp h]
    have hsub_inter : (B₁.interRaw B₂).fixedCoords ⊆ Hyperplane.prefixCoords n k := by
      rw [Hyperplane.fixedCoords_interRaw]
      exact Finset.union_subset hsub₁ hsub₂
    have hsum_eq : (∑ x : PrefixBox S k (Nat.le_of_lt hk),
          distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x * (ind A₁ x * ind A₂ x)) =
        distortionProb 𝒜 δ k (Nat.le_of_lt hk) (B₁.interRaw B₂).toFinset := by
      rw [distortionProb_hyperplane_eq_prefix hS 𝒜 δ (Nat.le_of_lt hk) hsub_inter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hmem := mem_toPrefix_interRaw_iff hcomp (Nat.le_of_lt hk) x
      dsimp only [ind]
      change distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
          ((if x ∈ B₁.toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0) *
            (if x ∈ B₂.toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0)) =
        if x ∈ (B₁.interRaw B₂).toPrefix k (Nat.le_of_lt hk) then
          distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x else 0
      by_cases h1x : x ∈ B₁.toPrefix k (Nat.le_of_lt hk) <;>
        by_cases h2x : x ∈ B₂.toPrefix k (Nat.le_of_lt hk)
      · rw [ite_eq_left h1x, ite_eq_left h2x, ite_eq_left (hmem.mpr ⟨h1x, h2x⟩), mul_one, mul_one]
      · rw [ite_eq_left h1x, ite_eq_right h2x, ite_eq_right (fun h ↦ h2x (hmem.mp h).2),
          mul_zero, mul_zero]
      · rw [ite_eq_right h1x, ite_eq_left h2x, ite_eq_right (fun h ↦ h1x (hmem.mp h).1),
          zero_mul, mul_zero]
      · rw [ite_eq_right h1x, ite_eq_right h2x, ite_eq_right (fun h ↦ h1x (hmem.mp h).1),
          zero_mul, mul_zero]
    have hfc : (B₁.interRaw B₂).fixedCoords =
        (A₁.fixedCoords ∪ A₂.fixedCoords).erase ⟨k, hk⟩ := by
      rw [Hyperplane.fixedCoords_interRaw,
        fixedCoords_prefixRestrict_of_mem_roundHyperplanes hk hA₁,
        fixedCoords_prefixRestrict_of_mem_roundHyperplanes hk hA₂]
      ext i
      simp only [Finset.mem_union, Finset.mem_erase]
      tauto
    rw [hsum_eq, ← hfc]
    exact distortionProb_hyperplane_le hS 𝒜 hδ k (Nat.le_of_lt hk) (B₁.interRaw B₂) hsub_inter
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcomp]
    have hzero : (∑ x : PrefixBox S k (Nat.le_of_lt hk),
          distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x * (ind A₁ x * ind A₂ x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnot := not_mem_toPrefix_both_of_not_compatible (Nat.le_of_lt hk) hsub₁ hcomp x
      dsimp only [ind]
      change distortionMeasure 𝒜 δ k (Nat.le_of_lt hk) x *
          ((if x ∈ B₁.toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0) *
            (if x ∈ B₂.toPrefix k (Nat.le_of_lt hk) then (1 : ℝ) else 0)) = 0
      by_cases h1x : x ∈ B₁.toPrefix k (Nat.le_of_lt hk)
      · have h2x : x ∉ B₂.toPrefix k (Nat.le_of_lt hk) := fun h2x ↦ hnot ⟨h1x, h2x⟩
        rw [ite_eq_left h1x, ite_eq_right h2x, mul_zero, mul_zero]
      · rw [ite_eq_right h1x, zero_mul, mul_zero]
    rw [hzero]

private lemma injOn_erase_fixedCoords_roundHyperplanes {𝒜 : Finset (Hyperplane S)}
    (hnp : NoParallel 𝒜) {k : ℕ} (hk : k < n) :
    Set.InjOn (fun A : Hyperplane S ↦ A.fixedCoords.erase ⟨k, hk⟩)
      ((roundHyperplanes 𝒜 k : Finset (Hyperplane S)) : Set (Hyperplane S)) := by
  intro A₁ h₁ A₂ h₂ heq
  dsimp only at heq
  rw [Finset.mem_coe] at h₁ h₂
  have hmem₁ : ⟨k, hk⟩ ∈ A₁.fixedCoords := roundHyperplanes_mem_fixedCoords hk h₁
  have hmem₂ : ⟨k, hk⟩ ∈ A₂.fixedCoords := roundHyperplanes_mem_fixedCoords hk h₂
  have hfc : A₁.fixedCoords = A₂.fixedCoords := by
    rw [← Finset.insert_erase hmem₁, ← Finset.insert_erase hmem₂, heq]
  exact (noParallel_iff_injOn_fixedCoords 𝒜).mp hnp
    (mem_roundHyperplanes_iff.mp h₁).1 (mem_roundHyperplanes_iff.mp h₂).1 hfc

/-- First-moment bound for a non-parallel collection whose erased round-`k` fixed-coordinate sets
lie in a target family `ℱ`. -/
theorem distortionExpectation_alphaRound_le_of_subset
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S))
    (hnp : NoParallel 𝒜) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n)
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : ∀ A ∈ roundHyperplanes 𝒜 k, A.fixedCoords.erase ⟨k, hk⟩ ∈ ℱ) :
    distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (alphaRound 𝒜 hk) ≤
      (Fintype.card (S ⟨k, hk⟩) : ℝ)⁻¹ * ∑ F ∈ ℱ, nu S δ F := by
  refine (distortionExpectation_alphaRound_le hS 𝒜 hδ hk).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  let f : Hyperplane S → Finset (Fin n) := fun A ↦ A.fixedCoords.erase ⟨k, hk⟩
  have hsub : (roundHyperplanes 𝒜 k).image f ⊆ ℱ := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨A, hA, rfl⟩
    exact hℱ A hA
  have himg : (∑ A ∈ roundHyperplanes 𝒜 k, nu S δ (f A)) =
      ∑ F ∈ (roundHyperplanes 𝒜 k).image f, nu S δ F :=
    (Finset.sum_image fun A₁ h₁ A₂ h₂ heq ↦
      injOn_erase_fixedCoords_roundHyperplanes hnp hk h₁ h₂ heq).symm
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun F _ _ ↦
    nu_nonneg S (fun i ↦ (hδ i).2.le) F

/-- Second-moment bound for a non-parallel collection whose erased round-`k` fixed-coordinate sets
lie in an arbitrary target family `ℱ`. -/
theorem distortionExpectation_alphaRound_sq_le_of_subset
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S))
    (hnp : NoParallel 𝒜) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n)
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : ∀ A ∈ roundHyperplanes 𝒜 k, A.fixedCoords.erase ⟨k, hk⟩ ∈ ℱ) :
    distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) ≤
      ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
        ∑ F₁ ∈ ℱ, ∑ F₂ ∈ ℱ, nu S δ (F₁ ∪ F₂) := by
  refine (distortionExpectation_alphaRound_sq_le_sum_pairs hS 𝒜 hδ hk).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  let f : Hyperplane S → Finset (Fin n) := fun A ↦ A.fixedCoords.erase ⟨k, hk⟩
  have hnu_nn : ∀ J : Finset (Fin n), 0 ≤ nu S δ J := nu_nonneg S fun i ↦ (hδ i).2.le
  have hdrop : (∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k,
        if (A₁.prefixRestrict k).Compatible (A₂.prefixRestrict k) then
          nu S δ ((A₁.fixedCoords ∪ A₂.fixedCoords).erase ⟨k, hk⟩)
        else 0) ≤
      ∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k,
        nu S δ (f A₁ ∪ f A₂) := by
    refine Finset.sum_le_sum fun A₁ _ ↦ Finset.sum_le_sum fun A₂ _ ↦ ?_
    have hunion : (A₁.fixedCoords ∪ A₂.fixedCoords).erase ⟨k, hk⟩ = f A₁ ∪ f A₂ := by
      ext i
      simp only [f, Finset.mem_erase, Finset.mem_union]
      tauto
    rw [hunion]
    split_ifs
    · exact le_rfl
    · exact hnu_nn _
  have hsub : (roundHyperplanes 𝒜 k).image f ⊆ ℱ := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨A, hA, rfl⟩
    exact hℱ A hA
  have hinj : Set.InjOn f (roundHyperplanes 𝒜 k : Set (Hyperplane S)) :=
    injOn_erase_fixedCoords_roundHyperplanes hnp hk
  have himg : (∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k, nu S δ (f A₁ ∪ f A₂)) =
      ∑ F₁ ∈ (roundHyperplanes 𝒜 k).image f,
        ∑ F₂ ∈ (roundHyperplanes 𝒜 k).image f, nu S δ (F₁ ∪ F₂) := by
    calc (∑ A₁ ∈ roundHyperplanes 𝒜 k, ∑ A₂ ∈ roundHyperplanes 𝒜 k, nu S δ (f A₁ ∪ f A₂))
        = ∑ A₁ ∈ roundHyperplanes 𝒜 k,
            ∑ F₂ ∈ (roundHyperplanes 𝒜 k).image f, nu S δ (f A₁ ∪ F₂) := by
          refine Finset.sum_congr rfl fun A₁ _ ↦
            (Finset.sum_image (g := f) (f := fun F₂ ↦ nu S δ (f A₁ ∪ F₂)) hinj).symm
      _ = ∑ F₁ ∈ (roundHyperplanes 𝒜 k).image f,
            ∑ F₂ ∈ (roundHyperplanes 𝒜 k).image f, nu S δ (F₁ ∪ F₂) :=
          (Finset.sum_image (g := f)
            (f := fun F₁ ↦ ∑ F₂ ∈ (roundHyperplanes 𝒜 k).image f, nu S δ (F₁ ∪ F₂)) hinj).symm
  refine hdrop.trans ?_
  rw [himg]
  calc (∑ F₁ ∈ (roundHyperplanes 𝒜 k).image f,
          ∑ F₂ ∈ (roundHyperplanes 𝒜 k).image f, nu S δ (F₁ ∪ F₂))
      ≤ ∑ F₁ ∈ (roundHyperplanes 𝒜 k).image f, ∑ F₂ ∈ ℱ, nu S δ (F₁ ∪ F₂) :=
        Finset.sum_le_sum fun F₁ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun F₂ _ _ ↦ hnu_nn _
    _ ≤ ∑ F₁ ∈ ℱ, ∑ F₂ ∈ ℱ, nu S δ (F₁ ∪ F₂) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun F₁ _ _ ↦
          Finset.sum_nonneg fun F₂ _ ↦ hnu_nn _

/-- Second-moment powerset bound for non-parallel hyperplanes:
`E_k[α_k(x)^2] ≤ |S_k|⁻² * ∑_{F₁, F₂ ⊆ [k]} ν(F₁ ∪ F₂)`. -/
theorem distortionExpectation_alphaRound_sq_le
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S))
    (hnp : NoParallel 𝒜) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) :
    distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) ≤
      ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
        ∑ F₁ ∈ (Hyperplane.prefixCoords n k).powerset,
          ∑ F₂ ∈ (Hyperplane.prefixCoords n k).powerset, nu S δ (F₁ ∪ F₂) := by
  refine distortionExpectation_alphaRound_sq_le_of_subset hS 𝒜 hnp hδ hk fun A hA ↦ ?_
  rw [Finset.mem_powerset, ← fixedCoords_prefixRestrict_of_mem_roundHyperplanes hk hA,
    Hyperplane.fixedCoords_prefixRestrict]
  exact Finset.inter_subset_right

end MomentBounds

/-! ### 4. Combinatorial Powerset Identities and Product Second-Moment Bound -/

section ProductMomentBound

private lemma sum_powerset_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (g : Finset ι → ℝ) :
    (∑ F ∈ (insert a s).powerset, g F) =
      (∑ F ∈ s.powerset, g F) + ∑ F ∈ s.powerset, g (insert a F) := by
  rw [Finset.powerset_insert]
  have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro F hF1 hF2
    rcases Finset.mem_image.mp hF2 with ⟨G, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hF1 (Finset.mem_insert_self a G))
  have hinj : ∀ G₁ ∈ s.powerset, ∀ G₂ ∈ s.powerset, insert a G₁ = insert a G₂ → G₁ = G₂ := by
    intro G₁ h₁ G₂ h₂ heq
    have ha₁ : a ∉ G₁ := fun h ↦ ha (Finset.mem_powerset.mp h₁ h)
    have ha₂ : a ∉ G₂ := fun h ↦ ha (Finset.mem_powerset.mp h₂ h)
    have := congrArg (fun t ↦ t.erase a) heq
    simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
  rw [Finset.sum_union hdisj, Finset.sum_image hinj]

/-- Double powerset-union product identity:
`∑_{F₁, F₂ ⊆ U} ∏_{j ∈ F₁ ∪ F₂} w_j = ∏_{j ∈ U} (1 + 3 * w_j)`. -/
theorem sum_union_powerset_eq_prod {ι : Type*} [DecidableEq ι] (U : Finset ι) (w : ι → ℝ) :
    (∑ F₁ ∈ U.powerset, ∑ F₂ ∈ U.powerset, ∏ j ∈ F₁ ∪ F₂, w j) =
      ∏ j ∈ U, (1 + 3 * w j) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, sum_powerset_insert ha]
    have hsplit1 : (∑ F₁ ∈ s.powerset, ∑ F₂ ∈ (insert a s).powerset, ∏ j ∈ F₁ ∪ F₂, w j) =
        (∑ F₁ ∈ s.powerset, ∑ F₂ ∈ s.powerset, ∏ j ∈ F₁ ∪ F₂, w j) +
          w a * ∑ F₁ ∈ s.powerset, ∑ F₂ ∈ s.powerset, ∏ j ∈ F₁ ∪ F₂, w j := by
      simp_rw [sum_powerset_insert ha, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun F₁ h₁ ↦ Finset.sum_congr rfl fun F₂ h₂ ↦ ?_
      have ha_not : a ∉ F₁ ∪ F₂ := by
        rw [Finset.mem_union]; push Not
        exact ⟨fun h ↦ ha (Finset.mem_powerset.mp h₁ h),
          fun h ↦ ha (Finset.mem_powerset.mp h₂ h)⟩
      rw [Finset.union_insert, Finset.prod_insert ha_not]
    have hsplit2 : (∑ F₁ ∈ s.powerset,
          ∑ F₂ ∈ (insert a s).powerset, ∏ j ∈ insert a F₁ ∪ F₂, w j) =
        w a * (∑ F₁ ∈ s.powerset, ∑ F₂ ∈ s.powerset, ∏ j ∈ F₁ ∪ F₂, w j) +
          w a * ∑ F₁ ∈ s.powerset, ∑ F₂ ∈ s.powerset, ∏ j ∈ F₁ ∪ F₂, w j := by
      simp_rw [sum_powerset_insert ha, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun F₁ h₁ ↦ Finset.sum_congr rfl fun F₂ h₂ ↦ ?_
        have ha_not : a ∉ F₁ ∪ F₂ := by
          rw [Finset.mem_union]; push Not
          exact ⟨fun h ↦ ha (Finset.mem_powerset.mp h₁ h),
            fun h ↦ ha (Finset.mem_powerset.mp h₂ h)⟩
        rw [Finset.insert_union, Finset.prod_insert ha_not]
      · refine Finset.sum_congr rfl fun F₁ h₁ ↦ Finset.sum_congr rfl fun F₂ h₂ ↦ ?_
        have ha_not : a ∉ F₁ ∪ F₂ := by
          rw [Finset.mem_union]; push Not
          exact ⟨fun h ↦ ha (Finset.mem_powerset.mp h₁ h),
            fun h ↦ ha (Finset.mem_powerset.mp h₂ h)⟩
        have heq : insert a F₁ ∪ insert a F₂ = insert a (F₁ ∪ F₂) := by
          rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
        rw [heq, Finset.prod_insert ha_not]
    rw [hsplit1, hsplit2]
    ring

/-- Expansion of `∏_{j ∈ U} (1 + 3 * w_j)` as `∑_{J ⊆ U} 3^{|J|} * ∏_{j ∈ J} w_j`. -/
theorem sum_three_pow_mul_prod_eq_prod {ι : Type*} (U : Finset ι) (w : ι → ℝ) :
    (∑ J ∈ U.powerset, (3 : ℝ) ^ J.card * ∏ j ∈ J, w j) =
      ∏ j ∈ U, (1 + 3 * w j) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, sum_powerset_insert ha]
    have hterm : (∑ J ∈ s.powerset, (3 : ℝ) ^ (insert a J).card * ∏ j ∈ insert a J, w j) =
        (3 * w a) * ∑ J ∈ s.powerset, (3 : ℝ) ^ J.card * ∏ j ∈ J, w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have haJ : a ∉ J := fun h ↦ ha (Finset.mem_powerset.mp hJ h)
      rw [Finset.card_insert_of_notMem haJ, Finset.prod_insert haJ, pow_succ]
      ring
    rw [hterm]
    ring

/-- Powerset union-multiplicity identity:
`∑_{F₁, F₂ ⊆ U} ∏_{j ∈ F₁ ∪ F₂} w_j = ∑_{J ⊆ U} 3^{|J|} * ∏_{j ∈ J} w_j`. -/
theorem sum_union_powerset_eq_sum_three_pow {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (w : ι → ℝ) :
    (∑ F₁ ∈ U.powerset, ∑ F₂ ∈ U.powerset, ∏ j ∈ F₁ ∪ F₂, w j) =
      ∑ J ∈ U.powerset, (3 : ℝ) ^ J.card * ∏ j ∈ J, w j :=
  (sum_union_powerset_eq_prod U w).trans (sum_three_pow_mul_prod_eq_prod U w).symm

/-- Powerset-union product identity specialized to `BoxCover.nu`. -/
theorem sum_union_powerset_nu {n : ℕ} (S : Fin n → Type*) [∀ i, Fintype (S i)]
    (δ : Fin n → ℝ) (U : Finset (Fin n)) :
    (∑ F₁ ∈ U.powerset, ∑ F₂ ∈ U.powerset, nu S δ (F₁ ∪ F₂)) =
      ∏ j ∈ U, (1 + 3 / ((1 - δ j) * (Fintype.card (S j) : ℝ))) := by
  simp_rw [nu_def]
  rw [sum_union_powerset_eq_prod U (fun j ↦ ((1 - δ j) * (Fintype.card (S j) : ℝ))⁻¹)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv]

/-- Product second-moment bound for non-parallel hyperplanes under an arbitrary distortion
schedule `δ : Fin n → ℝ`:
`E_k[α_k(x)^2] ≤ |S_k|⁻² * ∏_{j < k} (1 + 3 / ((1 - δ_j) * |S_j|))`. -/
theorem distortionExpectation_alphaRound_sq_le_prod {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S))
    (hnp : NoParallel 𝒜) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, 0 ≤ δ i ∧ δ i < 1) {k : ℕ} (hk : k < n) :
    distortionExpectation 𝒜 δ k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) ≤
      ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
        ∏ j ∈ Hyperplane.prefixCoords n k,
          (1 + 3 / ((1 - δ j) * (Fintype.card (S j) : ℝ))) := by
  rw [← sum_union_powerset_nu S δ (Hyperplane.prefixCoords n k)]
  exact distortionExpectation_alphaRound_sq_le hS 𝒜 hnp hδ hk

/-- Constant-schedule product second-moment bound for non-parallel hyperplanes:
`E_k[α_k(x)^2] ≤ |S_k|⁻² * ∏_{j < k} (1 + 3 / ((1 - δ) * |S_j|))`. -/
theorem distortionExpectation_alphaRound_sq_le_prod_const {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) (𝒜 : Finset (Hyperplane S))
    (hnp : NoParallel 𝒜) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {k : ℕ} (hk : k < n) :
    distortionExpectation 𝒜 (fun _ ↦ δ) k (Nat.le_of_lt hk) (fun x ↦ (alphaRound 𝒜 hk x) ^ 2) ≤
      ((Fintype.card (S ⟨k, hk⟩) : ℝ) ^ 2)⁻¹ *
        ∏ j ∈ Hyperplane.prefixCoords n k,
          (1 + 3 / ((1 - δ) * (Fintype.card (S j) : ℝ))) :=
  distortionExpectation_alphaRound_sq_le_prod hS 𝒜 hnp (fun _ ↦ ⟨hδ0, hδ1⟩) hk

end ProductMomentBound

/-! ### 5. Finite Geometric and Max-of-Exponents Product Bounds -/

section MaxExponentBounds

private lemma one_sub_mul_sum_pow (e : ℕ) (x : ℝ) :
    (1 - x) * ∑ a ∈ Finset.range (e + 1), x ^ a = 1 - x ^ (e + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Finite geometric series upper bound: for `0 ≤ x < 1` and `e : ℕ`,
`∑_{a = 0}^{e} x^a ≤ (1 - x)⁻¹`. -/
theorem sum_pow_le (e : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑ a ∈ Finset.range (e + 1), x ^ a) ≤ (1 - x)⁻¹ := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [← one_div, le_div_iff₀ h1x, mul_comm, one_sub_mul_sum_pow]
  have hpow : 0 ≤ x ^ (e + 1) := pow_nonneg hx0 _
  linarith

/-- Decomposition of the finite double max-exponent sum by value of `max a b`:
`∑_{a = 0}^{e} ∑_{b = 0}^{e} x^{max a b} = ∑_{m = 0}^{e} (2 * m + 1) * x^m`. -/
theorem sum_sum_pow_max_eq (e : ℕ) (x : ℝ) :
    (∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 1), x ^ max a b) =
      ∑ m ∈ Finset.range (e + 1), (2 * (m : ℝ) + 1) * x ^ m := by
  induction e with
  | zero => simp
  | succ e ih =>
    have houter : (∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 2), x ^ max a b) =
        (∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 1), x ^ max a b) +
          ((e + 1 : ℕ) : ℝ) * x ^ (e + 1) := by
      calc (∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 2), x ^ max a b)
          = ∑ a ∈ Finset.range (e + 1),
              ((∑ b ∈ Finset.range (e + 1), x ^ max a b) + x ^ max a (e + 1)) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_range_succ _ (e + 1)
        _ = (∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 1), x ^ max a b) +
              ∑ a ∈ Finset.range (e + 1), x ^ max a (e + 1) := Finset.sum_add_distrib
        _ = (∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 1), x ^ max a b) +
              ((e + 1 : ℕ) : ℝ) * x ^ (e + 1) := by
            congr 1
            have hconst : (∑ a ∈ Finset.range (e + 1), x ^ max a (e + 1)) =
                ∑ _ ∈ Finset.range (e + 1), x ^ (e + 1) := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [Nat.max_eq_right (Nat.le_of_lt (Finset.mem_range.mp ha))]
            rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlast : (∑ b ∈ Finset.range (e + 2), x ^ max (e + 1) b) =
        ((e + 1 : ℕ) : ℝ) * x ^ (e + 1) + x ^ (e + 1) := by
      rw [Finset.sum_range_succ, Nat.max_self]
      congr 1
      have hconst : (∑ b ∈ Finset.range (e + 1), x ^ max (e + 1) b) =
          ∑ _ ∈ Finset.range (e + 1), x ^ (e + 1) := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Nat.max_eq_left (Nat.le_of_lt (Finset.mem_range.mp hb))]
      rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (∑ a ∈ Finset.range (e + 2), ∑ b ∈ Finset.range (e + 2), x ^ max a b)
        = (∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 2), x ^ max a b) +
            ∑ b ∈ Finset.range (e + 2), x ^ max (e + 1) b :=
          Finset.sum_range_succ _ (e + 1)
      _ = ((∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 1), x ^ max a b) +
            ((e + 1 : ℕ) : ℝ) * x ^ (e + 1)) +
            (((e + 1 : ℕ) : ℝ) * x ^ (e + 1) + x ^ (e + 1)) := by
          rw [houter, hlast]
      _ = (∑ m ∈ Finset.range (e + 1), (2 * (m : ℝ) + 1) * x ^ m) +
            (2 * ((e + 1 : ℕ) : ℝ) + 1) * x ^ (e + 1) := by
          rw [ih]; ring
      _ = ∑ m ∈ Finset.range (e + 2), (2 * (m : ℝ) + 1) * x ^ m :=
          (Finset.sum_range_succ _ (e + 1)).symm

private lemma one_sub_sq_mul_sum_odd_mul_pow (e : ℕ) (x : ℝ) :
    (1 - x) ^ 2 * ∑ m ∈ Finset.range (e + 1), (2 * (m : ℝ) + 1) * x ^ m =
      (1 + x) - (2 + (2 * (e : ℝ) + 1) * (1 - x)) * x ^ (e + 1) := by
  induction e with
  | zero =>
    simp
    ring
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Finite double max-exponent bound: for `0 ≤ x < 1` and `e : ℕ`,
`∑_{a = 0}^{e} ∑_{b = 0}^{e} x^{max a b} ≤ (1 + x) / (1 - x)^2`. -/
theorem sum_sum_pow_max_le (e : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑ a ∈ Finset.range (e + 1), ∑ b ∈ Finset.range (e + 1), x ^ max a b) ≤
      (1 + x) / (1 - x) ^ 2 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hrem : 0 ≤ (2 + (2 * (e : ℝ) + 1) * (1 - x)) * x ^ (e + 1) := by positivity
  rw [le_div_iff₀ (sq_pos_of_pos h1x), mul_comm, sum_sum_pow_max_eq,
    one_sub_sq_mul_sum_odd_mul_pow]
  linarith

/-- Product form of `sum_sum_pow_max_le` over an arbitrary finite index set `B`. -/
theorem prod_sum_sum_pow_max_le {β : Type*} (B : Finset β) (e : β → ℕ) {x : β → ℝ}
    (hx0 : ∀ b ∈ B, 0 ≤ x b) (hx1 : ∀ b ∈ B, x b < 1) :
    (∏ b ∈ B, ∑ a ∈ Finset.range (e b + 1), ∑ a' ∈ Finset.range (e b + 1),
      x b ^ max a a') ≤
      ∏ b ∈ B, (1 + x b) / (1 - x b) ^ 2 := by
  refine Finset.prod_le_prod₀ (fun b hb ↦ ?_) (fun b hb ↦ sum_sum_pow_max_le (e b) (hx0 b hb)
    (hx1 b hb))
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun a' _ ↦ pow_nonneg (hx0 b hb) _

/-- Factorization of a single sum over `Fintype.piFinset` into a product of geometric bounds:
`∑_{f ∈ Π_b {0,…,e_b}} ∏_b x_b^{f b} ≤ ∏_b (1 - x_b)⁻¹`. -/
theorem sum_piFinset_prod_pow_le {β : Type*} [Fintype β] [DecidableEq β]
    (e : β → ℕ) {x : β → ℝ} (hx0 : ∀ b, 0 ≤ x b) (hx1 : ∀ b, x b < 1) :
    (∑ f ∈ Fintype.piFinset (fun b ↦ Finset.range (e b + 1)),
      ∏ b : β, x b ^ f b) ≤
      ∏ b : β, (1 - x b)⁻¹ := by
  have hfactor : (∏ b : β, ∑ a ∈ Finset.range (e b + 1), x b ^ a) =
      ∑ f ∈ Fintype.piFinset (fun b ↦ Finset.range (e b + 1)), ∏ b : β, x b ^ f b :=
    Finset.prod_univ_sum (t := fun b ↦ Finset.range (e b + 1)) (f := fun b a ↦ x b ^ a)
  rw [← hfactor]
  exact Finset.prod_le_prod₀ (fun b _ ↦ Finset.sum_nonneg fun a _ ↦ pow_nonneg (hx0 b) _)
    (fun b _ ↦ sum_pow_le (e b) (hx0 b) (hx1 b))

/-- Factorization of a double sum over `Fintype.piFinset` into a product of max-exponent bounds:
`∑_{f₁, f₂ ∈ Π_b {0,…,e_b}} ∏_b x_b^{max (f₁ b) (f₂ b)} ≤ ∏_b (1 + x_b) / (1 - x_b)^2`. -/
theorem sum_piFinset_prod_pow_max_le {β : Type*} [Fintype β] [DecidableEq β]
    (e : β → ℕ) {x : β → ℝ} (hx0 : ∀ b, 0 ≤ x b) (hx1 : ∀ b, x b < 1) :
    (∑ f₁ ∈ Fintype.piFinset (fun b ↦ Finset.range (e b + 1)),
      ∑ f₂ ∈ Fintype.piFinset (fun b ↦ Finset.range (e b + 1)),
        ∏ b : β, x b ^ max (f₁ b) (f₂ b)) ≤
      ∏ b : β, (1 + x b) / (1 - x b) ^ 2 := by
  let t : β → Finset ℕ := fun b ↦ Finset.range (e b + 1)
  have hfactor : (∑ f₁ ∈ Fintype.piFinset t, ∑ f₂ ∈ Fintype.piFinset t,
        ∏ b : β, x b ^ max (f₁ b) (f₂ b)) =
      ∏ b : β, ∑ a ∈ t b, ∑ a' ∈ t b, x b ^ max a a' := by
    have hprod : (∏ b : β, ∑ p ∈ t b ×ˢ t b, x b ^ max p.1 p.2) =
        ∑ h ∈ Fintype.piFinset (fun b ↦ t b ×ˢ t b), ∏ b : β, x b ^ max (h b).1 (h b).2 :=
      Finset.prod_univ_sum (t := fun b ↦ t b ×ˢ t b) (f := fun b p ↦ x b ^ max p.1 p.2)
    have hpair : (∑ f₁ ∈ Fintype.piFinset t, ∑ f₂ ∈ Fintype.piFinset t,
          ∏ b : β, x b ^ max (f₁ b) (f₂ b)) =
        ∑ h ∈ Fintype.piFinset (fun b ↦ t b ×ˢ t b), ∏ b : β, x b ^ max (h b).1 (h b).2 := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ b ↦ (p.1 b, p.2 b)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
        rw [Fintype.mem_piFinset]
        intro b
        exact Finset.mem_product.mpr ⟨hp.1 b, hp.2 b⟩
      · intro p₁ _ p₂ _ heq
        ext b
        · exact congrArg Prod.fst (congrFun heq b)
        · exact congrArg Prod.snd (congrFun heq b)
      · intro h hh
        rw [Fintype.mem_piFinset] at hh
        refine ⟨(fun b ↦ (h b).1, fun b ↦ (h b).2), ?_, ?_⟩
        · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
          exact ⟨fun b ↦ (Finset.mem_product.mp (hh b)).1,
            fun b ↦ (Finset.mem_product.mp (hh b)).2⟩
        · ext b <;> rfl
      · intro p _; rfl
    rw [hpair, ← hprod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_product]
  rw [hfactor]
  exact prod_sum_sum_pow_max_le Finset.univ e (fun b _ ↦ hx0 b) (fun b _ ↦ hx1 b)

end MaxExponentBounds

end BoxCover

end Papers.arxiv_2211_01417
