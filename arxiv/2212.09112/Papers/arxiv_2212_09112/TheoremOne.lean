module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On the Dotsenko-Fateev
   complex twin of the Selberg integral and its extensions", arXiv:2212.09112 (arXiv:2212.09112v1),
   https://arxiv.org/abs/2212.09112, DOI: https://doi.org/10.1007/s11139-023-00804-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09112.Defs

import Papers.arxiv_2212_09112.MainLemma

/-!
# Neretin's Complex Triangular Selberg Integral (Theorem 1)

Formalizes Theorem 1 and the Section 2.3 row-peeling
recurrence of Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
extensions* (`arXiv:2212.09112v1`):

1. **Row-peeling convergence and closed-form recurrences**:
   - `isNeretinTriangleConv_succ_iff`: decomposes `IsNeretinTriangleConv (n + 1) σ τ θ` for
     `1 ≤ n` into upper-triangle convergence `IsNeretinTriangleConv n` and bottom-row Main Lemma
     convergence `IsNeretinMainLemmaConv`.
   - `neretinTriangleRHS_succ`, `neretinTriangleRHS_ofComplex_real_pos`,
     `neretinTriangleRHS_ne_zero`: exact algebraic recurrence, strict positivity at real floor
     weights, and nonvanishing on the convergence domain for `neretinTriangleRHS`.
2. **Sharp Lebesgue integrability and `ENNReal` norm integral**:
   - `lintegral_norm_neretinTriangleIntegrand_eq_rhs`,
     `lintegral_norm_neretinTriangleIntegrand_eq_enorm_rhs`: exact evaluation of
     `∫⁻ Z, ‖neretinTriangleIntegrand n σ τ θ Z‖ₑ` in terms of `neretinTriangleRHS` at diagonal
     floor weights.
   - `integrable_neretinTriangleIntegrand` and `integrable_neretinTriangleIntegrand_iff`: for
     `1 ≤ n`, `neretinTriangleIntegrand n σ τ θ` is Lebesgue integrable on
     `NeretinTriangleSpace n` if and only if `IsNeretinTriangleConv n σ τ θ` holds.
3. **Section 2.3 recurrence and Theorem 1 evaluation**:
   - `neretinTriangleIntegral_succ`: integrating the bottom row `(z_{n,1}, …, z_{n,n})` via
     `neretinMainLemmaIntegral_eq` reduces `neretinTriangleIntegral (n + 1)` to
     `neretinTriangleIntegral n` times the single-row complex Beta/Selberg factor.
   - `neretinTriangleIntegral_eq`, `neretinTriangleIntegral_ne_zero`: proves
     `neretinTriangleIntegral n σ τ θ = neretinTriangleRHS n σ τ θ` (and nonvanishing) across the
     full convergence domain `IsNeretinTriangleConv n σ τ θ`.
4. **Non-vacuity and boundary sharpness witnesses**:
   - Concrete nonzero-spin evaluation `neretinTriangleIntegral_two_spin_witness` at `n = 2`
     evaluating to `-128 * π ^ 3`, instantiated `n = 3` evaluation
     `neretinTriangleIntegral_three_nonzeroSpin_witness`, and boundary non-integrability witnesses
     `not_integrable_neretinTriangleIntegrand_zero_floor_witness` and
     `not_integrable_neretinTriangleIntegrand_row_sum_one_witness`.

## Main declarations

- `Papers.arxiv_2212_09112.isNeretinTriangleConv_succ_iff`
- `Papers.arxiv_2212_09112.neretinTriangleRHS_succ`,
  `Papers.arxiv_2212_09112.neretinTriangleRHS_ofComplex_real_pos`,
  `Papers.arxiv_2212_09112.neretinTriangleRHS_ne_zero`
- `Papers.arxiv_2212_09112.lintegral_norm_neretinTriangleIntegrand_eq_rhs`,
  `Papers.arxiv_2212_09112.lintegral_norm_neretinTriangleIntegrand_eq_enorm_rhs`
- `Papers.arxiv_2212_09112.integrable_neretinTriangleIntegrand`,
  `Papers.arxiv_2212_09112.integrable_neretinTriangleIntegrand_iff`
- `Papers.arxiv_2212_09112.neretinTriangleIntegral_succ`,
  `Papers.arxiv_2212_09112.neretinTriangleIntegral_eq`,
  `Papers.arxiv_2212_09112.neretinTriangleIntegral_ne_zero`
- `Papers.arxiv_2212_09112.neretinTriangleIntegral_two_spin_witness`,
  `Papers.arxiv_2212_09112.neretinTriangleIntegral_three_nonzeroSpin_witness`,
  `Papers.arxiv_2212_09112.not_integrable_neretinTriangleIntegrand_zero_floor_witness`,
  `Papers.arxiv_2212_09112.not_integrable_neretinTriangleIntegrand_row_sum_one_witness`

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v1`: Theorem 1 and
  Section 2.3 (Proof of Theorem 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Real

/-! ### Private combinatorics, indexing, and nondegeneracy helpers -/

private lemma floor_sum {ι : Type*} (s : Finset ι) (α : ι → FieldExponent) :
    (∑ j ∈ s, α j).floor = ∑ j ∈ s, (α j).floor := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, FieldExponent.floor_add, ih]

private lemma ofComplex_floor_sum {ι : Type*} (s : Finset ι) (α : ι → FieldExponent) :
    FieldExponent.ofComplex (((∑ j ∈ s, α j).floor : ℝ) : ℂ) =
      ∑ j ∈ s, FieldExponent.ofComplex ((α j).floor : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, FieldExponent.floor_add, ofReal_add,
      FieldExponent.ofComplex_add, ih]

private lemma prod_neg_one_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (-1 : ℂ) ^ f i) = (-1 : ℂ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (by norm_num)]

private lemma prod_finCongr {M : Type*} [CommMonoid M] {a b : ℕ} (h : a = b) (f : Fin b → M) :
    (∏ p : Fin b, f p) = ∏ α : Fin a, f (Fin.cast h α) := by
  subst h; rfl

private lemma sum_finCongr {A : Type*} [AddCommMonoid A] {a b : ℕ} (h : a = b) (f : Fin b → A) :
    (∑ p : Fin b, f p) = ∑ α : Fin a, f (Fin.cast h α) := by
  subst h; rfl

private lemma forall_finCongr {a b : ℕ} (h : a = b) (P : Fin b → Prop) :
    (∀ p : Fin b, P p) ↔ ∀ α : Fin a, P (Fin.cast h α) := by
  subst h; rfl

private lemma prod_erase_finCongr {M : Type*} [CommMonoid M] {a b : ℕ} (h : a = b)
    (f : Fin b → Fin b → M) :
    (∏ p : Fin b, ∏ q ∈ Finset.univ.erase p, f p q) =
      ∏ α : Fin a, ∏ β ∈ Finset.univ.erase α, f (Fin.cast h α) (Fin.cast h β) := by
  subst h; rfl

private lemma prod_Ioi_finCongr {M : Type*} [CommMonoid M] {a b : ℕ} (h : a = b)
    (f : Fin b → Fin b → M) :
    (∏ p : Fin b, ∏ q ∈ Finset.Ioi p, f p q) =
      ∏ α : Fin a, ∏ β ∈ Finset.Ioi α, f (Fin.cast h α) (Fin.cast h β) := by
  subst h; rfl

private lemma prod_fin_split_last {M : Type*} [CommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → M) :
    (∏ j : Fin n, f j) =
      (∏ j : Fin (n - 1), f ⟨j.1, by have hj := j.isLt; omega⟩) *
        f ⟨n - 1, by omega⟩ := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [← e.prod_comp, Fin.prod_univ_castSucc]
  rfl

private lemma sum_fin_split_last {A : Type*} [AddCommMonoid A] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → A) :
    (∑ j : Fin n, f j) =
      (∑ j : Fin (n - 1), f ⟨j.1, by have hj := j.isLt; omega⟩) +
        f ⟨n - 1, by omega⟩ := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_castSucc]
  rfl

private lemma forall_fin_split_last {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Prop) :
    (∀ j : Fin n, P j) ↔
      (∀ j : Fin (n - 1), P ⟨j.1, by have hj := j.isLt; omega⟩) ∧ P ⟨n - 1, by omega⟩ := by
  refine ⟨fun h ↦ ⟨fun j ↦ h _, h _⟩, fun ⟨h1, h2⟩ ⟨v, hv⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hv) with rfl | hlt
  · exact h2
  · exact h1 ⟨v, hlt⟩

private lemma prod_univ_erase_eq_prod_Ioi {n : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin n → Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i := by
  have huniv : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, f i j := by
    rw [Finset.prod_sigma' Finset.univ Finset.Iio f,
      Finset.prod_sigma' Finset.univ Finset.Ioi (fun i j ↦ f j i)]
    exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun _ hp ↦ by simpa [Finset.mem_sigma] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma] using hq, rfl⟩) (fun _ _ ↦ rfl)
  have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [huniv i, Finset.prod_union (hdisj i)]
  rw [hsplit, hswap, mul_comm]

private noncomputable def triangleBottomRow {n : ℕ} (hn : 1 ≤ n)
    (Z : NeretinTriangleSpace n) : Fin n → ℂ :=
  fun α ↦ Z ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)

private def triangleInitTheta {n : ℕ} (hn : 1 ≤ n)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent)
    (j : Fin (n - 1)) (α : Fin (1 + j.1)) : FieldExponent :=
  θ ⟨j.1, by have hj := j.isLt; omega⟩ α

private def triangleLastTheta {n : ℕ} (hn : 1 ≤ n)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent) (α : Fin n) :
    FieldExponent :=
  θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)

private noncomputable def triangleStepFactor {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1) → FieldExponent)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent) : ℂ :=
  (-1 : ℂ) ^ (∑ α : Fin n, (triangleLastTheta hn θ α).diff) *
    (π : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) *
    ((gammaC (σ (Fin.last n)) * gammaC (τ (Fin.last n)) *
        ∏ α : Fin n, gammaC (triangleLastTheta hn θ α)) /
      gammaC (σ (Fin.last n) + τ (Fin.last n) + ∑ α : Fin n, triangleLastTheta hn θ α))

private noncomputable def triangleStepCoeff {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1) → FieldExponent)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent)
    (Z' : NeretinTriangleSpace n) : ℂ :=
  (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
      fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α)
        (σ ⟨j.1, by have hj := j.isLt; omega⟩ -
          σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - triangleInitTheta hn θ j α) *
      fieldPow (1 - Z' ⟨j.1, by have hj := j.isLt; omega⟩ α)
        (τ ⟨j.1, by have hj := j.isLt; omega⟩ -
          τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - triangleInitTheta hn θ j α)) *
    (∏ α : Fin n,
      fieldPow (triangleBottomRow hn Z' α)
        (σ ⟨n - 1, by omega⟩ - σ (Fin.last n) - triangleLastTheta hn θ α) *
      fieldPow (1 - triangleBottomRow hn Z' α)
        (τ ⟨n - 1, by omega⟩ - τ (Fin.last n) - triangleLastTheta hn θ α)) *
    (∏ j : Fin (n - 1),
      (∏ α : Fin (1 + j.1), ∏ p : Fin (1 + (j.1 + 1)),
        fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z' ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p)
          (triangleInitTheta hn θ j α - FieldExponent.unit)) /
      (∏ α : Fin (1 + j.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z' ⟨j.1, by have hj := j.isLt; omega⟩ β)
          (triangleInitTheta hn θ j α - FieldExponent.unit))) *
    (((-1 : ℂ) ^ (∑ α : Fin n, (triangleLastTheta hn θ α).diff)) ^ (n + 1) /
      ∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
        fieldPow (triangleBottomRow hn Z' α - triangleBottomRow hn Z' β)
          (triangleLastTheta hn θ α - FieldExponent.unit))

private def IsGenericTriangle (n : ℕ) (Z : NeretinTriangleSpace n) : Prop :=
  (∀ (j : Fin (n + 1 - 1)) (α : Fin (1 + j.1)), Z j α ≠ 0) ∧
    (∀ (j : Fin (n + 1 - 1)) (α : Fin (1 + j.1)), Z j α ≠ 1) ∧
    Function.Injective (fun p : (j : Fin (n + 1 - 1)) × Fin (1 + j.1) ↦ Z p.1 p.2)

private lemma isOpen_isGenericTriangle (n : ℕ) :
    IsOpen {Z : NeretinTriangleSpace n | IsGenericTriangle n Z} := by
  have hc : ∀ (j : Fin (n + 1 - 1)) (α : Fin (1 + j.1)),
      Continuous (fun Z : NeretinTriangleSpace n ↦ Z j α) :=
    fun j α ↦ (continuous_apply α).comp (continuous_apply j)
  have h0 : IsOpen {Z : NeretinTriangleSpace n |
      ∀ (j : Fin (n + 1 - 1)) (α : Fin (1 + j.1)), Z j α ≠ 0} := by
    simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun α ↦ isOpen_ne_fun (hc j α) continuous_const
  have h1 : IsOpen {Z : NeretinTriangleSpace n |
      ∀ (j : Fin (n + 1 - 1)) (α : Fin (1 + j.1)), Z j α ≠ 1} := by
    simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun α ↦ isOpen_ne_fun (hc j α) continuous_const
  have hinj : IsOpen {Z : NeretinTriangleSpace n |
      Function.Injective (fun p : (j : Fin (n + 1 - 1)) × Fin (1 + j.1) ↦ Z p.1 p.2)} := by
    have heq : {Z : NeretinTriangleSpace n |
        Function.Injective (fun p : (j : Fin (n + 1 - 1)) × Fin (1 + j.1) ↦ Z p.1 p.2)} =
      ⋂ p : { q : ((j : Fin (n + 1 - 1)) × Fin (1 + j.1)) ×
          ((j : Fin (n + 1 - 1)) × Fin (1 + j.1)) // q.1 ≠ q.2 },
        {Z | Z p.1.1.1 p.1.1.2 ≠ Z p.1.2.1 p.1.2.2} := by
      ext Z
      simp only [Set.mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall]
      exact ⟨fun h a b hab hZ ↦ hab (h hZ), fun h a b hZ ↦ by
        by_contra hab; exact h a b hab hZ⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun p ↦
      isOpen_ne_fun (hc p.1.1.1 p.1.1.2) (hc p.1.2.1 p.1.2.2)
  exact h0.inter (h1.inter hinj)

private lemma ae_isGenericTriangle : ∀ n : ℕ,
    ∀ᵐ Z : NeretinTriangleSpace n, IsGenericTriangle n Z
  | 0 => Eventually.of_forall fun _ ↦
      ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun p ↦ Fin.elim0 p.1⟩
  | n + 1 => by
    let S : Set (NeretinTriangleSpace n × (Fin (n + 1) → ℂ)) :=
      (fun q : NeretinTriangleSpace n × (Fin (n + 1) → ℂ) ↦
        (neretinTriangleSuccEquiv n).symm q.swap) ⁻¹'
        {Z : NeretinTriangleSpace (n + 1) | IsGenericTriangle (n + 1) Z}
    have hS_meas : MeasurableSet S :=
      (isOpen_isGenericTriangle (n + 1)).measurableSet.preimage
        ((neretinTriangleSuccEquiv n).symm.measurable.comp measurable_swap)
    have hae_swap : ∀ᵐ q : NeretinTriangleSpace n × (Fin (n + 1) → ℂ) ∂(volume.prod volume),
        q ∈ S := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem hS_meas]
      filter_upwards [ae_isGenericTriangle n] with Z' hZ'
      have hae_avoid : ∀ᵐ u : Fin (n + 1) → ℂ,
          ∀ (p : Fin (n + 1)) (j : Fin n) (α : Fin (1 + j.1)), u p ≠ Z' j α := by
        rw [volume_pi]
        exact ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun α ↦
          Measure.ae_eval_ne (fun _ : Fin (n + 1) ↦ (volume : Measure ℂ)) p (Z' j α)
      filter_upwards [ae_injective_ne_zero_ne_one (n + 1), hae_avoid] with u
        ⟨hu_inj, hu0, hu1⟩ huv
      change IsGenericTriangle (n + 1) ((neretinTriangleSuccEquiv n).symm (u, Z'))
      refine ⟨?_, ?_, ?_⟩
      · intro j α; revert α; refine Fin.lastCases (fun α ↦ ?_) (fun i α ↦ ?_) j
        · rw [neretinTriangleSuccEquiv_symm_apply_last]; exact hu0 _
        · rw [neretinTriangleSuccEquiv_symm_apply_castSucc]; exact hZ'.1 i α
      · intro j α; revert α; refine Fin.lastCases (fun α ↦ ?_) (fun i α ↦ ?_) j
        · rw [neretinTriangleSuccEquiv_symm_apply_last]; exact hu1 _
        · rw [neretinTriangleSuccEquiv_symm_apply_castSucc]; exact hZ'.2.1 i α
      · rintro ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ heq
        dsimp only at heq
        revert α₁; refine Fin.lastCases (fun α₁ ↦ ?_) (fun i₁ α₁ ↦ ?_) j₁ <;>
          (revert α₂; refine Fin.lastCases (fun α₂ heq ↦ ?_) (fun i₂ α₂ heq ↦ ?_) j₂)
        · rw [neretinTriangleSuccEquiv_symm_apply_last,
            neretinTriangleSuccEquiv_symm_apply_last] at heq
          have hc := hu_inj heq
          have hα : α₁ = α₂ := by
            simpa using congrArg (Fin.cast (Nat.add_comm n 1)) hc
          subst hα; rfl
        · rw [neretinTriangleSuccEquiv_symm_apply_last,
            neretinTriangleSuccEquiv_symm_apply_castSucc] at heq
          exact False.elim (huv _ i₂ α₂ heq)
        · rw [neretinTriangleSuccEquiv_symm_apply_castSucc,
            neretinTriangleSuccEquiv_symm_apply_last] at heq
          exact False.elim (huv _ i₁ α₁ heq.symm)
        · rw [neretinTriangleSuccEquiv_symm_apply_castSucc,
            neretinTriangleSuccEquiv_symm_apply_castSucc] at heq
          have hpair := @hZ'.2.2 ⟨i₁, α₁⟩ ⟨i₂, α₂⟩ heq
          cases hpair; rfl
    have hmp : MeasurePreserving
        (fun q : NeretinTriangleSpace n × (Fin (n + 1) → ℂ) ↦
          (neretinTriangleSuccEquiv n).symm q.swap)
        (volume.prod volume) volume := by
      have hswap : MeasurePreserving Prod.swap
          ((volume : Measure (NeretinTriangleSpace n)).prod (volume : Measure (Fin (n + 1) → ℂ)))
          ((volume : Measure (Fin (n + 1) → ℂ)).prod
            (volume : Measure (NeretinTriangleSpace n))) :=
        ⟨measurable_swap, Measure.prod_swap⟩
      have hsymm : MeasurePreserving (neretinTriangleSuccEquiv n).symm
          ((volume : Measure (Fin (n + 1) → ℂ)).prod (volume : Measure (NeretinTriangleSpace n)))
          volume := by
        rw [← Measure.volume_eq_prod]
        exact (volume_preserving_neretinTriangleSuccEquiv n).symm
      exact hsymm.comp hswap
    rw [ae_iff, ← hmp.map_eq]
    change (Measure.map (fun q ↦ (neretinTriangleSuccEquiv n).symm q.swap)
      (volume.prod volume)) {Z | IsGenericTriangle (n + 1) Z}ᶜ = 0
    rw [Measure.map_apply hmp.measurable (isOpen_isGenericTriangle (n + 1)).measurableSet.compl]
    exact ae_iff.mp hae_swap

private lemma volume_neretinTriangleSpace_univ_ne_zero (n : ℕ) :
    volume (univ : Set (NeretinTriangleSpace n)) ≠ 0 :=
  (isOpen_univ.measure_pos volume ⟨0, mem_univ 0⟩).ne'

private lemma IsGenericTriangle.bottomRow_generic {n : ℕ} (hn : 1 ≤ n)
    {Z : NeretinTriangleSpace n} (hZ : IsGenericTriangle n Z) :
    Function.Injective (triangleBottomRow hn Z) ∧
      (∀ α : Fin n, triangleBottomRow hn Z α ≠ 0) ∧
      (∀ α : Fin n, triangleBottomRow hn Z α ≠ 1) := by
  refine ⟨fun α β hab ↦ ?_, fun α ↦ hZ.1 _ _, fun α ↦ hZ.2.1 _ _⟩
  have hpair := @hZ.2.2 ⟨⟨n - 1, by omega⟩, Fin.cast (by dsimp; omega) α⟩
    ⟨⟨n - 1, by omega⟩, Fin.cast (by dsimp; omega) β⟩ hab
  injection hpair with _ hα
  exact Fin.ext (by simpa using congrArg Fin.val hα)

private lemma IsGenericTriangle.triangleStepCoeff_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {Z' : NeretinTriangleSpace n} (hZ' : IsGenericTriangle n Z')
    (σ τ : Fin (n + 1) → FieldExponent)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent) :
    triangleStepCoeff hn σ τ θ Z' ≠ 0 := by
  obtain ⟨hz_inj, hz0, hz1⟩ := hZ'.bottomRow_generic hn
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun α _ ↦
      mul_ne_zero (fieldPow_ne_zero (hZ'.1 _ _) _)
        (fieldPow_ne_zero (sub_ne_zero.mpr (hZ'.2.1 _ _).symm) _)
  · refine Finset.prod_ne_zero_iff.mpr fun α _ ↦
      mul_ne_zero (fieldPow_ne_zero (hz0 α) _)
        (fieldPow_ne_zero (sub_ne_zero.mpr (hz1 α).symm) _)
  · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun α _ ↦ Finset.prod_ne_zero_iff.mpr fun p _ ↦
        fieldPow_ne_zero (sub_ne_zero.mpr fun heq ↦ ?_) _)
      (Finset.prod_ne_zero_iff.mpr fun α _ ↦ Finset.prod_ne_zero_iff.mpr fun β hβ ↦
        fieldPow_ne_zero (sub_ne_zero.mpr fun heq ↦ ?_) _)
    · have hpair := @hZ'.2.2 ⟨⟨j.1, by have hj := j.isLt; omega⟩, α⟩
        ⟨⟨j.1 + 1, by have hj := j.isLt; omega⟩, p⟩ heq
      have hfst : j.1 = j.1 + 1 := congrArg (fun q ↦ q.1.1) hpair
      omega
    · have hpair := @hZ'.2.2 ⟨⟨j.1, by have hj := j.isLt; omega⟩, α⟩
        ⟨⟨j.1, by have hj := j.isLt; omega⟩, β⟩ heq
      injection hpair with _ hα
      exact (Finset.ne_of_mem_erase hβ) hα.symm
  · refine div_ne_zero (pow_ne_zero _ (zpow_ne_zero _ (by norm_num)))
      (Finset.prod_ne_zero_iff.mpr fun α _ ↦ Finset.prod_ne_zero_iff.mpr fun β hβ ↦
        fieldPow_ne_zero
          (sub_ne_zero.mpr fun heq ↦ (Finset.ne_of_mem_erase hβ) (hz_inj heq).symm) _)

/-! ### Row-peeling algebraic factorization -/

private lemma neretinTriangleIntegrand_succ_symm {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1) → FieldExponent)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent)
    (u : Fin (n + 1) → ℂ) (Z' : NeretinTriangleSpace n) :
    neretinTriangleIntegrand (n + 1) σ τ θ ((neretinTriangleSuccEquiv n).symm (u, Z')) =
      triangleStepCoeff hn σ τ θ Z' *
        neretinMainLemmaIntegrand (triangleBottomRow hn Z') (σ (Fin.last n)) (τ (Fin.last n))
          (triangleLastTheta hn θ) u := by
  let Z := (neretinTriangleSuccEquiv n).symm (u, Z')
  change neretinTriangleIntegrand (n + 1) σ τ θ Z = _
  have hcast : ∀ j : Fin n, Z ⟨j.1, by have hj := j.isLt; omega⟩ = Z' j := by
    rintro ⟨v, hv⟩
    exact neretinTriangleSuccEquiv_symm_apply_castSucc n u Z' ⟨v, hv⟩
  have hlast_idx : ∀ (idx : Fin (n + 1)) (hidx : idx.1 = n) (q : Fin (1 + idx.1)),
      Z idx q = u (Fin.cast (by omega) q) := by
    intro idx hidx q
    have hidx_eq : idx = Fin.last n := Fin.ext hidx
    subst hidx_eq
    exact neretinTriangleSuccEquiv_symm_apply_last n u Z' q
  rw [neretinTriangleIntegrand_def (by omega), neretinMainLemmaIntegrand_def, triangleStepCoeff]
  have hF1 :
      (∏ j : Fin n, ∏ α : Fin (1 + j.1),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (σ ⟨j.1, by have hj := j.isLt; omega⟩ -
            σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α) *
        fieldPow (1 - Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (τ ⟨j.1, by have hj := j.isLt; omega⟩ -
            τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α)) =
      (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
        fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (σ ⟨j.1, by have hj := j.isLt; omega⟩ -
            σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - triangleInitTheta hn θ j α) *
        fieldPow (1 - Z' ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (τ ⟨j.1, by have hj := j.isLt; omega⟩ -
            τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - triangleInitTheta hn θ j α)) *
      (∏ α : Fin n,
        fieldPow (triangleBottomRow hn Z' α)
          (σ ⟨n - 1, by omega⟩ - σ (Fin.last n) - triangleLastTheta hn θ α) *
        fieldPow (1 - triangleBottomRow hn Z' α)
          (τ ⟨n - 1, by omega⟩ - τ (Fin.last n) - triangleLastTheta hn θ α)) := by
    rw [prod_fin_split_last hn]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun α _ ↦ ?_
      rw [congrFun (hcast ⟨j.1, by have hj := j.isLt; omega⟩) α]; rfl
    · rw [prod_finCongr (show n = 1 + (⟨n - 1, by omega⟩ : Fin n).1 by dsimp; omega)]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      have hZ_last := congrFun (hcast ⟨n - 1, by omega⟩) (Fin.cast (by dsimp; omega) α)
      have hidx_last : (⟨(⟨n - 1, by omega⟩ : Fin n).1 + 1, by omega⟩ : Fin (n + 1)) =
          Fin.last n := Fin.ext (by dsimp; omega)
      rw [hZ_last, hidx_last]; rfl
  have hF2 :
      (∏ p : Fin (1 + (n + 1 - 1)),
        fieldPow (Z ⟨n + 1 - 1, by omega⟩ p) (σ ⟨n + 1 - 1, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨n + 1 - 1, by omega⟩ p)
            (τ ⟨n + 1 - 1, by omega⟩ - FieldExponent.unit)) =
      ∏ p : Fin (n + 1),
        fieldPow (u p) (σ (Fin.last n) - FieldExponent.unit) *
          fieldPow (1 - u p) (τ (Fin.last n) - FieldExponent.unit) := by
    rw [prod_finCongr (show n + 1 = 1 + (n + 1 - 1) by omega)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [hlast_idx _ rfl]; simp [Fin.cast_cast, Fin.last]
  have hF3 :
      (∏ j : Fin n,
        (∏ α : Fin (1 + j.1), ∏ p : Fin (1 + (j.1 + 1)),
          fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
            Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) (θ j α - FieldExponent.unit)) /
        (∏ α : Fin (1 + j.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
            Z ⟨j.1, by have hj := j.isLt; omega⟩ β) (θ j α - FieldExponent.unit))) =
      (∏ j : Fin (n - 1),
        (∏ α : Fin (1 + j.1), ∏ p : Fin (1 + (j.1 + 1)),
          fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α -
            Z' ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p)
            (triangleInitTheta hn θ j α - FieldExponent.unit)) /
        (∏ α : Fin (1 + j.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α -
            Z' ⟨j.1, by have hj := j.isLt; omega⟩ β)
            (triangleInitTheta hn θ j α - FieldExponent.unit))) *
      ((((-1 : ℂ) ^ (∑ α : Fin n, (triangleLastTheta hn θ α).diff)) ^ (n + 1) *
          ∏ α : Fin n, ∏ p : Fin (n + 1),
            fieldPow (u p - triangleBottomRow hn Z' α)
              (triangleLastTheta hn θ α - FieldExponent.unit)) /
        ∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
          fieldPow (triangleBottomRow hn Z' α - triangleBottomRow hn Z' β)
            (triangleLastTheta hn θ α - FieldExponent.unit)) := by
    rw [prod_fin_split_last hn]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      · refine Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
        rw [congrFun (hcast ⟨j.1, by have hj := j.isLt; omega⟩) α,
          congrFun (hcast ⟨j.1 + 1, by have hj := j.isLt; omega⟩) p]; rfl
      · refine Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦ ?_
        rw [congrFun (hcast ⟨j.1, by have hj := j.isLt; omega⟩) α,
          congrFun (hcast ⟨j.1, by have hj := j.isLt; omega⟩) β]; rfl
    · congr 1
      · rw [prod_finCongr (show n = 1 + (⟨n - 1, by omega⟩ : Fin n).1 by dsimp; omega)]
        have hnum : ∀ α : Fin n,
            (∏ p : Fin (1 + ((⟨n - 1, by omega⟩ : Fin n).1 + 1)),
              fieldPow (Z ⟨(⟨n - 1, by omega⟩ : Fin n).1, by omega⟩
                  (Fin.cast (by dsimp; omega) α) -
                Z ⟨(⟨n - 1, by omega⟩ : Fin n).1 + 1, by omega⟩ p)
                (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α) - FieldExponent.unit)) =
            ((-1 : ℂ) ^ (triangleLastTheta hn θ α).diff) ^ (n + 1) *
              ∏ p : Fin (n + 1),
                fieldPow (u p - triangleBottomRow hn Z' α)
                  (triangleLastTheta hn θ α - FieldExponent.unit) := fun α ↦ by
          rw [prod_finCongr
            (show n + 1 = 1 + ((⟨n - 1, by omega⟩ : Fin n).1 + 1) by dsimp; omega)]
          have hterms : ∀ p : Fin (n + 1),
              fieldPow (Z ⟨(⟨n - 1, by omega⟩ : Fin n).1, by omega⟩
                  (Fin.cast (by dsimp; omega) α) -
                Z ⟨(⟨n - 1, by omega⟩ : Fin n).1 + 1, by omega⟩ (Fin.cast (by dsimp; omega) p))
                (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α) - FieldExponent.unit) =
              (-1 : ℂ) ^ (triangleLastTheta hn θ α).diff *
                fieldPow (u p - triangleBottomRow hn Z' α)
                  (triangleLastTheta hn θ α - FieldExponent.unit) := fun p ↦ by
            have hZ1 := congrFun (hcast ⟨n - 1, by omega⟩) (Fin.cast (by dsimp; omega) α)
            have hZ2 : Z ⟨(⟨n - 1, by omega⟩ : Fin n).1 + 1, by omega⟩
                (Fin.cast (by dsimp; omega) p) = u p := by
              rw [hlast_idx _ (by dsimp; omega)]; simp [Fin.cast_cast]
            rw [hZ1, hZ2]
            change fieldPow (triangleBottomRow hn Z' α - u p)
                (triangleLastTheta hn θ α - FieldExponent.unit) = _
            rw [← neg_sub (u p) (triangleBottomRow hn Z' α), fieldPow_neg_left,
              FieldExponent.sub_diff, FieldExponent.unit_diff, sub_zero]
          rw [Finset.prod_congr rfl fun p _ ↦ hterms p, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_congr rfl fun α _ ↦ hnum α, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_pow, prod_neg_one_zpow]
      · rw [prod_erase_finCongr (show n = 1 + (⟨n - 1, by omega⟩ : Fin n).1 by dsimp; omega)]
        refine Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦ ?_
        rw [congrFun (hcast ⟨n - 1, by omega⟩) (Fin.cast (by dsimp; omega) α),
          congrFun (hcast ⟨n - 1, by omega⟩) (Fin.cast (by dsimp; omega) β)]; rfl
  have hF4 :
      (∏ p : Fin (1 + (n + 1 - 1)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z ⟨n + 1 - 1, by omega⟩ p - Z ⟨n + 1 - 1, by omega⟩ q) FieldExponent.unit) =
      ∏ p : Fin (n + 1), ∏ q ∈ Finset.Ioi p,
        fieldPow (u p - u q) FieldExponent.unit := by
    rw [prod_Ioi_finCongr (show n + 1 = 1 + (n + 1 - 1) by omega)]
    refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
    rw [hlast_idx _ rfl, hlast_idx _ rfl]; simp [Fin.cast_cast]
  change ((∏ j : Fin n, _) * _ * (∏ j : Fin n, _) * _) = _
  rw [hF1, hF2, hF3, hF4]
  ring

private lemma triangleStepCoeff_mul_neretinMainLemmaRHS {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1) → FieldExponent)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent)
    (Z' : NeretinTriangleSpace n) :
    triangleStepCoeff hn σ τ θ Z' *
        neretinMainLemmaRHS (triangleBottomRow hn Z') (σ (Fin.last n)) (τ (Fin.last n))
          (triangleLastTheta hn θ) =
      neretinTriangleIntegrand n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
        (triangleInitTheta hn θ) Z' * triangleStepFactor hn σ τ θ := by
  let z := triangleBottomRow hn Z'
  let θL := triangleLastTheta hn θ
  let S : ℂ := (-1 : ℂ) ^ (∑ α : Fin n, (θL α).diff)
  have hS_sq : S ^ 2 = 1 := by
    dsimp only [S]
    rw [sq, ← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow]
  have hS_pow : S ^ (n + 1) = S ^ (n - 1) := by
    rw [show n + 1 = (n - 1) + 2 by omega, pow_add, hS_sq, mul_one]
  have hS_ne : S ^ (n - 1) ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ (by norm_num))
  have hz_comb :
      (∏ α : Fin n,
        fieldPow (z α) (σ ⟨n - 1, by omega⟩ - σ (Fin.last n) - θL α) *
          fieldPow (1 - z α) (τ ⟨n - 1, by omega⟩ - τ (Fin.last n) - θL α)) *
      (∏ α : Fin n,
        fieldPow (z α) (σ (Fin.last n) + θL α - FieldExponent.unit) *
          fieldPow (1 - z α) (τ (Fin.last n) + θL α - FieldExponent.unit)) =
      ∏ p : Fin (1 + (n - 1)),
        fieldPow (Z' ⟨n - 1, by omega⟩ p)
          ((σ ∘ Fin.castSucc) ⟨n - 1, by omega⟩ - FieldExponent.unit) *
        fieldPow (1 - Z' ⟨n - 1, by omega⟩ p)
          ((τ ∘ Fin.castSucc) ⟨n - 1, by omega⟩ - FieldExponent.unit) := by
    rw [← Finset.prod_mul_distrib, prod_finCongr (show n = 1 + (n - 1) by omega)]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    have hexp1 : (σ ⟨n - 1, by omega⟩ - σ (Fin.last n) - θL α) +
        (σ (Fin.last n) + θL α - FieldExponent.unit) =
        (σ ∘ Fin.castSucc) ⟨n - 1, by omega⟩ - FieldExponent.unit := by
      change (σ ⟨n - 1, _⟩ - σ (Fin.last n) - θL α) + _ = σ ⟨n - 1, _⟩ - FieldExponent.unit
      abel
    have hexp2 : (τ ⟨n - 1, by omega⟩ - τ (Fin.last n) - θL α) +
        (τ (Fin.last n) + θL α - FieldExponent.unit) =
        (τ ∘ Fin.castSucc) ⟨n - 1, by omega⟩ - FieldExponent.unit := by
      change (τ ⟨n - 1, _⟩ - τ (Fin.last n) - θL α) + _ = τ ⟨n - 1, _⟩ - FieldExponent.unit
      abel
    calc (fieldPow (z α) (σ ⟨n - 1, by omega⟩ - σ (Fin.last n) - θL α) *
            fieldPow (1 - z α) (τ ⟨n - 1, by omega⟩ - τ (Fin.last n) - θL α)) *
          (fieldPow (z α) (σ (Fin.last n) + θL α - FieldExponent.unit) *
            fieldPow (1 - z α) (τ (Fin.last n) + θL α - FieldExponent.unit))
        = (fieldPow (z α) (σ ⟨n - 1, by omega⟩ - σ (Fin.last n) - θL α) *
            fieldPow (z α) (σ (Fin.last n) + θL α - FieldExponent.unit)) *
          (fieldPow (1 - z α) (τ ⟨n - 1, by omega⟩ - τ (Fin.last n) - θL α) *
            fieldPow (1 - z α) (τ (Fin.last n) + θL α - FieldExponent.unit)) := by ring
      _ = fieldPow (z α) ((σ ∘ Fin.castSucc) ⟨n - 1, by omega⟩ - FieldExponent.unit) *
            fieldPow (1 - z α) ((τ ∘ Fin.castSucc) ⟨n - 1, by omega⟩ - FieldExponent.unit) := by
          rw [← fieldPow_add, ← fieldPow_add, hexp1, hexp2]
      _ = _ := rfl
  have hden_flip :
      (∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
        fieldPow (z α - z β) (θL α - FieldExponent.unit)) =
      S ^ (n - 1) * ∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
        fieldPow (z β - z α) (θL α - FieldExponent.unit) := by
    have hinner : ∀ α : Fin n,
        (∏ β ∈ Finset.univ.erase α, fieldPow (z α - z β) (θL α - FieldExponent.unit)) =
        ((-1 : ℂ) ^ (θL α).diff) ^ (n - 1) *
          ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θL α - FieldExponent.unit) :=
      fun α ↦ by
      have hterm : ∀ β ∈ Finset.univ.erase α,
          fieldPow (z α - z β) (θL α - FieldExponent.unit) =
            (-1 : ℂ) ^ (θL α).diff * fieldPow (z β - z α) (θL α - FieldExponent.unit) :=
        fun β _ ↦ by
        rw [← neg_sub (z β) (z α), fieldPow_neg_left, FieldExponent.sub_diff,
          FieldExponent.unit_diff, sub_zero]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_congr rfl fun α _ ↦ hinner α, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_pow, prod_neg_one_zpow]
  have hoff_comb :
      (S ^ (n + 1) / ∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z α - z β) (θL α - FieldExponent.unit)) *
        (∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z β - z α) (θL α - FieldExponent.half)) =
      ∏ p : Fin (1 + (n - 1)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z' ⟨n - 1, by omega⟩ p - Z' ⟨n - 1, by omega⟩ q) FieldExponent.unit := by
    rw [hden_flip, hS_pow, div_mul_eq_mul_div, mul_div_mul_left _ _ hS_ne,
      ← Finset.prod_div_distrib]
    have hhalf_sub : ∀ α : Fin n,
        (θL α - FieldExponent.half) - (θL α - FieldExponent.unit) = FieldExponent.half :=
      fun α ↦ by
      rw [← FieldExponent.half_add_half]; abel
    have hquot :
        (∏ α : Fin n,
            (∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θL α - FieldExponent.half)) /
            ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θL α - FieldExponent.unit)) =
          ∏ α : Fin n, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) FieldExponent.half := by
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun β _ ↦ ?_
      rw [← fieldPow_sub, hhalf_sub α]
    rw [hquot, prod_univ_erase_eq_prod_Ioi (fun α β ↦ fieldPow (z β - z α) FieldExponent.half)]
    have hsymm : ∀ α β : Fin n,
        fieldPow (z β - z α) FieldExponent.half = fieldPow (z α - z β) FieldExponent.half :=
      fun α β ↦ by
      rw [← neg_sub (z α) (z β), fieldPow_neg_left, FieldExponent.half_diff, zpow_zero, one_mul]
    have hleft :
        (∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.half) =
          ∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) FieldExponent.half :=
      Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦ hsymm α β
    rw [hleft, ← Finset.prod_mul_distrib, prod_Ioi_finCongr (show n = 1 + (n - 1) by omega)]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    rw [← fieldPow_add, FieldExponent.half_add_half]; rfl
  rw [triangleStepCoeff, neretinMainLemmaRHS_def, neretinTriangleIntegrand_def hn,
    triangleStepFactor, ← hz_comb, ← hoff_comb]
  dsimp only [z, θL, S, Function.comp_apply, Fin.castSucc_mk]
  ring

private lemma norm_triangleStepCoeff_eq_ofComplex {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1) → FieldExponent)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent)
    (Z' : NeretinTriangleSpace n) :
    (‖triangleStepCoeff hn σ τ θ Z'‖ : ℂ) =
      triangleStepCoeff hn (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor) Z' := by
  have hsub_unit : ∀ e : FieldExponent,
      FieldExponent.ofComplex (e - FieldExponent.unit).floor =
        FieldExponent.ofComplex e.floor - FieldExponent.unit := fun e ↦ by
    rw [FieldExponent.floor_sub, FieldExponent.floor_unit, FieldExponent.unit_def,
      ← FieldExponent.ofComplex_sub, ofReal_sub, ofReal_one]
  have hsub_sub : ∀ a b c : FieldExponent,
      FieldExponent.ofComplex (a - b - c).floor =
        FieldExponent.ofComplex a.floor - FieldExponent.ofComplex b.floor -
          FieldExponent.ofComplex c.floor := fun a b c ↦ by
    rw [FieldExponent.floor_sub, FieldExponent.floor_sub, ofReal_sub, ofReal_sub,
      FieldExponent.ofComplex_sub, FieldExponent.ofComplex_sub]
  rw [triangleStepCoeff, triangleStepCoeff]
  simp only [norm_mul, norm_div, norm_prod, norm_pow, norm_zpow, norm_neg, norm_one, one_zpow,
    one_pow, ofReal_mul, ofReal_div, ofReal_prod, ofReal_one, norm_fieldPow_eq_fieldPow_ofComplex,
    hsub_unit, hsub_sub, triangleInitTheta, triangleLastTheta, FieldExponent.ofComplex_diff,
    Finset.sum_const_zero, zpow_zero]

/-! ### 1. Convergence decomposition and closed-form RHS recurrences -/

/-- Decomposition of `IsNeretinTriangleConv (n + 1) σ τ θ` for `1 ≤ n` into upper-triangle
convergence on `NeretinTriangleSpace n` and bottom-row Main Lemma convergence. -/
theorem isNeretinTriangleConv_succ_iff {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1) → FieldExponent)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent) :
    IsNeretinTriangleConv (n + 1) σ τ θ ↔
      IsNeretinTriangleConv n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
        (fun j α ↦ θ ⟨j.1, by have hj := j.isLt; omega⟩ α) ∧
      IsNeretinMainLemmaConv (σ (Fin.last n)) (τ (Fin.last n))
        (fun α : Fin n ↦ θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)) := by
  rw [isNeretinTriangleConv_iff, isNeretinTriangleConv_iff, isNeretinMainLemmaConv_iff]
  have hσ_iff : (∀ j : Fin (n + 1), 0 < (σ j).floor) ↔
      (∀ j : Fin n, 0 < (σ j.castSucc).floor) ∧ 0 < (σ (Fin.last n)).floor :=
    Fin.forall_fin_succ'
  have hτ_iff : (∀ j : Fin (n + 1), 0 < (τ j).floor) ↔
      (∀ j : Fin n, 0 < (τ j.castSucc).floor) ∧ 0 < (τ (Fin.last n)).floor :=
    Fin.forall_fin_succ'
  have hθ_iff : (∀ (j : Fin n) (α : Fin (1 + j.1)), 0 < (θ j α).floor) ↔
      (∀ (j : Fin (n - 1)) (α : Fin (1 + j.1)),
        0 < (θ ⟨j.1, by have hj := j.isLt; omega⟩ α).floor) ∧
      (∀ α : Fin n, 0 < (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)).floor) := by
    rw [forall_fin_split_last hn]
    exact and_congr_right' (forall_finCongr (by dsimp; omega) _)
  have hrow_iff :
      (∀ j : Fin (n + 1), (σ j + τ j + (if hj : j.1 = 0 then 0 else
        ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)).floor < 1) ↔
      (∀ j : Fin n, (σ j.castSucc + τ j.castSucc + (if hj : j.1 = 0 then 0 else
        ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)).floor < 1) ∧
      (σ (Fin.last n) + τ (Fin.last n) +
        ∑ α : Fin n, θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)).floor < 1 := by
    rw [Fin.forall_fin_succ']
    refine and_congr Iff.rfl ?_
    have hn0 : (Fin.last n).1 ≠ 0 := by simp; omega
    rw [dite_eq_right hn0]
    have hsum_eq :
        (∑ α : Fin (1 + ((Fin.last n).1 - 1)),
          θ ⟨(Fin.last n).1 - 1, by omega⟩ α) =
        ∑ α : Fin n, θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α) :=
      sum_finCongr (by simp; omega) _
    rw [hsum_eq]
  change (1 ≤ n + 1 ∧ (∀ j : Fin (n + 1), 0 < (σ j).floor) ∧
      (∀ j : Fin (n + 1), 0 < (τ j).floor) ∧
      (∀ (j : Fin n) (α : Fin (1 + j.1)), 0 < (θ j α).floor) ∧ _) ↔ _
  rw [hσ_iff, hτ_iff, hθ_iff, hrow_iff]
  dsimp only [Function.comp_apply]
  exact ⟨fun ⟨_, ⟨hσ1, hσ2⟩, ⟨hτ1, hτ2⟩, ⟨hθ1, hθ2⟩, ⟨hr1, hr2⟩⟩ ↦
      ⟨⟨hn, hσ1, hτ1, hθ1, hr1⟩, ⟨hσ2, hτ2, hθ2, hr2⟩⟩,
    fun ⟨⟨_, hσ1, hτ1, hθ1, hr1⟩, ⟨hσ2, hτ2, hθ2, hr2⟩⟩ ↦
      ⟨by omega, ⟨hσ1, hσ2⟩, ⟨hτ1, hτ2⟩, ⟨hθ1, hθ2⟩, ⟨hr1, hr2⟩⟩⟩

/-- Algebraic recurrence for `neretinTriangleRHS` at `n + 1` (`1 ≤ n`), peeling off the
bottom-row complex Selberg factor of Section 2.3. -/
theorem neretinTriangleRHS_succ {n : ℕ} (hn : 1 ≤ n) (σ τ : Fin (n + 1) → FieldExponent)
    (θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent) :
    neretinTriangleRHS (n + 1) σ τ θ =
      neretinTriangleRHS n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
        (fun j α ↦ θ ⟨j.1, by have hj := j.isLt; omega⟩ α) *
      ((-1 : ℂ) ^ (∑ α : Fin n,
          (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)).diff) *
        (π : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) *
        ((gammaC (σ (Fin.last n)) * gammaC (τ (Fin.last n)) *
            ∏ α : Fin n, gammaC (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α))) /
          gammaC (σ (Fin.last n) + τ (Fin.last n) +
            ∑ α : Fin n, θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)))) := by
  rw [neretinTriangleRHS_def (by omega), neretinTriangleRHS_def hn]
  have hdiff :
      (∑ j : Fin n, ∑ α : Fin (1 + j.1), (θ j α).diff) =
        (∑ j : Fin (n - 1), ∑ α : Fin (1 + j.1),
          (θ ⟨j.1, by have hj := j.isLt; omega⟩ α).diff) +
        ∑ α : Fin n, (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)).diff := by
    rw [sum_fin_split_last hn,
      sum_finCongr (show n = 1 + (⟨n - 1, by omega⟩ : Fin n).1 by dsimp; omega)]
  have htri : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    have heq : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  have hfac : (∏ j ∈ Finset.Icc 1 (n + 1), (j.factorial : ℂ)) =
      (∏ j ∈ Finset.Icc 1 n, (j.factorial : ℂ)) * ((n + 1).factorial : ℂ) := by
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
  have hθ_prod :
      (∏ j : Fin n, ∏ α : Fin (1 + j.1), gammaC (θ j α)) =
        (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
          gammaC (θ ⟨j.1, by have hj := j.isLt; omega⟩ α)) *
        ∏ α : Fin n, gammaC (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)) := by
    rw [prod_fin_split_last hn,
      prod_finCongr (show n = 1 + (⟨n - 1, by omega⟩ : Fin n).1 by dsimp; omega)]
  have hγ_prod :
      (∏ j : Fin (n + 1), gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
        if hj : j.1 = 0 then 0
        else ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)) =
      (∏ j : Fin n, gammaC (σ j.castSucc) * gammaC (τ j.castSucc) /
        gammaC (σ j.castSucc + τ j.castSucc +
          if hj : j.1 = 0 then 0
          else ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)) *
      (gammaC (σ (Fin.last n)) * gammaC (τ (Fin.last n)) /
        gammaC (σ (Fin.last n) + τ (Fin.last n) +
          ∑ α : Fin n, θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α))) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    have hn0 : (Fin.last n).1 ≠ 0 := by simp; omega
    rw [dite_eq_right hn0]
    have hsum_eq :
        (∑ α : Fin (1 + ((Fin.last n).1 - 1)),
          θ ⟨(Fin.last n).1 - 1, by omega⟩ α) =
        ∑ α : Fin n, θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α) :=
      sum_finCongr (by simp; omega) _
    rw [hsum_eq]
  change (-1 : ℂ) ^ (∑ j : Fin n, ∑ α : Fin (1 + j.1), (θ j α).diff) * _ * _ *
      (∏ j : Fin n, ∏ α : Fin (1 + j.1), gammaC (θ j α)) * _ = _
  rw [hdiff, zpow_add₀ (by norm_num), htri, pow_add, hfac, hθ_prod, hγ_prod]
  simp only [Function.comp_apply]
  ring

private lemma conv_floors_lt_one {n : ℕ} {σ τ : Fin n → FieldExponent}
    {θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv n σ τ θ) :
    (∀ j : Fin n, (σ j).floor < 1) ∧ (∀ j : Fin n, (τ j).floor < 1) ∧
      (∀ (j : Fin (n - 1)) (α : Fin (1 + j.1)), (θ j α).floor < 1) := by
  obtain ⟨_, hσ, hτ, hθ, hrow⟩ := hconv
  have hsum_nonneg : ∀ j : Fin n, 0 ≤ (if hj : j.1 = 0 then (0 : FieldExponent) else
      ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α).floor :=
    fun j ↦ by
    split_ifs with hj
    · simp
    · rw [floor_sum]
      exact Finset.sum_nonneg fun α _ ↦ (hθ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α).le
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j α ↦ ?_⟩
  · have hr := hrow j
    rw [FieldExponent.floor_add, FieldExponent.floor_add] at hr
    linarith [hτ j, hsum_nonneg j]
  · have hr := hrow j
    rw [FieldExponent.floor_add, FieldExponent.floor_add] at hr
    linarith [hσ j, hsum_nonneg j]
  · have hr := hrow ⟨j.1 + 1, by have hj := j.isLt; omega⟩
    have hj'0 : (⟨j.1 + 1, by have hj := j.isLt; omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
    rw [dite_eq_right hj'0, FieldExponent.floor_add, FieldExponent.floor_add, floor_sum] at hr
    have hle : (θ j α).floor ≤
        ∑ β : Fin (1 + ((⟨j.1 + 1, by have hj := j.isLt; omega⟩ : Fin n).1 - 1)),
          (θ ⟨(⟨j.1 + 1, by have hj := j.isLt; omega⟩ : Fin n).1 - 1,
            by dsimp; have hj := j.isLt; omega⟩ β).floor :=
      Finset.single_le_sum (fun β _ ↦ (hθ j β).le) (Finset.mem_univ α)
    linarith [hσ ⟨j.1 + 1, by have hj := j.isLt; omega⟩,
      hτ ⟨j.1 + 1, by have hj := j.isLt; omega⟩]

/-- At diagonal real floor weights `(σ_j.floor, τ_j.floor, θ_{j,α}.floor)` under
`IsNeretinTriangleConv n σ τ θ`, `neretinTriangleRHS` is real and strictly positive. -/
theorem neretinTriangleRHS_ofComplex_real_pos {n : ℕ} {σ τ : Fin n → FieldExponent}
    {θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv n σ τ θ) :
    0 < (neretinTriangleRHS n (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor)).re ∧
      (neretinTriangleRHS n (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor)).im = 0 := by
  obtain ⟨hσ_lt, hτ_lt, hθ_lt⟩ := conv_floors_lt_one hconv
  obtain ⟨hn, hσ, hτ, hθ, hrow⟩ := hconv
  have hγ_real : ∀ {r : ℝ}, 0 < r → r < 1 →
      gammaC (FieldExponent.ofComplex (r : ℂ)) =
        (((gammaC (FieldExponent.ofComplex (r : ℂ))).re : ℝ) : ℂ) :=
    fun hr0 hr1 ↦ Complex.ext rfl (gammaC_ofComplex_real_pos hr0 hr1).2
  have hθ_eq :
      (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
        gammaC (FieldExponent.ofComplex (θ j α).floor)) =
      ((∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
        (gammaC (FieldExponent.ofComplex (θ j α).floor)).re : ℝ) : ℂ) := by
    simp_rw [ofReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun α _ ↦
      hγ_real (hθ j α) (hθ_lt j α)
  have hθ_pos : 0 < ∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
      (gammaC (FieldExponent.ofComplex (θ j α).floor)).re :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun α _ ↦
      (gammaC_ofComplex_real_pos (hθ j α) (hθ_lt j α)).1
  let rowFloor : Fin n → ℝ := fun j ↦
    (σ j + τ j + (if hj : j.1 = 0 then 0 else
      ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)).floor
  have hrow_pos : ∀ j : Fin n, 0 < rowFloor j := fun j ↦ by
    dsimp only [rowFloor]
    rw [FieldExponent.floor_add, FieldExponent.floor_add]
    split_ifs with hj
    · simp only [FieldExponent.floor_zero, add_zero]; linarith [hσ j, hτ j]
    · rw [floor_sum]
      linarith [hσ j, hτ j,
        Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) ↦
          (hθ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α).le]
  have hrow_arg : ∀ j : Fin n,
      FieldExponent.ofComplex (σ j).floor + FieldExponent.ofComplex (τ j).floor +
        (if hj : j.1 = 0 then 0 else
          ∑ α : Fin (1 + (j.1 - 1)),
            FieldExponent.ofComplex (θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α).floor) =
      FieldExponent.ofComplex (rowFloor j : ℂ) := fun j ↦ by
    dsimp only [rowFloor]
    rw [FieldExponent.floor_add, FieldExponent.floor_add, ofReal_add, ofReal_add,
      FieldExponent.ofComplex_add, FieldExponent.ofComplex_add]
    congr 1
    split_ifs with hj
    · simp
    · exact (ofComplex_floor_sum Finset.univ _).symm
  have hγ_prod_eq :
      (∏ j : Fin n,
        gammaC (FieldExponent.ofComplex (σ j).floor) *
          gammaC (FieldExponent.ofComplex (τ j).floor) /
        gammaC (FieldExponent.ofComplex (σ j).floor + FieldExponent.ofComplex (τ j).floor +
          if hj : j.1 = 0 then 0 else
            ∑ α : Fin (1 + (j.1 - 1)),
              FieldExponent.ofComplex (θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α).floor)) =
      ((∏ j : Fin n,
        (gammaC (FieldExponent.ofComplex (σ j).floor)).re *
          (gammaC (FieldExponent.ofComplex (τ j).floor)).re /
        (gammaC (FieldExponent.ofComplex (rowFloor j : ℂ))).re : ℝ) : ℂ) := by
    rw [ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    conv_lhs =>
      rw [hrow_arg j, hγ_real (hσ j) (hσ_lt j), hγ_real (hτ j) (hτ_lt j),
        hγ_real (hrow_pos j) (hrow j)]
    rw [← ofReal_mul, ← ofReal_div]
  have hγ_prod_pos : 0 < ∏ j : Fin n,
      (gammaC (FieldExponent.ofComplex (σ j).floor)).re *
        (gammaC (FieldExponent.ofComplex (τ j).floor)).re /
      (gammaC (FieldExponent.ofComplex (rowFloor j : ℂ))).re :=
    Finset.prod_pos fun j _ ↦ div_pos
      (mul_pos (gammaC_ofComplex_real_pos (hσ j) (hσ_lt j)).1
        (gammaC_ofComplex_real_pos (hτ j) (hτ_lt j)).1)
      (gammaC_ofComplex_real_pos (hrow_pos j) (hrow j)).1
  have hrhs_eq :
      neretinTriangleRHS n (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor) =
      ((π ^ (n * (n + 1) / 2) * (∏ j ∈ Finset.Icc 1 n, (j.factorial : ℝ)) *
        (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
          (gammaC (FieldExponent.ofComplex (θ j α).floor)).re) *
        (∏ j : Fin n,
          (gammaC (FieldExponent.ofComplex (σ j).floor)).re *
            (gammaC (FieldExponent.ofComplex (τ j).floor)).re /
          (gammaC (FieldExponent.ofComplex (rowFloor j : ℂ))).re) : ℝ) : ℂ) := by
    rw [neretinTriangleRHS_def hn, hθ_eq, hγ_prod_eq]
    simp only [FieldExponent.ofComplex_diff, Finset.sum_const_zero, zpow_zero, one_mul,
      ofReal_mul, ofReal_pow, ofReal_prod, ofReal_natCast]
  rw [hrhs_eq, ofReal_re, ofReal_im]
  refine ⟨mul_pos (mul_pos (mul_pos (pow_pos Real.pi_pos _)
    (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j))) hθ_pos)
    hγ_prod_pos, rfl⟩

/-- `neretinTriangleRHS` never vanishes on the convergence domain
`IsNeretinTriangleConv n σ τ θ`. -/
theorem neretinTriangleRHS_ne_zero {n : ℕ} {σ τ : Fin n → FieldExponent}
    {θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv n σ τ θ) :
    neretinTriangleRHS n σ τ θ ≠ 0 := by
  obtain ⟨hσ_lt, hτ_lt, hθ_lt⟩ := conv_floors_lt_one hconv
  obtain ⟨hn, hσ, hτ, hθ, hrow⟩ := hconv
  rw [neretinTriangleRHS_def hn]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (zpow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun α _ ↦
      gammaC_ne_zero_of_floor_mem_Ioo (hθ j α) (hθ_lt j α)))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero
      (mul_ne_zero (gammaC_ne_zero_of_floor_mem_Ioo (hσ j) (hσ_lt j))
        (gammaC_ne_zero_of_floor_mem_Ioo (hτ j) (hτ_lt j)))
      (gammaC_ne_zero_of_floor_mem_Ioo ?_ (hrow j)))
  rw [FieldExponent.floor_add, FieldExponent.floor_add]
  split_ifs with hj
  · simp only [FieldExponent.floor_zero, add_zero]; linarith [hσ j, hτ j]
  · rw [floor_sum]
    linarith [hσ j, hτ j,
      Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) ↦
        (hθ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α).le]

/-! ### 2. `ENNReal` norm integral and sharp Lebesgue integrability -/

private lemma triangleStepFactor_ofComplex_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {σ τ : Fin (n + 1) → FieldExponent}
    {θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent}
    (hlast : IsNeretinMainLemmaConv (σ (Fin.last n)) (τ (Fin.last n)) (triangleLastTheta hn θ)) :
    triangleStepFactor hn (fun j ↦ FieldExponent.ofComplex (σ j).floor)
      (fun j ↦ FieldExponent.ofComplex (τ j).floor)
      (fun j α ↦ FieldExponent.ofComplex (θ j α).floor) ≠ 0 := by
  obtain ⟨hσ, hτ, hθ, hsum⟩ := hlast
  rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum] at hsum
  have hsum_θ_nonneg : 0 ≤ ∑ α : Fin n, (triangleLastTheta hn θ α).floor :=
    Finset.sum_nonneg fun α _ ↦ (hθ α).le
  rw [triangleStepFactor]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (div_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (gammaC_ne_zero_of_floor_mem_Ioo
            (by simpa [FieldExponent.floor_ofComplex] using hσ)
            (by rw [FieldExponent.floor_ofComplex, ofReal_re]; linarith))
          (gammaC_ne_zero_of_floor_mem_Ioo
            (by simpa [FieldExponent.floor_ofComplex] using hτ)
            (by rw [FieldExponent.floor_ofComplex, ofReal_re]; linarith)))
        (Finset.prod_ne_zero_iff.mpr fun α _ ↦
          gammaC_ne_zero_of_floor_mem_Ioo
            (by simpa [triangleLastTheta, FieldExponent.floor_ofComplex] using hθ α)
            (by
              have hle := Finset.single_le_sum (fun β _ ↦ (hθ β).le) (Finset.mem_univ α)
              simpa [triangleLastTheta, FieldExponent.floor_ofComplex] using
                lt_of_le_of_lt hle (by linarith))))
      (gammaC_ne_zero_of_floor_mem_Ioo ?_ ?_))
  · rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum]
    simp only [triangleLastTheta, FieldExponent.floor_ofComplex, ofReal_re]
    change 0 < (σ (Fin.last n)).floor + (τ (Fin.last n)).floor +
      ∑ α : Fin n, (triangleLastTheta hn θ α).floor
    linarith
  · rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum]
    simp only [triangleLastTheta, FieldExponent.floor_ofComplex, ofReal_re]
    exact hsum

private lemma lintegral_norm_succ_slice {n : ℕ} (hn : 1 ≤ n)
    {σ τ : Fin (n + 1) → FieldExponent}
    {θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent}
    (hlast : IsNeretinMainLemmaConv (σ (Fin.last n)) (τ (Fin.last n)) (triangleLastTheta hn θ)) :
    ∫⁻ Z : NeretinTriangleSpace (n + 1), ‖neretinTriangleIntegrand (n + 1) σ τ θ Z‖ₑ =
      (∫⁻ Z' : NeretinTriangleSpace n,
        ‖neretinTriangleIntegrand n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
          (triangleInitTheta hn θ) Z'‖ₑ) *
      ‖triangleStepFactor hn (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor)‖ₑ := by
  let σ₀ : Fin (n + 1) → FieldExponent := fun j ↦ FieldExponent.ofComplex (σ j).floor
  let τ₀ : Fin (n + 1) → FieldExponent := fun j ↦ FieldExponent.ofComplex (τ j).floor
  let θ₀ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent :=
    fun j α ↦ FieldExponent.ofComplex (θ j α).floor
  have hmp := (volume_preserving_neretinTriangleSuccEquiv n).symm
  have hcomp_meas : Measurable (fun p : (Fin (n + 1) → ℂ) × NeretinTriangleSpace n ↦
      ‖neretinTriangleIntegrand (n + 1) σ τ θ ((neretinTriangleSuccEquiv n).symm p)‖ₑ) :=
    ((measurable_neretinTriangleIntegrand (n + 1) σ τ θ).comp
      (neretinTriangleSuccEquiv n).symm.measurable).eNorm
  have hlhs : ∫⁻ Z : NeretinTriangleSpace (n + 1),
      ‖neretinTriangleIntegrand (n + 1) σ τ θ Z‖ₑ =
      ∫⁻ Z' : NeretinTriangleSpace n, ∫⁻ u : Fin (n + 1) → ℂ,
        ‖neretinTriangleIntegrand (n + 1) σ τ θ
          ((neretinTriangleSuccEquiv n).symm (u, Z'))‖ₑ := by
    rw [← hmp.lintegral_comp_emb (neretinTriangleSuccEquiv n).symm.measurableEmbedding,
      Measure.volume_eq_prod, lintegral_prod_symm _ hcomp_meas.aemeasurable]
  rw [hlhs]
  have hae_slice : ∀ᵐ Z' : NeretinTriangleSpace n,
      (∫⁻ u : Fin (n + 1) → ℂ,
        ‖neretinTriangleIntegrand (n + 1) σ τ θ
          ((neretinTriangleSuccEquiv n).symm (u, Z'))‖ₑ) =
      ‖neretinTriangleIntegrand n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
        (triangleInitTheta hn θ) Z'‖ₑ * ‖triangleStepFactor hn σ₀ τ₀ θ₀‖ₑ := by
    filter_upwards [ae_isGenericTriangle n] with Z' hZ'
    obtain ⟨hz_inj, hz0, hz1⟩ := hZ'.bottomRow_generic hn
    have hfun :
        (fun u : Fin (n + 1) → ℂ ↦
          ‖neretinTriangleIntegrand (n + 1) σ τ θ
            ((neretinTriangleSuccEquiv n).symm (u, Z'))‖ₑ) =
        fun u : Fin (n + 1) → ℂ ↦
          ‖triangleStepCoeff hn σ τ θ Z'‖ₑ *
            ‖neretinMainLemmaIntegrand (triangleBottomRow hn Z') (σ (Fin.last n))
              (τ (Fin.last n)) (triangleLastTheta hn θ) u‖ₑ :=
      funext fun u ↦ by rw [neretinTriangleIntegrand_succ_symm hn σ τ θ u Z', eNorm_mul]
    rw [hfun,
      lintegral_const_mul _
        (measurable_neretinMainLemmaIntegrand (triangleBottomRow hn Z') (σ (Fin.last n))
          (τ (Fin.last n)) (triangleLastTheta hn θ)).eNorm,
      lintegral_norm_neretinMainLemmaIntegrand_eq_rhs hz_inj hz0 hz1 hlast]
    have hcoeff_enorm :
        ‖triangleStepCoeff hn σ τ θ Z'‖ₑ = ‖triangleStepCoeff hn σ₀ τ₀ θ₀ Z'‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      calc ‖triangleStepCoeff hn σ τ θ Z'‖
          = ‖(‖triangleStepCoeff hn σ τ θ Z'‖ : ℂ)‖ := by
            rw [norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        _ = ‖triangleStepCoeff hn σ₀ τ₀ θ₀ Z'‖ := by
            rw [norm_triangleStepCoeff_eq_ofComplex]
    have hint_enorm : ‖neretinTriangleIntegrand n (σ₀ ∘ Fin.castSucc) (τ₀ ∘ Fin.castSucc)
        (triangleInitTheta hn θ₀) Z'‖ₑ =
        ‖neretinTriangleIntegrand n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
          (triangleInitTheta hn θ) Z'‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      calc ‖neretinTriangleIntegrand n (σ₀ ∘ Fin.castSucc) (τ₀ ∘ Fin.castSucc)
              (triangleInitTheta hn θ₀) Z'‖
          = ‖(‖neretinTriangleIntegrand n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
              (triangleInitTheta hn θ) Z'‖ : ℂ)‖ := by
            rw [norm_neretinTriangleIntegrand_eq_ofComplex]; rfl
        _ = ‖neretinTriangleIntegrand n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
              (triangleInitTheta hn θ) Z'‖ := by
            rw [norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hmain_rhs_eq :
        neretinMainLemmaRHS (triangleBottomRow hn Z')
          (FieldExponent.ofComplex (σ (Fin.last n)).floor)
          (FieldExponent.ofComplex (τ (Fin.last n)).floor)
          (fun α ↦ FieldExponent.ofComplex (triangleLastTheta hn θ α).floor) =
        neretinMainLemmaRHS (triangleBottomRow hn Z') (σ₀ (Fin.last n)) (τ₀ (Fin.last n))
          (triangleLastTheta hn θ₀) := rfl
    rw [hcoeff_enorm, hmain_rhs_eq, ← eNorm_mul,
      triangleStepCoeff_mul_neretinMainLemmaRHS hn σ₀ τ₀ θ₀ Z', eNorm_mul, hint_enorm]
  rw [lintegral_congr_ae hae_slice,
    lintegral_mul_const _
      (measurable_neretinTriangleIntegrand n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
        (triangleInitTheta hn θ)).eNorm]

/-- Exact `ENNReal` Lebesgue integral of `‖neretinTriangleIntegrand n σ τ θ Z‖ₑ` expressed as the
enorm of `neretinTriangleRHS` at diagonal floor weights. -/
theorem lintegral_norm_neretinTriangleIntegrand_eq_enorm_rhs {n : ℕ}
    {σ τ : Fin n → FieldExponent}
    {θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv n σ τ θ) :
    ∫⁻ Z : NeretinTriangleSpace n, ‖neretinTriangleIntegrand n σ τ θ Z‖ₑ =
      ‖neretinTriangleRHS n (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor)‖ₑ := by
  induction n with
  | zero => exact absurd hconv.1 (by omega)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have ⟨_, hσ, hτ, _, hrow⟩ := hconv
      have h0_σ : 0 < (σ 0).floor := hσ 0
      have h0_τ : 0 < (τ 0).floor := hτ 0
      have h0_sum : (σ 0 + τ 0).floor < 1 := by
        simpa using hrow 0
      have h1 : ∫⁻ Z : NeretinTriangleSpace 1, ‖neretinTriangleIntegrand 1 σ τ θ Z‖ₑ =
          ∫⁻ w : ℂ, ‖betaCIntegrand (σ 0) (τ 0) w‖ₑ := by
        simp_rw [neretinTriangleIntegrand_one]
        have he1 := volume_preserving_neretinTriangleOneEquiv.lintegral_comp_emb
          neretinTriangleOneEquiv.measurableEmbedding
          (fun z : Fin 1 → ℂ ↦ ‖betaCIntegrand (σ 0) (τ 0) (z 0)‖ₑ)
        have he2 := (volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb
          (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding
          (fun w : ℂ ↦ ‖betaCIntegrand (σ 0) (τ 0) w‖ₑ)
        exact he1.trans he2
      have hint_beta : Integrable (betaCIntegrand (σ 0) (τ 0)) volume :=
        integrable_betaCIntegrand_iff.mpr ⟨h0_σ, h0_τ, h0_sum⟩
      let σ₀ : Fin 1 → FieldExponent := fun j ↦ FieldExponent.ofComplex (σ j).floor
      let τ₀ : Fin 1 → FieldExponent := fun j ↦ FieldExponent.ofComplex (τ j).floor
      let θ₀ : (j : Fin 0) → Fin (1 + j.1) → FieldExponent :=
        fun j α ↦ FieldExponent.ofComplex (θ j α).floor
      have hcast : ((∫ w : ℂ, ‖betaCIntegrand (σ 0) (τ 0) w‖ : ℝ) : ℂ) =
          neretinTriangleRHS 1 σ₀ τ₀ θ₀ := by
        rw [← integral_complex_ofReal]
        simp_rw [norm_betaCIntegrand_eq_betaCIntegrand_ofComplex]
        have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        have hb : ∫ w : ℂ, betaCIntegrand (σ₀ 0) (τ₀ 0) w = (π : ℂ) * betaC (σ₀ 0) (τ₀ 0) := by
          rw [betaC_def]; field_simp [hpi]
        rw [hb, betaC_eq_gammaC_mul_gammaC_div
          (by simpa [σ₀, FieldExponent.floor_ofComplex] using h0_σ)
          (by simpa [τ₀, FieldExponent.floor_ofComplex] using h0_τ)
          (by
            rw [FieldExponent.floor_add]
            rw [FieldExponent.floor_add] at h0_sum
            simpa [σ₀, τ₀, FieldExponent.floor_ofComplex] using h0_sum),
          neretinTriangleRHS_one]
      have hpos := neretinTriangleRHS_ofComplex_real_pos hconv
      have hre : (∫ w : ℂ, ‖betaCIntegrand (σ 0) (τ 0) w‖) =
          (neretinTriangleRHS 1 σ₀ τ₀ θ₀).re := by
        simpa only [ofReal_re] using congrArg Complex.re hcast
      have hnorm_rhs : ‖neretinTriangleRHS 1 σ₀ τ₀ θ₀‖ = (neretinTriangleRHS 1 σ₀ τ₀ θ₀).re := by
        have hreal : neretinTriangleRHS 1 σ₀ τ₀ θ₀ = ((neretinTriangleRHS 1 σ₀ τ₀ θ₀).re : ℂ) :=
          Complex.ext rfl hpos.2
        conv_lhs => rw [hreal]
        rw [norm_real, Real.norm_of_nonneg hpos.1.le]
      change ∫⁻ Z : NeretinTriangleSpace 1, ‖neretinTriangleIntegrand 1 σ τ θ Z‖ₑ =
        ‖neretinTriangleRHS 1 σ₀ τ₀ θ₀‖ₑ
      rw [h1, ← ofReal_norm]
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_beta.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _), hre, hnorm_rhs]
    · obtain ⟨hinit, hlast⟩ := (isNeretinTriangleConv_succ_iff hm σ τ θ).mp hconv
      have hinit' : IsNeretinTriangleConv m (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
          (triangleInitTheta hm θ) := hinit
      rw [lintegral_norm_succ_slice hm hlast, ih hinit', ← eNorm_mul]
      congr 1
      rw [neretinTriangleRHS_succ hm]
      rfl

/-- Exact `ENNReal.ofReal` evaluation of `∫⁻ Z, ‖neretinTriangleIntegrand n σ τ θ Z‖ₑ` under
`IsNeretinTriangleConv n σ τ θ`. -/
theorem lintegral_norm_neretinTriangleIntegrand_eq_rhs {n : ℕ}
    {σ τ : Fin n → FieldExponent}
    {θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv n σ τ θ) :
    ∫⁻ Z : NeretinTriangleSpace n, ‖neretinTriangleIntegrand n σ τ θ Z‖ₑ =
      ENNReal.ofReal
        (neretinTriangleRHS n (fun j ↦ FieldExponent.ofComplex (σ j).floor)
          (fun j ↦ FieldExponent.ofComplex (τ j).floor)
          (fun j α ↦ FieldExponent.ofComplex (θ j α).floor)).re := by
  rw [lintegral_norm_neretinTriangleIntegrand_eq_enorm_rhs hconv, ← ofReal_norm]
  have hpos := neretinTriangleRHS_ofComplex_real_pos hconv
  congr 1
  let rhs := neretinTriangleRHS n (fun j ↦ FieldExponent.ofComplex (σ j).floor)
    (fun j ↦ FieldExponent.ofComplex (τ j).floor)
    (fun j α ↦ FieldExponent.ofComplex (θ j α).floor)
  have hreal : rhs = (rhs.re : ℂ) := Complex.ext rfl hpos.2
  change ‖rhs‖ = rhs.re
  conv_lhs => rw [hreal]
  rw [norm_real, Real.norm_of_nonneg hpos.1.le]

/-- Sufficiency of `IsNeretinTriangleConv n σ τ θ` for Lebesgue integrability of
`neretinTriangleIntegrand n σ τ θ`. -/
theorem integrable_neretinTriangleIntegrand {n : ℕ} {σ τ : Fin n → FieldExponent}
    {θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv n σ τ θ) :
    Integrable (neretinTriangleIntegrand n σ τ θ) volume := by
  refine ⟨(measurable_neretinTriangleIntegrand n σ τ θ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_norm_neretinTriangleIntegrand_eq_rhs hconv]
  exact ENNReal.ofReal_lt_top

/-- Sharp necessary and sufficient condition (`th:1`) for Lebesgue integrability of
`neretinTriangleIntegrand n σ τ θ` when `1 ≤ n`. -/
theorem integrable_neretinTriangleIntegrand_iff {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) :
    Integrable (neretinTriangleIntegrand n σ τ θ) volume ↔ IsNeretinTriangleConv n σ τ θ := by
  refine ⟨?_, integrable_neretinTriangleIntegrand⟩
  induction n with
  | zero => omega
  | succ m ih =>
    intro hint
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hint1 : Integrable (fun z : Fin 1 → ℂ ↦ betaCIntegrand (σ 0) (τ 0) (z 0)) volume := by
        change Integrable (fun Z : NeretinTriangleSpace 1 ↦
          neretinTriangleIntegrand 1 σ τ θ Z) volume at hint
        have hcomp : (fun Z : NeretinTriangleSpace 1 ↦ neretinTriangleIntegrand 1 σ τ θ Z) =
            (fun z : Fin 1 → ℂ ↦ betaCIntegrand (σ 0) (τ 0) (z 0)) ∘ neretinTriangleOneEquiv :=
          funext fun Z ↦ neretinTriangleIntegrand_one σ τ θ Z
        rw [hcomp] at hint
        exact (volume_preserving_neretinTriangleOneEquiv.integrable_comp_emb
          neretinTriangleOneEquiv.measurableEmbedding).mp hint
      have hint_beta : Integrable (betaCIntegrand (σ 0) (τ 0)) volume :=
        ((volume_preserving_funUnique (Fin 1) ℂ).integrable_comp_emb
          (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding).mp hint1
      obtain ⟨hσ0, hτ0, hsum0⟩ := integrable_betaCIntegrand_iff.mp hint_beta
      refine ⟨le_rfl, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ Fin.elim0 j, fun j ↦ ?_⟩
      · fin_cases j; exact hσ0
      · fin_cases j; exact hτ0
      · fin_cases j; simpa using hsum0
    · have hmp := (volume_preserving_neretinTriangleSuccEquiv m).symm
      have hint_prod : Integrable
          (fun p : (Fin (m + 1) → ℂ) × NeretinTriangleSpace m ↦
            neretinTriangleIntegrand (m + 1) σ τ θ ((neretinTriangleSuccEquiv m).symm p))
          ((volume : Measure (Fin (m + 1) → ℂ)).prod
            (volume : Measure (NeretinTriangleSpace m))) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp.integrable_comp_emb (neretinTriangleSuccEquiv m).symm.measurableEmbedding).mpr
          hint
      have hae_both := (ae_isGenericTriangle m).and hint_prod.prod_left_ae
      obtain ⟨Z'₀, hZ'₀_gen, hZ'₀_int⟩ : ∃ Z'₀ : NeretinTriangleSpace m,
          IsGenericTriangle m Z'₀ ∧
          Integrable (fun u : Fin (m + 1) → ℂ ↦
            neretinTriangleIntegrand (m + 1) σ τ θ
              ((neretinTriangleSuccEquiv m).symm (u, Z'₀))) volume := by
        by_contra hnone
        push Not at hnone
        exact volume_neretinTriangleSpace_univ_ne_zero m
          (measure_mono_null (fun Z' _ ↦ fun h ↦ hnone Z' h.1 h.2) (ae_iff.mp hae_both))
      have hZ'₀_eq :
          (fun u : Fin (m + 1) → ℂ ↦
            neretinTriangleIntegrand (m + 1) σ τ θ
              ((neretinTriangleSuccEquiv m).symm (u, Z'₀))) =
          fun u : Fin (m + 1) → ℂ ↦
            triangleStepCoeff hm σ τ θ Z'₀ *
              neretinMainLemmaIntegrand (triangleBottomRow hm Z'₀) (σ (Fin.last m))
                (τ (Fin.last m)) (triangleLastTheta hm θ) u :=
        funext fun u ↦ neretinTriangleIntegrand_succ_symm hm σ τ θ u Z'₀
      rw [hZ'₀_eq, integrable_const_mul_iff (hZ'₀_gen.triangleStepCoeff_ne_zero hm σ τ θ).isUnit]
        at hZ'₀_int
      have hlast : IsNeretinMainLemmaConv (σ (Fin.last m)) (τ (Fin.last m))
          (triangleLastTheta hm θ) :=
        (integrable_neretinMainLemmaIntegrand_iff _ _ _ _).mp hZ'₀_int |>.1
      have hfin : ∫⁻ Z : NeretinTriangleSpace (m + 1),
          ‖neretinTriangleIntegrand (m + 1) σ τ θ Z‖ₑ < ⊤ := hint.hasFiniteIntegral
      rw [lintegral_norm_succ_slice hm hlast] at hfin
      have hc_ne : ‖triangleStepFactor hm (fun j ↦ FieldExponent.ofComplex (σ j).floor)
          (fun j ↦ FieldExponent.ofComplex (τ j).floor)
          (fun j α ↦ FieldExponent.ofComplex (θ j α).floor)‖ₑ ≠ 0 :=
        eNorm_ne_zero.mpr (triangleStepFactor_ofComplex_ne_zero hm hlast)
      have hinit_lt : ∫⁻ Z' : NeretinTriangleSpace m,
          ‖neretinTriangleIntegrand m (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
            (triangleInitTheta hm θ) Z'‖ₑ < ⊤ := by
        by_contra htop
        have htop_eq : (∫⁻ Z' : NeretinTriangleSpace m,
            ‖neretinTriangleIntegrand m (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
              (triangleInitTheta hm θ) Z'‖ₑ) = ⊤ := top_le_iff.mp (not_lt.mp htop)
        rw [htop_eq, ENNReal.top_mul hc_ne] at hfin
        exact lt_irrefl ⊤ hfin
      have hint_init : Integrable
          (neretinTriangleIntegrand m (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
            (triangleInitTheta hm θ)) volume :=
        ⟨(measurable_neretinTriangleIntegrand m _ _ _).aestronglyMeasurable, hinit_lt⟩
      exact (isNeretinTriangleConv_succ_iff hm σ τ θ).mpr ⟨ih hm _ _ _ hint_init, hlast⟩

/-! ### 3. Section 2.3 recurrence and Theorem 1 evaluation (`th:1`, `eq:main`) -/

/-- Section 2.3 integral recurrence for `neretinTriangleIntegral`: under
`IsNeretinTriangleConv (n + 1) σ τ θ` with `1 ≤ n`, integrating over the bottom row reduces
`neretinTriangleIntegral (n + 1)` to `neretinTriangleIntegral n` times the single-row complex
Selberg factor. -/
theorem neretinTriangleIntegral_succ {n : ℕ} (hn : 1 ≤ n)
    {σ τ : Fin (n + 1) → FieldExponent}
    {θ : (j : Fin ((n + 1) - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv (n + 1) σ τ θ) :
    neretinTriangleIntegral (n + 1) σ τ θ =
      neretinTriangleIntegral n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
        (fun j α ↦ θ ⟨j.1, by have hj := j.isLt; omega⟩ α) *
      ((-1 : ℂ) ^ (∑ α : Fin n,
          (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)).diff) *
        (π : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) *
        ((gammaC (σ (Fin.last n)) * gammaC (τ (Fin.last n)) *
            ∏ α : Fin n, gammaC (θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α))) /
          gammaC (σ (Fin.last n) + τ (Fin.last n) +
            ∑ α : Fin n, θ ⟨n - 1, by omega⟩ (Fin.cast (by dsimp; omega) α)))) := by
  obtain ⟨_, hlast⟩ := (isNeretinTriangleConv_succ_iff hn σ τ θ).mp hconv
  have hint := integrable_neretinTriangleIntegrand hconv
  have hmp := (volume_preserving_neretinTriangleSuccEquiv n).symm
  have hint_prod : Integrable
      (fun p : (Fin (n + 1) → ℂ) × NeretinTriangleSpace n ↦
        neretinTriangleIntegrand (n + 1) σ τ θ ((neretinTriangleSuccEquiv n).symm p))
      ((volume : Measure (Fin (n + 1) → ℂ)).prod
        (volume : Measure (NeretinTriangleSpace n))) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb (neretinTriangleSuccEquiv n).symm.measurableEmbedding).mpr hint
  rw [neretinTriangleIntegral_def,
    ← hmp.integral_comp (neretinTriangleSuccEquiv n).symm.measurableEmbedding
      (neretinTriangleIntegrand (n + 1) σ τ θ),
    Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  have hae : ∀ᵐ Z' : NeretinTriangleSpace n,
      (∫ u : Fin (n + 1) → ℂ,
        neretinTriangleIntegrand (n + 1) σ τ θ
          ((neretinTriangleSuccEquiv n).symm (u, Z'))) =
      neretinTriangleIntegrand n (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc)
        (triangleInitTheta hn θ) Z' * triangleStepFactor hn σ τ θ := by
    filter_upwards [ae_isGenericTriangle n] with Z' hZ'
    obtain ⟨hz_inj, hz0, hz1⟩ := hZ'.bottomRow_generic hn
    have hfun :
        (fun u : Fin (n + 1) → ℂ ↦
          neretinTriangleIntegrand (n + 1) σ τ θ
            ((neretinTriangleSuccEquiv n).symm (u, Z'))) =
        fun u : Fin (n + 1) → ℂ ↦
          triangleStepCoeff hn σ τ θ Z' *
            neretinMainLemmaIntegrand (triangleBottomRow hn Z') (σ (Fin.last n))
              (τ (Fin.last n)) (triangleLastTheta hn θ) u :=
      funext fun u ↦ neretinTriangleIntegrand_succ_symm hn σ τ θ u Z'
    have hlast' :
        IsNeretinMainLemmaConv (σ (Fin.last n)) (τ (Fin.last n)) (triangleLastTheta hn θ) :=
      hlast
    rw [hfun, integral_const_mul, ← neretinMainLemmaIntegral_def,
      neretinMainLemmaIntegral_eq hz_inj hz0 hz1 hlast',
      triangleStepCoeff_mul_neretinMainLemmaRHS hn σ τ θ Z']
  rw [integral_congr_ae hae, integral_mul_const, ← neretinTriangleIntegral_def]
  rfl

/-- Neretin's Theorem 1: on the convergence domain
`IsNeretinTriangleConv n σ τ θ`, the complex triangular Selberg integral
`neretinTriangleIntegral n σ τ θ` evaluates to `neretinTriangleRHS n σ τ θ`. -/
theorem neretinTriangleIntegral_eq {n : ℕ} {σ τ : Fin n → FieldExponent}
    {θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv n σ τ θ) :
    neretinTriangleIntegral n σ τ θ = neretinTriangleRHS n σ τ θ := by
  induction n with
  | zero => exact absurd hconv.1 (by omega)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨_, hσ, hτ, _, hrow⟩ := hconv
      rw [neretinTriangleIntegral_one, neretinTriangleRHS_one,
        betaC_eq_gammaC_mul_gammaC_div (hσ 0) (hτ 0) (by simpa using hrow 0)]
    · obtain ⟨hinit, _⟩ := (isNeretinTriangleConv_succ_iff hm σ τ θ).mp hconv
      rw [neretinTriangleIntegral_succ hm hconv, neretinTriangleRHS_succ hm σ τ θ, ih hinit]

/-- On the convergence domain `IsNeretinTriangleConv n σ τ θ`,
`neretinTriangleIntegral n σ τ θ` is strictly nonzero. -/
theorem neretinTriangleIntegral_ne_zero {n : ℕ} {σ τ : Fin n → FieldExponent}
    {θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent}
    (hconv : IsNeretinTriangleConv n σ τ θ) :
    neretinTriangleIntegral n σ τ θ ≠ 0 := by
  rw [neretinTriangleIntegral_eq hconv]
  exact neretinTriangleRHS_ne_zero hconv

/-! ### 4. Concrete non-vacuity and boundary sharpness witnesses -/

/-- Non-vacuity witness for Theorem 1 at `n = 2`
(`\mathcal{C}_2 = \mathbb{C}^1 \times \mathbb{C}^2`) with nonzero angular spins
`σ 0 = ⟨3 / 4, 1⟩` and `θ 0 0 = ⟨3 / 4, 1⟩`: the 3-complex-dimensional integral is Lebesgue
integrable and evaluates explicitly to `-128 * π ^ 3`. -/
theorem neretinTriangleIntegral_two_spin_witness :
    let σ : Fin 2 → FieldExponent := ![⟨3 / 4, 1⟩, ⟨1 / 4, 0⟩]
    let τ : Fin 2 → FieldExponent := ![⟨1 / 4, 0⟩, ⟨1 / 4, 0⟩]
    let θ : (j : Fin 1) → Fin (1 + j.1) → FieldExponent := fun _ _ ↦ ⟨3 / 4, 1⟩
    IsNeretinTriangleConv 2 σ τ θ ∧
      Integrable (neretinTriangleIntegrand 2 σ τ θ) volume ∧
      neretinTriangleIntegral 2 σ τ θ = -128 * (π : ℂ) ^ 3 := by
  intro σ τ θ
  have hσ0 : σ ⟨0, by omega⟩ = ⟨3 / 4, 1⟩ := rfl
  have hσ1 : σ ⟨1, by omega⟩ = ⟨1 / 4, 0⟩ := rfl
  have hτ0 : τ ⟨0, by omega⟩ = ⟨1 / 4, 0⟩ := rfl
  have hτ1 : τ ⟨1, by omega⟩ = ⟨1 / 4, 0⟩ := rfl
  have hconv : IsNeretinTriangleConv 2 σ τ θ := by
    refine ⟨by omega, fun j ↦ ?_, fun j ↦ ?_, fun _ _ ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> rw [FieldExponent.floor_eq_fst_sub] <;> norm_num [σ]
    · fin_cases j <;> rw [FieldExponent.floor_eq_fst_sub] <;> norm_num [τ]
    · rw [FieldExponent.floor_eq_fst_sub]; norm_num [θ]
    · fin_cases j <;> dsimp only
      · rw [dite_eq_left rfl, add_zero, FieldExponent.floor_add, hσ0, hτ0,
          FieldExponent.floor_eq_fst_sub, FieldExponent.floor_eq_fst_sub]
        norm_num
      · rw [dite_eq_right (by norm_num), FieldExponent.floor_add, FieldExponent.floor_add,
          Fin.sum_univ_one, hσ1, hτ1, FieldExponent.floor_eq_fst_sub,
          FieldExponent.floor_eq_fst_sub]
        norm_num [θ, FieldExponent.floor_eq_fst_sub]
  refine ⟨hconv, integrable_neretinTriangleIntegrand hconv, ?_⟩
  rw [neretinTriangleIntegral_succ le_rfl hconv, neretinTriangleIntegral_one]
  simp only [Function.comp_apply, Fin.castSucc_zero, Fin.last, Fin.sum_univ_one,
    Fin.prod_univ_one]
  have hb0 : betaC (σ 0) (τ 0) = 4 := by
    simpa [σ, τ] using betaC_three_fourths_spin_one_quarter_witness
  have hsum_eq : σ ⟨1, by omega⟩ + τ ⟨1, by omega⟩ + ⟨3 / 4, 1⟩ = ⟨5 / 4, 1⟩ := by
    rw [hσ1, hτ1]; ext <;> norm_num
  have hσ1_g : gammaC ⟨1 / 4, 0⟩ = Gamma (1 / 4) / Gamma (3 / 4) := by
    rw [gammaC_eq_fst_div_of_diff_nonneg
      (by norm_num : (0 : ℤ) ≤ (⟨1 / 4, 0⟩ : FieldExponent).diff)]
    simp only [FieldExponent.snd_def, Int.cast_zero, sub_zero, zpow_zero, one_mul]
    congr 2; norm_num
  have hθ_g : gammaC ⟨3 / 4, 1⟩ = I * (Gamma (3 / 4) / Gamma (5 / 4)) := by
    rw [gammaC_eq_fst_div_of_diff_nonneg
      (by norm_num : (0 : ℤ) ≤ (⟨3 / 4, 1⟩ : FieldExponent).diff)]
    simp only [FieldExponent.snd_def, Int.cast_one, zpow_one]
    congr 3; norm_num
  have hG54 : Gamma (5 / 4 : ℂ) = (1 / 4 : ℂ) * Gamma (1 / 4 : ℂ) := by
    rw [show (5 / 4 : ℂ) = (1 / 4 : ℂ) + 1 by norm_num, Gamma_add_one (1 / 4) (by norm_num)]
  have hG14 : Gamma (1 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hG34 : Gamma (3 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hfac : ((1 + 1).factorial : ℂ) = 2 := by norm_num [Nat.factorial_succ]
  change (π : ℂ) * betaC (σ 0) (τ 0) *
      ((-1 : ℂ) ^ (1 : ℤ) * (π : ℂ) ^ 2 * ((1 + 1).factorial : ℂ) *
        ((gammaC (σ ⟨1, by omega⟩) * gammaC (τ ⟨1, by omega⟩) * gammaC ⟨3 / 4, 1⟩) /
          gammaC (σ ⟨1, by omega⟩ + τ ⟨1, by omega⟩ + ⟨3 / 4, 1⟩))) = _
  rw [hb0, hsum_eq, gammaC_five_fourths_one_fourth, hfac, zpow_one, hσ1, hτ1, hσ1_g, hθ_g, hG54]
  field_simp [hG14, hG34, I_ne_zero]
  ring

/-- Non-vacuity witness for Theorem 1 at `n = 3`
(`\mathcal{C}_3 = \mathbb{C}^1 \times \mathbb{C}^2 \times \mathbb{C}^3`) instantiated on
`isNeretinTriangleConv_nonzeroSpin_witness`: all ten spin parameters have nonzero spin `diff = 1`,
the integral converges, equals `neretinTriangleRHS`, and is nonzero. -/
theorem neretinTriangleIntegral_three_nonzeroSpin_witness :
    let σ : Fin 3 → FieldExponent := fun _ ↦ ⟨5 / 8, 1⟩
    let τ : Fin 3 → FieldExponent := fun _ ↦ ⟨5 / 8, 1⟩
    let θ : (j : Fin 2) → Fin (1 + j.1) → FieldExponent := fun _ _ ↦ ⟨5 / 8, 1⟩
    Integrable (neretinTriangleIntegrand 3 σ τ θ) volume ∧
      neretinTriangleIntegral 3 σ τ θ = neretinTriangleRHS 3 σ τ θ ∧
      neretinTriangleIntegral 3 σ τ θ ≠ 0 :=
  ⟨integrable_neretinTriangleIntegrand isNeretinTriangleConv_nonzeroSpin_witness,
    neretinTriangleIntegral_eq isNeretinTriangleConv_nonzeroSpin_witness,
    neretinTriangleIntegral_ne_zero isNeretinTriangleConv_nonzeroSpin_witness⟩

/-- Boundary sharpness witness at `n = 2`: setting `(σ 0).floor = 0` (`σ 0 = ⟨1 / 2, 1⟩`) while
all remaining positivity and row-sum inequalities hold strictly destroys Lebesgue integrability of
`neretinTriangleIntegrand`. -/
theorem not_integrable_neretinTriangleIntegrand_zero_floor_witness :
    let σ : Fin 2 → FieldExponent := ![⟨1 / 2, 1⟩, ⟨1 / 4, 0⟩]
    let τ : Fin 2 → FieldExponent := ![⟨1 / 4, 0⟩, ⟨1 / 4, 0⟩]
    let θ : (j : Fin 1) → Fin (1 + j.1) → FieldExponent := fun _ _ ↦ ⟨3 / 4, 1⟩
    (σ 0).floor = 0 ∧
      ¬ Integrable (neretinTriangleIntegrand 2 σ τ θ) volume := by
  intro σ τ θ
  have hfloor : (σ 0).floor = 0 := by
    rw [FieldExponent.floor_eq_fst_sub]; norm_num [σ]
  refine ⟨hfloor, ?_⟩
  rw [integrable_neretinTriangleIntegrand_iff (by omega)]
  rintro ⟨_, hσ, _, _, _⟩
  linarith [hσ 0]

/-- Boundary sharpness witness at `n = 2`: reaching the upper row-sum threshold
`(σ 1 + τ 1 + θ 0 0).floor = 1` while all individual floors lie strictly in `(0, 1)` destroys
Lebesgue integrability of `neretinTriangleIntegrand`. -/
theorem not_integrable_neretinTriangleIntegrand_row_sum_one_witness :
    let σ : Fin 2 → FieldExponent := ![⟨3 / 4, 1⟩, ⟨1 / 4, 0⟩]
    let τ : Fin 2 → FieldExponent := ![⟨1 / 4, 0⟩, ⟨1 / 4, 0⟩]
    let θ : (j : Fin 1) → Fin (1 + j.1) → FieldExponent := fun _ _ ↦ ⟨1, 1⟩
    (σ 1 + τ 1 + θ 0 0).floor = 1 ∧
      ¬ Integrable (neretinTriangleIntegrand 2 σ τ θ) volume := by
  intro σ τ θ
  have hsum1 : (σ 1 + τ 1 + θ 0 0).floor = 1 := by
    rw [FieldExponent.floor_add, FieldExponent.floor_add]
    simp only [FieldExponent.floor_eq_fst_sub, σ, τ, θ, Matrix.cons_val_one]; norm_num
  refine ⟨hsum1, ?_⟩
  rw [integrable_neretinTriangleIntegrand_iff (by omega)]
  rintro ⟨_, _, _, _, hrow⟩
  have hr1 := hrow 1
  rw [dite_eq_right (by norm_num)] at hr1
  change (σ 1 + τ 1 + ∑ α : Fin 1, θ 0 α).floor < 1 at hr1
  rw [Fin.sum_univ_one, hsum1] at hr1
  exact lt_irrefl (1 : ℝ) hr1

end Papers.arxiv_2212_09112
