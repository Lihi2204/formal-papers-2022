module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06385.VoronoiDescent
public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet
public import TauCeti.NumberTheory.NumberField.Units.Torsion

import TauCeti.NumberTheory.NumberField.Quadratic.Norm

/-!
# Real Quadratic Embeddings, Fundamental Units, and Reduced Unary Forms

This module sets up the general real-embedding identities, fundamental-unit sign normalization, and
reduction-domain criteria for arbitrary totally real quadratic number fields `K`:

- `Papers.arxiv_2207_06385.exists_two_ringHom_real_of_finrank_eq_two`: a totally real quadratic
  field has two distinct real embeddings `σ₁ ≠ σ₂` covering `K →+* ℝ`.
- `Papers.arxiv_2207_06385.exists_fundamentalUnit_quadratic`: existence of a fundamental unit
  `u` generating `(𝓞 K)ˣ` modulo `torsion K` with `1 < σ₁ (u : K)`.
- `Papers.arxiv_2207_06385.isReducedUnary_iff_fundamental_quadratic`: Lemma 1 characterizing
  `IsReducedUnary` via `u^2` and `u^{-2}`.
- `Papers.arxiv_2207_06385.isReducedUnary_iff_ratio_bounds`: coordinate-ratio characterization
  `((σ₁ u)^2)⁻¹ * σ₁ a ≤ σ₂ a ≤ (σ₁ u)^2 * σ₁ a` for `a ∈ reductionDomain K`.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 2.1 (Lemma 1 and
  inequality `(ineq1)`).

## Formalization Notes

None.
-/

public section

open NumberField NumberField.Units Module Polynomial
open scoped NumberField

namespace Papers.arxiv_2207_06385

section RealQuadraticEmbeddings

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- A totally real quadratic number field admits two distinct real embeddings covering all real
embeddings `K →+* ℝ`. -/
theorem exists_two_ringHom_real_of_finrank_eq_two (hdeg : Module.finrank ℚ K = 2) :
    ∃ σ₁ σ₂ : K →+* ℝ, σ₁ ≠ σ₂ ∧ ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂ := by
  classical
  have hcard : (Finset.univ : Finset (K →+* ℝ)).card = 2 := by
    rw [Finset.card_univ, card_ringHom_real, hdeg]
  obtain ⟨σ₁, σ₂, hne, huniv⟩ := Finset.card_eq_two.mp hcard
  refine ⟨σ₁, σ₂, hne, fun σ ↦ ?_⟩
  have hmem : σ ∈ ({σ₁, σ₂} : Finset (K →+* ℝ)) := huniv.symm ▸ Finset.mem_univ σ
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- Over a totally real quadratic field with embeddings `σ₁ ≠ σ₂`, `Algebra.trace ℚ K x` equals
`σ₁ x + σ₂ x` in `ℝ`. -/
theorem trace_eq_add_of_two_ringHom_real {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂)
    (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : ℝ) = σ₁ x + σ₂ x := by
  classical
  have huniv : (Finset.univ : Finset (K →+* ℝ)) = {σ₁, σ₂} := by
    ext σ; simp [hcov σ]
  have h := unaryTrace_eq_sum_real x 1
  rw [unaryTrace_one_right, huniv, Finset.sum_pair hne] at h
  simpa only [map_one, one_pow, mul_one] using h

/-- Over a totally real quadratic field with embeddings `σ₁ ≠ σ₂`, `unaryTrace a x` equals
`σ₁ a * (σ₁ x)^2 + σ₂ a * (σ₂ x)^2` in `ℝ`. -/
theorem unaryTrace_eq_of_two_ringHom_real {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂)
    (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) (a x : K) :
    ((unaryTrace a x : ℚ) : ℝ) = σ₁ a * (σ₁ x) ^ 2 + σ₂ a * (σ₂ x) ^ 2 := by
  classical
  have huniv : (Finset.univ : Finset (K →+* ℝ)) = {σ₁, σ₂} := by
    ext σ; simp [hcov σ]
  rw [unaryTrace_eq_sum_real, huniv, Finset.sum_pair hne]

/-- Over a totally real quadratic field with embeddings `σ₁ ≠ σ₂`, `Algebra.norm ℚ x` equals
`σ₁ x * σ₂ x` in `ℝ`. -/
theorem norm_eq_mul_of_two_ringHom_real {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂)
    (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) (x : K) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = σ₁ x * σ₂ x := by
  classical
  have huniv : (Finset.univ : Finset (K →+* ℝ)) = {σ₁, σ₂} := by
    ext σ; simp [hcov σ]
  rw [prod_ringHom_real_eq_norm, huniv, Finset.prod_pair hne]

/-- In a totally real quadratic field with embeddings `σ₁ ≠ σ₂`, an element `x : K` satisfying
`σ₁ x = σ₂ x` is rational (`Algebra.trace ℚ K x / 2`). -/
theorem eq_ratCast_of_ringHom_real_eq {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂)
    (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) {x : K} (heq : σ₁ x = σ₂ x) :
    x = ((Algebra.trace ℚ K x / 2 : ℚ) : K) := by
  apply σ₁.injective
  have htr := trace_eq_add_of_two_ringHom_real hne hcov x
  rw [← heq] at htr
  rw [map_ratCast, Rat.cast_div, Rat.cast_ofNat, htr]
  ring

/-- For any integer unit `v : (𝓞 K)ˣ` in a totally real quadratic field with embeddings
`σ₁ ≠ σ₂`, `(σ₁ (v : K))^2 * (σ₂ (v : K))^2 = 1`. -/
theorem sq_mul_sq_unit_eq_one_of_two_ringHom_real {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂)
    (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) (v : (𝓞 K)ˣ) :
    (σ₁ (v : K)) ^ 2 * (σ₂ (v : K)) ^ 2 = 1 := by
  have hnorm : ((Algebra.norm ℚ ((v : 𝓞 K) : K) : ℚ) : ℝ) = σ₁ (v : K) * σ₂ (v : K) :=
    norm_eq_mul_of_two_ringHom_real hne hcov (v : K)
  have hpm : Algebra.norm ℤ (v : 𝓞 K) = 1 ∨ Algebra.norm ℤ (v : 𝓞 K) = -1 :=
    Int.isUnit_iff.mp ((Units.isUnit v).map (Algebra.norm ℤ))
  have hsq : ((Algebra.norm ℚ ((v : 𝓞 K) : K) : ℚ) : ℝ) ^ 2 = 1 := by
    rw [← Algebra.coe_norm_int]
    rcases hpm with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  rw [hnorm, mul_pow] at hsq
  exact hsq

omit [NumberField K] [IsTotallyReal K] in
/-- Real embedding evaluation on the inverse of an integer unit `u : (𝓞 K)ˣ`. -/
theorem sigma_unit_inv (u : (𝓞 K)ˣ) (σ : K →+* ℝ) :
    σ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (σ (u : K))⁻¹ := by
  have h : σ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * σ (u : K) = 1 := by
    rw [← map_mul, ← map_mul (algebraMap (𝓞 K) K), ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h

omit [NumberField K] [IsTotallyReal K] in
/-- Real embedding evaluation on the square of an integer unit power `(u ^ k) ^ 2`. -/
theorem sigma_unit_zpow_sq (u : (𝓞 K)ˣ) (k : ℤ) (σ : K →+* ℝ) :
    σ ((((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) = ((σ (u : K)) ^ 2) ^ k := by
  have h1 : σ (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) = (σ (u : K)) ^ k := by
    rw [RingOfIntegers.coe_eq_algebraMap, NumberField.Units.coe_zpow, map_zpow₀]
  rw [map_pow, h1, ← zpow_natCast (σ (u : K) ^ k) 2, ← zpow_mul,
    ← zpow_natCast (σ (u : K)) 2, ← zpow_mul, mul_comm k ((2 : ℕ) : ℤ)]

/-- Pairs a chosen real embedding `σ₁ : K →+* ℝ` with its quadratic Galois conjugate
`σ₂ = σ₁ ∘ quadraticConj`, establishing distinctness, exhaustion, and swap identities. -/
theorem exists_ringHom_real_pair_with_conj (hdeg : Module.finrank ℚ K = 2)
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (σ₁ : K →+* ℝ) :
    let τ := NumberField.quadraticConj hmin hgen
    let σ₂ := σ₁.comp τ.toRingHom
    σ₁ ≠ σ₂ ∧ (∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) ∧ (∀ x : K, σ₁ (τ x) = σ₂ x) ∧
      (∀ x : K, σ₂ (τ x) = σ₁ x) := by
  let τ := NumberField.quadraticConj hmin hgen
  let σ₂ : K →+* ℝ := σ₁.comp τ.toRingHom
  have hne : σ₁ ≠ σ₂ := by
    intro heq
    have hθ : σ₁ (θ : K) = σ₂ (θ : K) := congrArg (fun f : K →+* ℝ ↦ f (θ : K)) heq
    have hτθ : σ₂ (θ : K) = -σ₁ (θ : K) := by
      simp [σ₂, τ, NumberField.quadraticConj_gen]
    have h0 : σ₁ (θ : K) = 0 := by linarith
    exact NumberField.coe_gen_ne_zero hmin (σ₁.injective (h0.trans (map_zero σ₁).symm))
  obtain ⟨τ₁, τ₂, hτne, hτcov⟩ := exists_two_ringHom_real_of_finrank_eq_two hdeg
  have hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂ := fun σ ↦ by
    rcases hτcov σ with rfl | rfl <;> rcases hτcov σ₁ with h1 | h1 <;>
      rcases hτcov σ₂ with h2 | h2
    · exact Or.inl h1.symm
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
    · exact absurd (h1.trans h2.symm) hne
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inr h2.symm
    · exact Or.inl h1.symm
    · exact Or.inl h1.symm
  refine ⟨hne, hcov, fun _ ↦ rfl, fun x ↦ ?_⟩
  change σ₁ (τ (τ x)) = σ₁ x
  rw [NumberField.quadraticConj_involutive hmin hgen x]

end RealQuadraticEmbeddings

section FundamentalUnitAndLemma1

private theorem mul_zpow_add_inv_ge_of_one_step {α₁ α₂ r : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hr : 0 < r) (hplus : α₁ + α₂ ≤ α₁ * r + α₂ * r⁻¹)
    (hminus : α₁ + α₂ ≤ α₁ * r⁻¹ + α₂ * r) (k : ℤ) :
    α₁ + α₂ ≤ α₁ * r ^ k + α₂ * r ^ (-k) := by
  have hnat : ∀ s : ℝ, 0 < s → ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ →
      β₁ + β₂ ≤ β₁ * s + β₂ * s⁻¹ → ∀ n : ℕ, β₁ + β₂ ≤ β₁ * s ^ n + β₂ * (s⁻¹) ^ n := by
    intro s hs β₁ β₂ hβ₁ hβ₂ hstep n
    induction n with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      have hsne : s ≠ 0 := hs.ne'
      have hid : (β₁ * s ^ (m + 1) + β₂ * (s⁻¹) ^ (m + 1)) -
          (β₁ * s ^ m + β₂ * (s⁻¹) ^ m) =
          (s - 1) * (β₁ * s ^ m - β₂ * (s⁻¹) ^ (m + 1)) := by
        rw [pow_succ, pow_succ]; field_simp; ring
      have hdiff0 : 0 ≤ (s - 1) * (β₁ - β₂ * s⁻¹) := by
        have : β₁ * s + β₂ * s⁻¹ - (β₁ + β₂) = (s - 1) * (β₁ - β₂ * s⁻¹) := by
          field_simp; ring
        linarith
      rcases lt_trichotomy s 1 with hslt | rfl | hsgt
      · have hm1 : s ^ m ≤ 1 := pow_le_one₀ hs.le hslt.le
        have hinv_ge : 1 ≤ (s⁻¹) ^ m := one_le_pow₀ ((one_le_inv₀ hs).mpr hslt.le)
        have hstep_le : β₁ ≤ β₂ * s⁻¹ := by nlinarith
        have hterm1 : β₁ * s ^ m ≤ β₁ := mul_le_of_le_one_right hβ₁.le hm1
        have hterm2 : β₂ * s⁻¹ ≤ β₂ * (s⁻¹) ^ (m + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (inv_nonneg.mpr hs.le) hinv_ge)
            hβ₂.le
        have hdiff_le : β₁ * s ^ m - β₂ * (s⁻¹) ^ (m + 1) ≤ 0 := by linarith
        linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hslt.le) hdiff_le]
      · simp
      · have hm1 : 1 ≤ s ^ m := one_le_pow₀ hsgt.le
        have hinv_le : (s⁻¹) ^ m ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr hs.le) (inv_le_one_of_one_le₀ hsgt.le)
        have hstep_ge : β₂ * s⁻¹ ≤ β₁ := by nlinarith
        have hterm1 : β₁ ≤ β₁ * s ^ m := le_mul_of_one_le_right hβ₁.le hm1
        have hterm2 : β₂ * (s⁻¹) ^ (m + 1) ≤ β₂ * s⁻¹ := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (inv_nonneg.mpr hs.le) hinv_le)
            hβ₂.le
        have hdiff_ge : 0 ≤ β₁ * s ^ m - β₂ * (s⁻¹) ^ (m + 1) := by linarith
        linarith [mul_nonneg (sub_nonneg.mpr hsgt.le) hdiff_ge]
  cases k with
  | ofNat n =>
    simpa [zpow_natCast, zpow_neg, inv_pow] using hnat r hr α₁ α₂ hα₁ hα₂ hplus n
  | negSucc n =>
    have hinv_r : 0 < r⁻¹ := inv_pos.mpr hr
    have h1 := hnat r⁻¹ hinv_r α₁ α₂ hα₁ hα₂ (by simpa [inv_inv] using hminus) (n + 1)
    rw [Int.negSucc_eq, zpow_neg, neg_neg]
    norm_cast
    simpa [inv_inv, inv_pow] using h1

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

omit [NumberField K] [IsTotallyReal K] in
private theorem sup_torsion_eq_top_of_closure_eq_top {g u : (𝓞 K)ˣ}
    (hg : Subgroup.closure {g} ⊔ NumberField.Units.torsion K = ⊤)
    (hu : u = g ∨ u = -g ∨ u = g⁻¹ ∨ u = -g⁻¹) :
    Subgroup.closure {u} ⊔ NumberField.Units.torsion K = ⊤ := by
  have hm1 : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K :=
    (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by simp⟩)
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Subgroup.closure {g} ⊔ NumberField.Units.torsion K := hg ▸ Subgroup.mem_top x
  rw [Subgroup.mem_sup] at hx ⊢
  obtain ⟨a, ha, ζ, hζ, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
  rcases hu with hu1 | hu1 | hu1 | hu1 <;> rw [hu1]
  · exact ⟨g ^ k, Subgroup.mem_closure_singleton.mpr ⟨k, rfl⟩, ζ, hζ, rfl⟩
  · refine ⟨(-g) ^ k, Subgroup.mem_closure_singleton.mpr ⟨k, rfl⟩,
      (-1 : (𝓞 K)ˣ) ^ k * ζ, Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm1 k) hζ, ?_⟩
    rw [← mul_assoc, ← mul_zpow]; simp
  · refine ⟨(g⁻¹) ^ (-k), Subgroup.mem_closure_singleton.mpr ⟨-k, rfl⟩, ζ, hζ, ?_⟩
    rw [inv_zpow, zpow_neg, inv_inv]
  · refine ⟨(-g⁻¹) ^ (-k), Subgroup.mem_closure_singleton.mpr ⟨-k, rfl⟩,
      (-1 : (𝓞 K)ˣ) ^ (-k) * ζ, Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm1 (-k)) hζ, ?_⟩
    rw [← mul_assoc, ← mul_zpow]
    simp

/-- Every totally real quadratic field admits a fundamental unit `u` generating `(𝓞 K)ˣ` modulo
`torsion K` with `1 < σ₁ (u : K)` for any chosen real embedding `σ₁ : K →+* ℝ`. -/
theorem exists_fundamentalUnit_quadratic (hdeg : Module.finrank ℚ K = 2) (σ₁ : K →+* ℝ) :
    ∃ u : (𝓞 K)ˣ, Subgroup.closure {u} ⊔ NumberField.Units.torsion K = ⊤ ∧
      1 < σ₁ (u : K) := by
  let w : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp σ₁)
  have hw : w.IsReal := IsTotallyReal.isReal w
  have hr : NumberField.Units.rank K = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hdeg hw
  let i0 : Fin (NumberField.Units.rank K) := ⟨0, by omega⟩
  have hfund : Subgroup.closure {NumberField.Units.fundSystem K i0} ⊔
      NumberField.Units.torsion K = ⊤ := by
    have : Nonempty (Fin (NumberField.Units.rank K)) := ⟨i0⟩
    have hrange : Set.range (NumberField.Units.fundSystem K) =
        {NumberField.Units.fundSystem K i0} :=
      Set.range_eq_singleton fun j ↦ congrArg (NumberField.Units.fundSystem K) (Fin.ext (by omega))
    simpa only [hrange] using NumberField.Units.closure_fundSystem_sup_torsion_eq_top (K := K)
  let g := NumberField.Units.fundSystem K i0
  have hg_not_tor : g ∉ NumberField.Units.torsion K :=
    NumberField.Units.fundSystem_notMem_torsion i0
  have hg_ne0 : σ₁ (g : K) ≠ 0 :=
    (map_ne_zero σ₁).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero g))
  have hg_sq_ne : (σ₁ (g : K)) ^ 2 ≠ 1 := by
    intro hsq1
    have hg2 : g ^ 2 = 1 := Units.ext (RingOfIntegers.coe_injective (σ₁.injective (by
      simpa [RingOfIntegers.coe_eq_algebraMap, map_pow, map_one] using hsq1)))
    exact hg_not_tor
      ((CommGroup.mem_torsion g).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, hg2⟩))
  have hg_abs_ne : |σ₁ (g : K)| ≠ 1 := fun habs ↦ hg_sq_ne (by rw [← sq_abs, habs, one_pow])
  rcases lt_or_gt_of_ne hg_abs_ne with hlt | hgt
  · rcases lt_or_gt_of_ne hg_ne0 with hneg | hpos
    · refine ⟨-g⁻¹, sup_torsion_eq_top_of_closure_eq_top hfund (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      have h1 := sigma_unit_inv g σ₁
      have h2 : σ₁ (((-g⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = -(σ₁ (g : K))⁻¹ := by
        change σ₁ (-(((g⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) = -(σ₁ (g : K))⁻¹
        rw [map_neg, h1]
      rw [h2]
      have habs : -1 < σ₁ (g : K) := (abs_lt.mp hlt).1
      have hneg_inv : 1 < (-σ₁ (g : K))⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
      linarith [show -(σ₁ (g : K))⁻¹ = (-σ₁ (g : K))⁻¹ by rw [inv_neg]]
    · refine ⟨g⁻¹, sup_torsion_eq_top_of_closure_eq_top hfund (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      rw [sigma_unit_inv g σ₁]
      exact (one_lt_inv₀ hpos).mpr (abs_lt.mp hlt).2
  · rcases lt_or_gt_of_ne hg_ne0 with hneg | hpos
    · refine ⟨-g, sup_torsion_eq_top_of_closure_eq_top hfund (Or.inr (Or.inl rfl)), ?_⟩
      have h1 : σ₁ ((-g : (𝓞 K)ˣ) : K) = -σ₁ (g : K) := by
        change σ₁ (-((g : 𝓞 K) : K)) = _; rw [map_neg]
      rw [h1]
      rcases lt_abs.mp hgt with h | h <;> linarith
    · exact ⟨g, hfund, by rcases lt_abs.mp hgt with h | h <;> linarith⟩

/-- **Lemma 1**: in a totally real quadratic field `K`, if `u : (𝓞 K)ˣ` generates
the unit group modulo `torsion K`, then a totally positive `a : K` is reduced (`IsReducedUnary a`)
if and only if `Tr(a) ≤ Tr(a u^2)` and `Tr(a) ≤ Tr(a u^{-2})`. -/
theorem isReducedUnary_iff_fundamental_quadratic (hdeg : Module.finrank ℚ K = 2)
    {u : (𝓞 K)ˣ} (hu : Subgroup.closure {u} ⊔ NumberField.Units.torsion K = ⊤)
    {a : K} (ha : IsTotallyPositive a) :
    IsReducedUnary a ↔
      Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) ∧
      Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) := by
  rw [isReducedUnary_iff]
  refine ⟨fun h ↦ ⟨h.2 u, h.2 u⁻¹⟩, fun ⟨hplus, hminus⟩ ↦ ⟨ha, fun v ↦ ?_⟩⟩
  have hv_mem : v ∈ Subgroup.closure {u} ⊔ NumberField.Units.torsion K := hu ▸ Subgroup.mem_top v
  rw [Subgroup.mem_sup] at hv_mem
  obtain ⟨g, hg, ζ, hζ, rfl⟩ := hv_mem
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp hg
  obtain ⟨σ₁, σ₂, hne, hcov⟩ := exists_two_ringHom_real_of_finrank_eq_two hdeg
  let w : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp σ₁)
  have hζ_cases := TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal
    (IsTotallyReal.isReal w) ⟨ζ, hζ⟩
  have hζ_sq : (((ζ : 𝓞 K) : K)) ^ 2 = 1 := by
    rcases hζ_cases with h1 | hm1
    · rw [show (ζ : (𝓞 K)ˣ) = 1 from h1]; simp
    · rw [show (ζ : (𝓞 K)ˣ) = -1 from hm1]; simp
  have hv_sq : (((u ^ k * ζ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 = (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by
    have hcoe : (((u ^ k * ζ : (𝓞 K)ˣ) : 𝓞 K) : K) =
        (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ζ : 𝓞 K) : K) := by
      rw [Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul,
        RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
    rw [hcoe, mul_pow, hζ_sq, mul_one]
  rw [hv_sq, ← Rat.cast_le (K := ℝ)]
  rw [trace_eq_add_of_two_ringHom_real hne hcov a,
    trace_eq_add_of_two_ringHom_real hne hcov (a * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2)]
  have hprod : (σ₁ (u : K)) ^ 2 * (σ₂ (u : K)) ^ 2 = 1 :=
    sq_mul_sq_unit_eq_one_of_two_ringHom_real hne hcov u
  have hσ₂_eq : (σ₂ (u : K)) ^ 2 = ((σ₁ (u : K)) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hz₁ : σ₁ ((((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) = ((σ₁ (u : K)) ^ 2) ^ k :=
    sigma_unit_zpow_sq u k σ₁
  have hz₂ : σ₂ ((((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) = ((σ₁ (u : K)) ^ 2) ^ (-k) := by
    rw [sigma_unit_zpow_sq u k σ₂, hσ₂_eq, inv_zpow, ← zpow_neg]
  rw [map_mul, map_mul, hz₁, hz₂]
  have hplusR : σ₁ a + σ₂ a ≤ σ₁ a * ((σ₁ (u : K)) ^ 2) + σ₂ a * ((σ₁ (u : K)) ^ 2)⁻¹ := by
    have h := Rat.cast_le (K := ℝ).mpr hplus
    rwa [trace_eq_add_of_two_ringHom_real hne hcov a,
      trace_eq_add_of_two_ringHom_real hne hcov (a * ((u : 𝓞 K) : K) ^ 2), map_mul, map_pow,
      map_mul, map_pow, hσ₂_eq] at h
  have hminusR : σ₁ a + σ₂ a ≤ σ₁ a * ((σ₁ (u : K)) ^ 2)⁻¹ + σ₂ a * ((σ₁ (u : K)) ^ 2) := by
    have h := Rat.cast_le (K := ℝ).mpr hminus
    have hu1 : σ₁ ((((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) = ((σ₁ (u : K)) ^ 2)⁻¹ := by simp
    have hu2 : σ₂ ((((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) = (σ₁ (u : K)) ^ 2 := by simp [hσ₂_eq]
    rwa [trace_eq_add_of_two_ringHom_real hne hcov a,
      trace_eq_add_of_two_ringHom_real hne hcov (a * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2),
      map_mul, map_mul, hu1, hu2] at h
  exact mul_zpow_add_inv_ge_of_one_step (ha.pos_of_ringHom_real σ₁) (ha.pos_of_ringHom_real σ₂)
    (sq_pos_iff.mpr ((map_ne_zero σ₁).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u))))
    hplusR hminusR k

/-- Coordinate-ratio characterization of `IsReducedUnary` in a real quadratic field:
`((σ₁ u)^2)⁻¹ * σ₁ a ≤ σ₂ a ≤ (σ₁ u)^2 * σ₁ a`. -/
theorem isReducedUnary_iff_ratio_bounds (hdeg : Module.finrank ℚ K = 2)
    {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂) (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂)
    {u : (𝓞 K)ˣ} (hu : Subgroup.closure {u} ⊔ NumberField.Units.torsion K = ⊤)
    (hu_gt : 1 < (σ₁ (u : K)) ^ 2) {a : K} (ha : IsTotallyPositive a) :
    IsReducedUnary a ↔
      ((σ₁ (u : K)) ^ 2)⁻¹ * σ₁ a ≤ σ₂ a ∧ σ₂ a ≤ (σ₁ (u : K)) ^ 2 * σ₁ a := by
  rw [isReducedUnary_iff_fundamental_quadratic hdeg hu ha]
  have hprod : (σ₁ (u : K)) ^ 2 * (σ₂ (u : K)) ^ 2 = 1 :=
    sq_mul_sq_unit_eq_one_of_two_ringHom_real hne hcov u
  have hσ₂_eq : (σ₂ (u : K)) ^ 2 = ((σ₁ (u : K)) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hu1 : σ₁ ((((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) = ((σ₁ (u : K)) ^ 2)⁻¹ := by simp
  have hu2 : σ₂ ((((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) = (σ₁ (u : K)) ^ 2 := by simp [hσ₂_eq]
  set r : ℝ := (σ₁ (u : K)) ^ 2
  have hrpos : 0 < r := by positivity
  have hr1 : 0 < r - 1 := sub_pos.mpr hu_gt
  have hiff_plus : Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) ↔
      σ₂ a ≤ r * σ₁ a := by
    rw [← Rat.cast_le (K := ℝ), trace_eq_add_of_two_ringHom_real hne hcov,
      trace_eq_add_of_two_ringHom_real hne hcov, map_mul, map_pow, map_mul, map_pow, hσ₂_eq]
    have hid : σ₁ a * r + σ₂ a * r⁻¹ - (σ₁ a + σ₂ a) = (r - 1) * (σ₁ a - r⁻¹ * σ₂ a) := by
      have : r ≠ 0 := hrpos.ne'; field_simp; ring
    have hmul : σ₁ a + σ₂ a ≤ σ₁ a * r + σ₂ a * r⁻¹ ↔ r⁻¹ * σ₂ a ≤ σ₁ a := by
      refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [mul_nonneg hr1.le (sub_nonneg.mpr h)]⟩
      have hprod_le : 0 ≤ (r - 1) * (σ₁ a - r⁻¹ * σ₂ a) := by linarith
      nlinarith
    rw [hmul, inv_mul_le_iff₀ hrpos]
  have hiff_minus :
      Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) ↔
        r⁻¹ * σ₁ a ≤ σ₂ a := by
    rw [← Rat.cast_le (K := ℝ), trace_eq_add_of_two_ringHom_real hne hcov,
      trace_eq_add_of_two_ringHom_real hne hcov, map_mul, map_mul, hu1, hu2]
    have hid : σ₁ a * r⁻¹ + σ₂ a * r - (σ₁ a + σ₂ a) = (r - 1) * (σ₂ a - r⁻¹ * σ₁ a) := by
      have : r ≠ 0 := hrpos.ne'; field_simp; ring
    refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [mul_nonneg hr1.le (sub_nonneg.mpr h)]⟩
    have hprod_le : 0 ≤ (r - 1) * (σ₂ a - r⁻¹ * σ₁ a) := by linarith
    nlinarith
  rw [hiff_plus, hiff_minus, and_comm]

end FundamentalUnitAndLemma1

end Papers.arxiv_2207_06385
