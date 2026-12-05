module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.ReverseDuality

/-!
# N-Shock Reverse Duality (`Theo:TRDNshock`), `N = L` Criterion, and Boundary Counterexamples

Reverse duality for the `N`-particle shock exclusion process (`arXiv:2211.02844v1`, Sections
2.3.3, 3, and 4.4):

1. **`N = L` criterion and blocking-measure stationarity**:
   `Papers.arxiv_2211_02844.reverseDual_nShock_eq_len_iff` proves that at `N = L`,
   `ShockConfig L L` is `Unique` and `shockMatrix = 0`, so reverse duality holds iff
   `αβ/(γδ) = q^{-2(L-1)}`; `Papers.arxiv_2211_02844.vecMul_asepMatrix_blocking_of_inManifoldBM`
   gives stationarity and zero bulk/boundary currents of the `N = L` blocking measure under
   `InManifoldBM 1 L`.
2. **Sharp `Theo:TRDNshock` equivalence (`1 ≤ N < L`)**:
   `Papers.arxiv_2211_02844.reverseDual_nShock_iff` establishes
   `IsReverseDualOperator Q W R ↔ IsShockStable r ℓ ρ ∧ InManifoldBM 1 N r ℓ α β γ δ` for
   interior distinct bulk densities `ρ j ∈ (0, 1)`.
3. **Domain-boundary counterexamples (`N = L` and `ρ_N ∈ {0, 1}` for `N ≥ 2`)**:
   `Papers.arxiv_2211_02844.erratum_trdNshock_eq_len_counterexample` exhibits `L = N = 2`
   witnesses where `IsReverseDualOperator Q W R` holds both while `¬ InManifoldB 2` /
   `¬ InManifoldBM 1 2` and while `¬ IsShockStable`;
   `Papers.arxiv_2211_02844.erratum_trdNshock_boundary_density_counterexample` exhibits
   `L = 3, N = 2` (`1 ≤ N < L`) with distinct `ρ j ∈ [0, 1]` (`ρ_2 = 1`) and positive denominators
   where `d_2 = 0` collapses `R = 0`, so `IsReverseDualOperator Q W R` holds while both
   `IsShockStable` and `InManifoldBM 1 2` fail.

## Main declarations

- `Papers.arxiv_2211_02844.reverseDual_nShock_eq_len_iff`
- `Papers.arxiv_2211_02844.vecMul_asepMatrix_blocking_of_inManifoldBM`
- `Papers.arxiv_2211_02844.reverseDual_nShock_iff`
- `Papers.arxiv_2211_02844.erratum_trdNshock_eq_len_counterexample`
- `Papers.arxiv_2211_02844.erratum_trdNshock_boundary_density_counterexample`

## Source correspondence

`main.tex`:
- Section 2.3.3 (ll. 991–993):
  `Papers.arxiv_2211_02844.vecMul_asepMatrix_blocking_of_inManifoldBM`.
- `\label{Theo:TRDNshock}` (ll. 1400–1425, 2234–2445):
  `Papers.arxiv_2211_02844.reverseDual_nShock_iff`,
  `Papers.arxiv_2211_02844.reverseDual_nShock_eq_len_iff`,
  `Papers.arxiv_2211_02844.erratum_trdNshock_eq_len_counterexample`,
  `Papers.arxiv_2211_02844.erratum_trdNshock_boundary_density_counterexample`.

## Formalization notes

**`Theo:TRDNshock` backward `iff` domain-boundary hypotheses (`N = L` and `ρ_j ∈ {0, 1}` for
`N ≥ 2`)**: (a) when `N = L`, `ShockConfig L L` is `Unique` and `shockMatrix = 0`, so
`IsReverseDualOperator` reduces to `αβ/(γδ) = q^{-2(L-1)}` without requiring `InManifoldB L` or
`IsShockStable` (`Papers.arxiv_2211_02844.reverseDual_nShock_eq_len_iff`,
`Papers.arxiv_2211_02844.erratum_trdNshock_eq_len_counterexample`); (b) for `1 ≤ N < L` with
`N ≥ 2`, allowing `ρ_j ∈ [0, 1]` as in `Def:shockprocess` lets `ρ_N = 1` give `d_N = 0` while
`1 ≤ (x.pos (N - 1)).val` for every `x : ShockConfig L N`, collapsing `R = 0` so `R W = Qᵀ R` holds
without `IsShockStable` or `InManifoldBM 1 N`
(`Papers.arxiv_2211_02844.erratum_trdNshock_boundary_density_counterexample`). The sharp `iff`
holds for all `1 ≤ N < L` with interior distinct bulk densities `0 < ρ_j < 1`, `ρ_{i+1} ≠ ρ_i`
(`Papers.arxiv_2211_02844.reverseDual_nShock_iff`; see `Papers/arxiv_2211_02844/README.md`
`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix ProbabilityTheory

/-! ### 1. Exact `N = L` reverse-duality criterion and blocking stationarity -/

section EqLenAndBlocking

private lemma hMinusMat_mulVec_shockDensity1' {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    hMinusMat r ℓ α γ *ᵥ bernoulliMarginal (shockDensity1 α γ) =
      ((r - ℓ) * shockDensity1 α γ) • (fun b : Bool ↦ if b then (1 : ℝ) else 0) := by
  ext s; have hsum : α + γ ≠ 0 := by linarith
  cases s <;> simp [Matrix.mulVec, dotProduct, hMinusMat_apply, shockDensity1_def,
    bernoulliMarginal_false, bernoulliMarginal_true] <;> field_simp <;> ring

private lemma hPlusMat_mulVec_of_fugacity_eq_div' {r ℓ β δ p : ℝ} (hβ : 0 < β) (hp1 : p ≠ 1)
    (hz : fugacity p = δ / β) :
    hPlusMat r ℓ β δ *ᵥ bernoulliMarginal p =
      (-(r - ℓ) * p) • (fun b : Bool ↦ if b then (1 : ℝ) else 0) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [fugacity_def] at hz
  have hcross : β * p = δ * (1 - p) := by field_simp at hz; linarith
  ext s
  cases s <;> simp [Matrix.mulVec, dotProduct, hPlusMat_apply, bernoulliMarginal_false,
    bernoulliMarginal_true] <;> linarith

private lemma hBulkMat_mulVec_shockStar_pair {r ℓ α γ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hα : 0 < α) (hγ : 0 < γ) (k : ℕ) :
    let p₀ := shockDensityStar α γ r ℓ k
    let p₁ := shockDensityStar α γ r ℓ (k + 1)
    let e1 : Bool → ℝ := fun b ↦ if b then 1 else 0
    hBulkMat r ℓ *ᵥ pairKet (bernoulliMarginal p₀) (bernoulliMarginal p₁) =
      ((r - ℓ) * p₁) • pairKet (bernoulliMarginal p₀) e1 -
        ((r - ℓ) * p₀) • pairKet e1 (bernoulliMarginal p₁) := by
  intro p₀ p₁ e1
  have h0a := shockDensityStar_pos hα hγ hr hℓ k
  have h0b := shockDensityStar_lt_one hα hγ hr hℓ k
  have h1a := shockDensityStar_pos hα hγ hr hℓ (k + 1)
  have h1b := shockDensityStar_lt_one hα hγ hr hℓ (k + 1)
  have he1t : e1 true = 1 := rfl
  have he1f : e1 false = 0 := rfl
  have ha : bernoulliMarginal p₀ false * bernoulliMarginal p₀ true ≠ 0 := by
    rw [bernoulliMarginal_false, bernoulliMarginal_true]
    exact mul_ne_zero (sub_pos.mpr h0b).ne' h0a.ne'
  have hat : bernoulliMarginal p₁ false * bernoulliMarginal p₁ true ≠ 0 := by
    rw [bernoulliMarginal_false, bernoulliMarginal_true]
    exact mul_ne_zero (sub_pos.mpr h1b).ne' h1a.ne'
  have hdet1 : vecDet (bernoulliMarginal p₀) e1 ≠ 0 := by
    rw [vecDet_def, bernoulliMarginal_false, bernoulliMarginal_true, he1t, he1f]
    have h := (sub_pos.mpr h0b).ne'
    linarith
  have hdet2 : vecDet (bernoulliMarginal p₁) e1 ≠ 0 := by
    rw [vecDet_def, bernoulliMarginal_false, bernoulliMarginal_true, he1t, he1f]
    have h := (sub_pos.mpr h1b).ne'
    linarith
  have hstepS := isShockStableStep_shockDensityStar hr hℓ hα hγ k
  have hproj := (hBulkMat_proj_C_iff hr hℓ ha hat hdet1 hdet2).mpr hstepS.2.2.2.2
  have hdt : ∀ p, dBulkTildeVec r ℓ (bernoulliMarginal p) e1 = 0 := fun p ↦ by
    rw [dBulkTildeVec_def, he1f]; ring
  have hdb : ∀ p, p ≠ 1 → dBulkVec r ℓ (bernoulliMarginal p) e1 = (r - ℓ) * p := fun p hp ↦ by
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
    rw [dBulkVec_def, vecDet_def, bernoulliMarginal_false, bernoulliMarginal_true, he1t, he1f]
    have hden : (1 - p) * 1 - p * 0 = 1 - p := by ring
    rw [hden]; field_simp
  rw [hdt p₀, hdt p₁, hdb p₁ h1b.ne, hdb p₀ h0b.ne, sub_self, zero_smul, zero_sub, neg_smul,
    neg_neg] at hproj
  exact hproj

/-- Exact `N = L` reverse-duality criterion (`2 ≤ L`): at `N = L`, `ShockConfig L L` is `Unique`
and `shockMatrix = 0`, so `IsReverseDualOperator` holds iff `αβ/(γδ) = q^{-2(L-1)}`
(regardless of `InManifoldB L` or `IsShockStable`). -/
theorem reverseDual_nShock_eq_len_iff {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (L + 1) → ℝ} (hρ : ∀ j : Fin (L + 1), 0 < ρ j ∧ ρ j < 1)
    (hstep : ∀ i : Fin L, ρ i.succ ≠ ρ i.castSucc) :
    let ρStar : Fin L → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    IsReverseDualOperator (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
        (asepMatrix hL r ℓ α β γ δ) (shockDualityMatrix (shockAsyms r ℓ ρ) ρ ρStar) ↔
      α * β / (γ * δ) = asepQ r ℓ ^ (-(2 * ((L : ℤ) - 1))) := by
  intro ρStar
  have hd_pos : ∀ i : Fin L, 0 < shockAsyms r ℓ ρ i :=
    shockAsyms_pos_of_bulk hne hρ hstep
  have hrevQ : IsReversibleMeasure
      (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
      (shockRevWeight (shockAsyms r ℓ ρ)) :=
    isReversibleMeasure_shockMatrix_of_bulk hne hρ hstep
  have hw_ne : ∀ x : ShockConfig L L, shockRevWeight (shockAsyms r ℓ ρ) x ≠ 0 := fun x ↦
    (shockRevWeight_pos hd_pos x).ne'
  have hQ0 : shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L = 0 := by
    ext x y
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    rw [shockMatrix_diag, Matrix.zero_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [shockTotalRate_apply, shockLeftRate_apply, shockRightRate_apply]
    have hnoL : ¬ CanHopLeft x i := fun hCL ↦ hopLeft_ne_self x i hCL (Subsingleton.elim _ _)
    have hnoR : ¬ CanHopRight x i := fun hCR ↦ hopRight_ne_self x i hCR (Subsingleton.elim _ _)
    rw [ite_eq_right hnoL, ite_eq_right hnoR, add_zero]
  have hiff_H : IsReverseDualOperator
      (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
      (asepMatrix hL r ℓ α β γ δ) (shockDualityMatrix (shockAsyms r ℓ ρ) ρ ρStar) ↔
      asepHamiltonian hL r ℓ α β γ δ *ᵥ
        ketProd (fun m ↦ bernoulliMarginal (ρStar m)) = 0 := by
    constructor
    · intro hR
      have hInt := intertwine_of_isReversibleMeasure_of_isReverseDualOperator hrevQ hw_ne hR
      have hH := (intertwine_iff_asepHamiltonian hL r ℓ α β γ δ _ _).mp hInt default
      rw [hQ0] at hH
      simpa [shockMeasureVec_of_eq_len] using hH
    · intro hH
      refine isReverseDualOperator_of_intertwine hrevQ ?_
      change shockMeasureMatrix (L := L) ρ ρStar * asepMatrix hL r ℓ α β γ δ =
        shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L *
          shockMeasureMatrix (L := L) ρ ρStar
      rw [intertwine_iff_asepHamiltonian hL r ℓ α β γ δ]
      intro x
      rw [Subsingleton.elim x default, hQ0]
      have hrow : shockMeasureMatrix (L := L) ρ ρStar default =
          ketProd (fun m ↦ bernoulliMarginal (ρStar m)) := by
        ext η; rw [shockMeasureMatrix_apply, shockMeasureVec_of_eq_len]
      rw [hrow]
      simpa using hH
  rw [hiff_H]
  have hρS_lt : ∀ i : Fin L, ρStar i < 1 := fun i ↦ shockDensityStar_lt_one hα hγ hr hℓ i.val
  have hrat_iff : α * β / (γ * δ) = asepQ r ℓ ^ (-(2 * ((L : ℤ) - 1))) ↔
      fugacity (ρStar ⟨L - 1, by omega⟩) = δ / β := by
    have hq := asepQ_ne_zero hr hℓ
    have hz : fugacity (ρStar ⟨L - 1, by omega⟩) =
        (α / γ) * (asepQ r ℓ ^ (-(2 * ((L : ℤ) - 1))))⁻¹ := by
      dsimp [ρStar]
      rw [fugacity_shockDensityStar hα.le hγ, shockFugacityStar_def, _root_.zpow_neg, inv_inv,
        ← zpow_natCast]
      congr 2; push_cast [show 1 ≤ L by omega]; ring
    rw [hz]
    constructor
    · intro h; rw [← h]; field_simp
    · intro h
      have hpow : asepQ r ℓ ^ (-(2 * ((L : ℤ) - 1))) ≠ 0 := zpow_ne_zero _ hq
      field_simp at h ⊢; linarith
  rw [hrat_iff]
  constructor
  · intro hH
    have h0 := congrFun hH (fun _ ↦ false)
    rw [asepHamiltonian_mulVec_ketProd_allFalse] at h0
    have hst0 : ρStar ⟨0, by omega⟩ = shockDensity1 α γ := by
      dsimp [ρStar]; exact shockDensityStar_zero hγ.ne' (by linarith)
    have hbd0 : α * bernoulliMarginal (ρStar ⟨0, by omega⟩) false -
        γ * bernoulliMarginal (ρStar ⟨0, by omega⟩) true = 0 := by
      rw [hst0, bernoulliMarginal_false, bernoulliMarginal_true, shockDensity1_def]
      have hsum : α + γ ≠ 0 := by linarith
      field_simp; ring
    have hprod_ne : ∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
        bernoulliMarginal (ρStar j) false ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [bernoulliMarginal_false]; exact (sub_pos.mpr (hρS_lt j)).ne'
    rw [hbd0, zero_mul, zero_add] at h0
    have hbdL : δ * bernoulliMarginal (ρStar ⟨L - 1, by omega⟩) false -
        β * bernoulliMarginal (ρStar ⟨L - 1, by omega⟩) true = 0 :=
      (mul_eq_zero.mp h0).resolve_left hprod_ne
    rw [bernoulliMarginal_false, bernoulliMarginal_true] at hbdL
    rw [fugacity_def]
    have h1 : 1 - ρStar ⟨L - 1, by omega⟩ ≠ 0 := (sub_pos.mpr (hρS_lt _)).ne'
    field_simp; linarith
  · intro hz_eq
    refine asepHamiltonian_mulVec_eq_len_ket hL r ℓ α β γ δ ρStar ?_ ?_ ?_
    · have hst0 : ρStar ⟨0, by omega⟩ = shockDensity1 α γ := by
        dsimp [ρStar]; exact shockDensityStar_zero hγ.ne' (by linarith)
      rw [hst0]; exact hMinusMat_mulVec_shockDensity1' hα hγ
    · exact hPlusMat_mulVec_of_fugacity_eq_div' hβ (hρS_lt _).ne hz_eq
    · intro k hk; exact hBulkMat_mulVec_shockStar_pair hr hℓ hne hα hγ k.val

/-- Stationarity and zero bulk/boundary currents of the `N = L` blocking measure under
`InManifoldBM 1 L`. -/
theorem vecMul_asepMatrix_blocking_of_inManifoldBM {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hBM : InManifoldBM 1 L r ℓ α β γ δ) (ρ : Fin (L + 1) → ℝ) :
    let ρStar : Fin L → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    let μ := shockMeasureVec (default : ShockConfig L L) ρ ρStar
    μ ᵥ* asepMatrix hL r ℓ α β γ δ = 0 ∧
      (∀ (k : Fin L) (hk : k.val + 1 < L),
        ∑ η : SpinConfig L, μ η * instCurrBulk r ℓ k hk η = 0) ∧
      (∑ η : SpinConfig L, μ η * leftCurr α γ (by omega) η = 0) ∧
      (∑ η : SpinConfig L, μ η * rightCurr β δ (by omega) η = 0) := by
  intro ρStar μ
  have hrat := alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM hr hℓ hα hβ hγ hδ hBM
  have hρS_lt : ∀ i : Fin L, ρStar i < 1 := fun i ↦ shockDensityStar_lt_one hα hγ hr hℓ i.val
  have hμ_eq : μ = ketProd (fun m ↦ bernoulliMarginal (ρStar m)) :=
    shockMeasureVec_of_eq_len (default : ShockConfig L L) ρ ρStar
  have hz_last : fugacity (ρStar ⟨L - 1, by omega⟩) = δ / β := by
    dsimp [ρStar]
    rw [fugacity_shockDensityStar hα.le hγ, shockFugacityStar_def, ← zpow_natCast,
      show ((2 * (L - 1) : ℕ) : ℤ) = 2 * ((L : ℤ) - ((1 : ℕ) : ℤ)) by
        push_cast [show 1 ≤ L by omega]; ring]
    have hinv : asepQ r ℓ ^ (2 * ((L : ℤ) - ((1 : ℕ) : ℤ))) = (α * β / (γ * δ))⁻¹ := by
      rw [hrat, _root_.zpow_neg, inv_inv]
    rw [hinv, inv_div]; field_simp
  have hstat : μ ᵥ* asepMatrix hL r ℓ α β γ δ = 0 := by
    rw [← generatorHamiltonian_mulVec_eq_zero_iff, Matrix.generatorHamiltonian_def,
      ← asepHamiltonian_def, hμ_eq]
    refine asepHamiltonian_mulVec_eq_len_ket hL r ℓ α β γ δ ρStar ?_ ?_ ?_
    · have hst0 : ρStar ⟨0, by omega⟩ = shockDensity1 α γ := by
        dsimp [ρStar]; exact shockDensityStar_zero hγ.ne' (by linarith)
      rw [hst0]; exact hMinusMat_mulVec_shockDensity1' hα hγ
    · exact hPlusMat_mulVec_of_fugacity_eq_div' hβ (hρS_lt _).ne hz_last
    · intro k hk; exact hBulkMat_mulVec_shockStar_pair hr hℓ hne hα hγ k.val
  refine ⟨hstat, ?_, ?_, ?_⟩
  · intro k hk
    rw [hμ_eq, expectation_instCurrBulk_ketProd r ℓ k hk _
      (fun _ ↦ bernoulliMarginal_false_add_true _) (ρStar k) (ρStar ⟨k.val + 1, hk⟩) rfl rfl]
    linarith [shockStep_ratio_eq hr hℓ (isShockStableStep_shockDensityStar hr hℓ hα hγ k.val)]
  · rw [hμ_eq, expectation_leftCurr_ketProd (by omega) α γ _
      (fun _ ↦ bernoulliMarginal_false_add_true _) (ρStar ⟨0, by omega⟩) rfl]
    have hst0 : ρStar ⟨0, by omega⟩ = shockDensity1 α γ := by
      dsimp [ρStar]; exact shockDensityStar_zero hγ.ne' (by linarith)
    rw [hst0, shockDensity1_def]; have hsum : α + γ ≠ 0 := by linarith
    field_simp; ring
  · rw [hμ_eq, expectation_rightCurr_ketProd (by omega) β δ _
      (fun _ ↦ bernoulliMarginal_false_add_true _) (ρStar ⟨L - 1, by omega⟩) rfl]
    rw [fugacity_def] at hz_last
    have h1 : 1 - ρStar ⟨L - 1, by omega⟩ ≠ 0 := (sub_pos.mpr (hρS_lt _)).ne'
    field_simp at hz_last ⊢; linarith

end EqLenAndBlocking

/-! ### 2. `N`-shock reverse duality (`Theo:TRDNshock`, `1 ≤ N < L`) and boundary cases -/

section NShockReverseDuality

private def xSplit {L N : ℕ} (hNL : N < L) (k : ℕ) : ShockConfig L N where
  pos j := if j.val < k then ⟨j.val, by omega⟩ else ⟨L - N + j.val, by omega⟩
  strictMono := by
    intro a b hab
    have ha : a.val < b.val := Fin.lt_def.mp hab
    change (if a.val < k then _ else _) < (if b.val < k then _ else _)
    split_ifs <;> simp only [Fin.lt_def] <;> omega

private lemma xSplit_pos_lt {L N : ℕ} (hNL : N < L) {k : ℕ} {j : Fin N}
    (hj : j.val < k) : (xSplit hNL k).pos j = ⟨j.val, by omega⟩ :=
  ite_eq_left hj

private lemma xSplit_pos_ge {L N : ℕ} (hNL : N < L) {k : ℕ} {j : Fin N}
    (hj : k ≤ j.val) : (xSplit hNL k).pos j = ⟨L - N + j.val, by omega⟩ :=
  ite_eq_right (not_lt.mpr hj)

private lemma expectations_occInd_at_shock_right {L N : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (dL dR : Fin N → ℝ) {ρ : Fin (N + 1) → ℝ} {ρStar : Fin N → ℝ}
    (hInt : shockMeasureMatrix (L := L) ρ ρStar * asepMatrix hL r ℓ α β γ δ =
      shockMatrix dL dR L * shockMeasureMatrix (L := L) ρ ρStar)
    (x : ShockConfig L N) (i₀ : Fin N) (hnoL : ¬ CanHopLeft x i₀) (hCR : CanHopRight x i₀) :
    ∑ η : SpinConfig L, shockMeasureVec x ρ ρStar η *
        asepGenerator hL r ℓ α β γ δ (fun ζ ↦ occInd (ζ (x.pos i₀))) η =
      dR i₀ * (ρ i₀.castSucc - ρStar i₀) := by
  let Q := shockMatrix dL dR L
  have hrow : ∑ y : ShockConfig L N, Q x y = 0 := by
    dsimp [Q]; rw [shockMatrix_def]; exact sum_jumpRateMatrix_row _ x
  have hexp := expectations_of_intertwine hL hInt x (fun ζ ↦ occInd (ζ (x.pos i₀)))
  simp only [shockMeasureMatrix_apply, sum_shockMeasureVec_mul_occInd] at hexp
  have hshift : ∑ y : ShockConfig L N, Q x y * shockSiteDensity y ρ ρStar (x.pos i₀) =
      ∑ y : ShockConfig L N, Q x y *
        (shockSiteDensity y ρ ρStar (x.pos i₀) - shockSiteDensity x ρ ρStar (x.pos i₀)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, zero_mul, sub_zero]
  rw [hexp, hshift]
  let y₀ := hopRight x i₀ hCR
  refine (Finset.sum_eq_single y₀ (fun y _ hy ↦ ?_) (by simp)).trans ?_
  · by_cases hyx : y = x
    · subst hyx; simp
    · by_cases hL' : ∃ j : Fin N, ∃ h : CanHopLeft x j, y = hopLeft x j h
      · obtain ⟨j, hj, rfl⟩ := hL'
        have hji : j ≠ i₀ := fun heq ↦ hnoL (heq ▸ hj)
        have h1 : shockSiteDensity (hopLeft x j hj) ρ ρStar (x.pos i₀) = ρStar i₀ := by
          rw [← hopLeft_pos_ne x hj hji.symm, shockSiteDensity_at_shock]
        rw [h1, shockSiteDensity_at_shock, sub_self, mul_zero]
      · by_cases hR' : ∃ j : Fin N, ∃ h : CanHopRight x j, y = hopRight x j h
        · obtain ⟨j, hj, rfl⟩ := hR'
          have hji : j ≠ i₀ := fun heq ↦ hy (by subst heq; rfl)
          have h1 : shockSiteDensity (hopRight x j hj) ρ ρStar (x.pos i₀) = ρStar i₀ := by
            rw [← hopRight_pos_ne x hj hji.symm, shockSiteDensity_at_shock]
          rw [h1, shockSiteDensity_at_shock, sub_self, mul_zero]
        · push Not at hL' hR'
          dsimp only [Q]
          rw [shockMatrix_eq_zero_of_ne dL dR L (Ne.symm hyx) hL' hR', zero_mul]
  · have hy0_Q : Q x y₀ = dR i₀ := shockMatrix_hopRight dL dR L hCR
    have hno : ∀ j : Fin N, y₀.pos j ≠ x.pos i₀ := fun j hj ↦ by
      by_cases hji : j = i₀
      · subst hji; dsimp [y₀] at hj; rw [hopRight_pos_self] at hj
        have hv := congrArg Fin.val hj; dsimp at hv; omega
      · dsimp [y₀] at hj; rw [hopRight_pos_ne x hCR hji] at hj
        exact hji (x.strictMono.injective hj)
    have hgap : shockGapIndex y₀ (x.pos i₀) = i₀.castSucc := by
      rcases Nat.eq_zero_or_pos i₀.val with hi0 | hi_pos
      · have hi0' : i₀ = ⟨0, lt_of_le_of_lt (Nat.zero_le _) i₀.isLt⟩ := Fin.ext hi0
        have hlt0 : x.pos i₀ < y₀.pos ⟨0, lt_of_le_of_lt (Nat.zero_le _) i₀.isLt⟩ := by
          rw [← hi0']; dsimp [y₀]; rw [hopRight_pos_self, Fin.lt_def]; dsimp; omega
        rw [shockGapIndex_lt_first (lt_of_le_of_lt (Nat.zero_le _) i₀.isLt) y₀ hlt0]
        ext; exact hi0.symm
      · let im : Fin N := ⟨i₀.val - 1, by omega⟩
        have him_lt : im.val + 1 < N := by dsimp [im]; omega
        have him_succ : (⟨im.val + 1, him_lt⟩ : Fin N) = i₀ := Fin.ext (by dsimp [im]; omega)
        have him_ne : im ≠ i₀ := Fin.ext_iff.ne.mpr (by dsimp [im]; omega)
        have h1 : y₀.pos im < x.pos i₀ := by
          dsimp [y₀]; rw [hopRight_pos_ne x hCR him_ne]
          exact x.strictMono (Fin.lt_def.mpr (by dsimp [im]; omega))
        have h2 : x.pos i₀ < y₀.pos ⟨im.val + 1, him_lt⟩ := by
          rw [him_succ]; dsimp [y₀]; rw [hopRight_pos_self, Fin.lt_def]; dsimp; omega
        rw [shockGapIndex_between y₀ him_lt h1 h2]
        ext; dsimp [im]; omega
    rw [hy0_Q, shockSiteDensity_of_forall_ne y₀ ρ ρStar hno, hgap, shockSiteDensity_at_shock]

/-- Sharp reverse-duality characterization (`1 ≤ N < L`) for interior distinct bulk densities
`ρ j ∈ (0, 1)` and `ρ i.succ ≠ ρ i.castSucc`. -/
theorem reverseDual_nShock_iff {L N : ℕ} (hN : 1 ≤ N) (hNL : N < L) {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hρ : ∀ j : Fin (N + 1), 0 < ρ j ∧ ρ j < 1)
    (hstep : ∀ i : Fin N, ρ i.succ ≠ ρ i.castSucc) :
    let hL : 2 ≤ L := by omega
    let ρStar : Fin N → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    IsReverseDualOperator (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
        (asepMatrix hL r ℓ α β γ δ) (shockDualityMatrix (shockAsyms r ℓ ρ) ρ ρStar) ↔
      IsShockStable r ℓ ρ ∧ InManifoldBM 1 N r ℓ α β γ δ := by
  intro hL ρStar
  constructor
  · intro hRev
    let dL := shockLeftRates r ℓ ρ
    let dR := shockRightRates r ℓ ρ
    let d := shockAsyms r ℓ ρ
    let Q := shockMatrix dL dR L
    let W := asepMatrix hL r ℓ α β γ δ
    let H := asepHamiltonian hL r ℓ α β γ δ
    have hd_pos : ∀ i : Fin N, 0 < d i := shockAsyms_pos_of_bulk hne hρ hstep
    have hrevQ : IsReversibleMeasure Q (shockRevWeight d) :=
      isReversibleMeasure_shockMatrix_of_bulk hne hρ hstep
    have hInt : shockMeasureMatrix (L := L) ρ ρStar * W = Q * shockMeasureMatrix (L := L) ρ ρStar :=
      intertwine_of_isReversibleMeasure_of_isReverseDualOperator hrevQ
        (fun x ↦ (shockRevWeight_pos hd_pos x).ne') hRev
    have hH : ∀ x : ShockConfig L N, H *ᵥ shockMeasureVec x ρ ρStar =
        -∑ y : ShockConfig L N, Q x y • shockMeasureVec y ρ ρStar :=
      (intertwine_iff_asepHamiltonian hL r ℓ α β γ δ _ _).mp hInt
    have hρS_pos : ∀ i : Fin N, 0 < ρStar i := fun i ↦ shockDensityStar_pos hα hγ hr hℓ i.val
    have hρS_lt : ∀ i : Fin N, ρStar i < 1 := fun i ↦ shockDensityStar_lt_one hα hγ hr hℓ i.val
    -- 1. xMin at allFalse => fugacity (ρ (Fin.last N)) = kappaPlus r ℓ β δ
    let xMin : ShockConfig L N := xSplit hNL N
    have hxMin_pos : ∀ i : Fin N, xMin.pos i = ⟨i.val, by omega⟩ := fun i ↦
      xSplit_pos_lt hNL i.isLt
    have hsite_xMin : ∀ k : Fin L, shockSiteDensity xMin ρ ρStar k =
        if hk : k.val < N then ρStar ⟨k.val, hk⟩ else ρ (Fin.last N) := fun k ↦ by
      by_cases hk : k.val < N
      · have hsh : xMin.pos ⟨k.val, hk⟩ = k := Fin.ext (by rw [hxMin_pos])
        rw [dite_eq_left hk]
        conv_lhs => arg 4; rw [← hsh]
        rw [shockSiteDensity_at_shock]
      · have hno : ∀ j : Fin N, xMin.pos j ≠ k := fun j hj ↦ by
          rw [hxMin_pos] at hj; have hv := congrArg Fin.val hj; dsimp at hv; omega
        have hgap : shockGapIndex xMin k = Fin.last N :=
          shockGapIndex_gt_last hN xMin (by
            rw [hxMin_pos]; exact Fin.lt_def.mpr (by dsimp; omega))
        rw [dite_eq_right hk, shockSiteDensity_of_forall_ne xMin ρ ρStar hno, hgap]
    have hxMin_CR : CanHopRight xMin ⟨N - 1, by omega⟩ :=
      ⟨by rw [hxMin_pos]; dsimp; omega, fun hlt ↦ by dsimp at hlt; omega⟩
    have hxMin_noL : ∀ j : Fin N, ¬ CanHopLeft xMin j := fun j hCL ↦ by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
      · have := hCL.1; rw [hxMin_pos] at this; dsimp at this; omega
      · have := hCL.2 hj_pos; rw [hxMin_pos, hxMin_pos] at this; dsimp at this; omega
    have hxMin_noR : ∀ j : Fin N, j ≠ ⟨N - 1, by omega⟩ → ¬ CanHopRight xMin j :=
        fun j hj hCR ↦ by
      have hjN : j.val + 1 < N := by
        have := j.isLt; have : j.val ≠ N - 1 := fun hv ↦ hj (Fin.ext hv); omega
      have := hCR.2 hjN; rw [hxMin_pos, hxMin_pos] at this; dsimp at this; omega
    let yMin := hopRight xMin ⟨N - 1, by omega⟩ hxMin_CR
    have hmin_Q : (-∑ y : ShockConfig L N, Q xMin y • shockMeasureVec y ρ ρStar) (fun _ ↦ false) =
        dR ⟨N - 1, by omega⟩ * (shockMeasureVec xMin ρ ρStar (fun _ ↦ false) -
          shockMeasureVec yMin ρ ρStar (fun _ ↦ false)) := by
      have hQ_single : ∑ y : ShockConfig L N, Q xMin y • shockMeasureVec y ρ ρStar =
          dR ⟨N - 1, by omega⟩ • (shockMeasureVec yMin ρ ρStar - shockMeasureVec xMin ρ ρStar) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xMin),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨hopRight_ne_self xMin _ hxMin_CR, Finset.mem_univ yMin⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase xMin).erase yMin,
            Q xMin y • shockMeasureVec y ρ ρStar = 0 := Finset.sum_eq_zero fun y hy ↦ by
          have hy_y0 := (Finset.mem_erase.mp hy).1
          have hy_x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          dsimp only [Q]
          rw [shockMatrix_eq_zero_of_ne dL dR L hy_x.symm
            (fun j hCL ↦ absurd hCL (hxMin_noL j))
            (fun j hCR ↦ by
              rcases eq_or_ne j ⟨N - 1, by omega⟩ with rfl | hj
              · exact fun h ↦ hy_y0 (h.trans rfl)
              · exact absurd hCR (hxMin_noR j hj)), zero_smul]
        have hdiag : Q xMin xMin = -dR ⟨N - 1, by omega⟩ := by
          dsimp only [Q]
          rw [shockMatrix_diag, ← Finset.add_sum_erase Finset.univ _
            (Finset.mem_univ ⟨N - 1, by omega⟩)]
          have hsum0 : ∑ i ∈ Finset.univ.erase ⟨N - 1, by omega⟩, shockTotalRate dL dR xMin i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [shockTotalRate_apply, shockLeftRate_apply, shockRightRate_apply,
                ite_eq_right (hxMin_noL i), ite_eq_right (hxMin_noR i (Finset.ne_of_mem_erase hi)),
                add_zero]
          rw [hsum0, add_zero, shockTotalRate_apply, shockLeftRate_apply, shockRightRate_apply,
            ite_eq_right (hxMin_noL _), ite_eq_left hxMin_CR, zero_add]
        rw [hrest, add_zero, hdiag]
        dsimp only [Q]
        rw [shockMatrix_hopRight dL dR L hxMin_CR, neg_smul, smul_sub]
        abel
      rw [hQ_single]; simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    let kNm1 : Fin L := ⟨N - 1, by omega⟩
    let kN : Fin L := ⟨N, by omega⟩
    have hne_NN : kN ≠ kNm1 := Fin.ext_iff.ne.mpr (by dsimp [kN, kNm1]; omega)
    have hmem_NN : kNm1 ∈ Finset.univ.erase kN :=
      Finset.mem_erase.mpr ⟨hne_NN.symm, Finset.mem_univ kNm1⟩
    let Q_prod : ℝ := ∏ j ∈ (Finset.univ.erase kN).erase kNm1,
      bernoulliMarginal (shockSiteDensity xMin ρ ρStar j) false
    have hμMin_f : shockMeasureVec xMin ρ ρStar (fun _ ↦ false) =
        Q_prod * (1 - ρStar ⟨N - 1, by omega⟩) * (1 - ρ (Fin.last N)) := by
      rw [shockMeasureVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kN),
        ← Finset.mul_prod_erase _ _ hmem_NN, hsite_xMin kN, dite_eq_right (by dsimp [kN]; omega),
        hsite_xMin kNm1, dite_eq_left (by dsimp [kNm1]; omega),
        bernoulliMarginal_false, bernoulliMarginal_false]
      change (1 - ρ (Fin.last N)) * ((1 - ρStar ⟨N - 1, by omega⟩) * Q_prod) = _
      ring
    have hμyMin_f : shockMeasureVec yMin ρ ρStar (fun _ ↦ false) =
        Q_prod * (1 - ρ (⟨N - 1, by omega⟩ : Fin N).castSucc) *
          (1 - ρStar ⟨N - 1, by omega⟩) := by
      rw [shockMeasureVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kN),
        ← Finset.mul_prod_erase _ _ hmem_NN]
      have hpos_val : (xMin.pos ⟨N - 1, by omega⟩).val = N - 1 :=
        congrArg Fin.val (hxMin_pos ⟨N - 1, by omega⟩)
      have htgt : (⟨(xMin.pos ⟨N - 1, by omega⟩).val + 1, hxMin_CR.1⟩ : Fin L) = kN :=
        Fin.ext (by dsimp [kN]; omega)
      have hpos : xMin.pos ⟨N - 1, by omega⟩ = kNm1 := hxMin_pos _
      have hrest : ∏ j ∈ (Finset.univ.erase kN).erase kNm1,
            bernoulliMarginal (shockSiteDensity yMin ρ ρStar j) false = Q_prod :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hj1 := (Finset.mem_erase.mp hj).1
          have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [shockSiteDensity_hopRight xMin ⟨N - 1, by omega⟩ hxMin_CR ρ ρStar j,
            htgt, hpos, ite_eq_right hj2, ite_eq_right hj1]
      have hkN_y : shockSiteDensity yMin ρ ρStar kN = ρStar ⟨N - 1, by omega⟩ := by
        rw [shockSiteDensity_hopRight xMin ⟨N - 1, by omega⟩ hxMin_CR ρ ρStar kN,
          ite_eq_left htgt.symm]
      have hkNm1_y : shockSiteDensity yMin ρ ρStar kNm1 =
          ρ (⟨N - 1, by omega⟩ : Fin N).castSucc := by
        rw [shockSiteDensity_hopRight xMin ⟨N - 1, by omega⟩ hxMin_CR ρ ρStar kNm1,
          ite_eq_right (by rw [htgt]; exact hne_NN.symm), ite_eq_left hpos.symm]
      rw [hrest, hkN_y, hkNm1_y, bernoulliMarginal_false, bernoulliMarginal_false]; ring
    have hP_min : (∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
          bernoulliMarginal (shockSiteDensity xMin ρ ρStar j) false) =
        Q_prod * (1 - ρStar ⟨N - 1, by omega⟩) := by
      have hmul : (∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
            bernoulliMarginal (shockSiteDensity xMin ρ ρStar j) false) *
            (1 - ρ (Fin.last N)) =
          Q_prod * (1 - ρStar ⟨N - 1, by omega⟩) * (1 - ρ (Fin.last N)) := by
        rw [← hμMin_f, shockMeasureVec_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨L - 1, by omega⟩),
          hsite_xMin ⟨L - 1, by omega⟩, dite_eq_right (by dsimp; omega),
          bernoulliMarginal_false, mul_comm]
      exact mul_right_cancel₀ (sub_pos.mpr (hρ (Fin.last N)).2).ne' hmul
    have hH_min := congrFun (hH xMin) (fun _ ↦ false)
    rw [shockMeasureVec_def, asepHamiltonian_mulVec_ketProd_allFalse] at hH_min
    have hmin_0 : α * bernoulliMarginal (shockSiteDensity xMin ρ ρStar ⟨0, by omega⟩) false -
        γ * bernoulliMarginal (shockSiteDensity xMin ρ ρStar ⟨0, by omega⟩) true = 0 := by
      rw [hsite_xMin ⟨0, by omega⟩, dite_eq_left (show 0 < N by omega)]
      have hst0 : ρStar ⟨0, by omega⟩ = shockDensity1 α γ := by
        dsimp [ρStar]; exact shockDensityStar_zero hγ.ne' (by linarith)
      rw [hst0, bernoulliMarginal_false, bernoulliMarginal_true, shockDensity1_def]
      have hsum : α + γ ≠ 0 := by linarith
      field_simp; ring
    rw [hmin_0, zero_mul, zero_add, hP_min, hsite_xMin ⟨L - 1, by omega⟩,
      dite_eq_right (by dsimp; omega), bernoulliMarginal_false, bernoulliMarginal_true,
      hmin_Q, hμMin_f, hμyMin_f] at hH_min
    have hQ_prod_ne : Q_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [hsite_xMin j, bernoulliMarginal_false]
      by_cases hj : j.val < N
      · rw [dite_eq_left hj]; exact (sub_pos.mpr (hρS_lt _)).ne'
      · rw [dite_eq_right hj]; exact (sub_pos.mpr (hρ (Fin.last N)).2).ne'
    have hfac_min_ne : Q_prod * (1 - ρStar ⟨N - 1, by omega⟩) ≠ 0 :=
      mul_ne_zero hQ_prod_ne (sub_pos.mpr (hρS_lt _)).ne'
    have hbdN : δ * (1 - ρ (Fin.last N)) - β * ρ (Fin.last N) =
        dR ⟨N - 1, by omega⟩ *
          (ρ (⟨N - 1, by omega⟩ : Fin N).castSucc - ρ (Fin.last N)) := by
      have hclr : (Q_prod * (1 - ρStar ⟨N - 1, by omega⟩)) *
          ((δ * (1 - ρ (Fin.last N)) - β * ρ (Fin.last N)) -
            dR ⟨N - 1, by omega⟩ *
              (ρ (⟨N - 1, by omega⟩ : Fin N).castSucc - ρ (Fin.last N))) = 0 := by
        linear_combination hH_min
      exact sub_eq_zero.mp ((mul_eq_zero.mp hclr).resolve_left hfac_min_ne)
    have hdR_last : dR ⟨N - 1, by omega⟩ *
          (ρ (⟨N - 1, by omega⟩ : Fin N).castSucc - ρ (Fin.last N)) =
        -(r - ℓ) * ρ (Fin.last N) * (1 - ρ (Fin.last N)) := by
      have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := Fin.ext (by simp; omega)
      have hneL := hstep ⟨N - 1, by omega⟩
      rw [hsucc] at hneL
      change shockRightRates r ℓ ρ ⟨N - 1, by omega⟩ * _ = _
      rw [shockRightRates_apply, shockJumpRight_def, asepCurrent_def, hsucc]
      have hne0 : ρ (Fin.last N) - ρ (⟨N - 1, by omega⟩ : Fin N).castSucc ≠ 0 :=
        sub_ne_zero.mpr hneL
      field_simp; ring
    rw [hdR_last] at hbdN
    have hfgN : fugacity (ρ (Fin.last N)) = kappaPlus r ℓ β δ :=
      ((kappaPlus_eq_fugacity_iff (r := r) (ℓ := ℓ) hβ hδ (hρ (Fin.last N)).1
        (hρ (Fin.last N)).2).mpr (by linarith)).symm
    -- 2. xMax at allFalse => α β / (γ δ) = q ^ (-(2 * (N - 1)))
    let xMax : ShockConfig L N := xSplit hNL 0
    have hxMax_pos : ∀ i : Fin N, xMax.pos i = ⟨L - N + i.val, by omega⟩ := fun i ↦
      xSplit_pos_ge hNL (Nat.zero_le _)
    have hsite_xMax : ∀ k : Fin L, shockSiteDensity xMax ρ ρStar k =
        if hk : L - N ≤ k.val then ρStar ⟨k.val - (L - N), by omega⟩ else ρ 0 := fun k ↦ by
      by_cases hk : L - N ≤ k.val
      · have hsh : xMax.pos ⟨k.val - (L - N), by omega⟩ = k :=
          Fin.ext (by rw [hxMax_pos]; dsimp; omega)
        rw [dite_eq_left hk]
        conv_lhs => arg 4; rw [← hsh]
        rw [shockSiteDensity_at_shock]
      · have hno : ∀ j : Fin N, xMax.pos j ≠ k := fun j hj ↦ by
          rw [hxMax_pos] at hj; have hv := congrArg Fin.val hj; dsimp at hv; omega
        have hgap : shockGapIndex xMax k = 0 :=
          shockGapIndex_lt_first hN xMax (by
            rw [hxMax_pos]; exact Fin.lt_def.mpr (by dsimp; omega))
        rw [dite_eq_right hk, shockSiteDensity_of_forall_ne xMax ρ ρStar hno, hgap]
    have hxMax_CL : CanHopLeft xMax ⟨0, hN⟩ :=
      ⟨by rw [hxMax_pos]; dsimp; omega, fun h0 ↦ by dsimp at h0; omega⟩
    have hxMax_noR : ∀ j : Fin N, ¬ CanHopRight xMax j := fun j hCR ↦ by
      rcases eq_or_ne j.val (N - 1) with hjN | hjN
      · have := hCR.1; rw [hxMax_pos] at this; dsimp at this; omega
      · have := hCR.2 (by have := j.isLt; omega); rw [hxMax_pos, hxMax_pos] at this
        dsimp at this; omega
    have hxMax_noL : ∀ j : Fin N, j ≠ ⟨0, hN⟩ → ¬ CanHopLeft xMax j := fun j hj hCL ↦ by
      have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun hv ↦ hj (Fin.ext hv)
      have := hCL.2 hj0; rw [hxMax_pos, hxMax_pos] at this; dsimp at this; omega
    let yMax := hopLeft xMax ⟨0, hN⟩ hxMax_CL
    have hmax_Q : (-∑ y : ShockConfig L N, Q xMax y • shockMeasureVec y ρ ρStar) (fun _ ↦ false) =
        dL ⟨0, hN⟩ * (shockMeasureVec xMax ρ ρStar (fun _ ↦ false) -
          shockMeasureVec yMax ρ ρStar (fun _ ↦ false)) := by
      have hQ_single : ∑ y : ShockConfig L N, Q xMax y • shockMeasureVec y ρ ρStar =
          dL ⟨0, hN⟩ • (shockMeasureVec yMax ρ ρStar - shockMeasureVec xMax ρ ρStar) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xMax),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨hopLeft_ne_self xMax _ hxMax_CL, Finset.mem_univ yMax⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase xMax).erase yMax,
            Q xMax y • shockMeasureVec y ρ ρStar = 0 := Finset.sum_eq_zero fun y hy ↦ by
          have hy_y0 := (Finset.mem_erase.mp hy).1
          have hy_x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          dsimp only [Q]
          rw [shockMatrix_eq_zero_of_ne dL dR L hy_x.symm
            (fun j hCL ↦ by
              rcases eq_or_ne j ⟨0, hN⟩ with rfl | hj
              · exact fun h ↦ hy_y0 (h.trans rfl)
              · exact absurd hCL (hxMax_noL j hj))
            (fun j hCR ↦ absurd hCR (hxMax_noR j)), zero_smul]
        have hdiag : Q xMax xMax = -dL ⟨0, hN⟩ := by
          dsimp only [Q]
          rw [shockMatrix_diag, ← Finset.add_sum_erase Finset.univ _
            (Finset.mem_univ ⟨0, hN⟩)]
          have hsum0 : ∑ i ∈ Finset.univ.erase ⟨0, hN⟩, shockTotalRate dL dR xMax i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [shockTotalRate_apply, shockLeftRate_apply, shockRightRate_apply,
                ite_eq_right (hxMax_noL i (Finset.ne_of_mem_erase hi)),
                ite_eq_right (hxMax_noR i), add_zero]
          rw [hsum0, add_zero, shockTotalRate_apply, shockLeftRate_apply, shockRightRate_apply,
            ite_eq_left hxMax_CL, ite_eq_right (hxMax_noR _), add_zero]
        rw [hrest, add_zero, hdiag]
        dsimp only [Q]
        rw [shockMatrix_hopLeft dL dR L hxMax_CL, neg_smul, smul_sub]
        abel
      rw [hQ_single]; simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    let kLN1 : Fin L := ⟨L - N - 1, by omega⟩
    let kLN : Fin L := ⟨L - N, by omega⟩
    have hne_LN : kLN1 ≠ kLN := Fin.ext_iff.ne.mpr (by dsimp [kLN1, kLN]; omega)
    have hmem_LN : kLN ∈ Finset.univ.erase kLN1 :=
      Finset.mem_erase.mpr ⟨hne_LN.symm, Finset.mem_univ kLN⟩
    let R_prod : ℝ := ∏ j ∈ (Finset.univ.erase kLN1).erase kLN,
      bernoulliMarginal (shockSiteDensity xMax ρ ρStar j) false
    have hμMax_f : shockMeasureVec xMax ρ ρStar (fun _ ↦ false) =
        R_prod * (1 - ρ 0) * (1 - ρStar ⟨0, hN⟩) := by
      rw [shockMeasureVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kLN1),
        ← Finset.mul_prod_erase _ _ hmem_LN, hsite_xMax kLN1,
        dite_eq_right (by dsimp [kLN1]; omega),
        hsite_xMax kLN, dite_eq_left (by dsimp [kLN]; omega),
        bernoulliMarginal_false, bernoulliMarginal_false]
      have hst : (⟨kLN.val - (L - N), by omega⟩ : Fin N) = ⟨0, hN⟩ :=
        Fin.ext (by dsimp [kLN]; omega)
      rw [hst]
      change (1 - ρ 0) * ((1 - ρStar ⟨0, hN⟩) * R_prod) = _
      ring
    have hμyMax_f : shockMeasureVec yMax ρ ρStar (fun _ ↦ false) =
        R_prod * (1 - ρStar ⟨0, hN⟩) * (1 - ρ (⟨0, hN⟩ : Fin N).succ) := by
      rw [shockMeasureVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kLN1),
        ← Finset.mul_prod_erase _ _ hmem_LN]
      have hpos_val : (xMax.pos ⟨0, hN⟩).val = L - N := congrArg Fin.val (hxMax_pos ⟨0, hN⟩)
      have htgt : (⟨(xMax.pos ⟨0, hN⟩).val - 1,
          by have := (xMax.pos ⟨0, hN⟩).isLt; omega⟩ : Fin L) = kLN1 :=
        Fin.ext (by dsimp [kLN1]; omega)
      have hpos : xMax.pos ⟨0, hN⟩ = kLN := hxMax_pos _
      have hrest : ∏ j ∈ (Finset.univ.erase kLN1).erase kLN,
            bernoulliMarginal (shockSiteDensity yMax ρ ρStar j) false = R_prod :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hj1 := (Finset.mem_erase.mp hj).1
          have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [shockSiteDensity_hopLeft xMax ⟨0, hN⟩ hxMax_CL ρ ρStar j,
            htgt, hpos, ite_eq_right hj2, ite_eq_right hj1]
      have hk1_y : shockSiteDensity yMax ρ ρStar kLN1 = ρStar ⟨0, hN⟩ := by
        rw [shockSiteDensity_hopLeft xMax ⟨0, hN⟩ hxMax_CL ρ ρStar kLN1, ite_eq_left htgt.symm]
      have hk_y : shockSiteDensity yMax ρ ρStar kLN = ρ (⟨0, hN⟩ : Fin N).succ := by
        rw [shockSiteDensity_hopLeft xMax ⟨0, hN⟩ hxMax_CL ρ ρStar kLN,
          ite_eq_right (by rw [htgt]; exact hne_LN.symm), ite_eq_left hpos.symm]
      rw [hrest, hk1_y, hk_y, bernoulliMarginal_false, bernoulliMarginal_false]; ring
    have hP_max0 : (∏ j ∈ Finset.univ.erase ⟨0, by omega⟩,
          bernoulliMarginal (shockSiteDensity xMax ρ ρStar j) false) =
        R_prod * (1 - ρStar ⟨0, hN⟩) := by
      have hmul : (∏ j ∈ Finset.univ.erase ⟨0, by omega⟩,
            bernoulliMarginal (shockSiteDensity xMax ρ ρStar j) false) * (1 - ρ 0) =
          R_prod * (1 - ρ 0) * (1 - ρStar ⟨0, hN⟩) := by
        rw [← hμMax_f, shockMeasureVec_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩),
          hsite_xMax ⟨0, by omega⟩, dite_eq_right (by dsimp; omega),
          bernoulliMarginal_false, mul_comm]
      have hsub : (∏ j ∈ Finset.univ.erase ⟨0, by omega⟩,
            bernoulliMarginal (shockSiteDensity xMax ρ ρStar j) false) * (1 - ρ 0) =
          (R_prod * (1 - ρStar ⟨0, hN⟩)) * (1 - ρ 0) := by linarith
      exact mul_right_cancel₀ (sub_pos.mpr (hρ 0).2).ne' hsub
    have hP_maxL_ne : (∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
          bernoulliMarginal (shockSiteDensity xMax ρ ρStar j) false) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [hsite_xMax j, bernoulliMarginal_false]
        by_cases hj : L - N ≤ j.val
        · rw [dite_eq_left hj]; exact (sub_pos.mpr (hρS_lt _)).ne'
        · rw [dite_eq_right hj]; exact (sub_pos.mpr (hρ 0).2).ne'
    have hH_max := congrFun (hH xMax) (fun _ ↦ false)
    rw [shockMeasureVec_def, asepHamiltonian_mulVec_ketProd_allFalse] at hH_max
    have h0_val : α * (1 - ρ 0) - γ * ρ 0 = (r - ℓ) * ρ 0 * (1 - ρ 0) :=
      ((kappaPlus_eq_inv_fugacity_iff (r := r) (ℓ := ℓ) hα hγ (hρ 0).1 (hρ 0).2).mp
        (by rw [hρ0, fugacity_leftDensity hα hγ, inv_inv])).symm
    have hdL_0 : dL ⟨0, hN⟩ * (ρ 0 - ρ (⟨0, hN⟩ : Fin N).succ) =
        -(r - ℓ) * ρ 0 * (1 - ρ 0) := by
      have h0eq : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
      have hne0 := hstep ⟨0, hN⟩
      rw [h0eq] at hne0
      change shockLeftRates r ℓ ρ ⟨0, hN⟩ * _ = _
      rw [shockLeftRates_apply, shockJumpLeft_def, asepCurrent_def, h0eq]
      have hne' : ρ (⟨0, hN⟩ : Fin N).succ - ρ 0 ≠ 0 := sub_ne_zero.mpr hne0
      field_simp; ring
    have hsite_xMax_0 : shockSiteDensity xMax ρ ρStar ⟨0, by omega⟩ = ρ 0 := by
      rw [hsite_xMax ⟨0, by omega⟩, dite_eq_right (by dsimp; omega)]
    have hsite_xMax_L : shockSiteDensity xMax ρ ρStar ⟨L - 1, by omega⟩ =
        ρStar ⟨N - 1, by omega⟩ := by
      rw [hsite_xMax ⟨L - 1, by omega⟩, dite_eq_left (by dsimp; omega)]
      congr 1; apply Fin.ext; dsimp; omega
    rw [hsite_xMax_0, hsite_xMax_L, bernoulliMarginal_false, bernoulliMarginal_true,
      bernoulliMarginal_false, bernoulliMarginal_true, h0_val, hP_max0, hmax_Q, hμMax_f,
      hμyMax_f] at hH_max
    have hcancel_max : dL ⟨0, hN⟩ * (R_prod * (1 - ρ 0) * (1 - ρStar ⟨0, hN⟩) -
          R_prod * (1 - ρStar ⟨0, hN⟩) * (1 - ρ (⟨0, hN⟩ : Fin N).succ)) =
        (r - ℓ) * ρ 0 * (1 - ρ 0) * (R_prod * (1 - ρStar ⟨0, hN⟩)) := by
      calc dL ⟨0, hN⟩ * (R_prod * (1 - ρ 0) * (1 - ρStar ⟨0, hN⟩) -
              R_prod * (1 - ρStar ⟨0, hN⟩) * (1 - ρ (⟨0, hN⟩ : Fin N).succ))
          = -(dL ⟨0, hN⟩ * (ρ 0 - ρ (⟨0, hN⟩ : Fin N).succ)) *
              (R_prod * (1 - ρStar ⟨0, hN⟩)) := by ring
        _ = _ := by rw [hdL_0]; ring
    rw [hcancel_max] at hH_max
    have hbd_Slast : δ * (1 - ρStar ⟨N - 1, by omega⟩) - β * ρStar ⟨N - 1, by omega⟩ = 0 := by
      have hclr : (∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
            bernoulliMarginal (shockSiteDensity xMax ρ ρStar j) false) *
          (δ * (1 - ρStar ⟨N - 1, by omega⟩) - β * ρStar ⟨N - 1, by omega⟩) = 0 := by
        linear_combination hH_max
      exact (mul_eq_zero.mp hclr).resolve_left hP_maxL_ne
    have hfgS_last : fugacity (ρStar ⟨N - 1, by omega⟩) = δ / β := by
      rw [fugacity_def]
      have h1 : 1 - ρStar ⟨N - 1, by omega⟩ ≠ 0 := (sub_pos.mpr (hρS_lt _)).ne'
      field_simp; linarith
    have hrat : α * β / (γ * δ) = asepQ r ℓ ^ (-(2 * ((N : ℤ) - 1))) := by
      dsimp [ρStar] at hfgS_last
      rw [fugacity_shockDensityStar hα.le hγ, shockFugacityStar_def] at hfgS_last
      have hq := asepQ_ne_zero hr hℓ
      have hexp : ((2 * (N - 1) : ℕ) : ℤ) = 2 * ((N : ℤ) - 1) := by push_cast [hN]; ring
      rw [← zpow_natCast (asepQ r ℓ), hexp] at hfgS_last
      have hpow : asepQ r ℓ ^ (2 * ((N : ℤ) - 1)) ≠ 0 := zpow_ne_zero _ hq
      rw [_root_.zpow_neg]
      field_simp at hfgS_last ⊢; linarith
    -- 3. Descending induction from i = N - 1 down to 0 via xLeft i
    have hq_ne : asepQ r ℓ ≠ 0 := asepQ_ne_zero hr hℓ
    have hdesc : ∀ k : ℕ, k ≤ N → ∀ i : Fin N, N - k ≤ i.val →
        IsShockStableStep r ℓ (ρ i.castSucc) (ρ i.succ) ∧
          fugacity (ρ i.castSucc) =
            asepQ r ℓ ^ (-(2 * ((N : ℤ) - i.val))) * kappaPlus r ℓ β δ := by
      intro k
      induction k with
      | zero => intro _ i hi; exfalso; have := i.isLt; omega
      | succ k ih =>
          intro hk i hi
          rcases lt_or_eq_of_le hi with hlt | heq
          · exact ih (Nat.le_of_succ_le hk) i (by omega)
          · have hsucc_eq : fugacity (ρ i.succ) =
                asepQ r ℓ ^ (-(2 * ((N : ℤ) - (i.val + 1)))) * kappaPlus r ℓ β δ := by
              by_cases hiN : i.val + 1 = N
              · have hsL : i.succ = Fin.last N := Fin.ext (by simp [hiN])
                have hiZ : (N : ℤ) - ((i.val : ℤ) + 1) = 0 := by omega
                rw [hsL, hfgN, hiZ]; simp
              · have hj_lt : i.val + 1 < N := by omega
                have hih := (ih (Nat.le_of_succ_le hk) ⟨i.val + 1, hj_lt⟩ (by dsimp; omega)).2
                have hcast : (⟨i.val + 1, hj_lt⟩ : Fin N).castSucc = i.succ := Fin.ext rfl
                rw [hcast] at hih
                simpa [Nat.cast_add, Nat.cast_one] using hih
            have hS_eq : fugacity (ρStar i) =
                asepQ r ℓ ^ (-(2 * ((N : ℤ) - (i.val + 1)))) * (δ / β) := by
              dsimp [ρStar]
              rw [fugacity_shockDensityStar hα.le hγ, shockFugacityStar_def]
              have hαγ : α / γ = (δ / β) * asepQ r ℓ ^ (-(2 * ((N : ℤ) - 1))) := by
                have hp : asepQ r ℓ ^ (-(2 * ((N : ℤ) - 1))) ≠ 0 := zpow_ne_zero _ hq_ne
                field_simp at hrat ⊢; linarith
              calc (α / γ) * asepQ r ℓ ^ (2 * i.val)
                  = (asepQ r ℓ ^ (-(2 * ((N : ℤ) - 1))) *
                      asepQ r ℓ ^ ((2 * i.val : ℕ) : ℤ)) * (δ / β) := by
                      rw [hαγ, zpow_natCast]; ring
                _ = asepQ r ℓ ^ (-(2 * ((N : ℤ) - (i.val + 1)))) * (δ / β) := by
                      rw [← zpow_add₀ hq_ne]; congr 2; push_cast; ring
            have hne_z : fugacity (ρ i.succ) ≠ fugacity (ρStar i) := by
              rw [hsucc_eq, hS_eq]
              intro heq_z
              have hkp_eq : kappaPlus r ℓ β δ = δ / β :=
                mul_left_cancel₀ (zpow_ne_zero _ hq_ne) heq_z
              exact kappaPlus_ne_div_of_ne hne hβ hδ hkp_eq
            let xL := xSplit hNL (i.val + 1)
            have hxL_lt : ∀ j : Fin N, j.val ≤ i.val → xL.pos j = ⟨j.val, by omega⟩ :=
              fun j hj ↦ xSplit_pos_lt hNL (by omega)
            have hxL_ge : ∀ j : Fin N, i.val < j.val → xL.pos j = ⟨L - N + j.val, by omega⟩ :=
              fun j hj ↦ xSplit_pos_ge hNL hj
            have hpx : (xL.pos i).val = i.val := congrArg Fin.val (hxL_lt i le_rfl)
            have hxL_noL : ¬ CanHopLeft xL i := fun hCL ↦ by
              rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
              · have := hCL.1; omega
              · have := hCL.2 hi_pos
                have hpm : (xL.pos ⟨i.val - 1, by omega⟩).val = i.val - 1 :=
                  congrArg Fin.val (hxL_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega))
                omega
            have hxL_CR : CanHopRight xL i := by
              refine ⟨by omega, fun hiN ↦ ?_⟩
              have hpn : (xL.pos ⟨i.val + 1, hiN⟩).val = L - N + (i.val + 1) :=
                congrArg Fin.val (hxL_ge ⟨i.val + 1, hiN⟩ (by dsimp; omega))
              omega
            have hL_rhs := expectations_occInd_at_shock_right hL dL dR hInt xL i hxL_noL hxL_CR
            let vL : Fin L → Bool → ℝ := fun m ↦
              bernoulliMarginal (shockSiteDensity xL ρ ρStar m)
            have hvL_norm : ∀ m : Fin L, vL m false + vL m true = 1 :=
              fun _ ↦ bernoulliMarginal_false_add_true _
            have hvL_i : vL (xL.pos i) = bernoulliMarginal (ρStar i) := by
              dsimp [vL]; rw [shockSiteDensity_at_shock]
            have hsite_next : shockSiteDensity xL ρ ρStar ⟨i.val + 1, by omega⟩ = ρ i.succ := by
              have hno : ∀ j : Fin N, xL.pos j ≠ ⟨i.val + 1, by omega⟩ := fun j hj ↦ by
                rcases le_or_gt j.val i.val with hle | hgt
                · rw [hxL_lt j hle] at hj; have hv := congrArg Fin.val hj; dsimp at hv; omega
                · rw [hxL_ge j hgt] at hj; have hv := congrArg Fin.val hj; dsimp at hv; omega
              have hgap : shockGapIndex xL ⟨i.val + 1, by omega⟩ = i.succ := by
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with hiN | hiN
                · have hi_last : (⟨N - 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
                  have hgt : xL.pos ⟨N - 1, by omega⟩ < ⟨i.val + 1, by omega⟩ := by
                    rw [hi_last, hxL_lt i le_rfl, Fin.lt_def]; dsimp; omega
                  rw [shockGapIndex_gt_last hN xL hgt]; ext; dsimp; omega
                · have h1 : xL.pos i < ⟨i.val + 1, by omega⟩ := by
                    rw [hxL_lt i le_rfl, Fin.lt_def]; dsimp; omega
                  have h2 : (⟨i.val + 1, by omega⟩ : Fin L) < xL.pos ⟨i.val + 1, hiN⟩ := by
                    rw [hxL_ge ⟨i.val + 1, hiN⟩ (by dsimp; omega), Fin.lt_def]; dsimp; omega
                  exact shockGapIndex_between xL hiN h1 h2
              rw [shockSiteDensity_of_forall_ne xL ρ ρStar hno, hgap]
            have hvL_next : vL ⟨(xL.pos i).val + 1, by omega⟩ =
                bernoulliMarginal (ρ i.succ) := by
              have hidx : (⟨(xL.pos i).val + 1, by omega⟩ : Fin L) = ⟨i.val + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              dsimp [vL]; rw [hidx, hsite_next]
            have hL_eq : -(r * ρStar i * (1 - ρ i.succ) - ℓ * (1 - ρStar i) * ρ i.succ) =
                dR i * (ρ i.castSucc - ρStar i) := by
              rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
              · have hpos0 : xL.pos i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                have hL_lhs := hL_rhs
                rw [hpos0] at hL_lhs
                simp only [asepGenerator_occInd_left] at hL_lhs
                have hsub : (∑ η : SpinConfig L, ketProd vL η * leftCurr α γ (by omega) η) -
                    ∑ η : SpinConfig L, ketProd vL η *
                      instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η =
                    dR i * (ρ i.castSucc - ρStar i) := by
                  simpa [shockMeasureVec_def, vL, mul_sub, Finset.sum_sub_distrib] using hL_lhs
                have hv0' : vL ⟨0, by omega⟩ = bernoulliMarginal (ρStar i) := by
                  rw [← hpos0]; exact hvL_i
                have hv1' : vL ⟨(⟨0, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ =
                    bernoulliMarginal (ρ i.succ) := by
                  have hidx : (⟨(⟨0, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) =
                      ⟨(xL.pos i).val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx]; exact hvL_next
                rw [expectation_leftCurr_ketProd (by omega) α γ vL hvL_norm (ρStar i) hv0',
                  expectation_instCurrBulk_ketProd r ℓ ⟨0, by omega⟩ (by dsimp; omega) vL hvL_norm
                    (ρStar i) (ρ i.succ) hv0' hv1'] at hsub
                have hst0 : ρStar i = shockDensity1 α γ := by
                  dsimp [ρStar]; rw [hi0]; exact shockDensityStar_zero hγ.ne' (by linarith)
                have hbd0 : α * (1 - ρStar i) - γ * ρStar i = 0 := by
                  rw [hst0, shockDensity1_def]; have hsum : α + γ ≠ 0 := by linarith
                  field_simp; ring
                rwa [hbd0, zero_sub] at hsub
              · have hpos_i : xL.pos i = ⟨i.val, by omega⟩ := hxL_lt i le_rfl
                have hpos_m : xL.pos ⟨i.val - 1, by omega⟩ = ⟨i.val - 1, by omega⟩ :=
                  hxL_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega)
                have hk0 : 0 < (xL.pos i).val := by omega
                have hkL : (xL.pos i).val + 1 < L := by omega
                have hL_lhs := hL_rhs
                simp_rw [asepGenerator_occInd_bulk hL r ℓ α β γ δ hk0 hkL] at hL_lhs
                have hsub : (∑ η : SpinConfig L, ketProd vL η *
                      instCurrBulk r ℓ ⟨(xL.pos i).val - 1, by omega⟩ (by dsimp; omega) η) -
                    ∑ η : SpinConfig L, ketProd vL η *
                      instCurrBulk r ℓ (xL.pos i) hkL η =
                    dR i * (ρ i.castSucc - ρStar i) := by
                  simpa [shockMeasureVec_def, vL, mul_sub, Finset.sum_sub_distrib] using hL_lhs
                have hkm_eq : (⟨(xL.pos i).val - 1, by omega⟩ : Fin L) =
                    xL.pos ⟨i.val - 1, by omega⟩ := Fin.ext (by rw [hpos_m]; dsimp; omega)
                have hkm_succ : (⟨(⟨(xL.pos i).val - 1, by omega⟩ : Fin L).val + 1,
                    by dsimp; omega⟩ : Fin L) = xL.pos i := Fin.ext (by dsimp; omega)
                have hvm : vL ⟨(xL.pos i).val - 1, by omega⟩ =
                    bernoulliMarginal (ρStar ⟨i.val - 1, by omega⟩) := by
                  dsimp [vL]; rw [hkm_eq, shockSiteDensity_at_shock]
                have hvm1 : vL ⟨(⟨(xL.pos i).val - 1, by omega⟩ : Fin L).val + 1,
                    by dsimp; omega⟩ = bernoulliMarginal (ρStar i) := by
                  rw [hkm_succ]; exact hvL_i
                rw [expectation_instCurrBulk_ketProd r ℓ ⟨(xL.pos i).val - 1, by omega⟩
                      (by dsimp; omega) vL hvL_norm (ρStar ⟨i.val - 1, by omega⟩) (ρStar i)
                      hvm hvm1,
                  expectation_instCurrBulk_ketProd r ℓ (xL.pos i) hkL vL hvL_norm
                    (ρStar i) (ρ i.succ) hvL_i hvL_next] at hsub
                have hstepS := isShockStableStep_shockDensityStar hr hℓ hα hγ (i.val - 1)
                have hρS_eq : ρStar ⟨i.val - 1, by omega⟩ = shockDensityStar α γ r ℓ (i.val - 1) :=
                  rfl
                have hρS_eq2 : ρStar i = shockDensityStar α γ r ℓ ((i.val - 1) + 1) := by
                  dsimp [ρStar]; congr 1; omega
                have hcur0 : r * ρStar ⟨i.val - 1, by omega⟩ * (1 - ρStar i) -
                    ℓ * (1 - ρStar ⟨i.val - 1, by omega⟩) * ρStar i = 0 := by
                  rw [hρS_eq, hρS_eq2]; linarith [shockStep_ratio_eq hr hℓ hstepS]
                rwa [hcur0, zero_sub] at hsub
            have hfac := shockCrossFactorRight (hρ i.castSucc).2 (hρ i.succ).2 (hρS_lt i)
              (hstep i) hL_eq
            have hell : ℓ * fugacity (ρ i.succ) = r * fugacity (ρ i.castSucc) :=
              sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne_z))
            have hst_i := isShockStableStep_of_ell_mul_fugacity_eq hr hℓ
              (hρ i.castSucc).1 (hρ i.castSucc).2 (hρ i.succ).1 (hρ i.succ).2 hell
            refine ⟨hst_i, ?_⟩
            have hq_step :
                fugacity (ρ i.castSucc) = asepQ r ℓ ^ (-2 : ℤ) * fugacity (ρ i.succ) := by
              rw [hst_i.2.2.2.2, ← mul_assoc, show (-2 : ℤ) = -(2 : ℕ) by rfl,
                _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero 2 hq_ne), one_mul]
            rw [hq_step, hsucc_eq, ← mul_assoc, ← zpow_add₀ hq_ne]
            congr 1; congr 1; ring
    have hstab : IsShockStable r ℓ ρ := fun i ↦ (hdesc N le_rfl i (by omega)).1
    refine ⟨hstab, (inManifoldBM_iff_inManifoldB_and_rateRatio hr hℓ hα hβ hγ hδ).mpr ⟨?_, hrat⟩⟩
    rw [inManifoldB_iff, ← hfgN, fugacity_last_of_isShockStable hstab, hρ0,
      fugacity_leftDensity hα hγ, mul_comm (kappaPlus r ℓ α γ), mul_assoc,
      inv_mul_cancel₀ (kappaPlus_pos hα hγ).ne', mul_one]
  · rintro ⟨hs, hBM⟩
    exact isReverseDualOperator_nShock_of_isShockStable hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM

/-- Domain-boundary counterexample (`N = L`): at `L = N = 2`,
`(r, ℓ, α, β, γ, δ) = (4, 1, 2, 1 / 2, 2, 2)` satisfies `αβ/(γδ) = q^{-2(L-1)}` with
`leftDensity 4 1 2 2 = 1 / 3 = ρ 0 = ρ' 0`, so `IsReverseDualOperator` holds both with a
shock-stable `ρ = ![1 / 3, 2 / 3, 8 / 9]` while `¬ InManifoldB 2` / `¬ InManifoldBM 1 2`, and with
a non-stable `ρ' = ![1 / 3, 1 / 2, 8 / 9]` satisfying all standing density and positive jump-rate
hypotheses (see `Papers/arxiv_2211_02844/README.md` `## Formalization Notes`). -/
theorem erratum_trdNshock_eq_len_counterexample :
    ∃ (r ℓ α β γ δ : ℝ) (ρ ρ' : Fin 3 → ℝ),
      0 < r ∧ 0 < ℓ ∧ r ≠ ℓ ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      ρ 0 = leftDensity r ℓ α γ ∧
      (∀ j : Fin 3, 0 < ρ j ∧ ρ j < 1) ∧
      (∀ i : Fin 2, ρ i.succ ≠ ρ i.castSucc) ∧
      ρ' 0 = leftDensity r ℓ α γ ∧
      (∀ j : Fin 3, 0 < ρ' j ∧ ρ' j < 1) ∧
      (∀ i : Fin 2, ρ' i.succ ≠ ρ' i.castSucc) ∧
      (∀ i : Fin 2, 0 < shockLeftRates r ℓ ρ i ∧ 0 < shockRightRates r ℓ ρ i) ∧
      (∀ i : Fin 2, 0 < shockLeftRates r ℓ ρ' i ∧ 0 < shockRightRates r ℓ ρ' i) ∧
      IsShockStable r ℓ ρ ∧ ¬ InManifoldB 2 r ℓ α β γ δ ∧ ¬ InManifoldBM 1 2 r ℓ α β γ δ ∧
      IsReverseDualOperator (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) 2)
        (asepMatrix le_rfl r ℓ α β γ δ)
        (shockDualityMatrix (shockAsyms r ℓ ρ) ρ (fun i ↦ shockDensityStar α γ r ℓ i.val)) ∧
      ¬ IsShockStable r ℓ ρ' ∧
      IsReverseDualOperator (shockMatrix (shockLeftRates r ℓ ρ') (shockRightRates r ℓ ρ') 2)
        (asepMatrix le_rfl r ℓ α β γ δ)
        (shockDualityMatrix (shockAsyms r ℓ ρ') ρ'
          (fun i ↦ shockDensityStar α γ r ℓ i.val)) := by
  let ρ : Fin 3 → ℝ := ![1 / 3, 2 / 3, 8 / 9]
  let ρ' : Fin 3 → ℝ := ![1 / 3, 1 / 2, 8 / 9]
  have hsq : Real.sqrt ((2 - 2 + 4 - 1 : ℝ) ^ 2 + 4 * 2 * 2) = 5 := by
    rw [show (2 - 2 + 4 - 1 : ℝ) ^ 2 + 4 * 2 * 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hkp : kappaPlus 4 1 2 2 = 2 := by rw [kappaPlus_def, hsq]; norm_num
  have hq : asepQ 4 1 = 2 := by
    rw [asepQ_def, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ0_left : leftDensity 4 1 2 2 = 1 / 3 := by rw [leftDensity_def, hkp]; norm_num
  have hρ0 : ρ 0 = leftDensity 4 1 2 2 := by simp [ρ, hρ0_left]
  have hρ'0 : ρ' 0 = leftDensity 4 1 2 2 := by simp [ρ', hρ0_left]
  have hρ_mem : ∀ j : Fin 3, 0 < ρ j ∧ ρ j < 1 := fun j ↦ by
    fin_cases j <;> norm_num [ρ]
  have hρ'_mem : ∀ j : Fin 3, 0 < ρ' j ∧ ρ' j < 1 := fun j ↦ by
    fin_cases j <;> norm_num [ρ']
  have hρ_step : ∀ i : Fin 2, ρ i.succ ≠ ρ i.castSucc := fun i ↦ by
    fin_cases i <;> norm_num [ρ]
  have hρ'_step : ∀ i : Fin 2, ρ' i.succ ≠ ρ' i.castSucc := fun i ↦ by
    fin_cases i <;> norm_num [ρ']
  have hrates : ∀ i : Fin 2, 0 < shockLeftRates 4 1 ρ i ∧ 0 < shockRightRates 4 1 ρ i :=
    fun i ↦ by
      fin_cases i <;>
        simp only [shockLeftRates_apply, shockRightRates_apply, shockJumpLeft_def,
          shockJumpRight_def, asepCurrent_def, ρ] <;>
        norm_num
  have hrates' : ∀ i : Fin 2, 0 < shockLeftRates 4 1 ρ' i ∧ 0 < shockRightRates 4 1 ρ' i :=
    fun i ↦ by
      fin_cases i <;>
        simp only [shockLeftRates_apply, shockRightRates_apply, shockJumpLeft_def,
          shockJumpRight_def, asepCurrent_def, ρ'] <;>
        norm_num
  have hrat : (2 : ℝ) * (1 / 2) / (2 * 2) = asepQ 4 1 ^ (-(2 * ((2 : ℤ) - 1))) := by
    rw [hq]; norm_num
  have hstab : IsShockStable 4 1 ρ := fun i ↦ by
    fin_cases i
    · refine ⟨by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], ?_⟩
      rw [hq, fugacity_def, fugacity_def]; norm_num [ρ]
    · refine ⟨by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], ?_⟩
      rw [hq, fugacity_def, fugacity_def]; norm_num [ρ]
  have hnotB : ¬ InManifoldB 2 4 1 2 (1 / 2) 2 2 := by
    intro hB
    rw [inManifoldB_iff, hkp, hq] at hB
    have hval : kappaPlus 4 1 (1 / 2) 2 = 8 := by linarith
    have hquad := kappaPlus_quadratic (r := 4) (ℓ := 1) (x := 1 / 2) (y := 2)
      (by norm_num) (by norm_num)
    rw [hval] at hquad
    norm_num at hquad
  have hnotStab : ¬ IsShockStable 4 1 ρ' := by
    intro hs
    have h0 := (hs 0).2.2.2.2
    rw [hq, fugacity_def, fugacity_def] at h0
    norm_num [ρ'] at h0
  refine ⟨4, 1, 2, 1 / 2, 2, 2, ρ, ρ',
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hρ0, hρ_mem, hρ_step, hρ'0, hρ'_mem, hρ'_step, hrates, hrates',
    hstab, hnotB, fun hBM ↦ hnotB hBM.1, ?_, hnotStab, ?_⟩
  · exact (reverseDual_nShock_eq_len_iff (L := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hρ_mem hρ_step).mpr hrat
  · exact (reverseDual_nShock_eq_len_iff (L := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hρ'_mem hρ'_step).mpr hrat

/-- Domain-boundary counterexample (`1 ≤ N < L`, `N = 2, L = 3`): allowing boundary bulk density
`ρ_2 = 1 ∈ [0, 1]` (`Def:shockprocess` l. 1216) with distinct `ρ = ![leftDensity 4 1 2 2, 2/3, 1]`
makes all jump rates nonnegative with nonzero denominators (`0 < shockLeftRates 4 1 ρ i`), yet
`shockAsyms 4 1 ρ 1 = 0` while `1 ≤ (x.pos 1).val` for every `x : ShockConfig 3 2`, collapsing
`shockDualityMatrix = 0` so `IsReverseDualOperator` holds while both `IsShockStable` and
`InManifoldBM 1 2` fail (see `Papers/arxiv_2211_02844/README.md` `## Formalization Notes`). -/
theorem erratum_trdNshock_boundary_density_counterexample :
    ∃ (r ℓ α β γ δ : ℝ) (ρ : Fin 3 → ℝ),
      0 < r ∧ 0 < ℓ ∧ r ≠ ℓ ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      ρ 0 = leftDensity r ℓ α γ ∧
      (∀ j : Fin 3, 0 ≤ ρ j ∧ ρ j ≤ 1) ∧
      (∀ i : Fin 2, ρ i.succ ≠ ρ i.castSucc) ∧
      (∀ i : Fin 2, 0 < shockLeftRates r ℓ ρ i ∧ 0 ≤ shockRightRates r ℓ ρ i) ∧
      (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) 3).IsMarkovGenerator ∧
      IsReverseDualOperator (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) 3)
        (asepMatrix (by omega : 2 ≤ 3) r ℓ α β γ δ)
        (shockDualityMatrix (shockAsyms r ℓ ρ) ρ (fun i ↦ shockDensityStar α γ r ℓ i.val)) ∧
      ¬ IsShockStable r ℓ ρ ∧ ¬ InManifoldBM 1 2 r ℓ α β γ δ := by
  have hsq : Real.sqrt ((2 - 2 + 4 - 1 : ℝ) ^ 2 + 4 * 2 * 2) = 5 := by
    rw [show (2 - 2 + 4 - 1 : ℝ) ^ 2 + 4 * 2 * 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hkp : kappaPlus 4 1 2 2 = 2 := by rw [kappaPlus_def, hsq]; norm_num
  have hq : asepQ 4 1 = 2 := by
    rw [asepQ_def, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ0 : leftDensity 4 1 2 2 = 1 / 3 := by rw [leftDensity_def, hkp]; norm_num
  let ρ : Fin 3 → ℝ := ![leftDensity 4 1 2 2, 2 / 3, 1]
  have hrates : ∀ i : Fin 2, 0 < shockLeftRates 4 1 ρ i ∧ 0 ≤ shockRightRates 4 1 ρ i := fun i ↦ by
    fin_cases i <;>
      simp only [shockLeftRates_apply, shockRightRates_apply, shockJumpLeft_def,
        shockJumpRight_def, asepCurrent_def, ρ] <;>
      norm_num [hρ0]
  have hd1_zero : shockAsyms 4 1 ρ 1 = 0 := by
    simp only [shockAsyms_apply, shockAsym_def, shockJumpRight_def, shockJumpLeft_def,
      asepCurrent_def, ρ]
    norm_num
  have hR_zero : shockDualityMatrix (L := 3) (shockAsyms 4 1 ρ) ρ
      (fun i : Fin 2 ↦ shockDensityStar 2 2 4 1 i.val) = 0 := by
    ext x η
    rw [shockDualityMatrix_apply, Matrix.zero_apply, shockRevWeight_apply, Fin.prod_univ_two]
    have hx1 : 1 ≤ (x.pos 1).val := by
      have hlt : x.pos 0 < x.pos 1 := x.strictMono (by decide : (0 : Fin 2) < 1)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hlt))
    have hpow0 : shockAsyms 4 1 ρ 1 ^ (2 * (x.pos 1).val) = 0 := by
      rw [hd1_zero]; exact zero_pow (by omega)
    rw [hpow0, mul_zero, zero_mul]
  refine ⟨4, 1, 2, 2, 2, 2, ρ,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    rfl,
    fun j ↦ by fin_cases j <;> simp [ρ, hρ0] <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [ρ, hρ0] <;> norm_num,
    hrates,
    isMarkovGenerator_shockMatrix (fun i ↦ (hrates i).1.le) (fun i ↦ (hrates i).2),
    ?_, ?_, ?_⟩
  · rw [isReverseDualOperator_iff, hR_zero, Matrix.zero_mul, Matrix.mul_zero]
  · intro hs
    have hlt1 := (hs 1).2.2.2.1
    simp [ρ] at hlt1
  · intro hBM
    have hB := (inManifoldB_iff 2 4 1 2 2 2 2).mp hBM.1
    rw [hkp, hq] at hB
    norm_num at hB

end NShockReverseDuality

end Papers.arxiv_2211_02844
