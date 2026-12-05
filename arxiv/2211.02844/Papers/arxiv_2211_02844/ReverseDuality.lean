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

public import Papers.arxiv_2211_02844.ShockClosure

/-!
# Reverse Duality for Single-Shock ASEP and Section 2.3.3 Boundary Special Cases

Necessary and sufficient single-shock reverse-duality characterization (`Theo:TRD1shock`) and
Section 2.3.3 boundary cases (`N = 0` Bernoulli product measures and `N = L` zero-current
reflecting blocking measures) (`arXiv:2211.02844v1`, Sections 2.3.3, 3, and 4).

## Main declarations

- **Shared algebraic & blocking helpers**: `Papers.arxiv_2211_02844.shockCrossFactorRight`,
  `Papers.arxiv_2211_02844.shockCrossFactorLeft`,
  `Papers.arxiv_2211_02844.isShockStableStep_of_ell_mul_fugacity_eq`,
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_eq_len_ket`.
- **Section 2.3.3 (`N = 0` Bernoulli and `N = L` reflecting blocking measures)**:
  `Papers.arxiv_2211_02844.inManifoldB_zero_iff`,
  `Papers.arxiv_2211_02844.inManifoldB_zero_iff_densities`,
  `Papers.arxiv_2211_02844.vecMul_asepMatrix_bernoulli_iff`,
  `Papers.arxiv_2211_02844.bernoulli_stationary_of_inManifoldB_zero`,
  `Papers.arxiv_2211_02844.vecMul_asepMatrix_reflecting_blocking`.
- **Single-shock reverse duality (`Theo:TRD1shock`)**:
  `Papers.arxiv_2211_02844.asepMatrix_vecMul_shockMeasureVec_zero_ne_zero_of_not_mem`,
  `Papers.arxiv_2211_02844.asepMatrix_vecMul_shockMeasureVec_zero_ne_zero`,
  `Papers.arxiv_2211_02844.reverseDual_oneShock_iff`,
  `Papers.arxiv_2211_02844.reverseDual_oneShock_param_iff`.

## Source correspondence

`main.tex`:
- Section 2.3.3 (ll. 949–998): `Papers.arxiv_2211_02844.inManifoldB_zero_iff`,
  `Papers.arxiv_2211_02844.inManifoldB_zero_iff_densities`,
  `Papers.arxiv_2211_02844.vecMul_asepMatrix_bernoulli_iff`,
  `Papers.arxiv_2211_02844.bernoulli_stationary_of_inManifoldB_zero`,
  `Papers.arxiv_2211_02844.vecMul_asepMatrix_reflecting_blocking`.
- `\label{Theo:TRD1shock}` (ll. 1287–1326, 1949–2176):
  `Papers.arxiv_2211_02844.asepMatrix_vecMul_shockMeasureVec_zero_ne_zero_of_not_mem`,
  `Papers.arxiv_2211_02844.asepMatrix_vecMul_shockMeasureVec_zero_ne_zero`,
  `Papers.arxiv_2211_02844.reverseDual_oneShock_iff`,
  `Papers.arxiv_2211_02844.reverseDual_oneShock_param_iff`.

## Formalization notes

Non-stationarity of `μ^0` holds unconditionally over all `ρ1 : ℝ` for `3 ≤ L`
(`Papers.arxiv_2211_02844.asepMatrix_vecMul_shockMeasureVec_zero_ne_zero`) and for all `2 ≤ L`
outside `Ioo 0 1 \ {leftDensity}`
(`Papers.arxiv_2211_02844.asepMatrix_vecMul_shockMeasureVec_zero_ne_zero_of_not_mem`), whereas at
`L = 2` with `(r, ℓ, α, β, γ, δ, ρ1) = (4, 1, 1, 1, 1, 4, 4/5)` one has `μ^0 ᵥ* W = 0` (yet
`IsReverseDualOperator` still fails because `0 < d_1`, so
`Papers.arxiv_2211_02844.reverseDual_oneShock_iff` holds unconditionally for all `2 ≤ L` and all
`ρ1 : ℝ`; see `Papers/arxiv_2211_02844/README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix ProbabilityTheory

/-! ### 1. Shared algebraic and expectation helpers -/

section Helpers

private def e1Vec' : Bool → ℝ := fun b ↦ if b then 1 else 0

private lemma e1Vec'_false : e1Vec' false = 0 := rfl
private lemma e1Vec'_true : e1Vec' true = 1 := rfl

private lemma vecDet_bernoulliMarginal_e1Vec' (p : ℝ) :
    vecDet (bernoulliMarginal p) e1Vec' = 1 - p := by
  rw [vecDet_def, bernoulliMarginal_false, bernoulliMarginal_true, e1Vec'_false, e1Vec'_true]; ring

private lemma dBulkTildeVec_bernoulliMarginal_e1Vec' (r ℓ p : ℝ) :
    dBulkTildeVec r ℓ (bernoulliMarginal p) e1Vec' = 0 := by
  rw [dBulkTildeVec_def, e1Vec'_false]; ring

private lemma dBulkVec_bernoulliMarginal_e1Vec' (r ℓ : ℝ) {p : ℝ} (hp : p ≠ 1) :
    dBulkVec r ℓ (bernoulliMarginal p) e1Vec' = (r - ℓ) * p := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [dBulkVec_def, vecDet_bernoulliMarginal_e1Vec', bernoulliMarginal_true,
    bernoulliMarginal_false]
  field_simp

private lemma expectation_asepGenerator_eq_zero {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    {μ : SpinConfig L → ℝ} (hμ : μ ᵥ* asepMatrix hL r ℓ α β γ δ = 0)
    (f : SpinConfig L → ℝ) :
    ∑ η : SpinConfig L, μ η * asepGenerator hL r ℓ α β γ δ f η = 0 := by
  have hgen : asepGenerator hL r ℓ α β γ δ f = asepMatrix hL r ℓ α β γ δ *ᵥ f := by
    rw [asepGenerator_def, asepMatrix_def, jumpRateMatrix_mulVec]
  calc ∑ η : SpinConfig L, μ η * asepGenerator hL r ℓ α β γ δ f η
      = μ ⬝ᵥ (asepMatrix hL r ℓ α β γ δ *ᵥ f) := by rw [← hgen]; rfl
    _ = (μ ᵥ* asepMatrix hL r ℓ α β γ δ) ⬝ᵥ f :=
        Matrix.dotProduct_mulVec μ (asepMatrix hL r ℓ α β γ δ) f
    _ = 0 := by rw [hμ, zero_dotProduct]

/-- Non-coincidence `kappaPlus r ℓ x y ≠ y / x` whenever `r ≠ ℓ`, `0 < x`, and `0 < y`. -/
theorem kappaPlus_ne_div_of_ne {r ℓ x y : ℝ} (hne : r ≠ ℓ) (hx : 0 < x) (hy : 0 < y) :
    kappaPlus r ℓ x y ≠ y / x := by
  intro heq
  have hquad := kappaPlus_quadratic (r := r) (ℓ := ℓ) hx.ne' (by positivity) (y := y)
  rw [heq] at hquad
  have hzero : -(r - ℓ) * (y / x) = 0 := by
    calc -(r - ℓ) * (y / x) = x * (y / x) ^ 2 - (y - x + r - ℓ) * (y / x) - y := by
          field_simp; ring
      _ = 0 := hquad
  exact (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne)) (div_pos hy hx).ne') hzero

private lemma r_mul_div_ne_ell_mul_inv_kappaPlus {r ℓ α γ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hα : 0 < α) (hγ : 0 < γ) :
    r * (α / γ) ≠ ℓ * (kappaPlus r ℓ α γ)⁻¹ := by
  intro heq
  have hkp := kappaPlus_pos (r := r) (ℓ := ℓ) hα hγ
  have hval : kappaPlus r ℓ α γ = (ℓ * γ) / (r * α) := by
    have h1 : kappaPlus r ℓ α γ * (r * (α / γ)) = ℓ := by
      rw [heq, mul_left_comm, mul_inv_cancel₀ hkp.ne', mul_one]
    field_simp at h1 ⊢
    linarith
  have hquad := kappaPlus_quadratic (r := r) (ℓ := ℓ) hα.ne' (by positivity) (y := γ)
  rw [hval] at hquad
  have hfact : (ℓ - r) * (ℓ * γ + α * r + ℓ * r) = 0 := by
    have hclr : r ^ 2 * α *
        (α * ((ℓ * γ) / (r * α)) ^ 2 - (γ - α + r - ℓ) * ((ℓ * γ) / (r * α)) - γ) =
        γ * ((ℓ - r) * (ℓ * γ + α * r + ℓ * r)) := by
      field_simp; ring
    rw [hquad, mul_zero] at hclr
    exact (mul_eq_zero.mp hclr.symm).resolve_left hγ.ne'
  have hpos : 0 < ℓ * γ + α * r + ℓ * r := by positivity
  exact (mul_ne_zero (sub_ne_zero.mpr hne.symm) hpos.ne') hfact

/-- Algebraic factorization for right-hop shock-stability inference:
`-(r s (1 - ρ1) - ℓ (1 - s) ρ1) = d^r(ρ0, ρ1) (ρ0 - s)` yields
`(z(ρ1) - z(s)) * (ℓ z(ρ1) - r z(ρ0)) = 0`. -/
theorem shockCrossFactorRight {r ℓ ρ0 ρ1 s : ℝ}
    (h0b : ρ0 < 1) (h1b : ρ1 < 1) (hsb : s < 1) (hdiff : ρ1 ≠ ρ0)
    (heq : -(r * s * (1 - ρ1) - ℓ * (1 - s) * ρ1) = shockJumpRight r ℓ ρ0 ρ1 * (ρ0 - s)) :
    (fugacity ρ1 - fugacity s) * (ℓ * fugacity ρ1 - r * fugacity ρ0) = 0 := by
  have hs0 : 1 - ρ0 ≠ 0 := (sub_pos.mpr h0b).ne'
  have hs1 : 1 - ρ1 ≠ 0 := (sub_pos.mpr h1b).ne'
  have hss : 1 - s ≠ 0 := (sub_pos.mpr hsb).ne'
  have hd : ρ1 - ρ0 ≠ 0 := sub_ne_zero.mpr hdiff
  rw [shockJumpRight_def, asepCurrent_def] at heq
  rw [fugacity_def, fugacity_def, fugacity_def]
  have hclear : (r * s * (1 - ρ1) - ℓ * (1 - s) * ρ1) * (ρ1 - ρ0) +
      (r - ℓ) * ρ1 * (1 - ρ1) * (ρ0 - s) = 0 := by
    field_simp at heq
    linarith
  have hnum : ((ρ1 / (1 - ρ1) - s / (1 - s)) * (ℓ * (ρ1 / (1 - ρ1)) - r * (ρ0 / (1 - ρ0)))) *
      ((1 - ρ1) ^ 2 * (1 - s) * (1 - ρ0)) =
      -((r * s * (1 - ρ1) - ℓ * (1 - s) * ρ1) * (ρ1 - ρ0) +
        (r - ℓ) * ρ1 * (1 - ρ1) * (ρ0 - s)) := by
    field_simp; ring
  rw [hclear, neg_zero] at hnum
  have hden : (1 - ρ1) ^ 2 * (1 - s) * (1 - ρ0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs1) hss) hs0
  exact (mul_eq_zero.mp hnum).resolve_right hden

/-- Algebraic factorization for left-hop shock-stability inference:
`r ρ0 (1 - s) - ℓ (1 - ρ0) s = d^ℓ(ρ0, ρ1) (ρ1 - s)` yields
`(z(ρ0) - z(s)) * (ℓ z(ρ1) - r z(ρ0)) = 0`. -/
theorem shockCrossFactorLeft {r ℓ ρ0 ρ1 s : ℝ}
    (h0b : ρ0 < 1) (h1b : ρ1 < 1) (hsb : s < 1) (hdiff : ρ1 ≠ ρ0)
    (heq : r * ρ0 * (1 - s) - ℓ * (1 - ρ0) * s = shockJumpLeft r ℓ ρ0 ρ1 * (ρ1 - s)) :
    (fugacity ρ0 - fugacity s) * (ℓ * fugacity ρ1 - r * fugacity ρ0) = 0 := by
  have hs0 : 1 - ρ0 ≠ 0 := (sub_pos.mpr h0b).ne'
  have hs1 : 1 - ρ1 ≠ 0 := (sub_pos.mpr h1b).ne'
  have hss : 1 - s ≠ 0 := (sub_pos.mpr hsb).ne'
  have hd : ρ1 - ρ0 ≠ 0 := sub_ne_zero.mpr hdiff
  rw [shockJumpLeft_def, asepCurrent_def] at heq
  rw [fugacity_def, fugacity_def, fugacity_def]
  have hclear : (r * ρ0 * (1 - s) - ℓ * (1 - ρ0) * s) * (ρ1 - ρ0) -
      (r - ℓ) * ρ0 * (1 - ρ0) * (ρ1 - s) = 0 := by
    field_simp at heq
    linarith
  have hnum : ((ρ0 / (1 - ρ0) - s / (1 - s)) * (ℓ * (ρ1 / (1 - ρ1)) - r * (ρ0 / (1 - ρ0)))) *
      ((1 - ρ0) ^ 2 * (1 - s) * (1 - ρ1)) =
      (r * ρ0 * (1 - s) - ℓ * (1 - ρ0) * s) * (ρ1 - ρ0) -
        (r - ℓ) * ρ0 * (1 - ρ0) * (ρ1 - s) := by
    field_simp; ring
  rw [hclear] at hnum
  have hden : (1 - ρ0) ^ 2 * (1 - s) * (1 - ρ1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs0) hss) hs1
  exact (mul_eq_zero.mp hnum).resolve_right hden

/-- Microscopic shock stability step `IsShockStableStep r ℓ ρ0 ρ1` from
`ℓ * fugacity ρ1 = r * fugacity ρ0`. -/
theorem isShockStableStep_of_ell_mul_fugacity_eq {r ℓ ρ0 ρ1 : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (h0a : 0 < ρ0) (h0b : ρ0 < 1) (h1a : 0 < ρ1) (h1b : ρ1 < 1)
    (heq : ℓ * fugacity ρ1 = r * fugacity ρ0) : IsShockStableStep r ℓ ρ0 ρ1 := by
  refine ⟨h0a, h0b, h1a, h1b, ?_⟩
  rw [asepQ_sq hr.le hℓ.le]
  field_simp
  linarith

/-- Telescoping proof that `asepHamiltonian *ᵥ ketProd (fun m ↦ bernoulliMarginal (ρStar m)) = 0`
from boundary and bulk site-telescoping identities (`N = L`). -/
theorem asepHamiltonian_mulVec_eq_len_ket {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ)
    (ρStar : Fin L → ℝ)
    (hleft : hMinusMat r ℓ α γ *ᵥ bernoulliMarginal (ρStar ⟨0, by omega⟩) =
      ((r - ℓ) * ρStar ⟨0, by omega⟩) • (fun b : Bool ↦ if b then (1 : ℝ) else 0))
    (hright : hPlusMat r ℓ β δ *ᵥ bernoulliMarginal (ρStar ⟨L - 1, by omega⟩) =
      (-(r - ℓ) * ρStar ⟨L - 1, by omega⟩) • (fun b : Bool ↦ if b then (1 : ℝ) else 0))
    (hbond : ∀ (k : Fin L) (hk : k.val + 1 < L),
      hBulkMat r ℓ *ᵥ pairKet (bernoulliMarginal (ρStar k))
          (bernoulliMarginal (ρStar ⟨k.val + 1, hk⟩)) =
        ((r - ℓ) * ρStar ⟨k.val + 1, hk⟩) •
            pairKet (bernoulliMarginal (ρStar k)) (fun b : Bool ↦ if b then (1 : ℝ) else 0) -
          ((r - ℓ) * ρStar k) •
            pairKet (fun b : Bool ↦ if b then (1 : ℝ) else 0)
              (bernoulliMarginal (ρStar ⟨k.val + 1, hk⟩))) :
    asepHamiltonian hL r ℓ α β γ δ *ᵥ
        ketProd (fun m ↦ bernoulliMarginal (ρStar m)) = 0 := by
  let e1 : Bool → ℝ := fun b ↦ if b then 1 else 0
  let v : Fin L → Bool → ℝ := fun m ↦ bernoulliMarginal (ρStar m)
  let uk : Fin L → SpinConfig L → ℝ := fun k ↦
    ((r - ℓ) * ρStar k) • ketProd (Function.update v k e1)
  have hm : localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) *ᵥ ketProd v = uk ⟨0, by omega⟩ := by
    rw [localOp_mulVec_ketProd]
    change ketProd (Function.update v ⟨0, by omega⟩
      (hMinusMat r ℓ α γ *ᵥ bernoulliMarginal (ρStar ⟨0, by omega⟩))) = _
    rw [hleft, ketProd_update_smul]
  have hp : localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ) *ᵥ ketProd v =
      -uk ⟨L - 1, by omega⟩ := by
    rw [localOp_mulVec_ketProd]
    change ketProd (Function.update v ⟨L - 1, by omega⟩
      (hPlusMat r ℓ β δ *ᵥ bernoulliMarginal (ρStar ⟨L - 1, by omega⟩))) = _
    rw [hright, ketProd_update_smul]
    simp only [uk, neg_smul, neg_mul]; rfl
  have hb : ∀ (k : Fin L) (hk : k.val + 1 < L),
      bondOp k hk (hBulkMat r ℓ) *ᵥ ketProd v = uk ⟨k.val + 1, hk⟩ - uk k := by
    intro k hk
    let k1 : Fin L := ⟨k.val + 1, hk⟩
    let c : Fin 2 → ℝ := fun m ↦ if m = 0 then (r - ℓ) * ρStar k1 else -(r - ℓ) * ρStar k
    let u : Fin 2 → Bool → ℝ := fun m ↦ if m = 0 then v k else e1
    let w : Fin 2 → Bool → ℝ := fun m ↦ if m = 0 then e1 else v k1
    have hpair : hBulkMat r ℓ *ᵥ pairKet (v k) (v k1) =
        ∑ m : Fin 2, c m • pairKet (u m) (w m) := by
      rw [Fin.sum_univ_two]
      simp only [c, u, w, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      change hBulkMat r ℓ *ᵥ pairKet (bernoulliMarginal (ρStar k))
          (bernoulliMarginal (ρStar ⟨k.val + 1, hk⟩)) = _
      rw [hbond k hk]; ext p
      rcases p with ⟨_ | _, _ | _⟩ <;>
        simp [e1, v, k1, bernoulliMarginal_false, bernoulliMarginal_true] <;> ring
    have hbo := bondOp_mulVec_ketProd_of_eq k hk (hBulkMat r ℓ) v Finset.univ c u w hpair
    rw [Fin.sum_univ_two] at hbo
    have h0 : Function.update (Function.update v k (u 0)) k1 (w 0) = Function.update v k1 e1 := by
      dsimp [u, w]; simp [Function.update_eq_self]
    have h1' : Function.update (Function.update v k (u 1)) k1 (w 1) =
        Function.update v k e1 := by
      dsimp [u, w]
      have hne_kk1 : k ≠ k1 := Fin.ext_iff.ne.mpr (by dsimp [k1]; omega)
      simp [Function.update_comm hne_kk1, Function.update_eq_self]
    rw [hbo, h0, h1']
    ext η
    simp only [c, uk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, k1]
    ring
  let g : ℕ → SpinConfig L → ℝ := fun n ↦ if hn : n < L then uk ⟨n, hn⟩ else 0
  have htele : (∑ k : Fin L, (if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) *ᵥ
        ketProd v) = uk ⟨L - 1, by omega⟩ - uk ⟨0, by omega⟩ := by
    let f : ℕ → SpinConfig L → ℝ := fun n ↦
      if hn : n + 1 < L then uk ⟨n + 1, hn⟩ - uk ⟨n, by omega⟩ else 0
    have hpt : ∀ k : Fin L,
        (if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) *ᵥ ketProd v = f k.val := by
      intro k
      by_cases hk : k.val + 1 < L
      · rw [dite_eq_left hk]; dsimp only [f]; rw [dite_eq_left hk]; exact hb k hk
      · rw [dite_eq_right hk, Matrix.zero_mulVec]; dsimp only [f]; rw [dite_eq_right hk]
    simp_rw [hpt]
    rw [Fin.sum_univ_eq_sum_range,
      show ∑ n ∈ Finset.range L, f n = ∑ n ∈ Finset.range ((L - 1) + 1), f n by congr 2; omega,
      Finset.sum_range_succ, show f (L - 1) = 0 by dsimp [f]; rw [dite_eq_right (by omega)],
      add_zero]
    have hfg : ∑ n ∈ Finset.range (L - 1), f n = ∑ n ∈ Finset.range (L - 1), (g (n + 1) - g n) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hn1 : n + 1 < L := by rw [Finset.mem_range] at hn; omega
        simp [f, g, hn1, show n < L by omega]
    rw [hfg, Finset.sum_range_sub g (L - 1)]
    simp [g, show 0 < L by omega, show L - 1 < L by omega]
  rw [asepHamiltonian_eq_sum_hBulk_hEdge, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
    htele, hm, hp]
  abel

end Helpers

/-! ### 2. Section 2.3.3 boundary cases (`N = 0` Bernoulli and `N = L` reflecting blocking) -/

section BoundaryCases

/-- At `N = 0`, `InManifoldB 0 r ℓ α β γ δ` reduces to `κ_+(α, γ) * κ_+(β, δ) = 1`. -/
theorem inManifoldB_zero_iff (r ℓ α β γ δ : ℝ) :
    InManifoldB 0 r ℓ α β γ δ ↔ kappaPlus r ℓ α γ * kappaPlus r ℓ β δ = 1 := by
  simp [inManifoldB_iff]

/-- At `N = 0` with positive boundary rates, `InManifoldB 0` holds iff `ρ_+ = ρ_-`. -/
theorem inManifoldB_zero_iff_densities {r ℓ α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    InManifoldB 0 r ℓ α β γ δ ↔ rightDensity r ℓ β δ = leftDensity r ℓ α γ := by
  rw [inManifoldB_iff_fugacity_div hα hβ hγ hδ, mul_zero, pow_zero,
    div_eq_one_iff_eq (fugacity_pos (leftDensity_pos hα hγ) (leftDensity_lt_one hα hγ)).ne']
  constructor
  · intro h
    rw [← densityOfFugacity_fugacity (rightDensity_lt_one hβ hδ).ne,
      ← densityOfFugacity_fugacity (leftDensity_lt_one hα hγ).ne, h]
  · intro h; rw [h]

/-- Stationarity of the uniform Bernoulli product measure `ketProd (fun _ ↦ bernoulliMarginal ρ)`
on finite lattices `2 ≤ L` holds iff `κ_+(α, γ)⁻¹ = fugacity ρ = κ_+(β, δ)`. -/
theorem vecMul_asepMatrix_bernoulli_iff {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ketProd (fun _ : Fin L ↦ bernoulliMarginal ρ) ᵥ* asepMatrix hL r ℓ α β γ δ = 0 ↔
      (kappaPlus r ℓ α γ)⁻¹ = fugacity ρ ∧ fugacity ρ = kappaPlus r ℓ β δ := by
  let μ : SpinConfig L → ℝ := ketProd fun _ : Fin L ↦ bernoulliMarginal ρ
  let v : Fin L → Bool → ℝ := fun _ ↦ bernoulliMarginal ρ
  have hv : ∀ j : Fin L, v j false + v j true = 1 := fun _ ↦ bernoulliMarginal_false_add_true ρ
  rw [← generatorHamiltonian_mulVec_eq_zero_iff, Matrix.generatorHamiltonian_def,
    ← asepHamiltonian_def]
  constructor
  · intro hH
    have hW : μ ᵥ* asepMatrix hL r ℓ α β γ δ = 0 :=
      (generatorHamiltonian_mulVec_eq_zero_iff _ _).mp
        (by simpa [Matrix.generatorHamiltonian_def, asepHamiltonian_def] using hH)
    have h0 := expectation_asepGenerator_eq_zero hL hW (fun ζ ↦ occInd (ζ ⟨0, by omega⟩))
    have hL1 := expectation_asepGenerator_eq_zero hL hW (fun ζ ↦ occInd (ζ ⟨L - 1, by omega⟩))
    simp only [asepGenerator_occInd_left, asepGenerator_occInd_right] at h0 hL1
    have hsub0 : (∑ η : SpinConfig L, μ η * leftCurr α γ (by omega) η) -
        ∑ η : SpinConfig L, μ η * instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η = 0 := by
      simpa [mul_sub, Finset.sum_sub_distrib] using h0
    have hsubL : (∑ η : SpinConfig L, μ η *
          instCurrBulk r ℓ ⟨L - 2, by omega⟩ (by dsimp; omega) η) -
        ∑ η : SpinConfig L, μ η * rightCurr β δ (by omega) η = 0 := by
      simpa [mul_sub, Finset.sum_sub_distrib] using hL1
    rw [expectation_leftCurr_ketProd (by omega) α γ v hv ρ rfl,
      sum_ketProd_mul_instCurrBulk r ℓ ρ v hv ⟨0, by omega⟩ (by dsimp; omega) rfl rfl,
      asepCurrent_def, sub_eq_zero] at hsub0
    rw [sum_ketProd_mul_instCurrBulk r ℓ ρ v hv ⟨L - 2, by omega⟩ (by dsimp; omega) rfl rfl,
      expectation_rightCurr_ketProd (by omega) β δ v hv ρ rfl,
      asepCurrent_def, sub_eq_zero] at hsubL
    refine ⟨?_, ?_⟩
    · have hk := (kappaPlus_eq_inv_fugacity_iff (r := r) (ℓ := ℓ) hα hγ hρ0 hρ1).mpr hsub0.symm
      rw [hk, inv_inv]
    · exact ((kappaPlus_eq_fugacity_iff (r := r) (ℓ := ℓ) hβ hδ hρ0 hρ1).mpr hsubL).symm
  · rintro ⟨hL_eq, hR_eq⟩
    have ha0 : bernoulliMarginal ρ false ≠ 0 := by
      rw [bernoulliMarginal_false]; exact (sub_pos.mpr hρ1).ne'
    have hz : 0 < vecFugacity (bernoulliMarginal ρ) := by
      rw [vecFugacity_bernoulliMarginal]; exact fugacity_pos hρ0 hρ1
    obtain ⟨hm_eig, hm_eps⟩ := epsMinus_eq_of_eigenvector hα hγ ha0 hz
      (by simpa [vecFugacity_bernoulliMarginal] using hL_eq.symm)
    obtain ⟨hp_eig, hp_eps⟩ := epsPlus_eq_of_eigenvector hβ hδ ha0 hz
      (by simpa [vecFugacity_bernoulliMarginal] using hR_eq)
    rw [asepHamiltonian_eq_sum_hBulk_hEdge, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec]
    have hbulk : (∑ k : Fin L, (if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) *ᵥ
        ketProd v) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k.val + 1 < L
      · rw [dite_eq_left hk]
        have hzero : hBulkMat r ℓ *ᵥ pairKet (v k) (v ⟨k.val + 1, hk⟩) = 0 := by
          rw [hBulkMat_mulVec_pairKet]; simp [v]
        have hpair : hBulkMat r ℓ *ᵥ pairKet (v k) (v ⟨k.val + 1, hk⟩) =
            ∑ m ∈ (∅ : Finset (Fin 1)), (0 : ℝ) • pairKet e1Vec' e1Vec' := by simp [hzero]
        simpa using bondOp_mulVec_ketProd_of_eq k hk (hBulkMat r ℓ) v ∅ _ _ _ hpair
      · rw [dite_eq_right hk, Matrix.zero_mulVec]
    have hm_val : epsMinus α γ (bernoulliMarginal ρ) = (r - ℓ) * ρ := by
      rw [hm_eps, vecFugacity_bernoulliMarginal, fugacity_def]
      have hsub : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
      field_simp; ring
    have hp_val : epsPlus β δ (bernoulliMarginal ρ) = -(r - ℓ) * ρ := by
      rw [hp_eps, vecFugacity_bernoulliMarginal, fugacity_def]
      have hsub : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
      field_simp; ring
    have hm' : localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) *ᵥ ketProd v =
        ((r - ℓ) * ρ) • ketProd v := by
      rw [localOp_mulVec_ketProd]; change ketProd (Function.update v ⟨0, by omega⟩
        (hMinusMat r ℓ α γ *ᵥ bernoulliMarginal ρ)) = _
      rw [hm_eig, hm_val, ketProd_update_smul, Function.update_eq_self]
    have hp' : localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ) *ᵥ ketProd v =
        (-(r - ℓ) * ρ) • ketProd v := by
      rw [localOp_mulVec_ketProd]; change ketProd (Function.update v ⟨L - 1, by omega⟩
        (hPlusMat r ℓ β δ *ᵥ bernoulliMarginal ρ)) = _
      rw [hp_eig, hp_val, ketProd_update_smul, Function.update_eq_self]
    rw [hbulk, zero_add, hm', hp']
    ext η; simp; ring

/-- Bernoulli stationarity corollary on `InManifoldB 0` (`ρ_+ = ρ_-`). -/
theorem bernoulli_stationary_of_inManifoldB_zero {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hB : InManifoldB 0 r ℓ α β γ δ) :
    ketProd (fun _ : Fin L ↦ bernoulliMarginal (leftDensity r ℓ α γ)) ᵥ*
        asepMatrix hL r ℓ α β γ δ = 0 := by
  refine (vecMul_asepMatrix_bernoulli_iff hL hα hβ hγ hδ
    (leftDensity_pos hα hγ) (leftDensity_lt_one hα hγ)).mpr ⟨?_, ?_⟩
  · rw [fugacity_leftDensity hα hγ]
  · rw [fugacity_leftDensity hα hγ,
      eq_inv_of_mul_eq_one_right ((inManifoldB_zero_iff r ℓ α β γ δ).mp hB)]

/-- Zero-current blocking measure at `N = L` for reflecting open ASEP (`α = β = γ = δ = 0`): for
any `0 < z0`, `shockMeasureVec (default : ShockConfig L L) ρ ρStar` with
`ρStar i = densityOfFugacity (z0 * q ^ (2 * i.val))` is a stationary probability distribution with
identically zero bulk current on every bond. -/
theorem vecMul_asepMatrix_reflecting_blocking {L : ℕ} (hL : 2 ≤ L) {r ℓ z0 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hz0 : 0 < z0) (ρ : Fin (L + 1) → ℝ) :
    let ρStar : Fin L → ℝ := fun i ↦ densityOfFugacity (z0 * asepQ r ℓ ^ (2 * i.val))
    let μ := shockMeasureVec (default : ShockConfig L L) ρ ρStar
    IsProbDist μ ∧
      μ ᵥ* asepMatrix hL r ℓ 0 0 0 0 = 0 ∧
      ∀ (k : Fin L) (hk : k.val + 1 < L),
        ∑ η : SpinConfig L, μ η * instCurrBulk r ℓ k hk η = 0 := by
  intro ρStar μ
  have hz_pos : ∀ i : Fin L, 0 < z0 * asepQ r ℓ ^ (2 * i.val) := fun i ↦
    mul_pos hz0 (pow_pos (asepQ_pos hr hℓ) _)
  have hρStar_pos : ∀ i : Fin L, 0 < ρStar i := fun i ↦ densityOfFugacity_pos (hz_pos i)
  have hρStar_lt : ∀ i : Fin L, ρStar i < 1 := fun i ↦
    densityOfFugacity_lt_one (by linarith [hz_pos i])
  have hprob : IsProbDist μ := by
    dsimp [μ]
    rw [shockMeasureVec_of_eq_len]
    refine isProbDist_iff.mpr ⟨fun η ↦ Finset.prod_nonneg fun k _ ↦ ?_, ?_⟩
    · cases η k <;> simp [bernoulliMarginal_false, bernoulliMarginal_true] <;>
        linarith [(hρStar_pos k).le, (hρStar_lt k).le]
    · rw [sum_ketProd]; simp
  have hμ_eq : μ = ketProd (fun m ↦ bernoulliMarginal (ρStar m)) :=
    shockMeasureVec_of_eq_len (default : ShockConfig L L) ρ ρStar
  have hstep_z : ∀ (k : Fin L) (hk : k.val + 1 < L),
      IsShockStableStep r ℓ (ρStar k) (ρStar ⟨k.val + 1, hk⟩) := by
    intro k hk
    refine ⟨hρStar_pos k, hρStar_lt k, hρStar_pos ⟨k.val + 1, hk⟩, hρStar_lt ⟨k.val + 1, hk⟩, ?_⟩
    have hne1 : z0 * asepQ r ℓ ^ (2 * k.val) ≠ -1 := by linarith [hz_pos k]
    have hne2 : z0 * asepQ r ℓ ^ (2 * (⟨k.val + 1, hk⟩ : Fin L).val) ≠ -1 := by
      linarith [hz_pos ⟨k.val + 1, hk⟩]
    dsimp [ρStar]
    rw [fugacity_densityOfFugacity hne2, fugacity_densityOfFugacity hne1]
    change z0 * asepQ r ℓ ^ (2 * (k.val + 1)) = asepQ r ℓ ^ 2 * (z0 * asepQ r ℓ ^ (2 * k.val))
    rw [Nat.mul_add, pow_add]; ring
  have hcurr : ∀ (k : Fin L) (hk : k.val + 1 < L),
      ∑ η : SpinConfig L, μ η * instCurrBulk r ℓ k hk η = 0 := by
    intro k hk
    rw [hμ_eq, expectation_instCurrBulk_ketProd r ℓ k hk _
      (fun _ ↦ bernoulliMarginal_false_add_true _) (ρStar k) (ρStar ⟨k.val + 1, hk⟩) rfl rfl]
    linarith [shockStep_ratio_eq hr hℓ (hstep_z k hk)]
  refine ⟨hprob, ?_, hcurr⟩
  rw [← generatorHamiltonian_mulVec_eq_zero_iff, Matrix.generatorHamiltonian_def,
    ← asepHamiltonian_def, hμ_eq]
  by_cases hne : r = ℓ
  · subst hne
    have hq1 : asepQ r r = 1 := (asepQ_eq_one_iff hr.le hr).mpr rfl
    have hc : ∀ i : Fin L, ρStar i = densityOfFugacity z0 := fun i ↦ by
      simp [ρStar, hq1]
    rw [asepHamiltonian_eq_sum_hBulk_hEdge, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec]
    have hm0 : localOp (L := L) ⟨0, by omega⟩ (hMinusMat r r 0 0) = 0 := by
      have h0 : hMinusMat r r 0 0 = 0 := by ext a b; cases a <;> cases b <;> simp [hMinusMat_apply]
      rw [h0]; ext a b; simp [localOp_apply]
    have hp0 : localOp (L := L) ⟨L - 1, by omega⟩ (hPlusMat r r 0 0) = 0 := by
      have h0 : hPlusMat r r 0 0 = 0 := by ext a b; cases a <;> cases b <;> simp [hPlusMat_apply]
      rw [h0]; ext a b; simp [localOp_apply]
    have hb0 : (∑ k : Fin L, (if hk : k.val + 1 < L then bondOp k hk (hBulkMat r r) else 0) *ᵥ
        ketProd (fun m ↦ bernoulliMarginal (ρStar m))) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k.val + 1 < L
      · rw [dite_eq_left hk]
        have hdet : vecDet (bernoulliMarginal (ρStar k))
            (bernoulliMarginal (ρStar ⟨k.val + 1, hk⟩)) = 0 := by
          rw [hc k, hc ⟨k.val + 1, hk⟩, vecDet_self]
        have hpair : hBulkMat r r *ᵥ pairKet (bernoulliMarginal (ρStar k))
              (bernoulliMarginal (ρStar ⟨k.val + 1, hk⟩)) =
            ∑ m ∈ (∅ : Finset (Fin 1)), (0 : ℝ) • pairKet e1Vec' e1Vec' := by
          simp [hBulkMat_mulVec_pairKet, hdet]
        simpa using bondOp_mulVec_ketProd_of_eq k hk (hBulkMat r r) _ ∅ _ _ _ hpair
      · rw [dite_eq_right hk, Matrix.zero_mulVec]
    rw [hb0, hm0, hp0]; simp
  · refine asepHamiltonian_mulVec_eq_len_ket hL r ℓ 0 0 0 0 ρStar ?_ ?_ ?_
    · ext s; cases s <;> simp [Matrix.mulVec, dotProduct, hMinusMat_apply, bernoulliMarginal_true]
    · ext s; cases s <;> simp [Matrix.mulVec, dotProduct, hPlusMat_apply, bernoulliMarginal_true]
    · intro k hk
      let a := bernoulliMarginal (ρStar k)
      let aTilde := bernoulliMarginal (ρStar ⟨k.val + 1, hk⟩)
      have ha : a false * a true ≠ 0 := by
        dsimp only [a]; rw [bernoulliMarginal_false, bernoulliMarginal_true]
        exact mul_ne_zero (sub_pos.mpr (hρStar_lt k)).ne' (hρStar_pos k).ne'
      have hat : aTilde false * aTilde true ≠ 0 := by
        dsimp only [aTilde]; rw [bernoulliMarginal_false, bernoulliMarginal_true]
        exact mul_ne_zero (sub_pos.mpr (hρStar_lt ⟨k.val + 1, hk⟩)).ne'
          (hρStar_pos ⟨k.val + 1, hk⟩).ne'
      have hdet1 : vecDet a e1Vec' ≠ 0 := by
        rw [vecDet_bernoulliMarginal_e1Vec']; exact (sub_pos.mpr (hρStar_lt k)).ne'
      have hdet2 : vecDet aTilde e1Vec' ≠ 0 := by
        rw [vecDet_bernoulliMarginal_e1Vec']
        exact (sub_pos.mpr (hρStar_lt ⟨k.val + 1, hk⟩)).ne'
      have hproj := (hBulkMat_proj_C_iff hr hℓ ha hat hdet1 hdet2).mpr (hstep_z k hk).2.2.2.2
      rw [dBulkTildeVec_bernoulliMarginal_e1Vec', dBulkTildeVec_bernoulliMarginal_e1Vec',
        dBulkVec_bernoulliMarginal_e1Vec' r ℓ (hρStar_lt ⟨k.val + 1, hk⟩).ne,
        dBulkVec_bernoulliMarginal_e1Vec' r ℓ (hρStar_lt k).ne, sub_self, zero_smul, zero_sub,
        neg_smul, neg_neg] at hproj
      rw [hproj]; ext p
      rcases p with ⟨_ | _, _ | _⟩ <;>
        simp [e1Vec', a, aTilde, bernoulliMarginal_false, bernoulliMarginal_true]

end BoundaryCases

/-! ### 3. Single-shock reverse duality (`Theo:TRD1shock`) -/

section OneShockReverseDuality

private lemma prod_oneShock_allFalse {L : ℕ} (ρ0 ρ1 ρStar : ℝ) (x : Fin L) :
    shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] (fun _ ↦ false) =
      (1 - ρStar) * (1 - ρ0) ^ x.val * (1 - ρ1) ^ (L - 1 - x.val) := by
  let sx := (shockConfigOneEquiv L).symm x
  have hsite : ∀ j : Fin L, shockSiteDensity sx ![ρ0, ρ1] ![ρStar] j =
      if j = x then ρStar else if j.val < x.val then ρ0 else ρ1 := fun j ↦ by
    by_cases hjx : j = x
    · subst hjx; have hx : sx.pos 0 = j := shockConfigOneEquiv_symm_apply L j 0
      rw [ite_eq_left rfl, ← hx, shockSiteDensity_at_shock]; rfl
    · have hno : ∀ i : Fin 1, sx.pos i ≠ j := fun i hi ↦ by
        rw [Subsingleton.elim i 0, shockConfigOneEquiv_symm_apply] at hi
        exact hjx hi.symm
      rw [ite_eq_right hjx, shockSiteDensity_of_forall_ne sx ![ρ0, ρ1] ![ρStar] hno]
      by_cases hlt : j.val < x.val
      · have hgap : shockGapIndex sx j = 0 :=
          shockGapIndex_lt_first Nat.zero_lt_one sx (by
            rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr hlt)
        rw [ite_eq_left hlt, hgap]; rfl
      · have hgt : x.val < j.val := lt_of_le_of_ne (not_lt.mp hlt) (fun he ↦ hjx (Fin.ext he.symm))
        have hgap : shockGapIndex sx j = 1 :=
          shockGapIndex_gt_last Nat.zero_lt_one sx (by
            rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr hgt)
        rw [ite_eq_right hlt, hgap]; rfl
  rw [shockMeasureVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    hsite x, ite_eq_left rfl, bernoulliMarginal_false]
  let g : Fin L → ℝ := fun j ↦ if j.val < x.val then 1 - ρ0 else 1 - ρ1
  have hcongr : ∏ j ∈ Finset.univ.erase x,
        bernoulliMarginal (shockSiteDensity sx ![ρ0, ρ1] ![ρStar] j) false =
      ∏ j ∈ Finset.univ.erase x, g j := Finset.prod_congr rfl fun j hj ↦ by
    rw [hsite j, ite_eq_right (Finset.ne_of_mem_erase hj)]
    by_cases hlt : j.val < x.val
    · dsimp only [g]; rw [ite_eq_left hlt, ite_eq_left hlt, bernoulliMarginal_false]
    · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_right hlt, bernoulliMarginal_false]
  rw [hcongr]
  have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase x)
    (fun j : Fin L ↦ j.val < x.val) g).symm
  have hA : (Finset.univ.erase x).filter (fun j : Fin L ↦ j.val < x.val) =
      Finset.image (fun m : Fin x.val ↦ ⟨m.val, lt_trans m.isLt x.isLt⟩) Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_image, true_and]
    exact ⟨fun ⟨_, hlt⟩ ↦ ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩,
      fun ⟨m, hm⟩ ↦ ⟨Fin.ext_iff.ne.mpr (by rw [← hm]; dsimp; exact m.isLt.ne),
        by rw [← hm]; exact m.isLt⟩⟩
  have hB : (Finset.univ.erase x).filter (fun j : Fin L ↦ ¬ j.val < x.val) =
      Finset.image (fun m : Fin (L - 1 - x.val) ↦ ⟨x.val + 1 + m.val, by omega⟩) Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_image, true_and]
    constructor
    · rintro ⟨hne, hge⟩
      have hj_gt : x.val < j.val :=
        lt_of_le_of_ne (not_lt.mp hge) (fun he ↦ hne (Fin.ext he.symm))
      exact ⟨⟨j.val - (x.val + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨m, hm⟩
      refine ⟨Fin.ext_iff.ne.mpr (by rw [← hm]; dsimp; omega), by rw [← hm]; dsimp; omega⟩
  have hpA : ∏ j ∈ (Finset.univ.erase x).filter (fun j : Fin L ↦ j.val < x.val), g j =
      (1 - ρ0) ^ x.val := by
    rw [hA, Finset.prod_image (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))]
    have hgA : ∀ m : Fin x.val, g ⟨m.val, lt_trans m.isLt x.isLt⟩ = 1 - ρ0 := fun m ↦
      ite_eq_left m.isLt
    simp_rw [hgA, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpB : ∏ j ∈ (Finset.univ.erase x).filter (fun j : Fin L ↦ ¬ j.val < x.val), g j =
      (1 - ρ1) ^ (L - 1 - x.val) := by
    rw [hB, Finset.prod_image (fun _ _ _ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega))]
    have hgB : ∀ m : Fin (L - 1 - x.val), g ⟨x.val + 1 + m.val, by omega⟩ = 1 - ρ1 := fun m ↦
      ite_eq_right (by dsimp; omega)
    simp_rw [hgB, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpart, hpA, hpB, mul_assoc]

private lemma prod_oneShock_erase_last {L : ℕ} (hL : 2 ≤ L) (ρ0 ρ1 ρStar : ℝ) :
    (∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
        bernoulliMarginal (shockSiteDensity ((shockConfigOneEquiv L).symm ⟨0, by omega⟩)
          ![ρ0, ρ1] ![ρStar] j) false) =
      (1 - ρStar) * (1 - ρ1) ^ (L - 2) := by
  let z0 : Fin L := ⟨0, by omega⟩
  let sx := (shockConfigOneEquiv L).symm z0
  have hsite : ∀ j : Fin L, j ∈ Finset.univ.erase ⟨L - 1, by omega⟩ →
      bernoulliMarginal (shockSiteDensity sx ![ρ0, ρ1] ![ρStar] j) false =
        if j = z0 then 1 - ρStar else 1 - ρ1 := fun j _ ↦ by
    by_cases hj0 : j = z0
    · have hx : sx.pos 0 = z0 := shockConfigOneEquiv_symm_apply L z0 0
      rw [hj0, ite_eq_left rfl, ← hx, shockSiteDensity_at_shock, bernoulliMarginal_false]; rfl
    · have hno : ∀ i : Fin 1, sx.pos i ≠ j := fun i hi ↦ by
        rw [Subsingleton.elim i 0, shockConfigOneEquiv_symm_apply] at hi; exact hj0 hi.symm
      have hgap : shockGapIndex sx j = 1 := shockGapIndex_gt_last Nat.zero_lt_one sx (by
        rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun hv ↦
          hj0 (Fin.ext hv))))
      rw [ite_eq_right hj0, shockSiteDensity_of_forall_ne sx ![ρ0, ρ1] ![ρStar] hno, hgap,
        bernoulliMarginal_false]; rfl
  have hmem0 : z0 ∈ Finset.univ.erase ⟨L - 1, by omega⟩ :=
    Finset.mem_erase.mpr ⟨Fin.ext_iff.ne.mpr (by dsimp [z0]; omega), Finset.mem_univ z0⟩
  rw [Finset.prod_congr rfl hsite, ← Finset.mul_prod_erase _ _ hmem0, ite_eq_left rfl]
  have hrest : ∏ j ∈ (Finset.univ.erase ⟨L - 1, by omega⟩).erase z0,
      (if j = z0 then 1 - ρStar else 1 - ρ1) = (1 - ρ1) ^ (L - 2) := by
    rw [Finset.prod_congr rfl (fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]),
      Finset.prod_const, Finset.card_erase_of_mem hmem0,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [hrest]

private lemma prod_oneShock_erase_zero {L : ℕ} (hL : 2 ≤ L) (ρ0 ρ1 ρStar : ℝ) :
    (∏ j ∈ Finset.univ.erase ⟨0, by omega⟩,
        bernoulliMarginal (shockSiteDensity ((shockConfigOneEquiv L).symm ⟨L - 1, by omega⟩)
          ![ρ0, ρ1] ![ρStar] j) false) =
      (1 - ρStar) * (1 - ρ0) ^ (L - 2) := by
  let xL : Fin L := ⟨L - 1, by omega⟩
  let sx := (shockConfigOneEquiv L).symm xL
  have hsite : ∀ j : Fin L, j ∈ Finset.univ.erase ⟨0, by omega⟩ →
      bernoulliMarginal (shockSiteDensity sx ![ρ0, ρ1] ![ρStar] j) false =
        if j = xL then 1 - ρStar else 1 - ρ0 := fun j _ ↦ by
    by_cases hjL : j = xL
    · have hx : sx.pos 0 = xL := shockConfigOneEquiv_symm_apply L xL 0
      rw [hjL, ite_eq_left rfl, ← hx, shockSiteDensity_at_shock, bernoulliMarginal_false]; rfl
    · have hno : ∀ i : Fin 1, sx.pos i ≠ j := fun i hi ↦ by
        rw [Subsingleton.elim i 0, shockConfigOneEquiv_symm_apply] at hi; exact hjL hi.symm
      have hgap : shockGapIndex sx j = 0 := shockGapIndex_lt_first Nat.zero_lt_one sx (by
        rw [shockConfigOneEquiv_symm_apply, Fin.lt_def]
        have := j.isLt; have : j.val ≠ L - 1 := fun hv ↦ hjL (Fin.ext hv); dsimp [xL]; omega)
      rw [ite_eq_right hjL, shockSiteDensity_of_forall_ne sx ![ρ0, ρ1] ![ρStar] hno, hgap,
        bernoulliMarginal_false]; rfl
  have hmemL : xL ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨Fin.ext_iff.ne.mpr (by dsimp [xL]; omega), Finset.mem_univ xL⟩
  rw [Finset.prod_congr rfl hsite, ← Finset.mul_prod_erase _ _ hmemL, ite_eq_left rfl]
  have hrest : ∏ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase xL,
      (if j = xL then 1 - ρStar else 1 - ρ0) = (1 - ρ0) ^ (L - 2) := by
    rw [Finset.prod_congr rfl (fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]),
      Finset.prod_const, Finset.card_erase_of_mem hmemL,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [hrest]

private lemma shockMeasureVec_zero_vecMul_eq_zero_imp {L : ℕ} (hL : 2 ≤ L)
    {r ℓ α β γ δ ρ0 ρ1 ρStar : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hγ : 0 < γ) (hρS : ρStar = shockDensity1 α γ)
    (hW : shockMeasureVec ((shockConfigOneEquiv L).symm ⟨0, by omega⟩) ![ρ0, ρ1] ![ρStar] ᵥ*
      asepMatrix hL r ℓ α β γ δ = 0) :
    0 < ρ1 ∧ ρ1 < 1 ∧ ρ1 ≠ leftDensity r ℓ α γ := by
  let zL0 : Fin L := ⟨0, by omega⟩
  let x0 : ShockConfig L 1 := (shockConfigOneEquiv L).symm zL0
  let v : Fin L → Bool → ℝ := fun j ↦
    bernoulliMarginal (shockSiteDensity x0 ![ρ0, ρ1] ![ρStar] j)
  have hv : ∀ j : Fin L, v j false + v j true = 1 := fun _ ↦ bernoulliMarginal_false_add_true _
  have hv0 : v zL0 = bernoulliMarginal ρStar := by
    dsimp [v]
    have hx : x0.pos 0 = zL0 := shockConfigOneEquiv_symm_apply L zL0 0
    rw [← hx, shockSiteDensity_at_shock]; rfl
  have hv1 : v ⟨1, by omega⟩ = bernoulliMarginal ρ1 := by
    dsimp [v]
    have hno : ∀ j : Fin 1, x0.pos j ≠ ⟨1, by omega⟩ := fun j hj ↦ by
      rw [Subsingleton.elim j 0, shockConfigOneEquiv_symm_apply] at hj
      have hv' := congrArg Fin.val hj; dsimp [zL0] at hv'; omega
    have hgap : shockGapIndex x0 ⟨1, by omega⟩ = 1 :=
      shockGapIndex_gt_last Nat.zero_lt_one x0 (by
        rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr (by dsimp [zL0]; omega))
    rw [shockSiteDensity_of_forall_ne x0 ![ρ0, ρ1] ![ρStar] hno, hgap]; rfl
  have hgen := expectation_asepGenerator_eq_zero hL hW (fun ζ ↦ occInd (ζ ⟨0, by omega⟩))
  simp only [asepGenerator_occInd_left] at hgen
  have hsub : (∑ η : SpinConfig L, shockMeasureVec x0 ![ρ0, ρ1] ![ρStar] η *
        leftCurr α γ (by omega) η) -
      ∑ η : SpinConfig L, shockMeasureVec x0 ![ρ0, ρ1] ![ρStar] η *
        instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η = 0 := by
    simpa [mul_sub, Finset.sum_sub_distrib] using hgen
  change (∑ η : SpinConfig L, ketProd v η * leftCurr α γ (by omega) η) -
      ∑ η : SpinConfig L, ketProd v η * instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η = 0
    at hsub
  rw [expectation_leftCurr_ketProd (by omega) α γ v hv ρStar hv0,
    expectation_instCurrBulk_ketProd r ℓ ⟨0, by omega⟩ (by dsimp; omega) v hv ρStar ρ1 hv0 hv1]
    at hsub
  have hbd : α * (1 - ρStar) - γ * ρStar = 0 := by
    rw [hρS, shockDensity1_def]; have hsum : α + γ ≠ 0 := by linarith
    field_simp; ring
  rw [hbd, zero_sub, neg_eq_zero] at hsub
  have hs0 : 0 < ρStar := hρS ▸ shockDensity1_pos hα hγ.le
  have hs1 : ρStar < 1 := hρS ▸ shockDensity1_lt_one hα.le hγ
  have hρ1_pos : 0 < ρ1 := by
    by_contra hle; push Not at hle
    have hlhs : 0 < r * ρStar * (1 - ρ1) := mul_pos (mul_pos hr hs0) (by linarith)
    have hrhs : ℓ * (1 - ρStar) * ρ1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hℓ.le (sub_pos.mpr hs1).le) hle
    linarith
  have hρ1_lt : ρ1 < 1 := by
    by_contra hge; push Not at hge
    have hlhs : r * ρStar * (1 - ρ1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le hs0.le) (by linarith)
    have hrhs : 0 < ℓ * (1 - ρStar) * ρ1 := mul_pos (mul_pos hℓ (sub_pos.mpr hs1)) (by linarith)
    linarith
  refine ⟨hρ1_pos, hρ1_lt, fun heq ↦ ?_⟩
  have hmul : r * (α / γ) = ℓ * (kappaPlus r ℓ α γ)⁻¹ := by
    have h1 : r * (ρStar / (1 - ρStar)) = ℓ * (ρ1 / (1 - ρ1)) := by
      have h1s : 1 - ρStar ≠ 0 := (sub_pos.mpr hs1).ne'
      have h11 : 1 - ρ1 ≠ 0 := (sub_pos.mpr hρ1_lt).ne'
      field_simp at hsub ⊢; linarith
    have hf1 : ρ1 / (1 - ρ1) = (kappaPlus r ℓ α γ)⁻¹ := by
      rw [← fugacity_def, heq, fugacity_leftDensity hα hγ]
    have hfs : ρStar / (1 - ρStar) = α / γ := by
      rw [← fugacity_def, hρS, fugacity_shockDensity1 hγ.ne' (by linarith)]
    rwa [hf1, hfs] at h1
  exact r_mul_div_ne_ell_mul_inv_kappaPlus hr hℓ hne hα hγ hmul

/-- Non-stationarity of `μ^0` for all `2 ≤ L` outside `Ioo 0 1 \ {leftDensity r ℓ α γ}`. -/
theorem asepMatrix_vecMul_shockMeasureVec_zero_ne_zero_of_not_mem {L : ℕ} (hL : 2 ≤ L)
    {r ℓ α β γ δ ρ0 ρ1 : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hγ : 0 < γ)
    (hnot : ρ1 ≤ 0 ∨ 1 ≤ ρ1 ∨ ρ1 = leftDensity r ℓ α γ) :
    shockMeasureVec ((shockConfigOneEquiv L).symm ⟨0, by omega⟩) ![ρ0, ρ1] ![shockDensity1 α γ] ᵥ*
        asepMatrix hL r ℓ α β γ δ ≠ 0 := by
  intro hW
  obtain ⟨h0, h1, hne0⟩ :=
    shockMeasureVec_zero_vecMul_eq_zero_imp hL hr hℓ hne hα hγ rfl hW
  rcases hnot with hle | hge | heq <;> [linarith; linarith; exact hne0 heq]

/-- Unconditional non-stationarity `μ^0 ᵥ* W ≠ 0` for all `3 ≤ L` and all `ρ1 : ℝ`. -/
theorem asepMatrix_vecMul_shockMeasureVec_zero_ne_zero {L : ℕ} (hL : 3 ≤ L)
    {r ℓ α β γ δ ρ0 ρ1 : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hγ : 0 < γ) :
    shockMeasureVec ((shockConfigOneEquiv L).symm ⟨0, by omega⟩) ![ρ0, ρ1] ![shockDensity1 α γ] ᵥ*
        asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ ≠ 0 := by
  intro hW
  let ρStar := shockDensity1 α γ
  obtain ⟨h0, h1, _⟩ :=
    shockMeasureVec_zero_vecMul_eq_zero_imp (by omega) hr hℓ hne hα hγ rfl hW
  let zL0 : Fin L := ⟨0, by omega⟩
  let x0 : ShockConfig L 1 := (shockConfigOneEquiv L).symm zL0
  let v : Fin L → Bool → ℝ := fun j ↦
    bernoulliMarginal (shockSiteDensity x0 ![ρ0, ρ1] ![ρStar] j)
  have hv : ∀ j : Fin L, v j false + v j true = 1 := fun _ ↦ bernoulliMarginal_false_add_true _
  have hsite : ∀ m : Fin L, 0 < m.val → v m = bernoulliMarginal ρ1 := fun m hm ↦ by
    dsimp [v]
    have hno : ∀ j : Fin 1, x0.pos j ≠ m := fun j hj ↦ by
      rw [Subsingleton.elim j 0, shockConfigOneEquiv_symm_apply] at hj
      have hv' := congrArg Fin.val hj; dsimp [zL0] at hv'; omega
    have hgap : shockGapIndex x0 m = 1 :=
      shockGapIndex_gt_last Nat.zero_lt_one x0 (by
        rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr hm)
    rw [shockSiteDensity_of_forall_ne x0 ![ρ0, ρ1] ![ρStar] hno, hgap]; rfl
  have hv0 : v zL0 = bernoulliMarginal ρStar := by
    dsimp [v]; have hx : x0.pos 0 = zL0 := shockConfigOneEquiv_symm_apply L zL0 0
    rw [← hx, shockSiteDensity_at_shock]; rfl
  have hL1 := expectation_asepGenerator_eq_zero (by omega) hW
    (fun ζ ↦ occInd (ζ ⟨L - 1, by omega⟩))
  simp only [asepGenerator_occInd_right] at hL1
  have hsubL : (∑ η : SpinConfig L, shockMeasureVec x0 ![ρ0, ρ1] ![ρStar] η *
        instCurrBulk r ℓ ⟨L - 2, by omega⟩ (by dsimp; omega) η) -
      ∑ η : SpinConfig L, shockMeasureVec x0 ![ρ0, ρ1] ![ρStar] η *
        rightCurr β δ (by omega) η = 0 := by
    simpa [mul_sub, Finset.sum_sub_distrib] using hL1
  change (∑ η : SpinConfig L, ketProd v η *
        instCurrBulk r ℓ ⟨L - 2, by omega⟩ (by dsimp; omega) η) -
      ∑ η : SpinConfig L, ketProd v η * rightCurr β δ (by omega) η = 0 at hsubL
  have hk_eq : (⟨(⟨L - 2, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) =
      ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [expectation_instCurrBulk_ketProd r ℓ ⟨L - 2, by omega⟩ (by dsimp; omega) v hv ρ1 ρ1
        (hsite ⟨L - 2, by omega⟩ (by dsimp; omega))
        (by rw [hk_eq]; exact hsite ⟨L - 1, by omega⟩ (by dsimp; omega)),
    expectation_rightCurr_ketProd (by omega) β δ v hv ρ1
      (hsite ⟨L - 1, by omega⟩ (by dsimp; omega))] at hsubL
  have hH : (asepHamiltonian (by omega : 2 ≤ L) r ℓ α β γ δ *ᵥ ketProd v)
      (fun _ ↦ false) = 0 := by
    have hH0 := (generatorHamiltonian_mulVec_eq_zero_iff (asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ)
      (ketProd v)).mpr hW
    rw [Matrix.generatorHamiltonian_def, ← asepHamiltonian_def] at hH0
    exact congrFun hH0 (fun _ ↦ false)
  rw [asepHamiltonian_mulVec_ketProd_allFalse] at hH
  change (α * v zL0 false - γ * v zL0 true) * _ +
      (∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩, v j false) *
        (δ * v ⟨L - 1, by omega⟩ false - β * v ⟨L - 1, by omega⟩ true) = 0 at hH
  rw [hv0, hsite ⟨L - 1, by omega⟩ (by dsimp; omega)] at hH
  have hbd0 : α * bernoulliMarginal ρStar false - γ * bernoulliMarginal ρStar true = 0 := by
    rw [bernoulliMarginal_false, bernoulliMarginal_true]
    dsimp [ρStar]; rw [shockDensity1_def]; have hsum : α + γ ≠ 0 := by linarith
    field_simp; ring
  rw [hbd0, zero_mul, zero_add, bernoulliMarginal_false, bernoulliMarginal_true] at hH
  have hprod_ne : ∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩, v j false ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      by_cases hj0 : j.val = 0
      · have hj' : j = zL0 := Fin.ext hj0
        rw [hj', hv0, bernoulliMarginal_false]
        exact (sub_pos.mpr (shockDensity1_lt_one hα.le hγ)).ne'
      · rw [hsite j (Nat.pos_of_ne_zero hj0), bernoulliMarginal_false]
        exact (sub_pos.mpr h1).ne'
  have hbdL : δ * (1 - ρ1) - β * ρ1 = 0 := (mul_eq_zero.mp hH).resolve_left hprod_ne
  have hcur : (r - ℓ) * ρ1 * (1 - ρ1) = 0 := by linarith
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) h0.ne') (sub_pos.mpr h1).ne') hcur

private lemma rwMatrix_superdiag' {dL dR : ℝ} {L : ℕ} {x y : Fin L} (h : y.val = x.val + 1) :
    rwMatrix dL dR L x y = dR := by
  have hy_lt : y.val < L := y.isLt
  have hxL : x.val + 1 ≠ L := by omega
  have hyx : y ≠ x := Fin.ext_iff.ne.mpr (by omega)
  have h1 : y.val + 1 ≠ x.val := by omega
  rw [rwMatrix_apply, ite_eq_right h1, ite_eq_right hyx, ite_eq_right hxL, ite_eq_left h]; ring

private lemma rwMatrix_subdiag' {dL dR : ℝ} {L : ℕ} {x y : Fin L} (h : y.val + 1 = x.val) :
    rwMatrix dL dR L x y = dL := by
  have hx0 : x.val ≠ 0 := by omega
  have hyx : y ≠ x := Fin.ext_iff.ne.mpr (by omega)
  have h2 : y.val ≠ x.val + 1 := by omega
  rw [rwMatrix_apply, ite_eq_right hx0, ite_eq_left h, ite_eq_right hyx, ite_eq_right h2]; ring

private lemma rwMatrix_of_ne_adj' {dL dR : ℝ} {L : ℕ} {x y : Fin L} (hxy : x ≠ y)
    (h1 : y.val + 1 ≠ x.val) (h2 : y.val ≠ x.val + 1) :
    rwMatrix dL dR L x y = 0 := by
  have hyx : y ≠ x := Ne.symm hxy
  rw [rwMatrix_apply, ite_eq_right h1, ite_eq_right hyx, ite_eq_right h2]; ring

/-- Unconditional reverse-duality characterization for the single-shock sector over all `ρ1 : ℝ`
and all lattice sizes `2 ≤ L`. -/
theorem reverseDual_oneShock_iff {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    let ρ0 := leftDensity r ℓ α γ
    let ρStar := shockDensity1 α γ
    let dL := shockJumpLeft r ℓ ρ0 ρ1
    let dR := shockJumpRight r ℓ ρ0 ρ1
    let d1 := shockAsym r ℓ ρ0 ρ1
    IsReverseDualOperator (rwMatrix dL dR L) (asepMatrix hL r ℓ α β γ δ)
        (rwShockDualityMatrix L d1 ρ0 ρ1 ρStar) ↔
      IsShockStableStep r ℓ ρ0 ρ1 ∧ InManifoldBM 1 1 r ℓ α β γ δ := by
  intro ρ0 ρStar dL dR d1
  have hρ0_pos : 0 < ρ0 := leftDensity_pos hα hγ
  have hρ0_lt : ρ0 < 1 := leftDensity_lt_one hα hγ
  have hρS_pos : 0 < ρStar := shockDensity1_pos hα hγ.le
  have hρS_lt : ρStar < 1 := shockDensity1_lt_one hα.le hγ
  let e := shockConfigOneEquiv L
  let ρVec : Fin 2 → ℝ := ![ρ0, ρ1]
  let ρStarVec : Fin 1 → ℝ := ![ρStar]
  let zL0 : Fin L := ⟨0, by omega⟩
  have hQ_eq : Matrix.reindex e e (shockMatrix (fun _ ↦ dL) (fun _ ↦ dR) L) = rwMatrix dL dR L :=
    shockMatrix_one_eq_rwMatrix (fun _ ↦ dL) (fun _ ↦ dR) L
  have hR_eq : Matrix.reindex e (Equiv.refl (SpinConfig L))
      (shockDualityMatrix (fun _ ↦ d1) ρVec ρStarVec) =
      rwShockDualityMatrix L d1 ρ0 ρ1 ρStar := by
    ext x η
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
      shockDualityMatrix_apply, rwShockDualityMatrix_apply, shockRevWeight_apply, Fin.prod_univ_one]
    rfl
  constructor
  · intro hRev
    have hnot : ¬ (ρ1 ≤ 0 ∨ 1 ≤ ρ1 ∨ ρ1 = ρ0) := by
      intro hbad
      have hd1_zero : d1 = 0 := by
        dsimp [d1]; rw [shockAsym_def]
        rcases eq_or_ne ρ1 ρ0 with rfl | hdiff
        · simp [shockJumpRight_def, shockJumpLeft_def]
        · have hdiv_le : dR / dL ≤ 0 := by
            dsimp [dR, dL]; rw [shockJumpRight_def, shockJumpLeft_def, asepCurrent_def,
              asepCurrent_def]
            have hne0 : ρ1 - ρ0 ≠ 0 := sub_ne_zero.mpr hdiff
            have hsimp : ((r - ℓ) * ρ1 * (1 - ρ1) / (ρ1 - ρ0)) /
                ((r - ℓ) * ρ0 * (1 - ρ0) / (ρ1 - ρ0)) =
                (ρ1 * (1 - ρ1)) / (ρ0 * (1 - ρ0)) := by field_simp
            rw [hsimp]
            have hnum : ρ1 * (1 - ρ1) ≤ 0 := by
              rcases hbad with hle | hge | rfl
              · exact mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
              · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
              · exact absurd rfl hdiff
            exact div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hρ0_pos (sub_pos.mpr hρ0_lt)).le
          exact Real.sqrt_eq_zero_of_nonpos hdiv_le
      rw [isReverseDualOperator_iff] at hRev
      have hrow0 : shockMeasureVec (e.symm zL0) ρVec ρStarVec ᵥ* asepMatrix hL r ℓ α β γ δ =
          (-dR) • shockMeasureVec (e.symm zL0) ρVec ρStarVec := by
        ext η
        have hent := congrFun (congrFun hRev zL0) η
        simp only [Matrix.mul_apply, Matrix.transpose_apply, rwShockDualityMatrix_apply] at hent
        have h0lhs : ∑ y : SpinConfig L, d1 ^ (2 * zL0.val) *
              shockMeasureVec (e.symm zL0) ρVec ρStarVec y * asepMatrix hL r ℓ α β γ δ y η =
            (shockMeasureVec (e.symm zL0) ρVec ρStarVec ᵥ* asepMatrix hL r ℓ α β γ δ) η := by
          simp [Matrix.vecMul, dotProduct, zL0]
        have h0rhs : ∑ x : Fin L, rwMatrix dL dR L x zL0 *
              (d1 ^ (2 * x.val) * shockMeasureVec (e.symm x) ρVec ρStarVec η) =
            ((-dR) • shockMeasureVec (e.symm zL0) ρVec ρStarVec) η := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ zL0)]
          have hrest : ∑ x ∈ Finset.univ.erase zL0, rwMatrix dL dR L x zL0 *
                (d1 ^ (2 * x.val) * shockMeasureVec (e.symm x) ρVec ρStarVec η) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hx0 : x.val ≠ 0 := fun hv ↦ (Finset.ne_of_mem_erase hx) (Fin.ext hv)
              have hpow0 : d1 ^ (2 * x.val) = 0 := by rw [hd1_zero]; exact zero_pow (by omega)
              simp [hpow0]
          have hdiag0 : rwMatrix dL dR L zL0 zL0 = -dR := by
            rw [rwMatrix_apply]
            simp [zL0, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ L by omega]
          rw [hrest, add_zero, hdiag0]; simp [zL0]
        rw [← h0lhs, ← h0rhs, hent]
      have hsum0 : ∑ η : SpinConfig L,
          (shockMeasureVec (e.symm zL0) ρVec ρStarVec ᵥ* asepMatrix hL r ℓ α β γ δ) η = 0 := by
        simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun η' _ ↦ by
          rw [← Finset.mul_sum, (isMarkovGenerator_asepMatrix hL hr.le hℓ.le hα.le hβ.le hγ.le
            hδ.le).row_sum η', mul_zero]
      have hsumR : ∑ η : SpinConfig L,
          ((-dR) • shockMeasureVec (e.symm zL0) ρVec ρStarVec) η = -dR := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_shockMeasureVec, mul_one]
      rw [hrow0, hsumR] at hsum0
      have hdR0 : dR = 0 := by linarith
      rw [hdR0, neg_zero, zero_smul] at hrow0
      exact asepMatrix_vecMul_shockMeasureVec_zero_ne_zero_of_not_mem hL hr hℓ hne hα hγ
        hbad (by simpa [e, zL0, ρVec, ρStarVec, ρStar] using hrow0)
    push Not at hnot
    obtain ⟨hρ1_pos, hρ1_lt, hρ1_ne⟩ := hnot
    have hdL_ne : dL ≠ 0 := by
      dsimp [dL]; rw [shockJumpLeft_def, asepCurrent_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hρ0_pos.ne')
        (sub_pos.mpr hρ0_lt).ne') (sub_ne_zero.mpr hρ1_ne)
    have hdiv_pos : 0 < dR / dL := by
      dsimp [dR, dL]; rw [shockJumpRight_def, shockJumpLeft_def, asepCurrent_def, asepCurrent_def]
      have hne0 : ρ1 - ρ0 ≠ 0 := sub_ne_zero.mpr hρ1_ne
      have hsimp : ((r - ℓ) * ρ1 * (1 - ρ1) / (ρ1 - ρ0)) /
          ((r - ℓ) * ρ0 * (1 - ρ0) / (ρ1 - ρ0)) = (ρ1 * (1 - ρ1)) / (ρ0 * (1 - ρ0)) := by
        field_simp
      rw [hsimp]
      exact div_pos (mul_pos hρ1_pos (sub_pos.mpr hρ1_lt)) (mul_pos hρ0_pos (sub_pos.mpr hρ0_lt))
    have hd1_pos : 0 < d1 := Real.sqrt_pos.mpr hdiv_pos
    have hrevQ : IsReversibleMeasure (rwMatrix dL dR L) (fun x : Fin L ↦ d1 ^ (2 * x.val)) :=
      isReversibleMeasure_rwMatrix_of_div_pos hdL_ne hdiv_pos.le
    have hInt : rwShockMeasureMatrix L ρ0 ρ1 ρStar * asepMatrix hL r ℓ α β γ δ =
        rwMatrix dL dR L * rwShockMeasureMatrix L ρ0 ρ1 ρStar :=
      intertwine_of_isReversibleMeasure_of_isReverseDualOperator hrevQ
        (fun x ↦ pow_ne_zero _ hd1_pos.ne') hRev
    have hH : ∀ x : Fin L, asepHamiltonian hL r ℓ α β γ δ *ᵥ rwShockMeasureMatrix L ρ0 ρ1 ρStar x =
        -∑ y : Fin L, rwMatrix dL dR L x y • rwShockMeasureMatrix L ρ0 ρ1 ρStar y :=
      (intertwine_iff_asepHamiltonian hL r ℓ α β γ δ _ _).mp hInt
    let μ : Fin L → SpinConfig L → ℝ := fun x ↦ shockMeasureVec (e.symm x) ρVec ρStarVec
    have hμ_row : ∀ x : Fin L, rwShockMeasureMatrix L ρ0 ρ1 ρStar x = μ x := fun _ ↦ rfl
    -- Step A: x = 0 at allFalse => fugacity ρ1 = kappaPlus r ℓ β δ
    have hH0 := congrFun (hH zL0) (fun _ ↦ false)
    rw [hμ_row zL0, show μ zL0 = ketProd _ from rfl, asepHamiltonian_mulVec_ketProd_allFalse] at hH0
    have hbd0_z : α * (1 - ρStar) - γ * ρStar = 0 := by
      dsimp [ρStar]; rw [shockDensity1_def]; have hsum : α + γ ≠ 0 := by linarith
      field_simp; ring
    have hm0_part : (α * bernoulliMarginal (shockSiteDensity (e.symm zL0) ρVec ρStarVec zL0)
          false -
        γ * bernoulliMarginal (shockSiteDensity (e.symm zL0) ρVec ρStarVec zL0) true) = 0 := by
      have hst : shockSiteDensity (e.symm zL0) ρVec ρStarVec zL0 = ρStar := by
        simpa [e, zL0, ρStarVec] using shockSiteDensity_at_shock (e.symm zL0) ρVec ρStarVec 0
      rw [hst, bernoulliMarginal_false, bernoulliMarginal_true]
      exact hbd0_z
    have hlast0 : shockSiteDensity (e.symm zL0) ρVec ρStarVec ⟨L - 1, by omega⟩ = ρ1 := by
      have hno : ∀ i : Fin 1, (e.symm zL0).pos i ≠ ⟨L - 1, by omega⟩ := fun i hi ↦ by
        rw [Subsingleton.elim i 0, shockConfigOneEquiv_symm_apply] at hi
        have hv := congrArg Fin.val hi; dsimp [zL0] at hv; omega
      have hgap : shockGapIndex (e.symm zL0) ⟨L - 1, by omega⟩ = 1 :=
        shockGapIndex_gt_last Nat.zero_lt_one _ (by
          rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr (by dsimp [zL0]; omega))
      rw [shockSiteDensity_of_forall_ne _ ρVec ρStarVec hno, hgap]; rfl
    have hR0 : (-∑ y : Fin L, rwMatrix dL dR L zL0 y • rwShockMeasureMatrix L ρ0 ρ1 ρStar y)
          (fun _ ↦ false) = dR * ((1 - ρStar) * (1 - ρ1) ^ (L - 2) * (ρ0 - ρ1)) := by
      have hsumQ : (-∑ y : Fin L, rwMatrix dL dR L zL0 y • μ y) (fun _ ↦ false) =
          dR * (μ zL0 (fun _ ↦ false) - μ ⟨1, by omega⟩ (fun _ ↦ false)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ zL0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨Fin.ext_iff.ne.mpr (by dsimp [zL0]; omega), Finset.mem_univ ⟨1, by omega⟩⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase zL0).erase ⟨1, by omega⟩,
            rwMatrix dL dR L zL0 y • μ y = 0 := Finset.sum_eq_zero fun y hy ↦ by
          have hy1 := (Finset.mem_erase.mp hy).1
          have hy0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          rw [rwMatrix_of_ne_adj' hy0.symm (by intro h; simp [zL0] at h)
            (fun h ↦ hy1 (Fin.ext (by dsimp [zL0] at h; exact h))), zero_smul]
        have hdiag0 : rwMatrix dL dR L zL0 zL0 = -dR := by
          rw [rwMatrix_apply]; simp [zL0, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ L by omega]
        rw [hrest, add_zero, hdiag0, rwMatrix_superdiag' (by simp [zL0])]
        simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]; ring
      simp_rw [hμ_row]
      rw [hsumQ]
      simp only [μ, e, ρVec, ρStarVec]
      rw [prod_oneShock_allFalse ρ0 ρ1 ρStar zL0, prod_oneShock_allFalse ρ0 ρ1 ρStar ⟨1, by omega⟩]
      have hp1 : (1 - ρ1) ^ (L - 1 - 0) = (1 - ρ1) * (1 - ρ1) ^ (L - 2) := by
        rw [← pow_succ']; congr 1; omega
      simp only [zL0, pow_zero, mul_one, pow_one,
        show L - 1 - 1 = L - 2 by omega, hp1]
      ring
    rw [hm0_part, zero_mul, zero_add, prod_oneShock_erase_last hL, hlast0, bernoulliMarginal_false,
      bernoulliMarginal_true, hR0] at hH0
    have hprod_ne0 : (1 - ρStar) * (1 - ρ1) ^ (L - 2) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr hρS_lt).ne' (pow_ne_zero _ (sub_pos.mpr hρ1_lt).ne')
    have hbd1 : δ * (1 - ρ1) - β * ρ1 = dR * (ρ0 - ρ1) := by
      have hclr : ((1 - ρStar) * (1 - ρ1) ^ (L - 2)) *
          ((δ * (1 - ρ1) - β * ρ1) - dR * (ρ0 - ρ1)) = 0 := by linear_combination hH0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hclr).resolve_left hprod_ne0)
    have hdR_diff : dR * (ρ0 - ρ1) = -(r - ℓ) * ρ1 * (1 - ρ1) := by
      dsimp [dR]; rw [shockJumpRight_def, asepCurrent_def]
      have hne0 : ρ1 - ρ0 ≠ 0 := sub_ne_zero.mpr hρ1_ne
      field_simp; ring
    rw [hdR_diff] at hbd1
    have hfg1 : fugacity ρ1 = kappaPlus r ℓ β δ :=
      ((kappaPlus_eq_fugacity_iff (r := r) (ℓ := ℓ) hβ hδ hρ1_pos hρ1_lt).mpr
        (by linarith)).symm
    -- Step B: x = L - 1 at allFalse => α β / (γ δ) = 1
    let xL : Fin L := ⟨L - 1, by omega⟩
    have hHL := congrFun (hH xL) (fun _ ↦ false)
    rw [hμ_row xL, show μ xL = ketProd _ from rfl, asepHamiltonian_mulVec_ketProd_allFalse] at hHL
    have h0_site : shockSiteDensity (e.symm xL) ρVec ρStarVec zL0 = ρ0 := by
      have hno : ∀ i : Fin 1, (e.symm xL).pos i ≠ zL0 := fun i hi ↦ by
        rw [Subsingleton.elim i 0, shockConfigOneEquiv_symm_apply] at hi
        have hv := congrArg Fin.val hi; dsimp [xL, zL0] at hv; omega
      have hgap : shockGapIndex (e.symm xL) zL0 = 0 :=
        shockGapIndex_lt_first Nat.zero_lt_one _ (by
          rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr (by dsimp [xL, zL0]; omega))
      rw [shockSiteDensity_of_forall_ne _ ρVec ρStarVec hno, hgap]; rfl
    have hL_site : shockSiteDensity (e.symm xL) ρVec ρStarVec xL = ρStar := by
      simpa [e, xL, ρStarVec] using shockSiteDensity_at_shock (e.symm xL) ρVec ρStarVec 0
    have h0_val : α * (1 - ρ0) - γ * ρ0 = (r - ℓ) * ρ0 * (1 - ρ0) :=
      ((kappaPlus_eq_inv_fugacity_iff (r := r) (ℓ := ℓ) hα hγ hρ0_pos hρ0_lt).mp
        (by rw [fugacity_leftDensity hα hγ, inv_inv])).symm
    have hprodL' : (∏ j ∈ Finset.univ.erase xL,
          bernoulliMarginal (shockSiteDensity (e.symm xL) ρVec ρStarVec j) false) =
        (1 - ρ0) ^ (L - 1) := by
      have hconst : ∀ j ∈ Finset.univ.erase xL,
          bernoulliMarginal (shockSiteDensity (e.symm xL) ρVec ρStarVec j) false = 1 - ρ0 :=
        fun j hj ↦ by
          have hno : ∀ i : Fin 1, (e.symm xL).pos i ≠ j := fun i hi ↦ by
            rw [Subsingleton.elim i 0, shockConfigOneEquiv_symm_apply] at hi
            exact (Finset.ne_of_mem_erase hj) hi.symm
          have hgap : shockGapIndex (e.symm xL) j = 0 :=
            shockGapIndex_lt_first Nat.zero_lt_one _ (by
              rw [shockConfigOneEquiv_symm_apply, Fin.lt_def]
              have := j.isLt
              have hne' : j.val ≠ L - 1 := fun hv ↦ (Finset.ne_of_mem_erase hj) (Fin.ext hv)
              dsimp [xL]; omega)
          rw [shockSiteDensity_of_forall_ne _ ρVec ρStarVec hno, hgap, bernoulliMarginal_false]; rfl
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hRL : (-∑ y : Fin L, rwMatrix dL dR L xL y • rwShockMeasureMatrix L ρ0 ρ1 ρStar y)
          (fun _ ↦ false) = dL * ((1 - ρStar) * (1 - ρ0) ^ (L - 2) * (ρ1 - ρ0)) := by
      let xLm : Fin L := ⟨L - 2, by omega⟩
      have hne_Lm : xLm ≠ xL := Fin.ext_iff.ne.mpr (by dsimp [xLm, xL]; omega)
      have hsumQ : (-∑ y : Fin L, rwMatrix dL dR L xL y • μ y) (fun _ ↦ false) =
          dL * (μ xL (fun _ ↦ false) - μ xLm (fun _ ↦ false)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xL),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_Lm, Finset.mem_univ xLm⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase xL).erase xLm,
            rwMatrix dL dR L xL y • μ y = 0 := Finset.sum_eq_zero fun y hy ↦ by
          have hy1 := (Finset.mem_erase.mp hy).1
          have hy2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          rw [rwMatrix_of_ne_adj' hy2.symm
            (fun h ↦ hy1 (Fin.ext (by dsimp [xLm, xL] at h ⊢; omega)))
            (fun h ↦ by have := y.isLt; dsimp [xL] at h; omega), zero_smul]
        have hdiagL : rwMatrix dL dR L xL xL = -dL := by
          rw [rwMatrix_apply]
          simp [show xL.val + 1 = L by dsimp [xL]; omega,
            show xL.val ≠ 0 by dsimp [xL]; omega, show L ≠ xL.val by dsimp [xL]; omega]
        rw [hrest, add_zero, hdiagL, rwMatrix_subdiag' (by dsimp [xLm, xL]; omega)]
        simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]; ring
      simp_rw [hμ_row]
      rw [hsumQ]
      simp only [μ, e, ρVec, ρStarVec]
      rw [prod_oneShock_allFalse ρ0 ρ1 ρStar xL, prod_oneShock_allFalse ρ0 ρ1 ρStar xLm]
      have hp0 : (1 - ρ0) ^ xL.val = (1 - ρ0) * (1 - ρ0) ^ (L - 2) := by
        rw [← pow_succ']; congr 1; dsimp [xL]; omega
      simp only [xL, xLm, show L - 1 - (L - 1) = 0 by omega, show L - 1 - (L - 2) = 1 by omega,
        pow_zero, pow_one, mul_one, hp0]
      ring
    have hdL_diff : dL * ((1 - ρStar) * (1 - ρ0) ^ (L - 2) * (ρ1 - ρ0)) =
        ((r - ℓ) * ρ0 * (1 - ρ0)) * ((1 - ρStar) * (1 - ρ0) ^ (L - 2)) := by
      dsimp [dL]; rw [shockJumpLeft_def, asepCurrent_def]
      have hne0 : ρ1 - ρ0 ≠ 0 := sub_ne_zero.mpr hρ1_ne
      field_simp
    rw [h0_site, bernoulliMarginal_false, bernoulliMarginal_true, h0_val,
      prod_oneShock_erase_zero hL, hprodL', hL_site, bernoulliMarginal_false,
      bernoulliMarginal_true, hRL, hdL_diff] at hHL
    have hS_zero : δ * (1 - ρStar) - β * ρStar = 0 := by
      have hclr : (1 - ρ0) ^ (L - 1) * (δ * (1 - ρStar) - β * ρStar) = 0 := by linarith
      exact (mul_eq_zero.mp hclr).resolve_left (pow_ne_zero _ (sub_pos.mpr hρ0_lt).ne')
    have hfgS_eq : α / γ = δ / β := by
      have h1 : δ * (1 - ρStar) = β * ρStar := sub_eq_zero.mp hS_zero
      have h1s : 1 - ρStar ≠ 0 := (sub_pos.mpr hρS_lt).ne'
      have hfz : ρStar / (1 - ρStar) = α / γ := by
        rw [← fugacity_def]; exact fugacity_shockDensity1 hγ.ne' (by linarith)
      have h2 : ρStar * γ = (1 - ρStar) * α := by field_simp at hfz; linarith
      have hmul : δ * (1 - ρStar) * (ρStar * γ) = β * ρStar * ((1 - ρStar) * α) :=
        congrArg₂ (· * ·) h1 h2
      have hmul' : (1 - ρStar) * ρStar * (δ * γ - β * α) = 0 := by linear_combination hmul
      have hprod_ne : (1 - ρStar) * ρStar ≠ 0 := mul_ne_zero h1s hρS_pos.ne'
      have heq' : δ * γ = β * α := sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hprod_ne)
      field_simp; linarith
    have hrat : α * β / (γ * δ) = asepQ r ℓ ^ (-(2 * ((1 : ℤ) - 1))) := by
      simp only [sub_self, mul_zero, neg_zero, zpow_zero]
      field_simp at hfgS_eq ⊢; linarith
    have hρ1_ne_S : ρ1 ≠ ρStar := by
      intro heq
      rw [heq, show ρStar = shockDensity1 α γ from rfl, fugacity_shockDensity1 hγ.ne' (by linarith),
        hfgS_eq] at hfg1
      exact kappaPlus_ne_div_of_ne hne hβ hδ hfg1.symm
    -- Step C: x = 0 against occInd (η 0) => IsShockStableStep r ℓ ρ0 ρ1
    have hexp := expectations_of_intertwine hL hInt zL0 (fun ζ ↦ occInd (ζ ⟨0, by omega⟩))
    simp only [asepGenerator_occInd_left] at hexp
    have hsub0 : (∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar zL0 η *
          leftCurr α γ (by omega) η) -
        ∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar zL0 η *
          instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η =
        dR * ((∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar ⟨1, by omega⟩ η *
            occInd (η ⟨0, by omega⟩)) -
          ∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar zL0 η *
            occInd (η ⟨0, by omega⟩)) := by
      have hRsum : ∑ y : Fin L, rwMatrix dL dR L zL0 y *
            (∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar y η *
              occInd (η ⟨0, by omega⟩)) =
          dR * ((∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar ⟨1, by omega⟩ η *
              occInd (η ⟨0, by omega⟩)) -
            ∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar zL0 η *
              occInd (η ⟨0, by omega⟩)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ zL0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨Fin.ext_iff.ne.mpr (by dsimp [zL0]; omega), Finset.mem_univ ⟨1, by omega⟩⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase zL0).erase ⟨1, by omega⟩,
            rwMatrix dL dR L zL0 y *
              (∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar y η *
                occInd (η ⟨0, by omega⟩)) =
            0 := Finset.sum_eq_zero fun y hy ↦ by
          have hy1 := (Finset.mem_erase.mp hy).1
          have hy0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          rw [rwMatrix_of_ne_adj' hy0.symm (by intro h; simp [zL0] at h)
            (fun h ↦ hy1 (Fin.ext (by dsimp [zL0] at h; exact h))), zero_mul]
        have hdiag0 : rwMatrix dL dR L zL0 zL0 = -dR := by
          rw [rwMatrix_apply]; simp [zL0, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ L by omega]
        rw [hrest, add_zero, hdiag0, rwMatrix_superdiag' (by simp [zL0])]; ring
      rw [hRsum] at hexp
      simpa [mul_sub, Finset.sum_sub_distrib] using hexp
    have hk0 : ∀ x : Fin L,
        (∑ η : SpinConfig L, rwShockMeasureMatrix L ρ0 ρ1 ρStar x η *
          occInd (η ⟨0, by omega⟩)) =
        shockSiteDensity (e.symm x) ρVec ρStarVec ⟨0, by omega⟩ := fun x ↦
      sum_shockMeasureVec_mul_occInd (e.symm x) ρVec ρStarVec ⟨0, by omega⟩
    have hs0_val : shockSiteDensity (e.symm zL0) ρVec ρStarVec ⟨0, by omega⟩ = ρStar := by
      simpa [e, zL0, ρStarVec] using shockSiteDensity_at_shock (e.symm zL0) ρVec ρStarVec 0
    have hs1_val : shockSiteDensity (e.symm ⟨1, by omega⟩) ρVec ρStarVec zL0 = ρ0 := by
      have hno : ∀ i : Fin 1, (e.symm ⟨1, by omega⟩).pos i ≠ zL0 := fun i hi ↦ by
        rw [Subsingleton.elim i 0, shockConfigOneEquiv_symm_apply] at hi
        have hv := congrArg Fin.val hi; dsimp [zL0] at hv; omega
      have hgap : shockGapIndex (e.symm ⟨1, by omega⟩) zL0 = 0 :=
        shockGapIndex_lt_first Nat.zero_lt_one _ (by
          rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr (by dsimp [zL0]; omega))
      rw [shockSiteDensity_of_forall_ne _ ρVec ρStarVec hno, hgap]; rfl
    rw [hk0 zL0, hk0 ⟨1, by omega⟩, hs0_val, hs1_val] at hsub0
    let v0 : Fin L → Bool → ℝ := fun j ↦
      bernoulliMarginal (shockSiteDensity (e.symm zL0) ρVec ρStarVec j)
    have h0v : v0 zL0 = bernoulliMarginal ρStar := by
      dsimp [v0]; exact congrArg bernoulliMarginal hs0_val
    have h1v : v0 ⟨1, by omega⟩ = bernoulliMarginal ρ1 := by
      dsimp [v0]
      have hno : ∀ i : Fin 1, (e.symm zL0).pos i ≠ ⟨1, by omega⟩ := fun i hi ↦ by
        rw [Subsingleton.elim i 0, shockConfigOneEquiv_symm_apply] at hi
        have hv := congrArg Fin.val hi; dsimp [zL0] at hv; omega
      have hgap : shockGapIndex (e.symm zL0) ⟨1, by omega⟩ = 1 :=
        shockGapIndex_gt_last Nat.zero_lt_one _ (by
          rw [shockConfigOneEquiv_symm_apply]; exact Fin.lt_def.mpr (by dsimp [zL0]; omega))
      rw [shockSiteDensity_of_forall_ne _ ρVec ρStarVec hno, hgap]; rfl
    have hμ0_eq : rwShockMeasureMatrix L ρ0 ρ1 ρStar zL0 = ketProd v0 := rfl
    rw [hμ0_eq, expectation_leftCurr_ketProd (by omega) α γ v0
        (fun _ ↦ bernoulliMarginal_false_add_true _) ρStar h0v,
      expectation_instCurrBulk_ketProd r ℓ zL0 (by dsimp [zL0]; omega) v0
        (fun _ ↦ bernoulliMarginal_false_add_true _) ρStar ρ1 h0v h1v,
      hbd0_z, zero_sub] at hsub0
    have hfac := shockCrossFactorRight hρ0_lt hρ1_lt hρS_lt hρ1_ne hsub0
    have hz_ne : fugacity ρ1 - fugacity ρStar ≠ 0 := by
      intro h0; have he := sub_eq_zero.mp h0
      rw [fugacity_eq_iff hρ1_lt.ne (by linarith [fugacity_pos hρS_pos hρS_lt])] at he
      rw [densityOfFugacity_fugacity hρS_lt.ne] at he
      exact hρ1_ne_S he
    have hell : ℓ * fugacity ρ1 = r * fugacity ρ0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz_ne)
    have hstab := isShockStableStep_of_ell_mul_fugacity_eq hr hℓ hρ0_pos hρ0_lt hρ1_pos hρ1_lt hell
    refine ⟨hstab, (inManifoldBM_iff_inManifoldB_and_rateRatio hr hℓ hα hβ hγ hδ).mpr ⟨?_, hrat⟩⟩
    rw [inManifoldB_iff, ← hfg1, ← inv_inv (kappaPlus r ℓ α γ), ← fugacity_leftDensity hα hγ]
    change (fugacity ρ0)⁻¹ * fugacity ρ1 = asepQ r ℓ ^ 2
    rw [hstab.2.2.2.2, mul_left_comm,
      inv_mul_cancel₀ (fugacity_pos hρ0_pos hρ0_lt).ne', mul_one]
  · rintro ⟨hstab, hBM⟩
    have hrew : IsReverseDualOperator (Matrix.reindex e e (shockMatrix (fun _ ↦ dL) (fun _ ↦ dR) L))
        (asepMatrix hL r ℓ α β γ δ)
        (Matrix.reindex e (Equiv.refl (SpinConfig L))
          (shockDualityMatrix (fun _ ↦ d1) ρVec ρStarVec)) := by
      refine (isReverseDualOperator_reindex_iff e _ _ _).mpr ?_
      have hs : IsShockStable r ℓ ρVec := fun i ↦ by rw [Subsingleton.elim i 0]; exact hstab
      have hdL : shockLeftRates r ℓ ρVec = fun _ ↦ dL := by ext i; rw [Subsingleton.elim i 0]; rfl
      have hdR : shockRightRates r ℓ ρVec = fun _ ↦ dR := by ext i; rw [Subsingleton.elim i 0]; rfl
      have hd1 : shockAsyms r ℓ ρVec = fun _ ↦ d1 := by ext i; rw [Subsingleton.elim i 0]; rfl
      have hρS : (fun i : Fin 1 ↦ shockDensityStar α γ r ℓ i.val) = ρStarVec := by
        ext i; rw [Subsingleton.elim i 0]; exact shockDensityStar_zero hγ.ne' (by linarith)
      have hfwd := isReverseDualOperator_nShock_of_isShockStable hL le_rfl hr hℓ hne hα hβ hγ hδ
        hs rfl hBM
      simpa only [hdL, hdR, hd1, hρS] using hfwd
    rwa [hQ_eq, hR_eq] at hrew

/-- Single-shock reverse duality in the `(ω_±, ρ_±)` boundary parametrization. -/
theorem reverseDual_oneShock_param_iff {L : ℕ} (hL : 2 ≤ L) {r ℓ ωm ωp ρm ρp ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hωmr : 0 < r + ωm) (hωmℓ : 0 < ℓ + ωm) (hωpr : 0 < r + ωp) (hωpℓ : 0 < ℓ + ωp)
    (hρm0 : 0 < ρm) (hρm1 : ρm < 1) (hρp0 : 0 < ρp) (hρp1 : ρp < 1) :
    let α := alphaParam r ωm ρm
    let γ := gammaParam ℓ ωm ρm
    let β := betaParam r ωp ρp
    let δ := deltaParam ℓ ωp ρp
    let ρStar := shockDensity1 α γ
    let dL := shockJumpLeft r ℓ ρm ρ1
    let dR := shockJumpRight r ℓ ρm ρ1
    let d1 := shockAsym r ℓ ρm ρ1
    IsReverseDualOperator (rwMatrix dL dR L) (asepMatrix hL r ℓ α β γ δ)
        (rwShockDualityMatrix L d1 ρm ρ1 ρStar) ↔
      IsShockStableStep r ℓ ρm ρ1 ∧
        fugacity ρp / fugacity ρm = asepQ r ℓ ^ 2 ∧
        (r + ωm) * (r + ωp) / ((ℓ + ωm) * (ℓ + ωp)) = asepQ r ℓ ^ 2 := by
  intro α γ β δ ρStar dL dR d1
  have hα := alphaParam_pos hωmr hρm0
  have hγ := gammaParam_pos hωmℓ hρm1
  have hβ := betaParam_pos hωpr hρp1
  have hδ := deltaParam_pos hωpℓ hρp0
  have hρm_eq : ρm = leftDensity r ℓ α γ :=
    (leftBoundaryParam_eq hα hγ hρm0 hρm1 rfl rfl).1
  rw [← inManifoldBM_param_iff (M := 1) (N := 1) hr hℓ hωmr hωmℓ hωpr hωpℓ hρm0 hρm1 hρp0 hρp1]
  have hmain := reverseDual_oneShock_iff (L := L) hL (ρ1 := ρ1) hr hℓ hne hα hβ hγ hδ
  dsimp only at hmain
  rwa [← hρm_eq] at hmain

end OneShockReverseDuality

end Papers.arxiv_2211_02844
