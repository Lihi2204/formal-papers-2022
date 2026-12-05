module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan,
   Zilong Liu, Xianfu Lei, Xiaohu Tang, "Low Ambiguity Zone: Theoretical Bounds and
   Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems",
   arXiv:2202.04793 (v1), https://arxiv.org/abs/2202.04793. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04793.ZoneGram

/-!
# Ambiguity Lower Bounds for Spectrally-Constrained Sequence Families

This module formalizes the periodic low ambiguity zone (LAZ), zero ambiguity zone (ZAZ), Tsai
low correlation zone (LCZ), Liu periodic correlation, and global auto- and cross-ambiguity lower
bounds for spectrally-constrained sequence (SCS) families from `arXiv:2202.04793v1` (Sections III
and IV-B), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04793.freq_diag_sq_le_weighted_sum_periodicCrossAmbiguity` and
  `Papers.arxiv_2202_04793.scs_weighted_sum_periodicCrossAmbiguity_ge`: frequency-domain
  diagonal Gram energy lower bound for spectrally-constrained sequence families.
* `Papers.arxiv_2202_04793.scs_laz_weighted_bound`,
  `Papers.arxiv_2202_04793.scs_laz_sq_lower_bound`,
  `Papers.arxiv_2202_04793.scs_laz_lower_bound`,
  `Papers.arxiv_2202_04793.scs_zaz_mul_le`,
  `Papers.arxiv_2202_04793.scs_zaz_rectZoneArea_le`,
  `Papers.arxiv_2202_04793.scs_lcz_tsai_sq_lower_bound`,
  `Papers.arxiv_2202_04793.scs_lcz_tsai_lower_bound`,
  `Papers.arxiv_2202_04793.liu_scs_periodic_corr_sq_lower_bound`, and
  `Papers.arxiv_2202_04793.liu_scs_periodic_corr_lower_bound`: periodic LAZ, ZAZ, Tsai LCZ, and
  Liu global periodic correlation bounds for SCS families.
* `Papers.arxiv_2202_04793.scs_global_weighted_bound`,
  `Papers.arxiv_2202_04793.scs_global_sq_lower_bound`,
  `Papers.arxiv_2202_04793.scs_globalAmbiguityMax_sq_lower_bound`,
  `Papers.arxiv_2202_04793.scs_global_autoAmbiguity_lower_bound`,
  `Papers.arxiv_2202_04793.scs_global_crossAmbiguity_lower_bound`,
  `Papers.arxiv_2202_04793.scs_autoAmbiguityMax_lower_bound`, and
  `Papers.arxiv_2202_04793.scs_crossAmbiguityMax_lower_bound`: global auto-, cross-, and joint
  ambiguity lower bounds for spectrally-constrained sequence families.

## Source correspondence

* Section III, Eq. (16): `liu_scs_periodic_corr_sq_lower_bound`,
  `liu_scs_periodic_corr_lower_bound`.
* Section IV-B, Theorem 2 and Remark 2 (Eqs. 34–43, ):
  `freq_diag_sq_le_weighted_sum_periodicCrossAmbiguity`,
  `scs_weighted_sum_periodicCrossAmbiguity_ge`, `scs_laz_weighted_bound`, `scs_laz_sq_lower_bound`,
  `scs_laz_lower_bound`, `scs_zaz_mul_le`, `scs_zaz_rectZoneArea_le`, `scs_lcz_tsai_sq_lower_bound`,
  `scs_lcz_tsai_lower_bound`.
* Section IV-B, Eq. (46) and Theorem 3 (Eqs. 44–48, ): `scs_global_weighted_bound`,
  `scs_global_sq_lower_bound`, `scs_globalAmbiguityMax_sq_lower_bound`,
  `scs_global_autoAmbiguity_lower_bound`, `scs_global_crossAmbiguity_lower_bound`,
  `scs_autoAmbiguityMax_lower_bound`, `scs_crossAmbiguityMax_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04793

open Complex BigOperators

/-! ### 1. Periodic LAZ, ZAZ, and LCZ Bounds for Spectrally-Constrained Sequences -/

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar (N := N) x : ℂ) = ZMod.stdAddChar (N := N) (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖(ZMod.stdAddChar (N := N) x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma scs_freq_inner_norm_sq {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) (τ₁ τ₂ ν₁ ν₂ : ZMod N) :
    ‖∑ f : ZMod N,
      (unitaryDft a (f + ν₁) * (ZMod.stdAddChar (N := N) (-(f * τ₁)) : ℂ)) *
        star (unitaryDft b (f + ν₂) * (ZMod.stdAddChar (N := N) (-(f * τ₂)) : ℂ))‖ ^ 2 =
    ‖periodicCrossAmbiguity a b (τ₁ - τ₂) (ν₂ - ν₁)‖ ^ 2 := by
  have hshift :
      (∑ f : ZMod N,
        (unitaryDft a (f + ν₁) * (ZMod.stdAddChar (N := N) (-(f * τ₁)) : ℂ)) *
          star (unitaryDft b (f + ν₂) * (ZMod.stdAddChar (N := N) (-(f * τ₂)) : ℂ))) =
      (ZMod.stdAddChar (N := N) (ν₂ * (τ₁ - τ₂)) : ℂ) *
        periodicCrossAmbiguity a b (τ₁ - τ₂) (ν₂ - ν₁) := by
    rw [periodicCrossAmbiguity_eq_sum_unitaryDft, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight ν₂) _ _ fun f ↦ ?_
    change (unitaryDft a (f + ν₁) * (ZMod.stdAddChar (N := N) (-(f * τ₁)) : ℂ)) *
        star (unitaryDft b (f + ν₂) * (ZMod.stdAddChar (N := N) (-(f * τ₂)) : ℂ)) =
      (ZMod.stdAddChar (N := N) (ν₂ * (τ₁ - τ₂)) : ℂ) *
        (unitaryDft a (f + ν₂ - (ν₂ - ν₁)) * star (unitaryDft b (f + ν₂)) *
          (ZMod.stdAddChar (N := N) (-((f + ν₂) * (τ₁ - τ₂))) : ℂ))
    simp only [star_mul', star_stdAddChar, neg_neg]
    have hsub : f + ν₂ - (ν₂ - ν₁) = f + ν₁ := by ring
    rw [hsub]
    have hchar :
        (ZMod.stdAddChar (N := N) (-(f * τ₁)) : ℂ) *
          (ZMod.stdAddChar (N := N) (f * τ₂) : ℂ) =
        (ZMod.stdAddChar (N := N) (ν₂ * (τ₁ - τ₂)) : ℂ) *
          (ZMod.stdAddChar (N := N) (-((f + ν₂) * (τ₁ - τ₂))) : ℂ) := by
      simp_rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc
      unitaryDft a (f + ν₁) * (ZMod.stdAddChar (N := N) (-(f * τ₁)) : ℂ) *
          (star (unitaryDft b (f + ν₂)) * (ZMod.stdAddChar (N := N) (f * τ₂) : ℂ))
        = unitaryDft a (f + ν₁) * star (unitaryDft b (f + ν₂)) *
            ((ZMod.stdAddChar (N := N) (-(f * τ₁)) : ℂ) *
              (ZMod.stdAddChar (N := N) (f * τ₂) : ℂ)) := by ring
      _ = (ZMod.stdAddChar (N := N) (ν₂ * (τ₁ - τ₂)) : ℂ) *
            (unitaryDft a (f + ν₁) * star (unitaryDft b (f + ν₂)) *
              (ZMod.stdAddChar (N := N) (-((f + ν₂) * (τ₁ - τ₂))) : ℂ)) := by rw [hchar]; ring
  rw [hshift, norm_mul, norm_stdAddChar, one_mul]

/-- Frequency-domain diagonal Gram inequality for any sequence family
$c : \mathrm{Fin}\, M \to \mathrm{ZMod}\, N \to \mathbb{C}$:
$\sum_{f} \left(\sum_{j=1}^M Z_x \sum_{\nu=0}^{Z_y-1} \|C_j(f + \nu)\|^2\right)^2$ is at most the
triangularly weighted sum of $\|AF_{c_j, c_k}(\tau, \nu)\|^2$ over `rectZone Zx Zy`. -/
theorem freq_diag_sq_le_weighted_sum_periodicCrossAmbiguity {N M Zx Zy : ℕ} [NeZero N]
    (c : Fin M → ZMod N → ℂ) :
    ∑ f : ZMod N,
      (∑ j : Fin M, (Zx : ℝ) * ∑ ν ∈ Finset.range Zy,
        ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) ^ 2 ≤
    ∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
      ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) *
        ‖periodicCrossAmbiguity (c j) (c k) (p.1 : ZMod N) (p.2 : ZMod N)‖ ^ 2 := by
  let W (x : Fin M × ℕ × ℕ) (f : ZMod N) : ℂ :=
    unitaryDft (c x.1) (f + (x.2.2 : ZMod N)) *
      (ZMod.stdAddChar (N := N) (-(f * (x.2.1 : ZMod N))) : ℂ)
  have hgram := sum_diag_sq_le_sum_inner_sq
    ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy)) Finset.univ W
  have hlhs :
      (∑ f : ZMod N,
        (∑ x ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy),
          ‖W x f‖ ^ 2) ^ 2) =
      ∑ f : ZMod N,
        (∑ j : Fin M, (Zx : ℝ) * ∑ ν ∈ Finset.range Zy,
          ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) ^ 2 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    congr 1
    simp only [W, Finset.sum_product, norm_mul, norm_stdAddChar, mul_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrhs :
      (∑ x ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy),
        ∑ y ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy),
          ‖∑ f : ZMod N, W x f * star (W y f)‖ ^ 2) =
      ∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
        ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) *
          ‖periodicCrossAmbiguity (c j) (c k) (p.1 : ZMod N) (p.2 : ZMod N)‖ ^ 2 := by
    rw [sum_prod_three_reorder (M := M) (Zx := Zx) (Zy := Zy)
      (fun j τ₁ ν₁ k τ₂ ν₂ ↦
        ‖∑ f : ZMod N, W (j, τ₁, ν₁) f * star (W (k, τ₂, ν₂) f)‖ ^ 2)]
    simp only [W, scs_freq_inner_norm_sq]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hswap :
        (∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
          ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
            ‖periodicCrossAmbiguity (c j) (c k) ((τ₁ : ZMod N) - (τ₂ : ZMod N))
              ((ν₂ : ZMod N) - (ν₁ : ZMod N))‖ ^ 2) =
        ∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
          ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
            ‖periodicCrossAmbiguity (c j) (c k) ((τ₁ : ZMod N) - (τ₂ : ZMod N))
              ((ν₁ : ZMod N) - (ν₂ : ZMod N))‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have h := sum_range_prod_sub Zx Zy (fun τ ν ↦
      ‖periodicCrossAmbiguity (c j) (c k) (τ : ZMod N) (ν : ZMod N)‖ ^ 2)
    simpa only [Int.cast_sub, Int.cast_natCast] using h
  rwa [hlhs, hrhs] at hgram

/-- For a spectrally-constrained sequence family $c$ with $|\Omega| < N$, the triangularly weighted
sum of $\|AF_{c_j, c_k}(\tau, \nu)\|^2$ over `rectZone Zx Zy` is at least $N (M Z_x Z_y)^2$. -/
theorem scs_weighted_sum_periodicCrossAmbiguity_ge {N M Zx Zy : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N) :
    (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 ≤
      ∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
        ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) *
          ‖periodicCrossAmbiguity (c j) (c k) (p.1 : ZMod N) (p.2 : ZMod N)‖ ^ 2 := by
  have hdiag := freq_diag_sq_le_weighted_sum_periodicCrossAmbiguity (Zx := Zx) (Zy := Zy) c
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N)) (fun _ ↦ (1 : ℝ))
    (fun f ↦ ∑ j : Fin M, (Zx : ℝ) * ∑ ν ∈ Finset.range Zy,
      ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hcs
  have hsum :
      (∑ f : ZMod N, ∑ j : Fin M, (Zx : ℝ) * ∑ ν ∈ Finset.range Zy,
        ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) =
      (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) := by
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin M,
        (∑ f : ZMod N, (Zx : ℝ) * ∑ ν ∈ Finset.range Zy,
          ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) =
        (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) := by
      intro j
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hν : ∀ ν : ℕ,
          (∑ f : ZMod N, ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) = (N : ℝ) := by
        intro ν
        have hbij :
            (∑ f : ZMod N, ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) =
              ∑ g : ZMod N, ‖unitaryDft (c j) g‖ ^ 2 :=
          Fintype.sum_equiv (Equiv.addRight (ν : ZMod N)) _ _ fun _ ↦ rfl
        rw [hbij]; exact (hc j).sum_norm_sq hΩ
      simp_rw [hν]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    simp_rw [hj]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum] at hcs
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdiag_ge :
      (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 ≤
        ∑ f : ZMod N,
          (∑ j : Fin M, (Zx : ℝ) * ∑ ν ∈ Finset.range Zy,
            ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hN_pos
  exact le_trans hdiag_ge hdiag

/-- Weighted periodic LAZ inequality for a spectrally-constrained sequence family $c$ on
`rectZone Zx Zy`:
$N (M Z_x Z_y)^2 \le M Z_x Z_y N^2 + M Z_x Z_y (M Z_x Z_y - 1) \theta^2$. -/
theorem scs_laz_weighted_bound {N M Zx Zy : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy)
    {θ : ℝ} (hLAZ : IsLowAmbiguityZone c (rectZone Zx Zy) θ) :
    (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 ≤
      (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
        (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) *
          ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1) * θ ^ 2 := by
  have hge := scs_weighted_sum_periodicCrossAmbiguity_ge (Zx := Zx) (Zy := Zy) hc hΩ
  have hle := weighted_sum_rectZone_le_of_origin_peak (N := N)
    (F := fun j k τ ν ↦ periodicCrossAmbiguity (c j) (c k) (τ : ZMod N) (ν : ZMod N))
    hZx hZy hLAZ.1
    (fun j ↦ by
      rw [Int.cast_zero, ← periodicAutoAmbiguity_def,
        (hc j).periodicAutoAmbiguity_zero_zero hΩ, Complex.norm_natCast])
    (fun j p hp hp0 ↦ hLAZ.2.1 j p hp hp0)
    (fun j k hjk p hp ↦ hLAZ.2.2 j k hjk p hp)
  linarith

/-- Squared periodic LAZ lower bound for spectrally-constrained sequence families:
$\theta^2 \ge \frac{N (M Z_x Z_y - N)}{M Z_x Z_y - 1}$. -/
theorem scs_laz_sq_lower_bound {N M Zx Zy : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hM : 1 < M * Zx * Zy)
    {θ : ℝ} (hLAZ : IsLowAmbiguityZone c (rectZone Zx Zy) θ) :
    (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (N : ℝ)) /
      ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1) ≤ θ ^ 2 := by
  have hw := scs_laz_weighted_bound hc hΩ hZx hZy hLAZ
  have hM_gt : (1 : ℝ) < (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) := by exact_mod_cast hM
  have hM_sub_pos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1 := sub_pos.mpr hM_gt
  have hM_pos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) := by linarith
  have hfactor :
      (0 : ℝ) < (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1) := by
    positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  have hlhs :
      (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1) *
        ((N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (N : ℝ)) /
          ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1)) =
      (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 -
        (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 := by field_simp
  rw [hlhs]; linarith

/-- Square-root periodic LAZ lower bound for spectrally-constrained sequence families:
$\theta \ge \sqrt{\frac{N (M Z_x Z_y - N)}{M Z_x Z_y - 1}}$. -/
theorem scs_laz_lower_bound {N M Zx Zy : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy)
    {θ : ℝ} (hLAZ : IsLowAmbiguityZone c (rectZone Zx Zy) θ) :
    Real.sqrt ((N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (N : ℝ)) /
      ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1)) ≤ θ := by
  by_cases hMgt : 1 < M * Zx * Zy
  · have hsq := scs_laz_sq_lower_bound hc hΩ hZx hZy hMgt hLAZ
    rw [← Real.sqrt_sq hLAZ.1]
    exact Real.sqrt_le_sqrt hsq
  · have hMZ1 : M * Zx * Zy = 1 := by
      have : 1 ≤ M * Zx * Zy := Nat.mul_pos (Nat.mul_pos hM hZx) hZy
      omega
    have hMZR : (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) = 1 := by exact_mod_cast hMZ1
    rw [hMZR, sub_self, div_zero, Real.sqrt_zero]
    exact hLAZ.1

/-- Periodic ZAZ bound $M Z_x Z_y \le N$ for a spectrally-constrained sequence family $c$. -/
theorem scs_zaz_mul_le {N M Zx Zy : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy)
    (hZAZ : IsZeroAmbiguityZone c (rectZone Zx Zy)) :
    M * Zx * Zy ≤ N := by
  have hw := scs_laz_weighted_bound hc hΩ hZx hZy hZAZ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hw
  have hpos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) := by
    have : 0 < N := NeZero.pos N; positivity
  have hle : (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) ≤ (N : ℝ) :=
    le_of_mul_le_mul_left (by linarith) hpos
  exact_mod_cast hle

/-- Area upper bound `rectZoneArea Zx Zy ≤ 4 * N / M` for a periodic ZAZ of a
spectrally-constrained sequence family $c$. -/
theorem scs_zaz_rectZoneArea_le {N M Zx Zy : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy)
    (hZAZ : IsZeroAmbiguityZone c (rectZone Zx Zy)) :
    (rectZoneArea Zx Zy : ℝ) ≤ 4 * (N : ℝ) / (M : ℝ) := by
  have hmul : ((M * Zx * Zy : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast scs_zaz_mul_le hc hΩ hM hZx hZy hZAZ
  push_cast at hmul
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rectZoneArea_def, le_div_iff₀ hM_pos]; push_cast; linarith

private lemma sum_norm_unitaryDft_sq_eq_sum_norm_sq {N : ℕ} [NeZero N] (a : ZMod N → ℂ) :
    ∑ f : ZMod N, ‖unitaryDft a f‖ ^ 2 = ∑ t : ZMod N, ‖a t‖ ^ 2 := by
  have hnorm := (ZMod.unitaryDFT N).norm_map (WithLp.toLp 2 a)
  have hsq := congrArg (· ^ 2) hnorm
  simpa only [EuclideanSpace.norm_sq_eq, unitaryDft_eq_unitaryDFT, PiLp.toLp_apply] using hsq

private lemma norm_periodicAutoAmbiguity_zero_zero_of_energy {N : ℕ} [NeZero N]
    {a : ZMod N → ℂ} (henergy : ∑ t : ZMod N, ‖a t‖ ^ 2 = (N : ℝ)) :
    ‖periodicAutoAmbiguity a 0 0‖ = (N : ℝ) := by
  rw [periodicAutoAmbiguity_def, periodicCrossAmbiguity_def]
  have hsum :
      (∑ t : ZMod N, a t * star (a (t + 0)) * (ZMod.stdAddChar (N := N) (0 * t) : ℂ)) =
        (((∑ t : ZMod N, ‖a t‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [add_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  rw [hsum, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), henergy]

private lemma scs_lcz_tsai_sq_lower_bound_of_energy {N M Zx : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (henergy : ∀ j : Fin M, ∑ t : ZMod N, ‖c j t‖ ^ 2 = (N : ℝ))
    (hzero : ∀ j : Fin M, ∀ f ∈ Ω, unitaryDft (c j) f = 0)
    (hΩ : Ω.card < N) (hZx : 1 ≤ Zx) (hMZx : 1 < M * Zx)
    {lam : ℝ} (hLCZ : IsLowCorrelationZone c Zx lam lam) :
    (N : ℝ) ^ 2 * ((M : ℝ) * (Zx : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
      (((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1)) ≤ lam ^ 2 := by
  have hLAZ : IsLowAmbiguityZone c (rectZone Zx 1) lam :=
    (isLowAmbiguityZone_rectZone_one_iff c Zx lam).mpr hLCZ
  have hdiag := freq_diag_sq_le_weighted_sum_periodicCrossAmbiguity (Zx := Zx) (Zy := 1) c
  have hle := weighted_sum_rectZone_le_of_origin_peak (N := N)
    (F := fun j k τ ν ↦ periodicCrossAmbiguity (c j) (c k) (τ : ZMod N) (ν : ZMod N))
    hZx le_rfl hLAZ.1
    (fun j ↦ by
      rw [Int.cast_zero, ← periodicAutoAmbiguity_def]
      exact norm_periodicAutoAmbiguity_zero_zero_of_energy (henergy j))
    (fun j p hp hp0 ↦ hLAZ.2.1 j p hp hp0)
    (fun j k hjk p hp ↦ hLAZ.2.2 j k hjk p hp)
  have hL_pos : (0 : ℝ) < ((N - Ω.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hΩ
  have hfreq_ge :
      (N : ℝ) ^ 2 * ((M : ℝ) * (Zx : ℝ)) ^ 2 / ((N - Ω.card : ℕ) : ℝ) ≤
        ∑ f : ZMod N,
          (∑ j : Fin M, (Zx : ℝ) * ∑ ν ∈ Finset.range 1,
            ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) ^ 2 := by
    have hsplit :
        (∑ f : ZMod N,
          (∑ j : Fin M, (Zx : ℝ) * ∑ ν ∈ Finset.range 1,
            ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) ^ 2) =
        ∑ f ∈ Ωᶜ, (∑ j : Fin M, (Zx : ℝ) * ‖unitaryDft (c j) f‖ ^ 2) ^ 2 := by
      rw [← Finset.sum_add_sum_compl Ω]
      have hΩ_sum :
          ∑ f ∈ Ω, (∑ j : Fin M, (Zx : ℝ) * ∑ ν ∈ Finset.range 1,
            ‖unitaryDft (c j) (f + (ν : ZMod N))‖ ^ 2) ^ 2 = 0 :=
        Finset.sum_eq_zero fun f hf ↦ by
          simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
          have hzero_j : ∀ j : Fin M, (Zx : ℝ) * ‖unitaryDft (c j) f‖ ^ 2 = 0 := fun j ↦ by
            rw [hzero j f hf, norm_zero, sq, zero_mul, mul_zero]
          simp [hzero_j]
      rw [hΩ_sum, zero_add]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
    rw [hsplit]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ωᶜ (fun _ ↦ (1 : ℝ))
      (fun f ↦ ∑ j : Fin M, (Zx : ℝ) * ‖unitaryDft (c j) f‖ ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
      ZMod.card] at hcs
    have hsum :
        (∑ f ∈ Ωᶜ, ∑ j : Fin M, (Zx : ℝ) * ‖unitaryDft (c j) f‖ ^ 2) =
          (M : ℝ) * (Zx : ℝ) * (N : ℝ) := by
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin M,
          (∑ f ∈ Ωᶜ, (Zx : ℝ) * ‖unitaryDft (c j) f‖ ^ 2) = (Zx : ℝ) * (N : ℝ) := fun j ↦ by
        rw [← Finset.mul_sum]
        have hfull :
            ∑ f ∈ Ωᶜ, ‖unitaryDft (c j) f‖ ^ 2 = ∑ f : ZMod N, ‖unitaryDft (c j) f‖ ^ 2 := by
          rw [← Finset.sum_add_sum_compl Ω
            (fun f ↦ ‖unitaryDft (c j) f‖ ^ 2)]
          have hΩ0 : ∑ f ∈ Ω, ‖unitaryDft (c j) f‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun f hf ↦ by rw [hzero j f hf, norm_zero, sq, zero_mul]
          rw [hΩ0, zero_add]
        rw [hfull, sum_norm_unitaryDft_sq_eq_sum_norm_sq, henergy j]
      simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum] at hcs
    rw [div_le_iff₀ hL_pos]
    linarith
  have htr := le_trans hfreq_ge (le_trans hdiag hle)
  push_cast at htr
  have hMZx_gt : (1 : ℝ) < (M : ℝ) * (Zx : ℝ) := by exact_mod_cast hMZx
  have hMZx_sub_pos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) - 1 := sub_pos.mpr hMZx_gt
  have hMZx_pos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) := by linarith
  have hfactor :
      (0 : ℝ) < ((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (Zx : ℝ)) * ((M : ℝ) * (Zx : ℝ) - 1) := by
    positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  have hlhs :
      ((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (Zx : ℝ)) * ((M : ℝ) * (Zx : ℝ) - 1) *
        ((N : ℝ) ^ 2 * ((M : ℝ) * (Zx : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
          (((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1))) =
      ((N - Ω.card : ℕ) : ℝ) *
        ((N : ℝ) ^ 2 * ((M : ℝ) * (Zx : ℝ)) ^ 2 / ((N - Ω.card : ℕ) : ℝ) -
          (M : ℝ) * (Zx : ℝ) * (N : ℝ) ^ 2) := by field_simp
  rw [hlhs]
  have hcomb :
      (N : ℝ) ^ 2 * ((M : ℝ) * (Zx : ℝ)) ^ 2 / ((N - Ω.card : ℕ) : ℝ) -
        (M : ℝ) * (Zx : ℝ) * (N : ℝ) ^ 2 ≤
      (M : ℝ) * (Zx : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1) * lam ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hL_pos)
  linarith

/-- Tsai's low correlation zone (LCZ) lower bound for spectrally-constrained sequence families,
obtained at $Z_y = 1$:
$\lambda^2 \ge \frac{N^2 (M Z_x - L)}{L (M Z_x - 1)}$ where $L = N - |\Omega|$. -/
theorem scs_lcz_tsai_sq_lower_bound {N M Zx : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hZx : 1 ≤ Zx) (hMZx : 1 < M * Zx)
    {lam : ℝ} (hLCZ : IsLowCorrelationZone c Zx lam lam) :
    (N : ℝ) ^ 2 * ((M : ℝ) * (Zx : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
      (((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1)) ≤ lam ^ 2 := by
  refine scs_lcz_tsai_sq_lower_bound_of_energy ?_ ?_ hΩ hZx hMZx hLCZ
  · intro j
    rw [← sum_norm_unitaryDft_sq_eq_sum_norm_sq]
    exact (hc j).sum_norm_sq hΩ
  · intro j f hf
    have hsq := (hc j) f
    rw [ite_eq_right (not_not.mpr hf)] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Square-root Tsai low correlation zone (LCZ) lower bound for spectrally-constrained sequence
families:
$\lambda \ge N \sqrt{\frac{M Z_x - L}{L (M Z_x - 1)}}$ where $L = N - |\Omega|$. -/
theorem scs_lcz_tsai_lower_bound {N M Zx : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx)
    {lam : ℝ} (hLCZ : IsLowCorrelationZone c Zx lam lam) :
    (N : ℝ) * Real.sqrt (((M : ℝ) * (Zx : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
      (((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1))) ≤ lam := by
  by_cases hMZx : 1 < M * Zx
  · by_cases hnum :
        0 ≤ ((M : ℝ) * (Zx : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
          (((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1))
    · have hsq := scs_lcz_tsai_sq_lower_bound hc hΩ hZx hMZx hLCZ
      have hlhs_nonneg :
          0 ≤ (N : ℝ) * Real.sqrt (((M : ℝ) * (Zx : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
            (((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (Zx : ℝ) - 1))) := by positivity
      rw [← Real.sqrt_sq hLCZ.1, ← Real.sqrt_sq hlhs_nonneg]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hnum]
      simpa only [mul_div_assoc] using hsq
    · push Not at hnum
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hnum), mul_zero]
      exact hLCZ.1
  · have hMZx1 : M * Zx = 1 := by nlinarith
    have hMZxR : (M : ℝ) * (Zx : ℝ) = 1 := by exact_mod_cast hMZx1
    rw [hMZxR, sub_self, mul_zero, div_zero, Real.sqrt_zero, mul_zero]
    exact hLCZ.1

/-- Liu's global periodic correlation lower bound for any sequence family $c$ of sequence energy
$N$ whose unitary DFT vanishes on $\Omega$, obtained at $Z_x = N$ and $Z_y = 1$:
$\lambda^2 \ge \frac{N^2 (N (M - 1) + N - L)}{L (N M - 1)}$ where $L = N - |\Omega|$. -/
theorem liu_scs_periodic_corr_sq_lower_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (henergy : ∀ j : Fin M, ∑ t : ZMod N, ‖c j t‖ ^ 2 = (N : ℝ))
    (hzero : ∀ j : Fin M, ∀ f ∈ Ω, unitaryDft (c j) f = 0)
    (hΩ : Ω.card < N) (hMN : 1 < M * N) {lam : ℝ} (hLCZ : IsLowCorrelationZone c N lam lam) :
    (N : ℝ) ^ 2 * ((N : ℝ) * ((M : ℝ) - 1) + (N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
      (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) * (M : ℝ) - 1)) ≤ lam ^ 2 := by
  have h := scs_lcz_tsai_sq_lower_bound_of_energy henergy hzero hΩ (NeZero.pos N) hMN hLCZ
  have hrew :
      (N : ℝ) ^ 2 * ((N : ℝ) * ((M : ℝ) - 1) + (N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
        (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) * (M : ℝ) - 1)) =
      (N : ℝ) ^ 2 * ((M : ℝ) * (N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
        (((N - Ω.card : ℕ) : ℝ) * ((M : ℝ) * (N : ℝ) - 1)) := by ring
  rwa [hrew]

/-- Square-root form of Liu's global periodic correlation lower bound for any sequence family $c$
of sequence energy $N$ whose unitary DFT vanishes on $\Omega$:
$\lambda \ge N \sqrt{\frac{N (M - 1) + N - L}{L (N M - 1)}}$ where $L = N - |\Omega|$. -/
theorem liu_scs_periodic_corr_lower_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (henergy : ∀ j : Fin M, ∑ t : ZMod N, ‖c j t‖ ^ 2 = (N : ℝ))
    (hzero : ∀ j : Fin M, ∀ f ∈ Ω, unitaryDft (c j) f = 0)
    (hΩ : Ω.card < N) (hM : 1 ≤ M) {lam : ℝ} (hLCZ : IsLowCorrelationZone c N lam lam) :
    (N : ℝ) * Real.sqrt (((N : ℝ) * ((M : ℝ) - 1) + (N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
      (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) * (M : ℝ) - 1))) ≤ lam := by
  by_cases hMN : 1 < M * N
  · by_cases hnum :
        0 ≤ ((N : ℝ) * ((M : ℝ) - 1) + (N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
          (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) * (M : ℝ) - 1))
    · have hsq := liu_scs_periodic_corr_sq_lower_bound henergy hzero hΩ hMN hLCZ
      have hlhs_nonneg :
          0 ≤ (N : ℝ) * Real.sqrt
            (((N : ℝ) * ((M : ℝ) - 1) + (N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
              (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) * (M : ℝ) - 1))) := by positivity
      rw [← Real.sqrt_sq hLCZ.1, ← Real.sqrt_sq hlhs_nonneg]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hnum]
      simpa only [mul_div_assoc] using hsq
    · push Not at hnum
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hnum), mul_zero]
      exact hLCZ.1
  · have hMN1 : M * N = 1 := by
      have : 1 ≤ M * N := Nat.mul_pos hM (NeZero.pos N)
      omega
    have hM1 : M = 1 := Nat.eq_one_of_mul_eq_one_right hMN1
    have hN1 : N = 1 := Nat.eq_one_of_mul_eq_one_left hMN1
    subst hM1; subst hN1
    have hΩ0 : Ω.card = 0 := by omega
    rw [hΩ0]
    norm_num
    exact hLCZ.1

/-! ### 2. Global Auto-, Cross-, and Joint Ambiguity Lower Bounds for SCS Families -/

private lemma scs_auto_sum_nonzero_doppler_le {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    {θA : ℝ} (hA : IsGlobalAutoAmbiguityBounded c θA) (j : Fin M) :
    (N : ℝ) ^ 3 ≤
      (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) +
        (N : ℝ) * ((N : ℝ) - 1) * θA ^ 2 := by
  have htotal := (hc j).sum_norm_periodicCrossAmbiguity_sq (hc j) hΩ
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))] at htotal
  have hzero := (hc j).sum_norm_periodicCrossAmbiguity_zero_right_sq (hc j) hΩ
  have hrest :
      (∑ ν ∈ Finset.univ.erase (0 : ZMod N), ∑ τ : ZMod N,
        ‖periodicCrossAmbiguity (c j) (c j) τ ν‖ ^ 2) ≤
      (N : ℝ) * ((N : ℝ) - 1) * θA ^ 2 := by
    have hpt : ∀ ν ∈ Finset.univ.erase (0 : ZMod N),
        (∑ τ : ZMod N, ‖periodicCrossAmbiguity (c j) (c j) τ ν‖ ^ 2) ≤ (N : ℝ) * θA ^ 2 := by
      intro ν hν
      have hν0 : ν ≠ 0 := (Finset.mem_erase.mp hν).1
      have hτ : ∀ τ : ZMod N, ‖periodicCrossAmbiguity (c j) (c j) τ ν‖ ^ 2 ≤ θA ^ 2 := fun τ ↦
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hA.1]
          exact hA.2 j τ ν (fun h ↦ hν0 (congrArg Prod.snd h)))
      calc
        (∑ τ : ZMod N, ‖periodicCrossAmbiguity (c j) (c j) τ ν‖ ^ 2)
          ≤ ∑ _τ : ZMod N, θA ^ 2 := Finset.sum_le_sum fun τ _ ↦ hτ τ
        _ = (N : ℝ) * θA ^ 2 := by simp [ZMod.card]
    calc
      (∑ ν ∈ Finset.univ.erase (0 : ZMod N), ∑ τ : ZMod N,
        ‖periodicCrossAmbiguity (c j) (c j) τ ν‖ ^ 2)
        ≤ ∑ _ν ∈ Finset.univ.erase (0 : ZMod N), (N : ℝ) * θA ^ 2 := Finset.sum_le_sum hpt
      _ = (N : ℝ) * ((N : ℝ) - 1) * θA ^ 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos N), Nat.cast_one]; ring
  linarith

private lemma scs_cross_sum_nonzero_doppler_le {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    {θC : ℝ} (hC : IsGlobalCrossAmbiguityBounded c θC) {j k : Fin M} (hjk : j ≠ k) :
    (N : ℝ) ^ 3 ≤
      (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) +
        (N : ℝ) * ((N : ℝ) - 1) * θC ^ 2 := by
  have htotal := (hc j).sum_norm_periodicCrossAmbiguity_sq (hc k) hΩ
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))] at htotal
  have hzero := (hc j).sum_norm_periodicCrossAmbiguity_zero_right_sq (hc k) hΩ
  have hrest :
      (∑ ν ∈ Finset.univ.erase (0 : ZMod N), ∑ τ : ZMod N,
        ‖periodicCrossAmbiguity (c j) (c k) τ ν‖ ^ 2) ≤
      (N : ℝ) * ((N : ℝ) - 1) * θC ^ 2 := by
    have hpt : ∀ ν ∈ Finset.univ.erase (0 : ZMod N),
        (∑ τ : ZMod N, ‖periodicCrossAmbiguity (c j) (c k) τ ν‖ ^ 2) ≤ (N : ℝ) * θC ^ 2 := by
      intro ν _
      have hτ : ∀ τ : ZMod N, ‖periodicCrossAmbiguity (c j) (c k) τ ν‖ ^ 2 ≤ θC ^ 2 := fun τ ↦
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC.1]
          exact hC.2 j k hjk τ ν)
      calc
        (∑ τ : ZMod N, ‖periodicCrossAmbiguity (c j) (c k) τ ν‖ ^ 2)
          ≤ ∑ _τ : ZMod N, θC ^ 2 := Finset.sum_le_sum fun τ _ ↦ hτ τ
        _ = (N : ℝ) * θC ^ 2 := by simp [ZMod.card]
    calc
      (∑ ν ∈ Finset.univ.erase (0 : ZMod N), ∑ τ : ZMod N,
        ‖periodicCrossAmbiguity (c j) (c k) τ ν‖ ^ 2)
        ≤ ∑ _ν ∈ Finset.univ.erase (0 : ZMod N), (N : ℝ) * θC ^ 2 := Finset.sum_le_sum hpt
      _ = (N : ℝ) * ((N : ℝ) - 1) * θC ^ 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos N), Nat.cast_one]; ring
  linarith

private lemma scs_nonzero_doppler_sqrt_le {N : ℕ} {Ω : Finset (ZMod N)}
    (hΩ : Ω.card < N) (hN : 1 < N) {θ : ℝ} (hθ : 0 ≤ θ)
    (hbound : (N : ℝ) ^ 3 ≤
      (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * θ ^ 2) :
    (N : ℝ) * Real.sqrt ((((N - Ω.card : ℕ) : ℝ) - 1) /
      (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1))) ≤ θ := by
  have hL_pos : (0 : ℝ) < ((N - Ω.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hΩ
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr hN_gt
  have hsq :
      (N : ℝ) ^ 2 * ((((N - Ω.card : ℕ) : ℝ) - 1) /
        (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1))) ≤ θ ^ 2 := by
    have hfactor : (0 : ℝ) < ((N - Ω.card : ℕ) : ℝ) * (N : ℝ) * ((N : ℝ) - 1) := by positivity
    refine le_of_mul_le_mul_left ?_ hfactor
    have hlhs :
        ((N - Ω.card : ℕ) : ℝ) * (N : ℝ) * ((N : ℝ) - 1) *
          ((N : ℝ) ^ 2 * ((((N - Ω.card : ℕ) : ℝ) - 1) /
            (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1)))) =
        ((N - Ω.card : ℕ) : ℝ) *
          ((N : ℝ) ^ 3 - (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ)) := by field_simp
    rw [hlhs]
    have hsub :
        (N : ℝ) ^ 3 - (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) ≤
          (N : ℝ) * ((N : ℝ) - 1) * θ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hL_pos)
    linarith
  rw [← Real.sqrt_sq hθ]
  refine le_trans ?_ (Real.sqrt_le_sqrt hsq)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hN_pos)]

/-- Weighted global auto- and cross-ambiguity inequality for a spectrally-constrained sequence
family $c$ with $|\Omega| < N$:
$N (M N^2)^2 \le M N^2 \left(\frac{N^3}{L} + N (N - 1) \theta_A^2\right) +
M (M - 1) N^2 \left(\frac{N^3}{L} + N (N - 1) \theta_C^2\right)$ where $L = N - |\Omega|$. -/
theorem scs_global_weighted_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    {θA θC : ℝ} (hA : IsGlobalAutoAmbiguityBounded c θA)
    (hC : IsGlobalCrossAmbiguityBounded c θC) :
    (N : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) ^ 2 ≤
      (M : ℝ) * (N : ℝ) ^ 2 *
        ((N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * θA ^ 2) +
      (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) ^ 2 *
        ((N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * θC ^ 2) := by
  let A := (N : ℝ) ^ 2 *
    ((N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * θA ^ 2)
  let C := (N : ℝ) ^ 2 *
    ((N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * θC ^ 2)
  have hpair : ∀ j k : Fin M, (N : ℝ) ^ 2 * (N : ℝ) ^ 3 ≤ C + (if j = k then A - C else 0) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, add_sub_cancel]
      exact mul_le_mul_of_nonneg_left (scs_auto_sum_nonzero_doppler_le hc hΩ hA j) (sq_nonneg _)
    · simp only [hjk, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (scs_cross_sum_nonzero_doppler_le hc hΩ hC hjk)
        (sq_nonneg _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin M))) ↦
    Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin M))) ↦ hpair j k
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A, C] at hsum
  linarith

/-- Global periodic ambiguity lower bound for spectrally-constrained sequence families:
$\theta^2 \ge \frac{N^2 (L - 1)}{L (N - 1)}$ where $L = N - |\Omega|$. -/
theorem scs_global_sq_lower_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 1 ≤ M) (hN : 1 < N) {θ : ℝ}
    (hA : IsGlobalAutoAmbiguityBounded c θ) (hC : IsGlobalCrossAmbiguityBounded c θ) :
    (N : ℝ) ^ 2 * (((N - Ω.card : ℕ) : ℝ) - 1) /
      (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1)) ≤ θ ^ 2 := by
  have hw := scs_global_weighted_bound hc hΩ hA hC
  have hL_pos : (0 : ℝ) < ((N - Ω.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hΩ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr hN_gt
  have hfactor :
      (0 : ℝ) < ((N - Ω.card : ℕ) : ℝ) * (M : ℝ) ^ 2 * (N : ℝ) ^ 3 * ((N : ℝ) - 1) := by
    positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  have hlhs :
      ((N - Ω.card : ℕ) : ℝ) * (M : ℝ) ^ 2 * (N : ℝ) ^ 3 * ((N : ℝ) - 1) *
        ((N : ℝ) ^ 2 * (((N - Ω.card : ℕ) : ℝ) - 1) /
          (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1))) =
      ((N - Ω.card : ℕ) : ℝ) *
        ((N : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) ^ 2 -
          (M : ℝ) ^ 2 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ))) := by
    field_simp
  have hcomb :
      (N : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) ^ 2 -
        (M : ℝ) ^ 2 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ)) ≤
      (M : ℝ) ^ 2 * (N : ℝ) ^ 3 * ((N : ℝ) - 1) * θ ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hL_pos)
  linarith

/-- Global periodic ambiguity lower bound specialized to `globalAmbiguityMax c`:
$\theta_{\max}^2 \ge \frac{N^2 (L - 1)}{L (N - 1)}$ where $L = N - |\Omega|$. -/
theorem scs_globalAmbiguityMax_sq_lower_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 1 ≤ M) (hN : 1 < N) :
    (N : ℝ) ^ 2 * (((N - Ω.card : ℕ) : ℝ) - 1) /
      (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1)) ≤ globalAmbiguityMax c ^ 2 :=
  scs_global_sq_lower_bound hc hΩ hM hN
    ((isGlobalAutoAmbiguityBounded_iff_autoAmbiguityMax_le c _).mpr
      (by rw [globalAmbiguityMax_def]; exact le_max_left _ _))
    ((isGlobalCrossAmbiguityBounded_iff_crossAmbiguityMax_le c _).mpr
      (by rw [globalAmbiguityMax_def]; exact le_max_right _ _))

/-- Global periodic auto-ambiguity lower bound for spectrally-constrained sequence families:
$\theta_A \ge \max\left\{N \sqrt{\frac{N - L}{L (N - 1)}},\;
N \sqrt{\frac{L - 1}{L (N - 1)}}\right\}$ where $L = N - |\Omega|$. -/
theorem scs_global_autoAmbiguity_lower_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 1 ≤ M) (hN : 1 < N)
    {θA : ℝ} (hA : IsGlobalAutoAmbiguityBounded c θA) :
    max ((N : ℝ) * Real.sqrt (((N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
          (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1))))
        ((N : ℝ) * Real.sqrt ((((N - Ω.card : ℕ) : ℝ) - 1) /
          (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1)))) ≤ θA := by
  let j₀ : Fin M := ⟨0, by omega⟩
  have hL_pos : (0 : ℝ) < ((N - Ω.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hΩ
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr hN_gt
  refine max_le ?_
    (scs_nonzero_doppler_sqrt_le hΩ hN hA.1 (scs_auto_sum_nonzero_doppler_le hc hΩ hA j₀))
  have hzero := (hc j₀).sum_norm_periodicCrossAmbiguity_zero_right_sq (hc j₀) hΩ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))] at hzero
  have hpeak : ‖periodicCrossAmbiguity (c j₀) (c j₀) 0 0‖ = (N : ℝ) := by
    rw [← periodicAutoAmbiguity_def, (hc j₀).periodicAutoAmbiguity_zero_zero hΩ,
      Complex.norm_natCast]
  have hrest :
      (∑ τ ∈ Finset.univ.erase (0 : ZMod N),
        ‖periodicCrossAmbiguity (c j₀) (c j₀) τ 0‖ ^ 2) ≤
      ((N : ℝ) - 1) * θA ^ 2 := by
    have hτ : ∀ τ ∈ Finset.univ.erase (0 : ZMod N),
        ‖periodicCrossAmbiguity (c j₀) (c j₀) τ 0‖ ^ 2 ≤ θA ^ 2 := by
      intro τ hτ
      have hτ0 : τ ≠ 0 := (Finset.mem_erase.mp hτ).1
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hA.1]
        exact hA.2 j₀ τ 0 (fun h ↦ hτ0 (congrArg Prod.fst h)))
    calc
      (∑ τ ∈ Finset.univ.erase (0 : ZMod N),
        ‖periodicCrossAmbiguity (c j₀) (c j₀) τ 0‖ ^ 2)
        ≤ ∑ _τ ∈ Finset.univ.erase (0 : ZMod N), θA ^ 2 := Finset.sum_le_sum hτ
      _ = ((N : ℝ) - 1) * θA ^ 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hpeak] at hzero
  have hsq :
      (N : ℝ) ^ 2 * (((N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
        (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1))) ≤ θA ^ 2 := by
    have hfactor : (0 : ℝ) < ((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1) := by positivity
    refine le_of_mul_le_mul_left ?_ hfactor
    have hlhs :
        ((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1) *
          ((N : ℝ) ^ 2 * (((N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
            (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1)))) =
        ((N - Ω.card : ℕ) : ℝ) *
          ((N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) - (N : ℝ) ^ 2) := by field_simp
    rw [hlhs]
    have hsub :
        (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) - (N : ℝ) ^ 2 ≤ ((N : ℝ) - 1) * θA ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hL_pos)
    linarith
  rw [← Real.sqrt_sq hA.1]
  refine le_trans ?_ (Real.sqrt_le_sqrt hsq)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hN_pos)]

/-- Global periodic cross-ambiguity lower bound for spectrally-constrained sequence families:
$\theta_C \ge \max\left\{\frac{N}{\sqrt{L}},\; N \sqrt{\frac{L - 1}{L (N - 1)}}\right\}$
where $L = N - |\Omega|$. -/
theorem scs_global_crossAmbiguity_lower_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 2 ≤ M) (hN : 1 < N)
    {θC : ℝ} (hC : IsGlobalCrossAmbiguityBounded c θC) :
    max ((N : ℝ) / Real.sqrt ((N - Ω.card : ℕ) : ℝ))
        ((N : ℝ) * Real.sqrt ((((N - Ω.card : ℕ) : ℝ) - 1) /
          (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1)))) ≤ θC := by
  let j₀ : Fin M := ⟨0, by omega⟩
  let j₁ : Fin M := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ by simpa [j₀, j₁] using congrArg Fin.val h
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  refine max_le ?_
    (scs_nonzero_doppler_sqrt_le hΩ hN hC.1 (scs_cross_sum_nonzero_doppler_le hc hΩ hC hj₀₁))
  have hzero := (hc j₀).sum_norm_periodicCrossAmbiguity_zero_right_sq (hc j₁) hΩ
  have hle :
      (∑ τ : ZMod N, ‖periodicCrossAmbiguity (c j₀) (c j₁) τ 0‖ ^ 2) ≤ (N : ℝ) * θC ^ 2 := by
    have hτ : ∀ τ : ZMod N, ‖periodicCrossAmbiguity (c j₀) (c j₁) τ 0‖ ^ 2 ≤ θC ^ 2 := fun τ ↦
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC.1]
        exact hC.2 j₀ j₁ hj₀₁ τ 0)
    calc
      (∑ τ : ZMod N, ‖periodicCrossAmbiguity (c j₀) (c j₁) τ 0‖ ^ 2)
        ≤ ∑ _τ : ZMod N, θC ^ 2 := Finset.sum_le_sum fun τ _ ↦ hτ τ
      _ = (N : ℝ) * θC ^ 2 := by simp [ZMod.card]
  rw [hzero] at hle
  have hsq : (N : ℝ) ^ 2 / ((N - Ω.card : ℕ) : ℝ) ≤ θC ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hN_pos
    have hlhs :
        (N : ℝ) * ((N : ℝ) ^ 2 / ((N - Ω.card : ℕ) : ℝ)) =
          (N : ℝ) ^ 3 / ((N - Ω.card : ℕ) : ℝ) := by ring
    rwa [hlhs]
  rw [← Real.sqrt_sq hC.1]
  refine le_trans ?_ (Real.sqrt_le_sqrt hsq)
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (le_of_lt hN_pos)]

/-- Global periodic auto-ambiguity lower bound specialized to `autoAmbiguityMax c` for a
spectrally-constrained sequence family $c$. -/
theorem scs_autoAmbiguityMax_lower_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 1 ≤ M) (hN : 1 < N) :
    max ((N : ℝ) * Real.sqrt (((N : ℝ) - ((N - Ω.card : ℕ) : ℝ)) /
          (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1))))
        ((N : ℝ) * Real.sqrt ((((N - Ω.card : ℕ) : ℝ) - 1) /
          (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1)))) ≤ autoAmbiguityMax c :=
  scs_global_autoAmbiguity_lower_bound hc hΩ hM hN (isGlobalAutoAmbiguityBounded_autoAmbiguityMax c)

/-- Global periodic cross-ambiguity lower bound specialized to `crossAmbiguityMax c` for a
spectrally-constrained sequence family $c$. -/
theorem scs_crossAmbiguityMax_lower_bound {N M : ℕ} [NeZero N]
    {Ω : Finset (ZMod N)} {c : Fin M → ZMod N → ℂ}
    (hc : IsSpectrallyConstrainedFamily Ω c) (hΩ : Ω.card < N)
    (hM : 2 ≤ M) (hN : 1 < N) :
    max ((N : ℝ) / Real.sqrt ((N - Ω.card : ℕ) : ℝ))
        ((N : ℝ) * Real.sqrt ((((N - Ω.card : ℕ) : ℝ) - 1) /
          (((N - Ω.card : ℕ) : ℝ) * ((N : ℝ) - 1)))) ≤ crossAmbiguityMax c :=
  scs_global_crossAmbiguity_lower_bound hc hΩ hM hN
    (isGlobalCrossAmbiguityBounded_crossAmbiguityMax c)

end Papers.arxiv_2202_04793
