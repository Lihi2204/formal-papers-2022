module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxu Hou, Mario Blaum, "On MDS Condition
   and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and Generalized Blaum-Roth
   Codes", arXiv:2209.05640 (v1), https://arxiv.org/abs/2209.05640. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05640.ErasedLines

/-!
# Erased Lines Recovery for Blaum-Roth ($\tau = 1$) Codes

Formalizes the Blaum-Roth ($\tau = 1$) specialization of Theorem 8 from Section IV.B
(`main.tex:1300-1339`) of Hanxu Hou and Mario Blaum (*"On MDS Condition and Erased Lines Recovery
of Generalized Expanded-Blaum-Roth Codes and Generalized Blaum-Roth Codes"*,
`arXiv:2209.05640v1`):

- **Slope $i \in \{r, r + 1, \ldots, p - 1\}$ with $k + r \le p - 1$** (`main.tex:1326-1339`):
  `br_erased_lines_recovery_slope_ge_r`, `canonicalBRSlopeWeightGe`,
  `slopeGoodOffsets_eq_range_of_le`, `slopeGoodOffsets_card_eq_r_of_le`,
  `br_erased_lines_recovery_slope_ge_r_canonical`, and
  `br_erased_lines_recovery_slope_ge_r_canonical_decode`.
- **Slope $i \in \{0, 1, \ldots, r - 1\}$ with $k + r \le p$** (`main.tex:1300-1324`):
  `memColumnPolyCode_slopeLinePoly_of_slope_lt_r`, `br_erased_lines_recovery_slope_lt_r`,
  `canonicalBRRowLt`, `canonicalBRSlopeWeightLt`, and
  `br_erased_lines_recovery_slope_lt_r_canonical`.
- **Non-vacuity witnesses**: `br_erased_lines_recovery_slope_lt_r_canonical_nonvacuous` and
  `br_erased_lines_recovery_slope_ge_r_canonical_nonvacuous`.
-/

public section

namespace Papers.arxiv_2209_05640

open Polynomial BigOperators Matrix

variable {F : Type*}

/-! ## Section IV.B.7: Blaum-Roth ($\tau = 1$), Slope $i \in \{r, \ldots, p - 1\}$ -/

/-- **BR code ($\tau = 1$) recovery for slope $i \in \{r, r + 1, \ldots, p - 1\}$**
(Section IV.B, lines 1326–1339): When $\tau = 1$ and $k + r \le p - 1$,
$\textsf{GBR}(p, 1, k, r, q, 1)$ recovers any $r$ erased lines $e_1, \ldots, e_r$ of slope $i$
whenever `gbrLineRecoveryMatrix F e w` (with $(i - u) w_u + 1 = 0$) is invertible over
$\mathbb{F}_q[x]/(1 + x + \cdots + x^{p-1})$. -/
theorem br_erased_lines_recovery_slope_ge_r [CommRing F] [CharP F 2]
    {p k r : ℕ} (hp : 0 < p)
    (hkr : k + r ≤ p - 1) {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGBRCodeword k r (geomSumPoly F p 1) s₁)
    (hs₂ : IsGBRCodeword k r (geomSumPoly F p 1) s₂)
    (i : ZMod (p * 1)) (e : Fin r → ZMod (p * 1)) (he : Function.Injective e)
    (w : Fin r → ZMod (p * 1))
    (hw : ∀ u : Fin r, (i - (u : ZMod (p * 1))) * w u + 1 = 0)
    (hcop : IsCoprime (gbrLineRecoveryMatrix F e w).det (geomSumPoly F p 1))
    (hagree : ∀ ℓ : ZMod (p * 1), (∀ h : Fin r, ℓ ≠ e h) →
      slopeLinePoly p 1 k r s₁ i ℓ = slopeLinePoly p 1 k r s₂ i ℓ) :
    (∀ h : Fin r, slopeLinePoly p 1 k r s₁ i (e h) = slopeLinePoly p 1 k r s₂ i (e h)) ∧
      s₁ = s₂ := by
  have : NeZero (p * 1) := ⟨by simpa using hp.ne'⟩
  exact gbr_erased_lines_unique_recovery hp Nat.one_pos (by simpa using hkr)
    hs₁ hs₂ i e he id w hw hcop hagree

/-- Canonical modular weight $(-(i - u))^{-1} \bmod p$ for Blaum-Roth ($\tau = 1$) recovery when
$r \le i < p$ (Section IV.B, lines 1326–1338). -/
def canonicalBRSlopeWeightGe (p r : ℕ) (i : ZMod (p * 1)) : Fin r → ZMod (p * 1) :=
  fun u ↦ (-(i - (u : ZMod (p * 1))))⁻¹

theorem canonicalBRSlopeWeightGe_def (p r : ℕ) (i : ZMod (p * 1)) :
    canonicalBRSlopeWeightGe p r i = fun u : Fin r ↦ (-(i - (u : ZMod (p * 1))))⁻¹ := by rfl

@[simp]
theorem canonicalBRSlopeWeightGe_apply (p r : ℕ) (i : ZMod (p * 1)) (u : Fin r) :
    canonicalBRSlopeWeightGe p r i u = (-(i - (u : ZMod (p * 1))))⁻¹ := by rfl

/-- When $r \le i < p$, every offset $\ell \in \{0, \ldots, r - 1\}$ satisfies
$p \nmid (i - \ell)$, so $\bar{\mathcal{I}} = \{0, \ldots, r - 1\}$. -/
theorem slopeGoodOffsets_eq_range_of_le {p r : ℕ} {i : ZMod (p * 1)}
    (hi_le : r ≤ i.val) (hi_lt : i.val < p) :
    slopeGoodOffsets p r (i.val : ℤ) = Finset.range r := by
  ext ℓ
  rw [mem_slopeGoodOffsets, Finset.mem_range]
  refine ⟨fun h ↦ h.1, fun hℓ ↦ ⟨hℓ, ?_⟩⟩
  rintro ⟨m, hm⟩
  have hpos : (0 : ℤ) < (i.val : ℤ) - (ℓ : ℤ) := by omega
  have hlt : (i.val : ℤ) - (ℓ : ℤ) < (p : ℤ) := by omega
  have hm_pos : 0 < m := by nlinarith
  nlinarith

/-- When $r \le i < p$, the good-offset set has cardinality $|\bar{\mathcal{I}}| = r$. -/
theorem slopeGoodOffsets_card_eq_r_of_le {p r : ℕ} {i : ZMod (p * 1)}
    (hi_le : r ≤ i.val) (hi_lt : i.val < p) :
    (slopeGoodOffsets p r (i.val : ℤ)).card = r := by
  rw [slopeGoodOffsets_eq_range_of_le hi_le hi_lt, Finset.card_range]

private theorem canonicalBRSlopeWeightGe_eqn {p r : ℕ} (hp : p.Prime)
    {i : ZMod (p * 1)} (hi_ge : r ≤ i.val) (u : Fin r) :
    (i - (u : ZMod (p * 1))) * canonicalBRSlopeWeightGe p r i u + 1 = 0 := by
  have : NeZero (p * 1) := ⟨by simpa using hp.ne_zero⟩
  have hi_val : i.val < p := by have h := i.val_lt; simpa using h
  have hndvd : ¬ ((p : ℤ) ∣ (i.val : ℤ) - (u.val : ℤ)) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < (i.val : ℤ) - (u.val : ℤ) := by omega
    have hlt : (i.val : ℤ) - (u.val : ℤ) < (p : ℤ) := by omega
    have hm_pos : 0 < m := by nlinarith
    nlinarith
  have hunit := isUnit_neg_sub_of_prime_pow hp (pow_zero p).symm i hndvd
  rw [canonicalBRSlopeWeightGe_apply]
  exact mul_neg_inv_add_one_eq_zero (ZMod.inv_mul_of_unit _ hunit)

/-- **Canonical BR code ($\tau = 1$) recovery for slope $i \in \{r, r + 1, \ldots, p - 1\}$**
(Section IV.B, lines 1326–1339), with canonical weights $w_u = (-(i - u))^{-1} \bmod p$. -/
theorem br_erased_lines_recovery_slope_ge_r_canonical [CommRing F] [CharP F 2]
    {p k r : ℕ} (hp : p.Prime)
    (hkr : k + r ≤ p - 1) {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGBRCodeword k r (geomSumPoly F p 1) s₁)
    (hs₂ : IsGBRCodeword k r (geomSumPoly F p 1) s₂)
    (i : ZMod (p * 1)) (hi_ge : r ≤ i.val)
    (e : Fin r → ZMod (p * 1)) (he : Function.Injective e)
    (hcop : IsCoprime
      (gbrLineRecoveryMatrix F e (canonicalBRSlopeWeightGe p r i)).det
      (geomSumPoly F p 1))
    (hagree : ∀ ℓ : ZMod (p * 1), (∀ h : Fin r, ℓ ≠ e h) →
      slopeLinePoly p 1 k r s₁ i ℓ = slopeLinePoly p 1 k r s₂ i ℓ) :
    (∀ h : Fin r, slopeLinePoly p 1 k r s₁ i (e h) = slopeLinePoly p 1 k r s₂ i (e h)) ∧
      s₁ = s₂ := by
  have hw := canonicalBRSlopeWeightGe_eqn hp hi_ge
  exact br_erased_lines_recovery_slope_ge_r hp.pos hkr hs₁ hs₂ i e he
    (canonicalBRSlopeWeightGe p r i) hw hcop hagree

/-- **Constructive canonical BR code ($\tau = 1$) recovery for slope $i \in \{r, \ldots, p - 1\}$**
(Section IV.B, lines 1326–1339): given invertibility of
`gbrLineRecoveryMatrix F e (canonicalBRSlopeWeightGe p r i)` over $\mathbb{F}_q[x]/(\Phi_{p,1}(x))$,
`reconstructGBRErasedLinePolys` recovers every erased line polynomial and
`reconstructColumnsFromSlopeLines` reconstructs the full BR codeword `s` from `known`. -/
theorem br_erased_lines_recovery_slope_ge_r_canonical_decode [CommRing F] [CharP F 2]
    {p k r : ℕ} [NeZero (p * 1)] (hp : p.Prime)
    (hkr : k + r ≤ p - 1) {s : Fin (k + r) → F[X]}
    (hs : IsGBRCodeword k r (geomSumPoly F p 1) s)
    (i : ZMod (p * 1)) (hi_ge : r ≤ i.val)
    (e : Fin r → ZMod (p * 1)) (he : Function.Injective e)
    (hunit : IsUnit ((toPolyQuot (geomSumPoly F p 1)).mapMatrix
      (gbrLineRecoveryMatrix F e (canonicalBRSlopeWeightGe p r i))))
    (known : ZMod (p * 1) → F[X])
    (hknown : ∀ ℓ : ZMod (p * 1), (∀ h : Fin r, ℓ ≠ e h) →
      known ℓ = slopeLinePoly p 1 k r s i ℓ) :
    let hcop : IsCoprime
        (gbrLineRecoveryMatrix F e (canonicalBRSlopeWeightGe p r i)).det
        (geomSumPoly F p 1) :=
      isUnit_mapMatrix_toPolyQuot_iff_isCoprime_det.mp hunit
    let erasedRec : Fin r → F[X] :=
      reconstructGBRErasedLinePolys F e (canonicalBRSlopeWeightGe p r i) known hcop
    let fullLines : ZMod (p * 1) → F[X] :=
      fun ℓ ↦ if hex : ∃ h : Fin r, ℓ = e h then erasedRec hex.choose else known ℓ
    (∀ h : Fin r, erasedRec h = slopeLinePoly p 1 k r s i (e h)) ∧
      reconstructColumnsFromSlopeLines p 1 k r i fullLines = s := by
  dsimp only
  have hcop : IsCoprime
      (gbrLineRecoveryMatrix F e (canonicalBRSlopeWeightGe p r i)).det
      (geomSumPoly F p 1) :=
    isUnit_mapMatrix_toPolyQuot_iff_isCoprime_det.mp hunit
  have herased : ∀ h : Fin r,
      reconstructGBRErasedLinePolys F e (canonicalBRSlopeWeightGe p r i) known hcop h =
        slopeLinePoly p 1 k r s i (e h) :=
    gbr_erased_lines_reconstruct hp.pos Nat.one_pos (by simpa using hkr) hs i e he id
      (canonicalBRSlopeWeightGe p r i)
      (canonicalBRSlopeWeightGe_eqn hp hi_ge) hcop known hknown
  have hdeg_lt : ∀ j : Fin (k + r), (s j).degree < ((p * 1 : ℕ) : WithBot ℕ) := fun j ↦
    lt_of_lt_of_le ((isGBRCodeword_iff.mp hs).1 j)
      (WithBot.coe_le_coe.mpr (le_trans (natDegree_geomSumPoly_le p 1)
        (Nat.mul_le_mul_right 1 (Nat.sub_le p 1))))
  refine ⟨herased, reconstructColumnsFromSlopeLines_eq i hdeg_lt fun ℓ ↦ ?_⟩
  split_ifs with hex
  · rw [herased hex.choose, ← hex.choose_spec]
  · exact hknown ℓ (not_exists.mp hex)

/-! ## Section IV.B.8: Blaum-Roth ($\tau = 1$), Slope $i \in \{0, \ldots, r - 1\}$ -/

private theorem one_add_X_dvd_iff_eval_one_eq_zero [CommRing F] [CharP F 2] (f : F[X]) :
    1 + X ∣ f ↔ f.eval 1 = 0 := by
  have h1 : (1 + (X : F[X])) = X - C 1 := by rw [map_one, CharTwo.sub_eq_add, add_comm]
  rw [h1, dvd_iff_isRoot, IsRoot.def]

private theorem poly_eval_finset_sum [Semiring F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (x : F) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

/-- When $\tau = 1$, $k + r \le p$, and $s$ is a codeword of
$\textsf{GEBR}(p, \tau = 1, k, r, q, 1)$, row $u_0 \in \{0, \ldots, r - 1\}$ of the parity-check
matrix forces every slope-$u_0$ line polynomial $\bar{s}_\ell(x)$ to belong to
$\mathcal{C}_p(1, \tau = 1, q, d)$ (Section IV.B, lines 1318–1320). -/
theorem memColumnPolyCode_slopeLinePoly_of_slope_lt_r [CommRing F] [CharP F 2]
    {p k r : ℕ} (hkr : k + r ≤ p) {s : Fin (k + r) → F[X]}
    (hs : IsGEBRCodeword p 1 k r 1 s) (u₀ : Fin r) (ℓ : ZMod (p * 1)) :
    MemColumnPolyCode p 1 1 (slopeLinePoly p 1 k r s (u₀ : ZMod (p * 1)) ℓ) := by
  have : NeZero (p * 1) := ⟨by have := u₀.isLt; omega⟩
  rw [memColumnPolyCode_iff]
  have hkr1 : k + r ≤ p * 1 := by rw [mul_one]; exact hkr
  refine ⟨lt_of_lt_of_le (degree_slopeLinePoly_lt p 1 k r s _ ℓ)
    (WithBot.coe_le_coe.mpr hkr1), ?_⟩
  rw [pow_one, mul_one, one_add_X_dvd_iff_eval_one_eq_zero, slopeLinePoly_def,
    poly_eval_finset_sum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  have hcyc := cyclicCoeff_eq_zero_of_one_add_X_pow_dvd ((isGEBRCodeword_iff.mp hs).2 u₀) ℓ
  rw [cyclicCoeff_finset_sum] at hcyc
  rw [← hcyc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cyclicCoeff_X_pow_mul_of_degree_lt
    (memColumnPolyCode_iff.mp ((isGEBRCodeword_iff.mp hs).1 j)).1, Nat.cast_mul]

/-- **BR code ($\tau = 1$) recovery for slope $i \in \{0, 1, \ldots, r - 1\}$ with $k + r \le p$**
(Section IV.B, lines 1300–1324): When $\tau = 1$, $p$ is odd, $k + r \le p$, and slope
$i = u_0 < r$, row $u_0$ forces every erased slope-$i$ line polynomial difference into
$\mathcal{C}_p(1, 1, q, d)$, so any $r - 1$ erased lines of slope $i$ are uniquely recovered when
the $(r - 1) \times (r - 1)$ recovery matrix is invertible over
$\mathbb{F}_q[x]/(1 + x + \cdots + x^{p-1})$. -/
theorem br_erased_lines_recovery_slope_lt_r [CommRing F] [CharP F 2]
    {p k r : ℕ} (hp : Odd p)
    (hkr : k + r ≤ p) {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGBRCodeword k r (geomSumPoly F p 1) s₁)
    (hs₂ : IsGBRCodeword k r (geomSumPoly F p 1) s₂)
    (u₀ : Fin r) (e : Fin (r - 1) → ZMod (p * 1)) (he : Function.Injective e)
    (u_row : Fin (r - 1) → Fin r) (w : Fin (r - 1) → ZMod (p * 1))
    (hw : ∀ s : Fin (r - 1),
      ((u₀ : ZMod (p * 1)) - (u_row s : ZMod (p * 1))) * w s + 1 = 0)
    (hcop : IsCoprime (gbrLineRecoveryMatrix F e w).det (geomSumPoly F p 1))
    (hagree : ∀ ℓ : ZMod (p * 1), (∀ h : Fin (r - 1), ℓ ≠ e h) →
      slopeLinePoly p 1 k r s₁ (u₀ : ZMod (p * 1)) ℓ =
        slopeLinePoly p 1 k r s₂ (u₀ : ZMod (p * 1)) ℓ) :
    (∀ h : Fin (r - 1),
      slopeLinePoly p 1 k r s₁ (u₀ : ZMod (p * 1)) (e h) =
        slopeLinePoly p 1 k r s₂ (u₀ : ZMod (p * 1)) (e h)) ∧ s₁ = s₂ := by
  have : NeZero (p * 1) := ⟨by have := hp.pos; omega⟩
  let i : ZMod (p * 1) := (u₀ : ZMod (p * 1))
  let diff : ZMod (p * 1) → F[X] := fun ℓ ↦ slopeLinePoly p 1 k r (s₁ - s₂) i ℓ
  have hdiff_out : ∀ ℓ : ZMod (p * 1), (∀ h : Fin (r - 1), ℓ ≠ e h) → diff ℓ = 0 := fun ℓ hℓ ↦ by
    dsimp [diff]; rw [slopeLinePoly_sub, hagree ℓ hℓ, sub_self]
  have hhs : IsGBRCodeword k r (geomSumPoly F p 1) (s₁ - s₂) := hs₁.sub hs₂
  have hdeg_lt : ∀ s : Fin (k + r) → F[X], IsGBRCodeword k r (geomSumPoly F p 1) s →
      ∀ j : Fin (k + r), (s j).degree < ((p * 1 : ℕ) : WithBot ℕ) := fun s hs j ↦
    lt_of_lt_of_le ((isGBRCodeword_iff.mp hs).1 j)
      (WithBot.coe_le_coe.mpr (le_trans (natDegree_geomSumPoly_le p 1)
        (Nat.mul_le_mul_right 1 (Nat.sub_le p 1))))
  have hdvd_row : ∀ s : Fin (r - 1),
      geomSumPoly F p 1 ∣ (gbrLineRecoveryMatrix F e w).mulVec (fun h ↦ diff (e h)) s := by
    intro s
    have hrow : (gbrLineRecoveryMatrix F e w).mulVec (fun h ↦ diff (e h)) s =
        ∑ ℓ : ZMod (p * 1), X ^ (ℓ * w s).val * diff ℓ := by
      simp only [Matrix.mulVec, dotProduct, gbrLineRecoveryMatrix_apply]
      exact sum_erased_eq_sum_univ_of_eq_outside e he
        (fun ℓ : ZMod (p * 1) ↦ (X : F[X]) ^ (ℓ * w s).val * diff ℓ)
        (fun ℓ hℓ ↦ by rw [hdiff_out ℓ hℓ, mul_zero])
    rw [hrow]
    exact gbr_shifted_sum_slopeLinePoly_dvd Nat.one_pos hhs (u_row s) i (w s) (hw s)
  have heval_eq_cyc : ∀ ℓ : ZMod (p * 1), (diff ℓ).eval 1 =
      cyclicCoeff (p * 1) (∑ j : Fin (k + r), X ^ ((u₀ : ℕ) * (j : ℕ)) * (s₁ - s₂) j) ℓ := by
    intro ℓ; dsimp only [diff, i]
    rw [slopeLinePoly_def, poly_eval_finset_sum, cyclicCoeff_finset_sum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cyclicCoeff_X_pow_mul_of_degree_lt (hdeg_lt (s₁ - s₂) hhs j), Nat.cast_mul]
  have heval_step : ∀ ℓ : ZMod (p * 1),
      (diff (ℓ - (1 : ZMod (p * 1)))).eval 1 = (diff ℓ).eval 1 := fun ℓ ↦ by
    rw [heval_eq_cyc, heval_eq_cyc]
    simpa using (geomSumPoly_dvd_iff_forall_cyclicCoeff_sub_tau_eq Nat.one_pos _).mp
      ((isGBRCodeword_iff.mp hhs).2 u₀) ℓ
  have heval_nat : ∀ m : ℕ, (diff (m : ZMod (p * 1))).eval 1 = (diff 0).eval 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hsub := heval_step ((m + 1 : ℕ) : ZMod (p * 1))
      push_cast at hsub; rw [add_sub_cancel_right] at hsub; push_cast; rw [← hsub, ih]
  have heval_const : ∀ ℓ : ZMod (p * 1), (diff ℓ).eval 1 = (diff 0).eval 1 := fun ℓ ↦ by
    rw [← ZMod.natCast_zmod_val ℓ, heval_nat]
  have hr_pos : 0 < r := Fin.pos u₀
  have hcard_lt : (Finset.univ.image e).card < (Finset.univ : Finset (ZMod (p * 1))).card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_univ, ZMod.card]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hcard_lt with ⟨ℓ₀, _, hℓ₀_not⟩
  have hℓ₀_ne : ∀ h : Fin (r - 1), ℓ₀ ≠ e h := fun h heq ↦
    hℓ₀_not (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, heq.symm⟩)
  have heval_zero : (diff 0).eval 1 = 0 := by
    rw [← heval_const ℓ₀, hdiff_out ℓ₀ hℓ₀_ne, eval_zero]
  have herased : ∀ h : Fin (r - 1),
      slopeLinePoly p 1 k r s₁ i (e h) = slopeLinePoly p 1 k r s₂ i (e h) := fun h ↦ by
    have hdvd_1X : 1 + (X : F[X]) ^ 1 ∣ diff (e h) := by
      rw [pow_one, one_add_X_dvd_iff_eval_one_eq_zero, heval_const (e h), heval_zero]
    have hdvd_prod : (1 + (X : F[X]) ^ 1) * geomSumPoly F p 1 ∣ diff (e h) :=
      (isCoprime_one_add_X_pow_geomSumPoly hp 1).mul_dvd hdvd_1X
        (dvd_of_isCoprime_det_of_dvd_mulVec hcop hdvd_row h)
    rw [one_add_X_pow_mul_geomSumPoly] at hdvd_prod
    have hkr1 : k + r ≤ p * 1 := by rw [mul_one]; exact hkr
    have hdeg_diff : (diff (e h)).degree < ((p * 1 : ℕ) : WithBot ℕ) :=
      lt_of_lt_of_le (degree_slopeLinePoly_lt p 1 k r (s₁ - s₂) i (e h))
        (WithBot.coe_le_coe.mpr hkr1)
    have hzero : diff (e h) = 0 := by
      ext m; rw [coeff_zero]
      by_cases hm : m < p * 1
      · have hcyc := cyclicCoeff_eq_zero_of_one_add_X_pow_dvd hdvd_prod (m : ZMod (p * 1))
        rwa [cyclicCoeff_of_degree_lt hdeg_diff, ZMod.val_natCast_of_lt hm] at hcyc
      · exact coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg_diff (WithBot.coe_le_coe.mpr (le_of_not_gt hm)))
    dsimp [diff] at hzero; rw [slopeLinePoly_sub] at hzero; exact sub_eq_zero.mp hzero
  refine ⟨herased, eq_of_forall_slopeLinePoly_eq i (hdeg_lt s₁ hs₁) (hdeg_lt s₂ hs₂) fun ℓ ↦ ?_⟩
  by_cases hex : ∃ h : Fin (r - 1), ℓ = e h <;>
    [exact hex.elim fun h hh ↦ hh ▸ herased h; exact hagree ℓ (not_exists.mp hex)]

/-- Canonical increasing enumeration of $\{0, \ldots, r - 1\} \setminus \{u_0\}$ for
Blaum-Roth ($\tau = 1$) recovery when $i = u_0 < r$ (Section IV.B, lines 1301–1310). -/
def canonicalBRRowLt {r : ℕ} (u₀ : Fin r) : Fin (r - 1) → Fin r :=
  (Finset.univ.erase u₀).orderEmbOfFin (by simp [Finset.card_erase_of_mem])

theorem canonicalBRRowLt_def {r : ℕ} (u₀ : Fin r) :
    canonicalBRRowLt u₀ =
      (Finset.univ.erase u₀).orderEmbOfFin (by simp [Finset.card_erase_of_mem]) := by rfl

@[simp]
theorem canonicalBRRowLt_apply {r : ℕ} (u₀ : Fin r) (s : Fin (r - 1)) :
    canonicalBRRowLt u₀ s =
      (Finset.univ.erase u₀).orderEmbOfFin (by simp [Finset.card_erase_of_mem]) s := by rfl

theorem canonicalBRRowLt_ne {r : ℕ} (u₀ : Fin r) (s : Fin (r - 1)) :
    canonicalBRRowLt u₀ s ≠ u₀ :=
  (Finset.mem_erase.mp
    (Finset.orderEmbOfFin_mem (Finset.univ.erase u₀) (by simp [Finset.card_erase_of_mem]) s)).1

/-- Canonical modular weight $(-(u_0 - u_{\mathrm{row}}(s)))^{-1} \bmod p$ for Blaum-Roth
($\tau = 1$) recovery when $i = u_0 < r$ (Section IV.B, lines 1301–1310). -/
def canonicalBRSlopeWeightLt (p : ℕ) {r : ℕ} (u₀ : Fin r) : Fin (r - 1) → ZMod (p * 1) :=
  fun s ↦ (-((u₀ : ZMod (p * 1)) - (canonicalBRRowLt u₀ s : ZMod (p * 1))))⁻¹

theorem canonicalBRSlopeWeightLt_def (p : ℕ) {r : ℕ} (u₀ : Fin r) :
    canonicalBRSlopeWeightLt p u₀ =
      fun s ↦ (-((u₀ : ZMod (p * 1)) - (canonicalBRRowLt u₀ s : ZMod (p * 1))))⁻¹ := by rfl

@[simp]
theorem canonicalBRSlopeWeightLt_apply (p : ℕ) {r : ℕ} (u₀ : Fin r) (s : Fin (r - 1)) :
    canonicalBRSlopeWeightLt p u₀ s =
      (-((u₀ : ZMod (p * 1)) - (canonicalBRRowLt u₀ s : ZMod (p * 1))))⁻¹ := by rfl

/-- **Canonical BR code ($\tau = 1$) recovery for slope $i = u_0 \in \{0, 1, \ldots, r - 1\}$ with
$k + r \le p$** (Section IV.B, lines 1300–1324). -/
theorem br_erased_lines_recovery_slope_lt_r_canonical [CommRing F] [CharP F 2]
    {p k r : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hkr : k + r ≤ p) {s₁ s₂ : Fin (k + r) → F[X]}
    (hs₁ : IsGBRCodeword k r (geomSumPoly F p 1) s₁)
    (hs₂ : IsGBRCodeword k r (geomSumPoly F p 1) s₂)
    (u₀ : Fin r) (e : Fin (r - 1) → ZMod (p * 1)) (he : Function.Injective e)
    (hcop : IsCoprime
      (gbrLineRecoveryMatrix F e (canonicalBRSlopeWeightLt p u₀)).det
      (geomSumPoly F p 1))
    (hagree : ∀ ℓ : ZMod (p * 1), (∀ h : Fin (r - 1), ℓ ≠ e h) →
      slopeLinePoly p 1 k r s₁ (u₀ : ZMod (p * 1)) ℓ =
        slopeLinePoly p 1 k r s₂ (u₀ : ZMod (p * 1)) ℓ) :
    (∀ h : Fin (r - 1),
      slopeLinePoly p 1 k r s₁ (u₀ : ZMod (p * 1)) (e h) =
        slopeLinePoly p 1 k r s₂ (u₀ : ZMod (p * 1)) (e h)) ∧ s₁ = s₂ := by
  have : NeZero (p * 1) := ⟨by simpa using hp.ne_zero⟩
  have hrp : r ≤ p := le_trans (Nat.le_add_left r k) hkr
  have hw : ∀ s : Fin (r - 1),
      ((u₀ : ZMod (p * 1)) - (canonicalBRRowLt u₀ s : ZMod (p * 1))) *
        canonicalBRSlopeWeightLt p u₀ s + 1 = 0 := by
    intro s
    have hne : (canonicalBRRowLt u₀ s : ℕ) ≠ (u₀ : ℕ) :=
      fun heq ↦ canonicalBRRowLt_ne u₀ s (Fin.ext heq)
    have hltp : ∀ x : Fin r, (x : ℕ) < p * 1 := fun x ↦
      lt_of_lt_of_le x.isLt (by rw [mul_one]; exact hrp)
    have hndvd :
        ¬ ((p : ℤ) ∣ (((u₀ : ZMod (p * 1)).val : ℤ) - ((canonicalBRRowLt u₀ s : ℕ) : ℤ))) := by
      rw [ZMod.val_natCast_of_lt (hltp u₀)]
      rintro ⟨m, hm⟩
      have hgt : -(p : ℤ) < (u₀.val : ℤ) - ((canonicalBRRowLt u₀ s).val : ℤ) := by
        have := hltp (canonicalBRRowLt u₀ s); rw [mul_one] at this; omega
      have hlt : (u₀.val : ℤ) - ((canonicalBRRowLt u₀ s).val : ℤ) < (p : ℤ) := by
        have := hltp u₀; rw [mul_one] at this; omega
      have hm0 : m = 0 := by nlinarith
      rw [hm0, mul_zero] at hm; exact hne (by omega)
    have hunit := isUnit_neg_sub_of_prime_pow hp (pow_zero p).symm (u₀ : ZMod (p * 1)) hndvd
    rw [canonicalBRSlopeWeightLt_apply]
    exact mul_neg_inv_add_one_eq_zero (ZMod.inv_mul_of_unit _ hunit)
  exact br_erased_lines_recovery_slope_lt_r hp_odd hkr hs₁ hs₂ u₀ e he
    (canonicalBRRowLt u₀) (canonicalBRSlopeWeightLt p u₀) hw hcop hagree

/-! ## Section IV.B.9: Non-Vacuity Witnesses for Blaum-Roth Canonical Theorems -/

private theorem two_eq_zero_poly_br : (2 : (ZMod 2)[X]) = 0 :=
  CharP.cast_eq_zero ((ZMod 2)[X]) 2

private theorem br_deg_add_lt {p q : (ZMod 2)[X]} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) (hq : q.degree < (n : WithBot ℕ)) :
    (p + q).degree < (n : WithBot ℕ) := lt_of_le_of_lt (degree_add_le p q) (max_lt hp hq)

private theorem br_zmod_inv_eq_of_mul_eq_one {n : ℕ} {a b : ZMod n} (h : a * b = 1) :
    a⁻¹ = b := by
  have hu : IsUnit a := ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩
  rw [← one_mul b, ← ZMod.inv_mul_of_unit a hu, mul_assoc, h, mul_one]

private theorem br_geomSumPoly_5_1_natDegree :
    (geomSumPoly (ZMod 2) 5 1).natDegree = 4 := by
  have hdeg :
      ((1 : (ZMod 2)[X]) + X + X ^ 2 + X ^ 3).degree < ((X : (ZMod 2)[X]) ^ 4).degree := by
    have h1 : (1 : (ZMod 2)[X]).degree < (4 : WithBot ℕ) := by rw [degree_one]; decide
    have hX : (X : (ZMod 2)[X]).degree < (4 : WithBot ℕ) := by rw [degree_X]; decide
    have hX2 : ((X : (ZMod 2)[X]) ^ 2).degree < (4 : WithBot ℕ) := by rw [degree_X_pow]; decide
    have hX3 : ((X : (ZMod 2)[X]) ^ 3).degree < (4 : WithBot ℕ) := by rw [degree_X_pow]; decide
    rw [degree_X_pow]; exact br_deg_add_lt (br_deg_add_lt (br_deg_add_lt h1 hX) hX2) hX3
  rw [geomSumPoly_def]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, mul_one, pow_zero]
  rw [show (1 : (ZMod 2)[X]) + X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4 =
      X ^ 4 + (1 + X + X ^ 2 + X ^ 3) by ring,
    natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

/-- Concrete non-vacuity witness for `br_erased_lines_recovery_slope_lt_r_canonical`
($p = 5$, $k = 3$, $r = 2$, $k + r = p$, slope $u_0 = 0$, $e = (0)$). -/
theorem br_erased_lines_recovery_slope_lt_r_canonical_nonvacuous :
    let u₀ : Fin 2 := 0
    let e : Fin 1 → ZMod (5 * 1) := ![0]
    Nat.Prime 5 ∧ Odd 5 ∧ 3 + 2 ≤ 5 ∧ Function.Injective e ∧
      IsCoprime (gbrLineRecoveryMatrix (ZMod 2) e (canonicalBRSlopeWeightLt 5 u₀)).det
        (geomSumPoly (ZMod 2) 5 1) ∧
      ∃ s : Fin 5 → (ZMod 2)[X], IsGBRCodeword 3 2 (geomSumPoly (ZMod 2) 5 1) s ∧ s ≠ 0 := by
  intro u₀ e
  refine ⟨by decide, by decide, by decide, fun a b hab ↦ by fin_cases a; fin_cases b; rfl,
    ?_, ![0, X, 1 + X, 1, 0], ?_, fun hs ↦ ?_⟩
  · rw [Matrix.det_fin_one, gbrLineRecoveryMatrix_apply]
    dsimp [e]; rw [zero_mul, ZMod.val_zero, pow_zero]; exact isCoprime_one_left
  · rw [isGBRCodeword_iff, br_geomSumPoly_5_1_natDegree]
    have h1 : (1 : (ZMod 2)[X]).degree < (4 : WithBot ℕ) := by rw [degree_one]; decide
    have hX : (X : (ZMod 2)[X]).degree < (4 : WithBot ℕ) := by rw [degree_X]; decide
    refine ⟨fun j ↦ ?_, fun u ↦ ?_⟩
    · fin_cases j <;> dsimp only <;> first
        | exact WithBot.bot_lt_coe _ | exact hX | exact br_deg_add_lt h1 hX | exact h1
    · fin_cases u <;> refine ⟨0, ?_⟩
      · rw [show (∑ j : Fin 5, (X : (ZMod 2)[X]) ^ (0 * (j : ℕ)) *
            ![0, X, 1 + X, 1, 0] j) = 2 * (1 + X) by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
            Matrix.cons_val_succ]; ring, two_eq_zero_poly_br, zero_mul, mul_zero]
      · rw [show (∑ j : Fin 5, (X : (ZMod 2)[X]) ^ (1 * (j : ℕ)) *
            ![0, X, 1 + X, 1, 0] j) = 2 * (X ^ 2 + X ^ 3) by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Matrix.cons_val_zero,
            Matrix.cons_val_succ, Fin.coe_ofNat_eq_mod]; ring,
          two_eq_zero_poly_br, zero_mul, mul_zero]
  · have h3 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) (congrFun hs 3); simp at h3

/-- Concrete non-vacuity witness for `br_erased_lines_recovery_slope_ge_r_canonical`
($p = 5$, $k = 2$, $r = 2$, $k + r = p - 1$, slope $i = 2$, $e = (0, 1)$). -/
theorem br_erased_lines_recovery_slope_ge_r_canonical_nonvacuous :
    let i : ZMod (5 * 1) := 2
    let e : Fin 2 → ZMod (5 * 1) := ![0, 1]
    Nat.Prime 5 ∧ 2 + 2 ≤ 5 - 1 ∧ 2 ≤ i.val ∧ Function.Injective e ∧
      IsCoprime (gbrLineRecoveryMatrix (ZMod 2) e (canonicalBRSlopeWeightGe 5 2 i)).det
        (geomSumPoly (ZMod 2) 5 1) ∧
      ∃ s : Fin 4 → (ZMod 2)[X], IsGBRCodeword 2 2 (geomSumPoly (ZMod 2) 5 1) s ∧ s ≠ 0 := by
  intro i e
  refine ⟨by decide, by decide, by decide,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide,
    ?_, ![0, X, 1 + X, 1], ?_, fun hs ↦ ?_⟩
  · have hw0 : canonicalBRSlopeWeightGe 5 2 i 0 = 2 := by
      rw [canonicalBRSlopeWeightGe_apply]; exact br_zmod_inv_eq_of_mul_eq_one (by decide)
    have hw1 : canonicalBRSlopeWeightGe 5 2 i 1 = 4 := by
      rw [canonicalBRSlopeWeightGe_apply]; exact br_zmod_inv_eq_of_mul_eq_one (by decide)
    have hM : gbrLineRecoveryMatrix (ZMod 2) e (canonicalBRSlopeWeightGe 5 2 i) =
        Matrix.of ![![1, X ^ 2], ![1, X ^ 4]] := by
      ext u h; rw [gbrLineRecoveryMatrix_apply]
      fin_cases u <;> fin_cases h <;> dsimp [e]
      · rw [hw0, zero_mul, ZMod.val_zero, pow_zero]
      · rw [hw0]; rfl
      · rw [hw1, zero_mul, ZMod.val_zero, pow_zero]
      · rw [hw1]; rfl
    rw [hM, Matrix.det_fin_two_of]; refine ⟨X + X ^ 2 + X ^ 3, 1 + X + X ^ 3, ?_⟩
    rw [geomSumPoly_def]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, mul_one, pow_zero]
    rw [show (X + X ^ 2 + X ^ 3 : (ZMod 2)[X]) * (1 * X ^ 4 - X ^ 2) +
        (1 + X + X ^ 3) * (1 + X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4) =
        1 + 2 * (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) by ring,
      two_eq_zero_poly_br, zero_mul, add_zero]
  · rw [isGBRCodeword_iff, br_geomSumPoly_5_1_natDegree]
    have h1 : (1 : (ZMod 2)[X]).degree < (4 : WithBot ℕ) := by rw [degree_one]; decide
    have hX : (X : (ZMod 2)[X]).degree < (4 : WithBot ℕ) := by rw [degree_X]; decide
    refine ⟨fun j ↦ ?_, fun u ↦ ?_⟩
    · fin_cases j <;> dsimp only <;> first
        | exact WithBot.bot_lt_coe _ | exact hX | exact br_deg_add_lt h1 hX | exact h1
    · fin_cases u <;> refine ⟨0, ?_⟩
      · rw [show (∑ j : Fin 4, (X : (ZMod 2)[X]) ^ (0 * (j : ℕ)) *
            ![0, X, 1 + X, 1] j) = 2 * (1 + X) by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
            Matrix.cons_val_succ]; ring,
          two_eq_zero_poly_br, zero_mul, mul_zero]
      · rw [show (∑ j : Fin 4, (X : (ZMod 2)[X]) ^ (1 * (j : ℕ)) *
            ![0, X, 1 + X, 1] j) = 2 * (X ^ 2 + X ^ 3) by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Matrix.cons_val_zero,
            Matrix.cons_val_succ, Fin.coe_ofNat_eq_mod]; ring,
          two_eq_zero_poly_br, zero_mul, mul_zero]
  · have h3 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) (congrFun hs 3); simp at h3

end Papers.arxiv_2209_05640

end
