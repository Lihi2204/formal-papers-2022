module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "Optimal periodic
   $L_2$-discrepancy and diaphony bounds for higher order digital sequences",
   arXiv:2212.05747 (v1), https://arxiv.org/abs/2212.05747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05747.WalshAntideriv

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exact Walsh Kernel Coefficients, Bounds, and Absolute Summability

Exact closed-form evaluation of $\rho(k, l)$ (`rho1D_eq`), compiling counterexamples
to the printed coefficients in Lemma 10 (`main.tex:352–363`) and line 484 of `arXiv:2212.05747v1`,
sharp uniform bounds `abs_rho1D_le` and `abs_rhoMulti_le`, and absolute summability
`summable_abs_rho1D` and `summable_abs_rhoMulti`.

## Main declarations

- `Papers.arxiv_2212_05747.rho1D_eq`: exact closed-form evaluation of $\rho(k, l)$ for
  $k, l \ge 1$.
- `paperPrintedRho1D`, `rho1D_1_1_ne_paperPrinted`, `rho1D_3_3_ne_paperPrinted`,
  `rho1D_5_3_ne_paperPrinted`, `rho1D_7_1_ne_paperPrinted`, `rho1D_1_7_ne_paperPrinted`,
  `abs_rho1D_3_3_gt_paperBound`, `rhoMulti_line484_counterexample`: counterexamples to the two
  constant-factor discrepancies in `arXiv:2212.05747v1`.
- `abs_rho1D_le`, `abs_rhoMulti_le`, `summable_abs_rho1D`, `summable_abs_rhoMulti`: sharp
  coefficient bounds and absolute summability.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`, Section 3, Lemma 10 at lines 352--363,
  and line 484): `rho1D_eq`, `abs_rho1D_le`, `abs_rhoMulti_le`, `summable_abs_rho1D`,
  `summable_abs_rhoMulti`.

## Formalization notes

In `main.tex` (`arXiv:2212.05747v1`), the printed formula for
$\rho(k, l)$ in Lemma 10 (`main.tex:352–363`) differs from $6 \gamma_2(k, l)$ by constant factors of
$1/2$, $2$, and $6$, and the bound $|\rho(\mathbf{k}, \mathbf{l})| \le
2^{-(\mu(\mathbf{k}) +
\mu(\mathbf{l}))}$ at line 484 omits a factor of $2^d$; see `README.md#formalization-notes`
and the counterexamples proved below under standard Lean axioms.
-/

public section

open scoped BigOperators
open MeasureTheory Set

namespace Papers.arxiv_2212_05747

/-! ### 4. Exact Closed Form for $\rho(k, l)$, Bounds, and Absolute Summability -/

private lemma rho1D_eq_of_le {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : topBit1 l ≤ topBit1 k) :
    rho1D k l =
      if k = l then
        if topRem k = 0 then 1 / (2 : ℝ) ^ (2 * topBit1 k + 1)
        else 1 / (2 : ℝ) ^ (2 * topBit1 k - 1)
      else if topRem k = topRem l ∧ 0 < topRem k then
        3 / (2 : ℝ) ^ (topBit1 k + topBit1 l + 1)
      else if 0 < topRem k ∧ secondRem k = l then
        -(3 / (2 : ℝ) ^ (topBit1 k + secondBit1 k + 1))
      else 0 := by
  rw [rho1D_eq_six_mul_integral hk hl, integral_walshAntideriv_eq hk,
    integral_walshAntideriv_eq hl]
  have hi : IntervalIntegrable (fun x ↦ walshAntideriv k x * walshAntideriv l x) volume 0 1 :=
    ((continuousOn_walshAntideriv_Icc k).mul
      (continuousOn_walshAntideriv_Icc l)).intervalIntegrable_of_Icc zero_le_one
  rcases eq_or_lt_of_le hkl with heq | hlt
  · set d := topBit1 k - 1
    have hd_l : topBit1 l - 1 = d := by omega
    rw [integral_adjacent_cells d hi]
    have hcell : ∀ c ∈ Finset.range (2 ^ d),
        ∫ x in ((c : ℝ) / (2 : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d),
          walshAntideriv k x * walshAntideriv l x =
          walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ d) *
            walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d) * (1 / (12 * ((2 : ℝ) ^ d) ^ 3)) := by
      intro c hc
      rw [Finset.mem_range] at hc
      have hcongr : Set.EqOn (fun x ↦ walshAntideriv k x * walshAntideriv l x)
          (fun x ↦ (walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ d) *
            walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d) / ((2 : ℝ) ^ d) ^ 2) *
              (tentFun ((2 : ℝ) ^ d * x - c)) ^ 2)
          (Set.uIcc ((c : ℝ) / (2 : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d)) := fun x hx ↦ by
        have hle : (c : ℝ) / (2 : ℝ) ^ d ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d := by
          gcongr; exact_mod_cast Nat.le_succ c
        rw [Set.uIcc_of_le hle] at hx
        have h1 := walshAntideriv_cell hk hc hx.1 hx.2
        have hc' : c < 2 ^ (topBit1 l - 1) := hd_l.symm ▸ hc
        have h2 := walshAntideriv_cell hl hc' (hd_l.symm ▸ hx.1) (hd_l.symm ▸ hx.2)
        rw [hd_l] at h2
        dsimp only
        rw [h1, h2]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_tent_sq_cell]; ring
    rw [Finset.sum_congr rfl hcell, ← Finset.sum_mul]
    have hs := sum_walsh2_mul_eq_integral d (topRem k) (topRem l) (topRem_lt hk)
      (hd_l ▸ topRem_lt hl)
    have hrem_eq : topRem k = topRem l ↔ k = l := by
      constructor
      · intro h
        rw [← topRem_add_pow hk, ← topRem_add_pow hl, h, heq]
      · intro h; subst h; rfl
    have hprod : (∑ c ∈ Finset.range (2 ^ d),
        walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ d) * walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d)) *
        (1 / (12 * ((2 : ℝ) ^ d) ^ 3)) =
        if k = l then 1 / (12 * ((2 : ℝ) ^ d) ^ 2) else 0 := by
      have hite : (if topRem k = topRem l then (1 : ℝ) else 0) = if k = l then 1 else 0 := by
        simp only [hrem_eq]
      calc _ = ((1 / (2 : ℝ) ^ d) * ∑ c ∈ Finset.range (2 ^ d),
              walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ d) *
                walsh2 (topRem l) ((c : ℝ) / (2 : ℝ) ^ d)) *
              (1 / (12 * ((2 : ℝ) ^ d) ^ 2)) := by field_simp
        _ = (if k = l then 1 else 0) * (1 / (12 * ((2 : ℝ) ^ d) ^ 2)) := by rw [hs, hite]
        _ = _ := by split_ifs <;> ring
    rw [hprod]
    by_cases hkl_eq : k = l
    · subst hkl_eq; simp only [↓reduceIte]
      have h2d : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
      by_cases hkr0 : topRem k = 0
      · simp only [hkr0, ↓reduceIte]
        have hd1 : 2 * topBit1 k + 1 = 2 * d + 3 := by have := topBit1_pos hk; omega
        have hd2 : topBit1 k + 1 = d + 2 := by have := topBit1_pos hk; omega
        rw [hd1, hd2, pow_add, pow_add, ← h2d]; norm_num; field_simp; ring
      · simp only [hkr0, ↓reduceIte]
        have hd1 : 2 * topBit1 k - 1 = 2 * d + 1 := by have := topBit1_pos hk; omega
        rw [hd1, pow_add, ← h2d]; norm_num; field_simp; ring
    · simp only [hkl_eq, ↓reduceIte]
      have hne_rem : topRem k ≠ topRem l := fun h ↦ hkl_eq (hrem_eq.mp h)
      have hnot_both : ¬ (topRem k = 0 ∧ topRem l = 0) :=
        fun ⟨h1, h2⟩ ↦ hne_rem (h1.trans h2.symm)
      have hnot_sec : ¬ (0 < topRem k ∧ secondRem k = l) := fun ⟨_, hsec⟩ ↦ by
        have h1 := secondRem_lt (by omega)
        have h2 := secondBit1_lt_topBit1 hk
        have hle_exp : secondBit1 k - 1 ≤ topBit1 l - 1 := by omega
        rw [hsec] at h1
        exact (pow_topBit1_sub_one_le hl).not_gt
          (h1.trans_le (Nat.pow_le_pow_right (by norm_num) hle_exp))
      simp only [hnot_sec, ↓reduceIte]
      by_cases hrem : topRem k = 0
      · have hl0 : topRem l ≠ 0 := fun h ↦ hnot_both ⟨hrem, h⟩
        simp [hrem, hl0]
      · have hpos : ¬ (topRem k = topRem l ∧ 0 < topRem k) := fun ⟨h, _⟩ ↦ hne_rem h
        simp [hrem, hpos]
  · set a₁ := topBit1 k
    set b₁ := topBit1 l
    set M := 2 ^ (a₁ - 1)
    set L := 2 ^ (b₁ - 1)
    set Q := 2 ^ (a₁ - 1 - b₁)
    have ha1 : 1 ≤ a₁ := topBit1_pos hk
    have hb1 : 1 ≤ b₁ := topBit1_pos hl
    have hMQ : M = Q * 2 ^ b₁ := by
      dsimp [M, Q]; rw [← pow_add]; congr 1; omega
    have hQpos : 0 < Q := by positivity
    have hL2 : 2 * L = 2 ^ b₁ := by
      dsimp [L]; rw [← pow_succ']; congr 1; omega
    rw [integral_adjacent_cells (a₁ - 1) hi]
    have hcell : ∀ c ∈ Finset.range M,
        ∫ x in ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1))..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1)),
          walshAntideriv k x * walshAntideriv l x =
          (1 / (4 * (2 : ℝ) ^ (a₁ - 1))) *
            ∫ x in ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1))..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1)),
              walsh2 (topRem k) x * walshAntideriv l x := by
      intro c hc
      rw [Finset.mem_range] at hc
      set d := c / Q
      set e := d / 2
      have hd_lt : d < 2 * L := by
        rw [hL2]; exact Nat.div_lt_of_lt_mul (by rwa [← hMQ])
      have he_lt : e < L := Nat.div_lt_of_lt_mul hd_lt
      have hc_lo : d * Q ≤ c := Nat.div_mul_le_self c Q
      have hc_hi : c + 1 ≤ (d + 1) * Q := by
        change c < (c / Q + 1) * Q
        simpa [mul_comm] using Nat.lt_mul_div_succ c hQpos
      have hMR : (0 : ℝ) < (2 : ℝ) ^ (a₁ - 1) := by positivity
      have hLR : (0 : ℝ) < (2 : ℝ) ^ (b₁ - 1) := by positivity
      have hMQ_R : (2 : ℝ) ^ (a₁ - 1) = (Q : ℝ) * (2 * (2 : ℝ) ^ (b₁ - 1)) := by
        exact_mod_cast (hL2 ▸ hMQ)
      have hle : (c : ℝ) / (2 : ℝ) ^ (a₁ - 1) ≤ ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1) := by
        gcongr; exact_mod_cast Nat.le_succ c
      let s := walsh2 (topRem l) ((e : ℝ) / (2 : ℝ) ^ (b₁ - 1)) * (1 / (2 : ℝ) ^ (b₁ - 1))
      have hw_aff : ∃ A B : ℝ, ∀ x ∈ Set.uIcc ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1))
          (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1)),
          walshAntideriv l x = A * x + B := by
        rw [Set.uIcc_of_le hle]
        by_cases hpar : d % 2 = 0
        · have hd2 : d = 2 * e := by omega
          refine ⟨s * (2 : ℝ) ^ (b₁ - 1), -(s * e), fun x hx ↦ ?_⟩
          have hx_lo : (e : ℝ) / (2 : ℝ) ^ (b₁ - 1) ≤ x := by
            refine le_trans ?_ hx.1
            rw [hMQ_R, div_le_div_iff₀ hLR (by positivity)]
            have hnat : e * (Q * (2 * 2 ^ (b₁ - 1))) ≤ c * 2 ^ (b₁ - 1) := by
              calc e * (Q * (2 * 2 ^ (b₁ - 1))) = (2 * e) * Q * 2 ^ (b₁ - 1) := by ring
                _ = d * Q * 2 ^ (b₁ - 1) := by rw [hd2]
                _ ≤ c * 2 ^ (b₁ - 1) := Nat.mul_le_mul_right _ hc_lo
            exact_mod_cast hnat
          have hx_hi : x ≤ ((e + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b₁ - 1) := by
            refine le_trans hx.2 ?_
            rw [hMQ_R, div_le_div_iff₀ (by positivity) hLR]
            have hnat : (c + 1) * 2 ^ (b₁ - 1) ≤ (e + 1) * (Q * (2 * 2 ^ (b₁ - 1))) := by
              calc (c + 1) * 2 ^ (b₁ - 1) ≤ (d + 1) * Q * 2 ^ (b₁ - 1) :=
                    Nat.mul_le_mul_right _ hc_hi
                _ ≤ (2 * e + 2) * Q * 2 ^ (b₁ - 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
                _ = (e + 1) * (Q * (2 * 2 ^ (b₁ - 1))) := by ring
            exact_mod_cast hnat
          have hx_mid : (2 : ℝ) ^ (b₁ - 1) * x - e ≤ 1 / 2 := by
            have hx_m : x ≤ ((e : ℝ) + 1 / 2) / (2 : ℝ) ^ (b₁ - 1) := by
              refine le_trans hx.2 ?_
              rw [hMQ_R, div_le_div_iff₀ (by positivity) hLR]
              have hci : c + 1 ≤ (2 * e + 1) * Q := hd2 ▸ hc_hi
              have hciR : ((c + 1 : ℕ) : ℝ) ≤ ((2 * e + 1 : ℕ) : ℝ) * (Q : ℝ) := by
                exact_mod_cast hci
              push_cast at hciR ⊢
              nlinarith [hLR.le]
            have := mul_le_mul_of_nonneg_left hx_m hLR.le
            field_simp at this ⊢; linarith
          rw [walshAntideriv_cell hl he_lt hx_lo hx_hi, tentFun_def, min_eq_left (by linarith)]
          dsimp [s]; ring
        · have hd2 : d = 2 * e + 1 := by omega
          refine ⟨-(s * (2 : ℝ) ^ (b₁ - 1)), s * (1 + e), fun x hx ↦ ?_⟩
          have hx_lo : (e : ℝ) / (2 : ℝ) ^ (b₁ - 1) ≤ x := by
            refine le_trans ?_ hx.1
            rw [hMQ_R, div_le_div_iff₀ hLR (by positivity)]
            have hnat : e * (Q * (2 * 2 ^ (b₁ - 1))) ≤ c * 2 ^ (b₁ - 1) := by
              calc e * (Q * (2 * 2 ^ (b₁ - 1))) = (2 * e) * Q * 2 ^ (b₁ - 1) := by ring
                _ ≤ d * Q * 2 ^ (b₁ - 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
                _ ≤ c * 2 ^ (b₁ - 1) := Nat.mul_le_mul_right _ hc_lo
            exact_mod_cast hnat
          have hx_hi : x ≤ ((e + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (b₁ - 1) := by
            refine le_trans hx.2 ?_
            rw [hMQ_R, div_le_div_iff₀ (by positivity) hLR]
            have hnat : (c + 1) * 2 ^ (b₁ - 1) ≤ (e + 1) * (Q * (2 * 2 ^ (b₁ - 1))) := by
              calc (c + 1) * 2 ^ (b₁ - 1) ≤ (d + 1) * Q * 2 ^ (b₁ - 1) :=
                    Nat.mul_le_mul_right _ hc_hi
                _ = (2 * e + 2) * Q * 2 ^ (b₁ - 1) := by rw [hd2]
                _ = (e + 1) * (Q * (2 * 2 ^ (b₁ - 1))) := by ring
            exact_mod_cast hnat
          have hx_mid : 1 / 2 ≤ (2 : ℝ) ^ (b₁ - 1) * x - e := by
            have hx_m : ((e : ℝ) + 1 / 2) / (2 : ℝ) ^ (b₁ - 1) ≤ x := by
              refine le_trans ?_ hx.1
              rw [hMQ_R, div_le_div_iff₀ hLR (by positivity)]
              have hci : (2 * e + 1) * Q ≤ c := hd2 ▸ hc_lo
              have hciR : ((2 * e + 1 : ℕ) : ℝ) * (Q : ℝ) ≤ (c : ℝ) := by exact_mod_cast hci
              push_cast at hciR ⊢
              nlinarith [hLR.le]
            have := mul_le_mul_of_nonneg_left hx_m hLR.le
            field_simp at this ⊢; linarith
          rw [walshAntideriv_cell hl he_lt hx_lo hx_hi, tentFun_def, min_eq_right (by linarith)]
          dsimp [s]; ring
      rcases hw_aff with ⟨A, B, hw_ab⟩
      have hL_cell : Set.EqOn (fun x ↦ walshAntideriv k x * walshAntideriv l x)
          (fun x ↦ (walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1)) / (2 : ℝ) ^ (a₁ - 1)) *
            (((A / (2 : ℝ) ^ (a₁ - 1)) * ((2 : ℝ) ^ (a₁ - 1) * x - c) +
              (A * c / (2 : ℝ) ^ (a₁ - 1) + B)) * tentFun ((2 : ℝ) ^ (a₁ - 1) * x - c)))
          (Set.uIcc ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1)) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1))) :=
        fun x hx ↦ by
          have hx' := hx
          rw [Set.uIcc_of_le hle] at hx'
          dsimp only
          rw [walshAntideriv_cell hk hc hx'.1 hx'.2, hw_ab x hx]
          dsimp only [a₁]; field_simp; ring
      have hR_ae : ∀ᵐ x : ℝ,
          x ∈ Set.uIoc ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1)) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1)) →
          walsh2 (topRem k) x * walshAntideriv l x =
            walsh2 (topRem k) ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1)) * (A * x + B) := by
        filter_upwards [ae_ne_real (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1))] with x hxb hx
        rw [Set.uIoc_of_le hle] at hx
        have hmem : x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1))
            (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1)) := ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩
        have hc0 : (c : ℝ) / (2 : ℝ) ^ (a₁ - 1) ∈
            Set.Ico ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1)) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1)) :=
          ⟨le_rfl, div_lt_div_of_pos_right (by push_cast; linarith) hMR⟩
        rw [walsh2_const_on_cell (topRem_lt hk) hmem hc0,
          hw_ab x (Set.uIoc_subset_uIcc (Set.uIoc_of_le hle ▸ hx))]
      have haff_int :
          ∫ x in ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1))..(((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1)),
            (A * x + B) =
          ((A / (2 : ℝ) ^ (a₁ - 1)) / 2 + (A * c / (2 : ℝ) ^ (a₁ - 1) + B)) /
            (2 : ℝ) ^ (a₁ - 1) := by
        have hd : ∀ x ∈ Set.uIcc ((c : ℝ) / (2 : ℝ) ^ (a₁ - 1))
            (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a₁ - 1)),
            HasDerivAt (fun x ↦ A * x ^ 2 / 2 + B * x) (A * x + B) x := fun x _ ↦ by
          convert (((hasDerivAt_pow 2 x).const_mul A).div_const 2).add
            ((hasDerivAt_id x).const_mul B) using 1
          · ext y; simp only [Pi.add_apply, id_eq]
          · ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        field_simp; push_cast; ring
      rw [intervalIntegral.integral_congr hL_cell, intervalIntegral.integral_const_mul,
        integral_tent_poly_cell, intervalIntegral.integral_congr_ae hR_ae,
        intervalIntegral.integral_const_mul, haff_int]
      ring
    rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum,
      ← integral_adjacent_cells (a₁ - 1)
        (intervalIntegrable_walsh2_mul_walshAntideriv (topRem k) l),
      integral_walsh2_mul_walshAntideriv (topRem k) hl]
    have hne_kl : k ≠ l := fun h ↦ hlt.ne (congrArg topBit1 h).symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_kl)]
    by_cases hkr0 : topRem k = 0
    · simp only [hkr0, ↓reduceIte]
      have hnot_rem : ¬ (0 = topRem l ∧ 0 < 0) := by omega
      have hnot_sec : ¬ (0 < 0 ∧ secondRem k = l) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_rem),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_sec)]
      have h4m : 4 * (2 : ℝ) ^ (a₁ - 1) = (2 : ℝ) ^ (a₁ + 1) := by
        rw [show a₁ + 1 = (a₁ - 1) + 2 by omega, pow_add]; norm_num; ring
      rw [h4m]; split_ifs <;> ring
    · have hkr1 : 1 ≤ topRem k := Nat.one_le_iff_ne_zero.mpr hkr0
      simp only [hkr0, ↓reduceIte]
      rcases lt_trichotomy (topBit1 (topRem k)) b₁ with ha2_lt | ha2_eq | ha2_gt
      · dsimp only [b₁] at ha2_lt
        simp only [ha2_lt, ↓reduceIte]
        have hnot_sec : ¬ (0 < topRem k ∧ secondRem k = l) := fun ⟨_, hsec⟩ ↦ by
          have hlt2 : l < 2 ^ (secondBit1 k - 1) := hsec ▸ secondRem_lt hkr1
          have hle2 : 2 ^ (b₁ - 1) < 2 ^ (secondBit1 k - 1) :=
            (pow_topBit1_sub_one_le hl).trans_lt hlt2
          have hlt_b : b₁ - 1 < secondBit1 k - 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hle2
          change b₁ - 1 < topBit1 (topRem k) - 1 at hlt_b; omega
        by_cases hrem : topRem k = topRem l
        · have hrl : 0 < topRem l := hrem ▸ hkr1
          simp only [hrem, hrl, ↓reduceIte, zero_mul, sub_zero]
          dsimp only [b₁]
          rw [show a₁ + topBit1 l + 1 = (a₁ - 1) + (topBit1 l + 1) + 1 by omega,
            pow_add, pow_add]
          norm_num; field_simp; ring
        · simp only [hrem, false_and, ↓reduceIte, hnot_sec, zero_mul, mul_zero, sub_self]
      · have hnot_rem : ¬ (topRem k = topRem l ∧ 0 < topRem k) := fun ⟨h, _⟩ ↦ by
          have h1 := topRem_lt hl
          have h2 := pow_topBit1_sub_one_le hkr1
          dsimp only [b₁] at ha2_eq
          rw [ha2_eq, h] at h2
          exact h1.not_ge h2
        have hnot_sec : ¬ (0 < topRem k ∧ secondRem k = l) := fun ⟨_, h⟩ ↦ by
          have h1 := secondRem_lt hkr1
          have h2 := pow_topBit1_sub_one_le hl
          change secondRem k < 2 ^ (topBit1 (topRem k) - 1) at h1
          dsimp only [b₁] at ha2_eq
          rw [ha2_eq, h] at h1
          exact h1.not_ge h2
        dsimp only [b₁] at ha2_eq
        simp only [ha2_eq, lt_self_iff_false, ↓reduceIte, hnot_rem, hnot_sec,
          zero_mul, mul_zero, sub_self]
      · dsimp only [b₁] at ha2_gt
        simp only [not_lt.2 ha2_gt.le, ne_of_gt ha2_gt, ↓reduceIte]
        have hnot_rem : ¬ (topRem k = topRem l ∧ 0 < topRem k) := fun ⟨h, _⟩ ↦ by
          have h1 := topRem_lt hl
          have h2 := pow_topBit1_sub_one_le hkr1
          have hpow : 2 ^ (topBit1 l - 1) < 2 ^ (topBit1 (topRem k) - 1) :=
            Nat.pow_lt_pow_right (by norm_num) (by omega)
          rw [← h] at h1
          exact (h1.trans hpow).not_ge h2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_rem)]
        by_cases hsec : secondRem k = l
        · have hsec' : l = topRem (topRem k) := hsec.symm
          have hkr_pos : 0 < topRem k := hkr1
          simp only [hsec', hsec, hkr_pos, and_self, ↓reduceIte, zero_mul, sub_zero]
          change 6 * (1 / (4 * (2 : ℝ) ^ (a₁ - 1)) * -(1 / (2 : ℝ) ^ (secondBit1 k + 1))) =
            -(3 / (2 : ℝ) ^ (a₁ + secondBit1 k + 1))
          rw [show a₁ + secondBit1 k + 1 =
              (a₁ - 1) + (secondBit1 k + 1) + 1 by omega, pow_add, pow_add]; norm_num
          field_simp; ring
        · have hsec' : l ≠ topRem (topRem k) := Ne.symm hsec
          simp only [hsec', hsec, and_false, ↓reduceIte, zero_mul, mul_zero, sub_self]

/-- Exact closed-form evaluation of the one-dimensional Walsh–RKHS kernel coefficients
$\rho(k, l)$ for $k, l \ge 1$. -/
theorem rho1D_eq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    rho1D k l =
      if k = l then
        if topRem k = 0 then 1 / (2 : ℝ) ^ (2 * topBit1 k + 1)
        else 1 / (2 : ℝ) ^ (2 * topBit1 k - 1)
      else if topRem k = topRem l ∧ 0 < topRem k then
        3 / (2 : ℝ) ^ (topBit1 k + topBit1 l + 1)
      else if 0 < topRem k ∧ secondRem k = l then
        -(3 / (2 : ℝ) ^ (topBit1 k + secondBit1 k + 1))
      else if 0 < topRem l ∧ k = secondRem l then
        -(3 / (2 : ℝ) ^ (topBit1 l + secondBit1 l + 1))
      else 0 := by
  rcases le_total (topBit1 l) (topBit1 k) with hkl | hlk
  · rw [rho1D_eq_of_le hk hl hkl]
    have h4 : ¬ (0 < topRem l ∧ k = secondRem l) := fun ⟨hlr, h⟩ ↦ by
      have hlt : 2 ^ (topBit1 k - 1) < 2 ^ (secondBit1 l - 1) :=
        (pow_topBit1_sub_one_le hk).trans_lt (h ▸ secondRem_lt hlr)
      have hlt1 : topBit1 k - 1 < secondBit1 l - 1 :=
        (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
      have hlt2 := secondBit1_lt_topBit1 hl
      omega
    simp only [h4, ↓reduceIte]
  · rw [rho1D_symm k l, rho1D_eq_of_le hl hk hlk]
    have hk_sec : ¬ (0 < topRem k ∧ secondRem k = l) := fun ⟨hkr, h⟩ ↦ by
      have hlt : 2 ^ (topBit1 l - 1) < 2 ^ (secondBit1 k - 1) :=
        (pow_topBit1_sub_one_le hl).trans_lt (h ▸ secondRem_lt hkr)
      have hlt1 : topBit1 l - 1 < secondBit1 k - 1 :=
        (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
      have hlt2 := secondBit1_lt_topBit1 hk
      omega
    have hrem_iff : (topRem l = topRem k ∧ 0 < topRem l) ↔
        (topRem k = topRem l ∧ 0 < topRem k) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩⟩
    by_cases h1 : k = l
    · subst h1; simp
    · have h1' : l ≠ k := Ne.symm h1
      by_cases h2 : topRem k = topRem l ∧ 0 < topRem k
      · have h2' := hrem_iff.mpr h2
        split_ifs
        all_goals first | (rw [add_comm (topBit1 l) (topBit1 k)]) | contradiction
      · have h2' : ¬ (topRem l = topRem k ∧ 0 < topRem l) := fun h ↦ h2 (hrem_iff.mp h)
        by_cases h3 : 0 < topRem l ∧ secondRem l = k
        · have h3' : 0 < topRem l ∧ k = secondRem l := ⟨h3.1, h3.2.symm⟩
          split_ifs
          all_goals first | rfl | contradiction
        · have h3' : ¬ (0 < topRem l ∧ k = secondRem l) := fun h ↦ h3 ⟨h.1, h.2.symm⟩
          split_ifs
          all_goals first | rfl | contradiction

/-- The printed coefficient formula $\rho_{\mathrm{printed}}(k, l)$ in `arXiv:2212.05747v1`,
which omits a factor of $2$ or $1/2$ on the diagonal and a factor of $6$ on the nonzero
off-diagonal entries. -/
noncomputable def paperPrintedRho1D (k l : ℕ) : ℝ :=
  if k = 0 ∧ l = 0 then 1
  else if k = 0 ∨ l = 0 then 0
  else if k = l then 1 / (2 : ℝ) ^ (2 * topBit1 k)
  else if topRem k = topRem l ∧ 0 < topRem k then
    1 / (2 : ℝ) ^ (topBit1 k + topBit1 l + 2)
  else if 0 < topRem k ∧ secondRem k = l then
    -(1 / (2 : ℝ) ^ (topBit1 k + secondBit1 k + 2))
  else if 0 < topRem l ∧ k = secondRem l then
    -(1 / (2 : ℝ) ^ (topBit1 l + secondBit1 l + 2))
  else 0

private lemma topBit1_1 : topBit1 1 = 1 := by decide
private lemma topBit1_3 : topBit1 3 = 2 := by decide
private lemma topBit1_5 : topBit1 5 = 3 := by decide
private lemma topBit1_7 : topBit1 7 = 3 := by decide
private lemma topRem_1 : topRem 1 = 0 := by decide
private lemma topRem_3 : topRem 3 = 1 := by decide
private lemma topRem_5 : topRem 5 = 1 := by decide
private lemma topRem_7 : topRem 7 = 3 := by decide
private lemma secondBit1_7 : secondBit1 7 = 2 := by decide
private lemma secondRem_7 : secondRem 7 = 1 := by decide

theorem rho1D_1_1_ne_paperPrinted :
    rho1D 1 1 = 1 / 8 ∧ paperPrintedRho1D 1 1 = 1 / 4 ∧ rho1D 1 1 ≠ paperPrintedRho1D 1 1 := by
  have h := rho1D_eq (k := 1) (l := 1) le_rfl le_rfl
  simp only [topBit1_1, topRem_1, ↓reduceIte] at h
  simp only [paperPrintedRho1D, topBit1_1]
  norm_num [h]

theorem rho1D_3_3_ne_paperPrinted :
    rho1D 3 3 = 1 / 8 ∧ paperPrintedRho1D 3 3 = 1 / 16 ∧ rho1D 3 3 ≠ paperPrintedRho1D 3 3 := by
  have h := rho1D_eq (k := 3) (l := 3) (by norm_num) (by norm_num)
  simp only [topBit1_3, topRem_3, ↓reduceIte] at h
  simp only [paperPrintedRho1D, topBit1_3]
  norm_num [h]

theorem rho1D_5_3_ne_paperPrinted :
    rho1D 5 3 = 3 / 64 ∧ paperPrintedRho1D 5 3 = 1 / 128 ∧
      rho1D 5 3 ≠ paperPrintedRho1D 5 3 := by
  have h := rho1D_eq (k := 5) (l := 3) (by norm_num) (by norm_num)
  simp only [topBit1_5, topBit1_3, topRem_5, topRem_3] at h
  simp only [paperPrintedRho1D, topBit1_5, topBit1_3, topRem_5, topRem_3]
  norm_num [h]

theorem rho1D_7_1_ne_paperPrinted :
    rho1D 7 1 = -(3 / 64) ∧ paperPrintedRho1D 7 1 = -(1 / 128) ∧
      rho1D 7 1 ≠ paperPrintedRho1D 7 1 := by
  have h := rho1D_eq (k := 7) (l := 1) (by norm_num) le_rfl
  simp only [topBit1_7, topBit1_1, topRem_7, topRem_1, secondBit1_7, secondRem_7] at h
  simp only [paperPrintedRho1D, topBit1_7, topBit1_1, topRem_7, topRem_1,
    secondBit1_7, secondRem_7]
  norm_num [h]

theorem rho1D_1_7_ne_paperPrinted :
    rho1D 1 7 = -(3 / 64) ∧ paperPrintedRho1D 1 7 = -(1 / 128) ∧
      rho1D 1 7 ≠ paperPrintedRho1D 1 7 := by
  have h := rho1D_eq (k := 1) (l := 7) le_rfl (by norm_num)
  simp only [topBit1_7, topBit1_1, topRem_7, topRem_1, secondBit1_7, secondRem_7] at h
  simp only [paperPrintedRho1D, topBit1_7, topBit1_1, topRem_7, topRem_1,
    secondBit1_7, secondRem_7]
  norm_num [h]

theorem abs_rho1D_3_3_gt_paperBound :
    |rho1D 3 3| = 1 / 8 ∧ (1 / (2 : ℝ) ^ (topBit1 3 + topBit1 3)) = 1 / 16 ∧
      (1 / (2 : ℝ) ^ (topBit1 3 + topBit1 3)) < |rho1D 3 3| := by
  have h := rho1D_3_3_ne_paperPrinted.1
  simp only [topBit1_3]
  norm_num [h]

/-- Exact $d$-dimensional counterexample to the unscaled bound
$|\rho(\mathbf{k}, \mathbf{l})| \le 2^{-(\mu(\mathbf{k}) + \mu(\mathbf{l}))}$ in
`arXiv:2212.05747v1`: taking $\mathbf{k} = \mathbf{l} = (3, \dots, 3)$ gives
$|\rho(\mathbf{k}, \mathbf{l})| = 2^{-3d}$ whereas
$2^{-(\mu(\mathbf{k}) + \mu(\mathbf{l}))} = 2^{-4d}$, exceeding the unscaled bound by $2^d$ for
every $d \ge 1$. -/
theorem rhoMulti_line484_counterexample {d : ℕ} (hd : 1 ≤ d) :
    let k : Fin d → ℕ := fun _ ↦ 3
    |rhoMulti k k| = (1 / 8 : ℝ) ^ d ∧
      1 / (2 : ℝ) ^ (∑ j : Fin d, topBit1 (k j) + ∑ j : Fin d, topBit1 (k j)) =
        (1 / 16 : ℝ) ^ d ∧
      1 / (2 : ℝ) ^ (∑ j : Fin d, topBit1 (k j) + ∑ j : Fin d, topBit1 (k j)) <
        |rhoMulti k k| := by
  intro k
  have hrho : rhoMulti k k = (1 / 8 : ℝ) ^ d := by
    simp only [rhoMulti_def, k, rho1D_3_3_ne_paperPrinted.1, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hmu : ∑ j : Fin d, topBit1 (k j) + ∑ j : Fin d, topBit1 (k j) = 4 * d := by
    simp [k, topBit1_3]; ring
  have hpow : 1 / (2 : ℝ) ^ (4 * d) = (1 / 16 : ℝ) ^ d := by
    rw [pow_mul, one_div, ← inv_pow]; norm_num
  have hlt : (1 / 16 : ℝ) ^ d < (1 / 8 : ℝ) ^ d :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  rw [hrho, hmu, hpow, abs_of_nonneg (by positivity)]
  exact ⟨rfl, rfl, hlt⟩

/-! ### 4. Bounds, Absolute Summability, and Discrepancy Expansion -/

@[simp, grind =]
theorem rhoMulti_zero_left {d : ℕ} (l : Fin d → ℕ) :
    rhoMulti (0 : Fin d → ℕ) l = if l = 0 then 1 else 0 := by
  by_cases hl : l = 0
  · subst hl
    simp [rhoMulti_def]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]
    have hex : ∃ j : Fin d, l j ≠ 0 := by
      by_contra hall; push Not at hall; exact hl (funext hall)
    obtain ⟨j, hj⟩ := hex
    rw [rhoMulti_def]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [rho1D_of_zero_left (Nat.one_le_iff_ne_zero.mpr hj)]

@[simp, grind =]
theorem rhoMulti_zero_right {d : ℕ} (k : Fin d → ℕ) :
    rhoMulti k (0 : Fin d → ℕ) = if k = 0 then 1 else 0 := by
  rw [rhoMulti_symm]; exact rhoMulti_zero_left k

/-- Sharp uniform upper bound $|\rho(k, l)| \le 2 / 2^{\mu(k) + \mu(l)}$ for all
$k, l \in \mathbb{N}$. -/
theorem abs_rho1D_le (k l : ℕ) :
    |rho1D k l| ≤ 2 / (2 : ℝ) ^ (topBit1 k + topBit1 l) := by
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hl0 : l = 0
    · subst hl0; norm_num
    · rw [rho1D_of_zero_left (Nat.one_le_iff_ne_zero.mpr hl0), abs_zero]; positivity
  by_cases hl0 : l = 0
  · subst hl0; rw [rho1D_of_zero_right (Nat.one_le_iff_ne_zero.mpr hk0), abs_zero]; positivity
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
  rw [rho1D_eq hk hl]
  split_ifs with h1 h2 h3 h4 h5
  · subst h1
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (2 : ℝ) ^ (topBit1 k + topBit1 k) ≤ 2 * (2 : ℝ) ^ (2 * topBit1 k + 1) := by
      rw [show topBit1 k + topBit1 k = 2 * topBit1 k by ring, pow_succ]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * topBit1 k) by positivity]
    linarith
  · subst h1
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : 1 ≤ topBit1 k := topBit1_pos hk
    have heq : (2 : ℝ) ^ (topBit1 k + topBit1 k) = 2 * (2 : ℝ) ^ (2 * topBit1 k - 1) := by
      rw [show topBit1 k + topBit1 k = (2 * topBit1 k - 1) + 1 by omega, pow_succ]
      ring
    linarith
  · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (topBit1 k + topBit1 l) := by positivity
    linarith
  · rw [abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hlt := secondRem_lt h4.1
    rw [h4.2] at hlt
    have hbl : topBit1 l ≤ secondBit1 k - 1 := QMC.digitLen_le_of_lt_pow hlt
    have hs2 : 1 ≤ secondBit1 k := topBit1_pos h4.1
    have hpow : (2 : ℝ) ^ (topBit1 k + topBit1 l + 1) ≤
        (2 : ℝ) ^ (topBit1 k + secondBit1 k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hpow
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (topBit1 k + topBit1 l) := by positivity
    linarith
  · rw [abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hlt := secondRem_lt h5.1
    rw [← h5.2] at hlt
    have hbk : topBit1 k ≤ secondBit1 l - 1 := QMC.digitLen_le_of_lt_pow hlt
    have hs2 : 1 ≤ secondBit1 l := topBit1_pos h5.1
    have hl2 : secondBit1 l < topBit1 l := secondBit1_lt_topBit1 hl
    have hpow : (2 : ℝ) ^ (topBit1 k + topBit1 l + 1) ≤
        (2 : ℝ) ^ (topBit1 l + secondBit1 l + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hpow
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (topBit1 k + topBit1 l) := by positivity
    linarith
  · rw [abs_zero]; positivity

/-- Sharp multivariate bound $|\rho(\mathbf{k}, \mathbf{l})| \le
2^d / 2^{\mu(\mathbf{k}) + \mu(\mathbf{l})}$ for all $\mathbf{k}, \mathbf{l} \in \mathbb{N}^d$. -/
theorem abs_rhoMulti_le {d : ℕ} (k l : Fin d → ℕ) :
    |rhoMulti k l| ≤
      (2 : ℝ) ^ d / (2 : ℝ) ^ (∑ j : Fin d, (topBit1 (k j) + topBit1 (l j))) := by
  have hprod :
      (2 : ℝ) ^ d / (2 : ℝ) ^ (∑ j : Fin d, (topBit1 (k j) + topBit1 (l j))) =
        ∏ j : Fin d, (2 / (2 : ℝ) ^ (topBit1 (k j) + topBit1 (l j))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, rhoMulti_def, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    (fun j _ ↦ abs_rho1D_le (k j) (l j))

private lemma summable_extend_of_injective {α β : Type*} (φ : α → β) (hφ : Function.Injective φ)
    {g : α → ℝ} (hg : Summable g) :
    Summable (Function.extend φ g 0) := by
  have h1 : Summable (fun x : Set.range φ ↦ Function.extend φ g 0 x) := by
    refine (Equiv.ofInjective φ hφ).summable_iff.mp ?_
    exact hg.congr fun a ↦ (hφ.extend_apply g 0 a).symm
  rw [← Function.comp_def (Function.extend φ g 0) Subtype.val,
    summable_subtype_iff_indicator] at h1
  refine h1.congr fun b ↦ ?_
  by_cases hb : b ∈ Set.range φ
  · simp [Set.indicator_of_mem hb]
  · simp [Set.indicator_of_notMem hb, Function.extend_apply' _ _ _ hb]

private lemma extend_nonneg {α β : Type*} (φ : α → β) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) (b : β) :
    0 ≤ Function.extend φ g 0 b := by
  classical
  rw [Function.extend_def]
  split_ifs
  · exact hg _
  · rfl

private lemma inv_nat_sq_summable : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
  (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)

private lemma two_pow_add_second_inj :
    Function.Injective (fun p : (ℕ × ℕ) × ℕ ↦
      (2 ^ (topBit1 p.2 + p.1.2 + p.1.1 + 1) + 2 ^ (topBit1 p.2 + p.1.2) + p.2, p.2)) := by
  rintro ⟨⟨u₁, v₁⟩, l₁⟩ ⟨⟨u₂, v₂⟩, l₂⟩ h
  have hl : l₁ = l₂ := (Prod.mk.inj h).2
  subst hl
  have h1 : 2 ^ (topBit1 l₁ + v₁ + u₁ + 1) + 2 ^ (topBit1 l₁ + v₁) =
      2 ^ (topBit1 l₁ + v₂ + u₂ + 1) + 2 ^ (topBit1 l₁ + v₂) := by
    have h0 := (Prod.mk.inj h).1
    dsimp only at h0; omega
  have h2 : 2 ^ topBit1 l₁ * (2 ^ v₁ * (2 ^ (u₁ + 1) + 1)) =
      2 ^ topBit1 l₁ * (2 ^ v₂ * (2 ^ (u₂ + 1) + 1)) := by
    have e1 : 2 ^ (topBit1 l₁ + v₁ + u₁ + 1) + 2 ^ (topBit1 l₁ + v₁) =
        2 ^ topBit1 l₁ * (2 ^ v₁ * (2 ^ (u₁ + 1) + 1)) := by
      rw [show topBit1 l₁ + v₁ + u₁ + 1 = topBit1 l₁ + (v₁ + (u₁ + 1)) by omega, pow_add, pow_add]
      ring
    have e2 : 2 ^ (topBit1 l₁ + v₂ + u₂ + 1) + 2 ^ (topBit1 l₁ + v₂) =
        2 ^ topBit1 l₁ * (2 ^ v₂ * (2 ^ (u₂ + 1) + 1)) := by
      rw [show topBit1 l₁ + v₂ + u₂ + 1 = topBit1 l₁ + (v₂ + (u₂ + 1)) by omega, pow_add, pow_add]
      ring
    rw [← e1, ← e2, h1]
  have h3 : 2 ^ v₁ * (2 ^ (u₁ + 1) + 1) = 2 ^ v₂ * (2 ^ (u₂ + 1) + 1) :=
    Nat.eq_of_mul_eq_mul_left (by positivity) h2
  have hv : v₁ = v₂ := by
    rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
    · exfalso
      have h4 : 2 ^ v₁ * (2 ^ (u₁ + 1) + 1) =
          2 ^ v₁ * (2 ^ (v₂ - v₁) * (2 ^ (u₂ + 1) + 1)) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]; exact h3
      have h5 : 2 ^ (u₁ + 1) + 1 = 2 ^ (v₂ - v₁) * (2 ^ (u₂ + 1) + 1) :=
        Nat.eq_of_mul_eq_mul_left (by positivity) h4
      have hodd : (2 ^ (u₁ + 1) + 1) % 2 = 1 := by
        rw [pow_succ', Nat.mul_add_mod]
      have heven : (2 ^ (v₂ - v₁) * (2 ^ (u₂ + 1) + 1)) % 2 = 0 := by
        rw [show v₂ - v₁ = (v₂ - v₁ - 1) + 1 by omega, pow_succ', mul_assoc, Nat.mul_mod_right]
      omega
    · exact heq
    · exfalso
      have h4 : 2 ^ v₂ * (2 ^ (v₁ - v₂) * (2 ^ (u₁ + 1) + 1)) =
          2 ^ v₂ * (2 ^ (u₂ + 1) + 1) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]; exact h3
      have h5 : 2 ^ (v₁ - v₂) * (2 ^ (u₁ + 1) + 1) = 2 ^ (u₂ + 1) + 1 :=
        Nat.eq_of_mul_eq_mul_left (by positivity) h4
      have hodd : (2 ^ (u₂ + 1) + 1) % 2 = 1 := by
        rw [pow_succ', Nat.mul_add_mod]
      have heven : (2 ^ (v₁ - v₂) * (2 ^ (u₁ + 1) + 1)) % 2 = 0 := by
        rw [show v₁ - v₂ = (v₁ - v₂ - 1) + 1 by omega, pow_succ', mul_assoc, Nat.mul_mod_right]
      omega
  subst hv
  have h4 : 2 ^ (u₁ + 1) + 1 = 2 ^ (u₂ + 1) + 1 := Nat.eq_of_mul_eq_mul_left (by positivity) h3
  have hu : u₁ = u₂ := by
    have h5 : 2 ^ (u₁ + 1) = 2 ^ (u₂ + 1) := by omega
    have h6 := (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) h5
    omega
  subst hu; rfl

/-- Absolute summability of the 1D Walsh–Fourier kernel coefficients
$\sum_{k, l \ge 0} |\rho(k, l)|$. -/
theorem summable_abs_rho1D : Summable (fun p : ℕ × ℕ ↦ |rho1D p.1 p.2|) := by
  let f0 : ℕ × ℕ → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  have hf0 : Summable f0 :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp hp)
  let φ1 : ℕ → ℕ × ℕ := fun k ↦ (k, k)
  have hφ1 : Function.Injective φ1 := fun _ _ h ↦ (Prod.mk.inj h).1
  let g1 : ℕ → ℝ := fun k ↦ 2 * ((1 : ℝ) / (k : ℝ) ^ 2)
  have hg1 : Summable g1 := inv_nat_sq_summable.mul_left 2
  let F1 := Function.extend φ1 g1 0
  have hF1 : Summable F1 := summable_extend_of_injective φ1 hφ1 hg1
  let φ2 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 ^ (topBit1 p.2 + p.1) + topRem p.2, p.2)
  have hφ2 : Function.Injective φ2 := by
    rintro ⟨u₁, l₁⟩ ⟨u₂, l₂⟩ h
    have hl : l₁ = l₂ := (Prod.mk.inj h).2
    subst hl
    have h1 : 2 ^ (topBit1 l₁ + u₁) = 2 ^ (topBit1 l₁ + u₂) := by
      have h0 := (Prod.mk.inj h).1
      dsimp only at h0; omega
    have h2 := (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) h1
    have hu : u₁ = u₂ := by omega
    subst hu; rfl
  let g2 : ℕ × ℕ → ℝ := fun p ↦ (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ p.1 * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
  have hg2 : Summable g2 :=
    (summable_geometric_two.mul_of_nonneg inv_nat_sq_summable
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  let F2 := Function.extend φ2 g2 0
  let F3 := Function.extend (fun p : ℕ × ℕ ↦ (φ2 p).swap) g2 0
  have hF2 : Summable F2 := summable_extend_of_injective φ2 hφ2 hg2
  have hF3 : Summable F3 :=
    summable_extend_of_injective _ (Prod.swap_injective.comp hφ2) hg2
  let φ4 : (ℕ × ℕ) × ℕ → ℕ × ℕ := fun p ↦
    (2 ^ (topBit1 p.2 + p.1.2 + p.1.1 + 1) + 2 ^ (topBit1 p.2 + p.1.2) + p.2, p.2)
  let g4 : (ℕ × ℕ) × ℕ → ℝ := fun p ↦
    (3 / 16 : ℝ) * (((1 / 2 : ℝ) ^ p.1.1 * (1 / 4 : ℝ) ^ p.1.2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
  have hg4_uv : Summable (fun q : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ q.1 * (1 / 4 : ℝ) ^ q.2) :=
    summable_geometric_two.mul_of_nonneg
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hg4 : Summable g4 :=
    (hg4_uv.mul_of_nonneg inv_nat_sq_summable
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  let F4 := Function.extend φ4 g4 0
  let F5 := Function.extend (fun p : (ℕ × ℕ) × ℕ ↦ (φ4 p).swap) g4 0
  have hF4 : Summable F4 := summable_extend_of_injective φ4 two_pow_add_second_inj hg4
  have hF5 : Summable F5 :=
    summable_extend_of_injective _ (Prod.swap_injective.comp two_pow_add_second_inj) hg4
  have hsum : Summable (fun p : ℕ × ℕ ↦ f0 p + F1 p + F2 p + F3 p + F4 p + F5 p) :=
    ((((hf0.add hF1).add hF2).add hF3).add hF4).add hF5
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ⟨k, l⟩ ↦ ?_) hsum
  have hf0_nn : 0 ≤ f0 (k, l) := by dsimp [f0]; split_ifs <;> norm_num
  have hF1_nn : 0 ≤ F1 (k, l) := extend_nonneg φ1 (fun _ ↦ by positivity) (k, l)
  have hF2_nn : 0 ≤ F2 (k, l) := extend_nonneg φ2 (fun _ ↦ by positivity) (k, l)
  have hF3_nn : 0 ≤ F3 (k, l) := extend_nonneg _ (fun _ ↦ by positivity) (k, l)
  have hF4_nn : 0 ≤ F4 (k, l) := extend_nonneg φ4 (fun _ ↦ by positivity) (k, l)
  have hF5_nn : 0 ≤ F5 (k, l) := extend_nonneg _ (fun _ ↦ by positivity) (k, l)
  have hdiag_bd : ∀ {m : ℕ} (hm : 1 ≤ m),
      (1 : ℝ) / (2 : ℝ) ^ (2 * topBit1 m - 1) ≤ F1 (m, m) := fun {m} hm ↦ by
    have hval : F1 (m, m) = 2 * ((1 : ℝ) / (m : ℝ) ^ 2) := hφ1.extend_apply g1 0 m
    rw [hval]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ topBit1 m := by exact_mod_cast lt_pow_topBit1 m
    have hm_sq : (m : ℝ) ^ 2 < 2 * (2 : ℝ) ^ (2 * topBit1 m - 1) := by
      have ha : 1 ≤ topBit1 m := topBit1_pos hm
      have hexp : 2 * topBit1 m = (2 * topBit1 m - 1) + 1 := by omega
      have h2 : (2 : ℝ) ^ (2 * topBit1 m) = 2 * (2 : ℝ) ^ (2 * topBit1 m - 1) := by
        conv_lhs => rw [hexp, pow_succ]
        ring
      calc (m : ℝ) ^ 2 < ((2 : ℝ) ^ topBit1 m) ^ 2 := by gcongr
        _ = (2 : ℝ) ^ (2 * topBit1 m) := by rw [← pow_mul, mul_comm (topBit1 m) 2]
        _ = 2 * (2 : ℝ) ^ (2 * topBit1 m - 1) := h2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hrem_bd : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → topRem a = topRem b → topBit1 b < topBit1 a →
      3 / (2 : ℝ) ^ (topBit1 a + topBit1 b + 1) ≤ g2 (topBit1 a - topBit1 b - 1, b) :=
    fun {a b} _ hb _ hba ↦ by
      set u := topBit1 a - topBit1 b - 1
      have ha_eq : topBit1 a = topBit1 b + u + 1 := by omega
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
      have hb_lt : (b : ℝ) ^ 2 < (2 : ℝ) ^ (2 * topBit1 b) := by
        have h1 : (b : ℝ) < (2 : ℝ) ^ topBit1 b := by exact_mod_cast lt_pow_topBit1 b
        calc (b : ℝ) ^ 2 < ((2 : ℝ) ^ topBit1 b) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ (2 * topBit1 b) := by rw [← pow_mul, mul_comm (topBit1 b) 2]
      have heq_l : 3 / (2 : ℝ) ^ (topBit1 a + topBit1 b + 1) =
          (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ u * ((1 : ℝ) / (2 : ℝ) ^ (2 * topBit1 b))) := by
        rw [ha_eq, show topBit1 b + u + 1 + topBit1 b + 1 = 2 * topBit1 b + u + 2 by omega,
          pow_add, pow_add, one_div, one_div, inv_pow]; norm_num; ring
      rw [heq_l]
      dsimp only [g2]
      gcongr
  have hsec_bd : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → 0 < topRem a → secondRem a = b →
      3 / (2 : ℝ) ^ (topBit1 a + secondBit1 a + 1) ≤
        g4 ((topBit1 a - secondBit1 a - 1, secondBit1 a - topBit1 b - 1), b) :=
    fun {a b} ha hb har hsec ↦ by
      have hlt_b : b < 2 ^ (secondBit1 a - 1) := hsec ▸ secondRem_lt har
      have hbl : topBit1 b ≤ secondBit1 a - 1 := QMC.digitLen_le_of_lt_pow hlt_b
      have hs2 : 1 ≤ secondBit1 a := topBit1_pos har
      have hs1 : secondBit1 a < topBit1 a := secondBit1_lt_topBit1 ha
      set v := secondBit1 a - topBit1 b - 1
      set u := topBit1 a - secondBit1 a - 1
      have hs2_eq : secondBit1 a = topBit1 b + v + 1 := by omega
      have ha_eq : topBit1 a = topBit1 b + v + u + 2 := by omega
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
      have hb_lt : (b : ℝ) ^ 2 < (2 : ℝ) ^ (2 * topBit1 b) := by
        have h1 : (b : ℝ) < (2 : ℝ) ^ topBit1 b := by exact_mod_cast lt_pow_topBit1 b
        calc (b : ℝ) ^ 2 < ((2 : ℝ) ^ topBit1 b) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ (2 * topBit1 b) := by rw [← pow_mul, mul_comm (topBit1 b) 2]
      have heq_l : 3 / (2 : ℝ) ^ (topBit1 a + secondBit1 a + 1) =
          (3 / 16 : ℝ) * (((1 / 2 : ℝ) ^ u * (1 / 4 : ℝ) ^ v) *
            ((1 : ℝ) / (2 : ℝ) ^ (2 * topBit1 b))) := by
        rw [ha_eq, hs2_eq,
          show topBit1 b + v + u + 2 + (topBit1 b + v + 1) + 1 =
            2 * topBit1 b + u + 2 * v + 4 by omega,
          pow_add, pow_add, pow_add, show (2 : ℝ) ^ (2 * v) = (4 : ℝ) ^ v by
            rw [pow_mul]; norm_num,
          show (1 / 2 : ℝ) ^ u = 1 / (2 : ℝ) ^ u by rw [one_div, inv_pow, one_div],
          show (1 / 4 : ℝ) ^ v = 1 / (4 : ℝ) ^ v by rw [one_div, inv_pow, one_div],
          show (2 : ℝ) ^ 4 = 16 by norm_num]
        ring
      rw [heq_l]
      dsimp only [g4]
      gcongr
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hl0 : l = 0
    · subst hl0; norm_num [f0]; linarith
    · rw [rho1D_of_zero_left (Nat.one_le_iff_ne_zero.mpr hl0), abs_zero]; linarith
  by_cases hl0 : l = 0
  · subst hl0; rw [rho1D_of_zero_right (Nat.one_le_iff_ne_zero.mpr hk0), abs_zero]; linarith
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
  rw [rho1D_eq hk hl]
  split_ifs with h1 h2 h3 h4 h5
  · subst h1
    rw [abs_of_nonneg (by positivity)]
    have hle : 1 / (2 : ℝ) ^ (2 * topBit1 k + 1) ≤ 1 / (2 : ℝ) ^ (2 * topBit1 k - 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith [hdiag_bd hk]
  · subst h1
    rw [abs_of_nonneg (by positivity)]
    linarith [hdiag_bd hk]
  · rw [abs_of_nonneg (by positivity)]
    rcases lt_trichotomy (topBit1 k) (topBit1 l) with hlt | heq | hgt
    · have hpair : (fun p : ℕ × ℕ ↦ (φ2 p).swap) (topBit1 l - topBit1 k - 1, k) = (k, l) := by
        dsimp [φ2, Prod.swap]
        ext
        · rfl
        · have : topBit1 k + (topBit1 l - topBit1 k - 1) = topBit1 l - 1 := by omega
          rw [this, h3.1, topRem_add_pow hl]
      have hF : F3 (k, l) = g2 (topBit1 l - topBit1 k - 1, k) := by
        rw [← hpair]; exact (Prod.swap_injective.comp hφ2).extend_apply g2 0 _
      have hbd := hrem_bd hl hk h3.1.symm hlt
      rw [add_comm (topBit1 l) (topBit1 k)] at hbd
      linarith
    · exfalso; apply h1
      rw [← topRem_add_pow hk, ← topRem_add_pow hl, h3.1, heq]
    · have hpair : φ2 (topBit1 k - topBit1 l - 1, l) = (k, l) := by
        dsimp [φ2]
        ext
        · have : topBit1 l + (topBit1 k - topBit1 l - 1) = topBit1 k - 1 := by omega
          rw [this, ← h3.1, topRem_add_pow hk]
        · rfl
      have hF : F2 (k, l) = g2 (topBit1 k - topBit1 l - 1, l) := by
        rw [← hpair]; exact hφ2.extend_apply g2 0 _
      linarith [hrem_bd hk hl h3.1 hgt]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    have hlt_b : l < 2 ^ (secondBit1 k - 1) := h4.2 ▸ secondRem_lt h4.1
    have hbl : topBit1 l ≤ secondBit1 k - 1 := QMC.digitLen_le_of_lt_pow hlt_b
    have hs2 : 1 ≤ secondBit1 k := topBit1_pos h4.1
    have hs1 : secondBit1 k < topBit1 k := secondBit1_lt_topBit1 hk
    have hpair : φ4 ((topBit1 k - secondBit1 k - 1, secondBit1 k - topBit1 l - 1), l) = (k, l) := by
      dsimp [φ4]
      ext
      · have e1 : topBit1 l + (secondBit1 k - topBit1 l - 1) = secondBit1 k - 1 := by omega
        have e2 : secondBit1 k - 1 + (topBit1 k - secondBit1 k - 1) + 1 = topBit1 k - 1 := by omega
        have hsr : 2 ^ (secondBit1 k - 1) + secondRem k = topRem k := topRem_add_pow h4.1
        rw [e1, e2, ← h4.2, add_assoc, hsr, topRem_add_pow hk]
      · rfl
    have hF : F4 (k, l) =
        g4 ((topBit1 k - secondBit1 k - 1, secondBit1 k - topBit1 l - 1), l) := by
      rw [← hpair]; exact two_pow_add_second_inj.extend_apply g4 0 _
    linarith [hsec_bd hk hl h4.1 h4.2]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    have hlt_b : k < 2 ^ (secondBit1 l - 1) := h5.2 ▸ secondRem_lt h5.1
    have hbk : topBit1 k ≤ secondBit1 l - 1 := QMC.digitLen_le_of_lt_pow hlt_b
    have hs2 : 1 ≤ secondBit1 l := topBit1_pos h5.1
    have hs1 : secondBit1 l < topBit1 l := secondBit1_lt_topBit1 hl
    have hpair : (fun p : (ℕ × ℕ) × ℕ ↦ (φ4 p).swap)
        ((topBit1 l - secondBit1 l - 1, secondBit1 l - topBit1 k - 1), k) = (k, l) := by
      dsimp [φ4, Prod.swap]
      ext
      · rfl
      · have e1 : topBit1 k + (secondBit1 l - topBit1 k - 1) = secondBit1 l - 1 := by omega
        have e2 : secondBit1 l - 1 + (topBit1 l - secondBit1 l - 1) + 1 = topBit1 l - 1 := by omega
        have hsr : 2 ^ (secondBit1 l - 1) + secondRem l = topRem l := topRem_add_pow h5.1
        rw [e1, e2, h5.2, add_assoc, hsr, topRem_add_pow hl]
    have hF : F5 (k, l) =
        g4 ((topBit1 l - secondBit1 l - 1, secondBit1 l - topBit1 k - 1), k) := by
      rw [← hpair]; exact (Prod.swap_injective.comp two_pow_add_second_inj).extend_apply g4 0 _
    linarith [hsec_bd hl hk h5.1 h5.2.symm]
  · rw [abs_zero]; linarith

lemma hasSum_fin_prod_real {d : ℕ} (f : Fin d → ℕ × ℕ → ℝ) (s : Fin d → ℝ)
    (hf : ∀ i, HasSum (f i) (s i)) (hfn : ∀ i, Summable fun p ↦ ‖f i p‖) :
    HasSum (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ ∏ i : Fin d, f i (p.1 i, p.2 i))
      (∏ i : Fin d, s i) ∧
      Summable (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ ‖∏ i : Fin d, f i (p.1 i, p.2 i)‖) := by
  induction d with
  | zero =>
    have hsum : HasSum (fun _ : (Fin 0 → ℕ) × (Fin 0 → ℕ) ↦ (1 : ℝ)) 1 := by
      convert hasSum_fintype (fun _ : (Fin 0 → ℕ) × (Fin 0 → ℕ) ↦ (1 : ℝ)); simp
    exact ⟨by simpa only [Finset.univ_eq_empty, Finset.prod_empty] using hsum,
      (hasSum_fintype (fun _ : (Fin 0 → ℕ) × (Fin 0 → ℕ) ↦ (1 : ℝ))).summable.congr
        fun _ ↦ by simp⟩
  | succ d ih =>
    obtain ⟨ihSum, ihNorm⟩ := ih (fun i ↦ f i.succ) (fun i ↦ s i.succ)
      (fun i ↦ hf i.succ) (fun i ↦ hfn i.succ)
    let gtail : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun q ↦ ∏ i : Fin d, f i.succ (q.1 i, q.2 i)
    have hmulNorm : Summable fun q : (ℕ × ℕ) × ((Fin d → ℕ) × (Fin d → ℕ)) ↦
        ‖f 0 q.1 * gtail q.2‖ :=
      Summable.mul_norm (f := f 0) (g := gtail) (hfn 0) ihNorm
    have hmulSum : HasSum (fun q : (ℕ × ℕ) × ((Fin d → ℕ) × (Fin d → ℕ)) ↦
          f 0 q.1 * gtail q.2)
        (s 0 * ∏ i : Fin d, s i.succ) := by
      have htsum := tsum_mul_tsum_of_summable_norm (f := f 0) (g := gtail) (hfn 0) ihNorm
      rw [(hf 0).tsum_eq, ihSum.tsum_eq] at htsum
      rw [htsum]
      exact (Summable.of_norm hmulNorm).hasSum
    let e : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ) ≃
        (ℕ × ℕ) × ((Fin d → ℕ) × (Fin d → ℕ)) :=
      { toFun := fun p ↦ ((p.1 0, p.2 0), (fun i ↦ p.1 i.succ, fun i ↦ p.2 i.succ))
        invFun := fun q ↦ (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
        left_inv := fun p ↦ Prod.ext
          (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
          (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> rfl }
    have hcomp (p : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ)) :
        ∏ i : Fin (d + 1), f i (p.1 i, p.2 i) = f 0 (e p).1 * gtail (e p).2 :=
      Fin.prod_univ_succ fun i ↦ f i (p.1 i, p.2 i)
    refine ⟨?_, (e.summable_iff.mpr hmulNorm).congr fun p ↦ congrArg norm (hcomp p).symm⟩
    rw [Fin.prod_univ_succ]
    exact (e.hasSum_iff.mpr hmulSum).congr_fun fun p ↦ hcomp p

/-- Absolute summability of the multivariate coefficients $\sum_{\mathbf{k}, \mathbf{l}}
|\rho(\mathbf{k}, \mathbf{l})|$. -/
theorem summable_abs_rhoMulti (d : ℕ) :
    Summable (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ |rhoMulti p.1 p.2|) := by
  have h := (hasSum_fin_prod_real (d := d) (fun _ p ↦ |rho1D p.1 p.2|)
    (fun _ ↦ ∑' p : ℕ × ℕ, |rho1D p.1 p.2|)
    (fun _ ↦ summable_abs_rho1D.hasSum)
    (fun _ ↦ summable_abs_rho1D.congr fun p ↦ by rw [Real.norm_eq_abs, abs_abs])).2
  refine h.congr fun p ↦ ?_
  rw [rhoMulti_def, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
    Finset.abs_prod]

end Papers.arxiv_2212_05747
