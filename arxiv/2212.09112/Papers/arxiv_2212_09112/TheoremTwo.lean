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

public import Papers.arxiv_2212_09112.TheoremOne
public import Papers.arxiv_2212_09112.TrapezoidRecurrence

import Papers.arxiv_2212_09112.MainLemma

/-!
# Neretin's Complex Trapezoidal Selberg Integral (Theorem 2)

Proves Theorem 2 and the
base-case specialization Eq. of Yu. A. Neretin, *On the Dotsenko-Fateev
complex twin of the Selberg integral and its extensions* (`arXiv:2212.09112v1`):

1. **Specialization of $H_n^{m, 1}$ to Theorem 1**:
   - `neretinAuxOneParam` and `neretinAuxOneTheta` encode the `k = 1` parameter tuple of Section
     2.5 (`main.tex` lines 1170–1177).
   - `neretinAuxIntegrand_one_ae_eq_triangle` and `neretinAuxIntegral_one_eq_triangle` identify
     `neretinAuxIntegrand m n 1` almost everywhere on `NeretinTriangleSpace n` with
     `neretinTriangleIntegrand n`.
   - `neretinAuxIntegral_one_eq_Hnm1` and `neretinAuxIntegral_one_eq_rhs` establish Eq. via
     Theorem 1 (`neretinTriangleIntegral_eq`).
2. **Sufficient convergence and closed-form evaluation of Theorem 2**:
   - `integrable_neretinAuxIntegrand` and `integrable_neretinTrapezoidIntegrand` prove absolute
     Lebesgue integrability under `IsNeretinTrapezoidConv`.
   - `neretinTrapezoidIntegral_eq` cancels the nonzero $\Gamma^{\mathbb{C}}$ factors of Lemma
     `\label{l:H}` (`neretinAuxIntegral_one_eq_trapezoid` and `neretinAuxGammaProd_ne_zero`) to
     prove $J_n^m = \mathrm{neretinTrapezoidRHS}$, accompanied by
     `neretinAuxIntegral_eq`, `neretinTrapezoidRHS_ne_zero`, `neretinTrapezoidIntegral_ne_zero`,
     and the nonzero-spin witness `neretinTrapezoidIntegral_two_three_nonzeroSpin_witness`.

## Main declarations

- `Papers.arxiv_2212_09112.neretinAuxOneParam`,
  `Papers.arxiv_2212_09112.neretinAuxOneTheta`
- `Papers.arxiv_2212_09112.neretinAuxIntegrand_one_eq_triangle_of_ne`,
  `Papers.arxiv_2212_09112.neretinAuxIntegrand_one_ae_eq_triangle`,
  `Papers.arxiv_2212_09112.neretinAuxIntegral_one_eq_triangle`
- `Papers.arxiv_2212_09112.isNeretinTriangleConv_neretinAuxOne`,
  `Papers.arxiv_2212_09112.neretinAuxIntegral_one_eq_Hnm1`,
  `Papers.arxiv_2212_09112.neretinAuxIntegral_one_eq_rhs`
- `Papers.arxiv_2212_09112.integrable_neretinAuxIntegrand`,
  `Papers.arxiv_2212_09112.integrable_neretinTrapezoidIntegrand`,
  `Papers.arxiv_2212_09112.neretinTrapezoidIntegral_eq`,
  `Papers.arxiv_2212_09112.neretinAuxIntegral_eq`,
  `Papers.arxiv_2212_09112.neretinTrapezoidRHS_ne_zero`,
  `Papers.arxiv_2212_09112.neretinTrapezoidIntegral_ne_zero`,
  `Papers.arxiv_2212_09112.neretinTrapezoidIntegral_two_three_nonzeroSpin_witness`

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v1`: Theorem 2 and Section 2.5 (`\label{eq:Hnm1}` and Proof of
  Theorem 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Real

/-! ### Private combinatorics and measure helpers -/

private lemma ae_triangle_coords_ne_zero_ne_one (n : ℕ) :
    ∀ᵐ Z : NeretinTriangleSpace n,
      ∀ (j : Fin (n + 1 - 1)) (α : Fin (1 + j.1)), Z j α ≠ 0 ∧ Z j α ≠ 1 := by
  rw [ae_all_iff]; intro j
  have hqmp : QuasiMeasurePreserving (Function.eval j)
      (volume : Measure (NeretinTriangleSpace n)) (volume : Measure (Fin (1 + j.1) → ℂ)) := by
    rw [volume_pi]
    exact Measure.quasiMeasurePreserving_eval
      (fun i : Fin (n + 1 - 1) ↦ (volume : Measure (Fin (1 + i.1) → ℂ))) j
  exact (hqmp.ae (ae_injective_ne_zero_ne_one (1 + j.1))).mono fun Z hZ α ↦
    ⟨hZ.2.1 α, hZ.2.2 α⟩

private lemma prod_fin_split {a b c : ℕ} {R : Type*} [CommMonoid R] (h : a + b = c)
    (f : Fin c → R) :
    (∏ j : Fin c, f j) =
      (∏ r : Fin a, f ⟨r.1, by have := r.isLt; omega⟩) *
        ∏ s : Fin b, f ⟨a + s.1, by have := s.isLt; omega⟩ := by
  subst h
  rw [Fin.prod_univ_add]
  rfl

private lemma sum_fin_split {a b c : ℕ} {R : Type*} [AddCommMonoid R] (h : a + b = c)
    (f : Fin c → R) :
    (∑ j : Fin c, f j) =
      (∑ r : Fin a, f ⟨r.1, by have := r.isLt; omega⟩) +
        ∑ s : Fin b, f ⟨a + s.1, by have := s.isLt; omega⟩ := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

private lemma sum_Ico_one_id (m : ℕ) : ∑ k ∈ Finset.Ico 1 m, k = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_Ico_succ_top (by omega), ih]
      have h2 : 2 * ((k' + 1) * k' / 2 + (k' + 1)) = (k' + 2) * (k' + 1) := by
        have hmul := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k' + 1))
        simp only [Nat.add_sub_cancel] at hmul
        linarith
      exact Nat.eq_div_of_mul_eq_right two_ne_zero h2

private lemma sum_fin_one_add (m : ℕ) :
    ∑ r : Fin (m - 1), (1 + r.1) = m * (m - 1) / 2 := by
  have hbij : (∑ r : Fin (m - 1), (1 + r.1)) = ∑ k ∈ Finset.Ico 1 m, k :=
    Finset.sum_bij (fun r _ ↦ 1 + r.1)
      (fun r _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := r.isLt; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Ico] at hk; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Ico] at hk; dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, sum_Ico_one_id]

private lemma tri_num_ge {m n : ℕ} (hmn : m ≤ n) :
    m * (m - 1) / 2 ≤ n * (n + 1) / 2 := by
  have hle : m * (m - 1) ≤ n * (n + 1) :=
    Nat.mul_le_mul hmn (by omega)
  exact Nat.div_le_div_right hle

/-! ### 1. Specialization of $H_n^{m, 1}$ to Theorem 1 -/

/-- Unary parameter vector $(\sigma_m + (m - 1)\nu, \dots, \sigma_m + \nu, \sigma_m, \sigma_{m+1},
\dots, \sigma_n)$ reducing the auxiliary integral $H_n^{m, 1}$ to Theorem 1 (`main.tex` lines
1171–1173). -/
def neretinAuxOneParam {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent) (j : Fin n) : FieldExponent :=
  if j.1 < m - 1 then
    σ ⟨0, by omega⟩ + (m - 1 - j.1) • ν
  else
    σ ⟨j.1 - (m - 1), by have := j.isLt; omega⟩

/-- Unfolding identity for `neretinAuxOneParam`. -/
theorem neretinAuxOneParam_def {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent) (j : Fin n) :
    neretinAuxOneParam hm hmn σ ν j =
      if j.1 < m - 1 then
        σ ⟨0, by omega⟩ + (m - 1 - j.1) • ν
      else
        σ ⟨j.1 - (m - 1), by have := j.isLt; omega⟩ := by
  unfold neretinAuxOneParam; rfl

/-- Coupling parameter array $(\{\nu\}, \dots, \{\nu, \dots, \nu\}, \{\theta_{m\alpha}\}, \dots,
\{\theta_{(n-1)\alpha}\})$ reducing $H_n^{m, 1}$ to Theorem 1 (`main.tex` lines 1175–1177). -/
def neretinAuxOneTheta {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (j : Fin (n - 1)) (α : Fin (1 + j.1)) : FieldExponent :=
  if hj : j.1 < m - 1 then ν
  else θ ⟨j.1 - (m - 1), by have := j.isLt; omega⟩ (Fin.cast (by dsimp; omega) α)

/-- Unfolding identity for `neretinAuxOneTheta`. -/
theorem neretinAuxOneTheta_def {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (j : Fin (n - 1)) (α : Fin (1 + j.1)) :
    neretinAuxOneTheta hm hmn ν θ j α =
      if hj : j.1 < m - 1 then ν
      else θ ⟨j.1 - (m - 1), by have := j.isLt; omega⟩ (Fin.cast (by dsimp; omega) α) := by
  unfold neretinAuxOneTheta; rfl

private lemma neretinAuxOneParam_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent) {j : Fin n} (hj : j.1 < m - 1) :
    neretinAuxOneParam hm hmn σ ν j = σ ⟨0, by omega⟩ + (m - 1 - j.1) • ν := by
  rw [neretinAuxOneParam_def, ite_eq_left hj]

private lemma neretinAuxOneParam_ge {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent) {j : Fin n} (hj : m - 1 ≤ j.1) :
    neretinAuxOneParam hm hmn σ ν j = σ ⟨j.1 - (m - 1), by have := j.isLt; omega⟩ := by
  rw [neretinAuxOneParam_def, ite_eq_right (not_lt.mpr hj)]

private lemma neretinAuxOneParam_add {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent) (s : Fin (n + 1 - m)) :
    neretinAuxOneParam hm hmn σ ν ⟨m - 1 + s.1, by have := s.isLt; omega⟩ = σ s := by
  rw [neretinAuxOneParam_def, ite_eq_right (show ¬ m - 1 + s.1 < m - 1 by omega)]
  congr 1; ext; dsimp; omega

private lemma neretinAuxOneParam_sub_succ_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent) {j : Fin (n - 1)}
    (hj : j.1 < m - 1) :
    neretinAuxOneParam hm hmn σ ν ⟨j.1, by have := j.isLt; omega⟩ -
      neretinAuxOneParam hm hmn σ ν ⟨j.1 + 1, by have := j.isLt; omega⟩ = ν := by
  have hj_lt : j.1 < n - 1 := j.isLt
  rw [neretinAuxOneParam_lt hm hmn σ ν hj]
  by_cases hj1 : j.1 + 1 < m - 1
  · rw [neretinAuxOneParam_lt hm hmn σ ν (j := ⟨j.1 + 1, by omega⟩) hj1]
    dsimp only
    rw [show m - 1 - j.1 = (m - 1 - (j.1 + 1)) + 1 by omega, succ_nsmul]
    abel
  · rw [neretinAuxOneParam_ge hm hmn σ ν (j := ⟨j.1 + 1, by omega⟩) (by dsimp; omega)]
    have hidx : (⟨j.1 + 1 - (m - 1), by omega⟩ : Fin (n + 1 - m)) = ⟨0, by omega⟩ := by
      ext; dsimp; omega
    dsimp only
    rw [hidx, show m - 1 - j.1 = 1 by omega, one_smul]
    abel

private lemma neretinAuxOneTheta_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (ν : FieldExponent) (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    {j : Fin (n - 1)} (hj : j.1 < m - 1) (α : Fin (1 + j.1)) :
    neretinAuxOneTheta hm hmn ν θ j α = ν := by
  rw [neretinAuxOneTheta_def, dite_eq_left hj]

private lemma neretinAuxOneTheta_ge {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (ν : FieldExponent) (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (s : Fin (n - m)) (α : Fin (1 + (m - 1 + s.1))) :
    neretinAuxOneTheta hm hmn ν θ ⟨m - 1 + s.1, by have := s.isLt; omega⟩ α =
      θ s (Fin.cast (by omega) α) := by
  have hgen : ∀ (a b : Fin (n - m)) (hab : a = b) (x : Fin (m + a.1)),
      θ a x = θ b (Fin.cast (by rw [hab]) x) := by rintro a b rfl x; rfl
  rw [neretinAuxOneTheta_def, dite_eq_right (show ¬ m - 1 + s.1 < m - 1 by omega)]
  have hidx : (⟨m - 1 + s.1 - (m - 1), by have := s.isLt; omega⟩ : Fin (n - m)) = s := by
    ext; dsimp; omega
  dsimp only
  rw [hgen _ _ hidx]
  exact congrArg (θ s) (Fin.ext rfl)

/-- Pointwise equality between `neretinAuxIntegrand m n 1` and `neretinTriangleIntegrand n` away
from coordinate zeros and ones. -/
theorem neretinAuxIntegrand_one_eq_triangle_of_ne {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    {Z : NeretinTriangleSpace n}
    (hZ : ∀ (j : Fin (n + 1 - 1)) (α : Fin (1 + j.1)), Z j α ≠ 0 ∧ Z j α ≠ 1) :
    neretinAuxIntegrand m n 1 σ τ ν θ Z =
      neretinTriangleIntegrand n (neretinAuxOneParam hm hmn σ ν)
        (neretinAuxOneParam hm hmn τ ν) (neretinAuxOneTheta hm hmn ν θ) Z := by
  have hn : 1 ≤ n := le_trans hm hmn
  rw [neretinAuxIntegrand_def le_rfl hm hmn, neretinTriangleIntegrand_def hn]
  have hdiag : (∏ α : Fin (1 + 0), ∏ β ∈ Finset.univ.erase α,
      fieldPow (Z ⟨0, by omega⟩ β - Z ⟨0, by omega⟩ α) (ν - FieldExponent.half)) = 1 :=
    Finset.prod_eq_one fun α _ ↦ Finset.prod_eq_one fun β hβ ↦
      False.elim (Finset.ne_of_mem_erase hβ (Fin.ext (by have := α.isLt; have := β.isLt; omega)))
  have hunary :
      (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
        fieldPow (Z ⟨j.1, by have := j.isLt; omega⟩ α)
          (neretinAuxOneParam hm hmn σ ν ⟨j.1, by have := j.isLt; omega⟩ -
            neretinAuxOneParam hm hmn σ ν ⟨j.1 + 1, by have := j.isLt; omega⟩ -
            neretinAuxOneTheta hm hmn ν θ j α) *
        fieldPow (1 - Z ⟨j.1, by have := j.isLt; omega⟩ α)
          (neretinAuxOneParam hm hmn τ ν ⟨j.1, by have := j.isLt; omega⟩ -
            neretinAuxOneParam hm hmn τ ν ⟨j.1 + 1, by have := j.isLt; omega⟩ -
            neretinAuxOneTheta hm hmn ν θ j α)) =
      ∏ s : Fin (n - m), ∏ α : Fin (m + s.1),
        fieldPow (Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) α))
          (σ ⟨s.1, by have := s.isLt; omega⟩ - σ ⟨s.1 + 1, by have := s.isLt; omega⟩ - θ s α) *
        fieldPow (1 - Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) α))
          (τ ⟨s.1, by have := s.isLt; omega⟩ - τ ⟨s.1 + 1, by have := s.isLt; omega⟩ - θ s α) := by
    rw [prod_fin_split (show (m - 1) + (n - m) = n - 1 by omega)]
    have hleft : (∏ r : Fin (m - 1), ∏ α : Fin (1 + r.1),
        fieldPow (Z ⟨r.1, by have := r.isLt; omega⟩ α)
          (neretinAuxOneParam hm hmn σ ν ⟨r.1, by have := r.isLt; omega⟩ -
            neretinAuxOneParam hm hmn σ ν ⟨r.1 + 1, by have := r.isLt; omega⟩ -
            neretinAuxOneTheta hm hmn ν θ ⟨r.1, by have := r.isLt; omega⟩ α) *
        fieldPow (1 - Z ⟨r.1, by have := r.isLt; omega⟩ α)
          (neretinAuxOneParam hm hmn τ ν ⟨r.1, by have := r.isLt; omega⟩ -
            neretinAuxOneParam hm hmn τ ν ⟨r.1 + 1, by have := r.isLt; omega⟩ -
            neretinAuxOneTheta hm hmn ν θ ⟨r.1, by have := r.isLt; omega⟩ α)) = 1 := by
      refine Finset.prod_eq_one fun r _ ↦ Finset.prod_eq_one fun α _ ↦ ?_
      have hr : r.1 < m - 1 := r.isLt
      have hθr := neretinAuxOneTheta_lt hm hmn ν θ (j := ⟨r.1, by omega⟩) hr α
      have hσr : neretinAuxOneParam hm hmn σ ν ⟨r.1, by omega⟩ -
          neretinAuxOneParam hm hmn σ ν ⟨r.1 + 1, by omega⟩ -
          neretinAuxOneTheta hm hmn ν θ ⟨r.1, by omega⟩ α = 0 := by
        rw [neretinAuxOneParam_sub_succ_lt hm hmn σ ν (j := ⟨r.1, by omega⟩) hr, hθr, sub_self]
      have hτr : neretinAuxOneParam hm hmn τ ν ⟨r.1, by omega⟩ -
          neretinAuxOneParam hm hmn τ ν ⟨r.1 + 1, by omega⟩ -
          neretinAuxOneTheta hm hmn ν θ ⟨r.1, by omega⟩ α = 0 := by
        rw [neretinAuxOneParam_sub_succ_lt hm hmn τ ν (j := ⟨r.1, by omega⟩) hr, hθr, sub_self]
      obtain ⟨hz0, hz1⟩ := hZ ⟨r.1, by omega⟩ α
      rw [hσr, hτr, fieldPow_zero_right hz0,
        fieldPow_zero_right (sub_ne_zero.mpr hz1.symm), mul_one]
    rw [hleft, one_mul]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    dsimp only
    refine Finset.prod_bij (fun α _ ↦ Fin.cast (by omega) α) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun β _ ↦ ⟨Fin.cast (by omega) β, Finset.mem_univ _, by ext; rfl⟩)
      (fun α _ ↦ ?_)
    have hs_lt := s.isLt
    have hσ0 := neretinAuxOneParam_add hm hmn σ ν ⟨s.1, by omega⟩
    have hσ1 := neretinAuxOneParam_add hm hmn σ ν ⟨s.1 + 1, by omega⟩
    have hτ0 := neretinAuxOneParam_add hm hmn τ ν ⟨s.1, by omega⟩
    have hτ1 := neretinAuxOneParam_add hm hmn τ ν ⟨s.1 + 1, by omega⟩
    have hθs := neretinAuxOneTheta_ge hm hmn ν θ s α
    dsimp only at hσ0 hσ1 hτ0 hτ1 hθs ⊢
    have hidx1 : (⟨m - 1 + (s.1 + 1), by omega⟩ : Fin n) = ⟨m - 1 + s.1 + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx1] at hσ1 hτ1
    have hZeq : Z ⟨m - 1 + s.1, by omega⟩ α =
        Z ⟨m - 1 + s.1, by omega⟩
          (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) (Fin.cast (by omega) α)) :=
      congrArg (Z _) (Fin.ext rfl)
    rw [hσ0, hσ1, hτ0, hτ1, hθs, hZeq]
  have hbot :
      (∏ p : Fin (1 + (n - 1)),
        fieldPow (Z ⟨n - 1, by omega⟩ p)
          (neretinAuxOneParam hm hmn σ ν ⟨n - 1, by omega⟩ - FieldExponent.unit) *
        fieldPow (1 - Z ⟨n - 1, by omega⟩ p)
          (neretinAuxOneParam hm hmn τ ν ⟨n - 1, by omega⟩ - FieldExponent.unit)) =
      ∏ p : Fin (1 + (n - 1)),
        fieldPow (Z ⟨n - 1, by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨n - 1, by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit) := by
    have hσb := neretinAuxOneParam_add hm hmn σ ν ⟨n - m, by omega⟩
    have hτb := neretinAuxOneParam_add hm hmn τ ν ⟨n - m, by omega⟩
    have hidx : (⟨m - 1 + (n - m), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    dsimp only at hσb hτb
    rw [hidx] at hσb hτb
    rw [hσb, hτb]
  have hcoup :
      (∏ j : Fin (n - 1),
        (∏ α : Fin (1 + j.1), ∏ p : Fin (1 + (j.1 + 1)),
          fieldPow (Z ⟨j.1, by have := j.isLt; omega⟩ α -
            Z ⟨j.1 + 1, by have := j.isLt; omega⟩ p)
            (neretinAuxOneTheta hm hmn ν θ j α - FieldExponent.unit)) /
        (∏ α : Fin (1 + j.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨j.1, by have := j.isLt; omega⟩ α -
            Z ⟨j.1, by have := j.isLt; omega⟩ β)
            (neretinAuxOneTheta hm hmn ν θ j α - FieldExponent.unit))) =
      (∏ r : Fin (m - 1),
        (∏ α : Fin (1 + r.1), ∏ p : Fin (1 + (r.1 + 1)),
          fieldPow (Z ⟨r.1, by have := r.isLt; omega⟩ α -
            Z ⟨r.1 + 1, by have := r.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
        (∏ α : Fin (1 + r.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨r.1, by have := r.isLt; omega⟩ α -
            Z ⟨r.1, by have := r.isLt; omega⟩ β) (ν - FieldExponent.unit))) *
      (∏ s : Fin (n - m),
        (∏ α : Fin (m + s.1), ∏ p : Fin (1 + (m - 1 + s.1 + 1)),
          fieldPow (Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) α) -
            Z ⟨m - 1 + s.1 + 1, by have := s.isLt; omega⟩ p) (θ s α - FieldExponent.unit)) /
        (∏ α : Fin (m + s.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) α) -
            Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) β))
            (θ s α - FieldExponent.unit))) := by
    rw [prod_fin_split (show (m - 1) + (n - m) = n - 1 by omega)]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hθr : ∀ α : Fin (1 + r.1),
          neretinAuxOneTheta hm hmn ν θ ⟨r.1, by have := r.isLt; omega⟩ α = ν := fun α ↦
        neretinAuxOneTheta_lt hm hmn ν θ (j := ⟨r.1, by have := r.isLt; omega⟩) r.isLt α
      simp_rw [hθr]
    · refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hθs : ∀ α : Fin (1 + (m - 1 + s.1)),
          neretinAuxOneTheta hm hmn ν θ ⟨m - 1 + s.1, by have := s.isLt; omega⟩ α =
            θ s (Fin.cast (by omega) α) := fun α ↦ neretinAuxOneTheta_ge hm hmn ν θ s α
      simp_rw [hθs]
      let e : Fin (1 + (m - 1 + s.1)) ≃ Fin (m + s.1) := finCongr (by omega)
      congr 1
      · refine Finset.prod_bij (fun α _ ↦ e α) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun β _ ↦ ⟨e.symm β, Finset.mem_univ _, e.apply_symm_apply β⟩) (fun α _ ↦ ?_)
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hZa : Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩ α =
            Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) (e α)) :=
          congrArg (Z _) (Fin.ext rfl)
        rw [hZa]; rfl
      · refine Finset.prod_bij (fun α _ ↦ e α) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun β _ ↦ ⟨e.symm β, Finset.mem_univ _, e.apply_symm_apply β⟩) (fun α _ ↦ ?_)
        refine Finset.prod_bij (fun β _ ↦ e β)
          (fun β hβ ↦ Finset.mem_erase.mpr
            ⟨e.injective.ne (Finset.ne_of_mem_erase hβ), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun γ hγ ↦ ⟨e.symm γ, Finset.mem_erase.mpr
            ⟨e.symm.injective.ne (by simpa using Finset.ne_of_mem_erase hγ), Finset.mem_univ _⟩,
            e.apply_symm_apply γ⟩)
          (fun β _ ↦ ?_)
        have hZa : Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩ α =
            Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) (e α)) :=
          congrArg (Z _) (Fin.ext rfl)
        have hZb : Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩ β =
            Z ⟨m - 1 + s.1, by have := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = 1 + (m - 1 + s.1) by omega) (e β)) :=
          congrArg (Z _) (Fin.ext rfl)
        rw [hZa, hZb]; rfl
  rw [hdiag, mul_one, hunary, hbot, hcoup]
  ring

/-- Almost-everywhere identification of `neretinAuxIntegrand m n 1` with
`neretinTriangleIntegrand n` at the specialized parameters (`main.tex` lines 1167–1178). -/
theorem neretinAuxIntegrand_one_ae_eq_triangle {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinAuxIntegrand m n 1 σ τ ν θ =ᵐ[volume]
      neretinTriangleIntegrand n (neretinAuxOneParam hm hmn σ ν)
        (neretinAuxOneParam hm hmn τ ν) (neretinAuxOneTheta hm hmn ν θ) :=
  (ae_triangle_coords_ne_zero_ne_one n).mono fun _ hZ ↦
    neretinAuxIntegrand_one_eq_triangle_of_ne hm hmn σ τ ν θ hZ

/-- Integral identification $H_n^{m, 1} = \mathrm{neretinTriangleIntegral}$ (`main.tex` lines
1167–1178). -/
theorem neretinAuxIntegral_one_eq_triangle {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinAuxIntegral m n 1 σ τ ν θ =
      neretinTriangleIntegral n (neretinAuxOneParam hm hmn σ ν)
        (neretinAuxOneParam hm hmn τ ν) (neretinAuxOneTheta hm hmn ν θ) := by
  rw [neretinAuxIntegral_def, neretinTriangleIntegral_def]
  exact integral_congr_ae (neretinAuxIntegrand_one_ae_eq_triangle hm hmn σ τ ν θ)

private lemma sum_prev_neretinAuxOneTheta_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (ν : FieldExponent) (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) {j : Fin n}
    (hj : j.1 < m - 1) :
    (if h0 : j.1 = 0 then (0 : FieldExponent)
      else ∑ α : Fin (1 + (j.1 - 1)),
        neretinAuxOneTheta hm hmn ν θ ⟨j.1 - 1, by have := j.isLt; omega⟩ α) = j.1 • ν := by
  split_ifs with h0
  · rw [h0, zero_smul]
  · have hθ : ∀ α : Fin (1 + (j.1 - 1)),
        neretinAuxOneTheta hm hmn ν θ ⟨j.1 - 1, by have := j.isLt; omega⟩ α = ν := fun α ↦
      neretinAuxOneTheta_lt hm hmn ν θ (j := ⟨j.1 - 1, by have := j.isLt; omega⟩)
        (by dsimp; omega) α
    simp_rw [hθ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, show 1 + (j.1 - 1) = j.1 by omega]

private lemma sum_prev_neretinAuxOneTheta_ge {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (ν : FieldExponent) (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (s : Fin (n + 1 - m)) :
    (if h0 : m - 1 + s.1 = 0 then (0 : FieldExponent)
      else ∑ α : Fin (1 + (m - 1 + s.1 - 1)),
        neretinAuxOneTheta hm hmn ν θ ⟨m - 1 + s.1 - 1, by have := s.isLt; omega⟩ α) =
      if hs : s.1 = 0 then (m - 1) • ν
      else ∑ α : Fin (m + (s.1 - 1)), θ ⟨s.1 - 1, by have := s.isLt; omega⟩ α := by
  have hs_lt := s.isLt
  by_cases hs : s.1 = 0
  · rw [dite_eq_left hs]
    by_cases hm1 : m = 1
    · rw [dite_eq_left (by omega), hm1, Nat.sub_self, zero_smul]
    · rw [dite_eq_right (by omega)]
      have hθ : ∀ α : Fin (1 + (m - 1 + s.1 - 1)),
          neretinAuxOneTheta hm hmn ν θ ⟨m - 1 + s.1 - 1, by omega⟩ α = ν := fun α ↦
        neretinAuxOneTheta_lt hm hmn ν θ (j := ⟨m - 1 + s.1 - 1, by omega⟩) (by dsimp; omega) α
      simp_rw [hθ]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        show 1 + (m - 1 + s.1 - 1) = m - 1 by omega]
  · rw [dite_eq_right hs, dite_eq_right (by omega)]
    let s' : Fin (n - m) := ⟨s.1 - 1, by omega⟩
    have hθ : ∀ α : Fin (1 + (m - 1 + s.1 - 1)),
        neretinAuxOneTheta hm hmn ν θ ⟨m - 1 + s.1 - 1, by omega⟩ α =
          θ s' (Fin.cast (by dsimp [s']; omega) α) := fun α ↦ by
      have hge := neretinAuxOneTheta_ge hm hmn ν θ s'
        (Fin.cast (show 1 + (m - 1 + s.1 - 1) = 1 + (m - 1 + s'.1) by dsimp [s']; omega) α)
      have hidx : (⟨m - 1 + s'.1, by omega⟩ : Fin (n - 1)) =
          ⟨m - 1 + s.1 - 1, by omega⟩ := by ext; dsimp [s']; omega
      have hgen : ∀ (a b : Fin (n - 1)) (hab : a = b) (x : Fin (1 + a.1)),
          neretinAuxOneTheta hm hmn ν θ a x =
            neretinAuxOneTheta hm hmn ν θ b (Fin.cast (by rw [hab]) x) := by
        rintro a b rfl x; rfl
      rw [hgen _ _ hidx.symm]
      exact (congrArg (neretinAuxOneTheta hm hmn ν θ _) (Fin.ext rfl)).trans
        (hge.trans (congrArg (θ s') (Fin.ext rfl)))
    simp_rw [hθ]
    let e : Fin (1 + (m - 1 + s.1 - 1)) ≃ Fin (m + s'.1) := finCongr (by dsimp [s']; omega)
    exact Finset.sum_bij (fun α _ ↦ e α) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun β _ ↦ ⟨e.symm β, Finset.mem_univ _, e.apply_symm_apply β⟩)
      (fun α _ ↦ congrArg (θ s') (Fin.ext rfl))

/-- `IsNeretinTrapezoidConv m n σ τ ν θ` implies Theorem 1 convergence
`IsNeretinTriangleConv n` for the specialized `k = 1` parameters (`main.tex` lines 1240–1249). -/
theorem isNeretinTriangleConv_neretinAuxOne {m n : ℕ} {hm : 1 ≤ m} {hmn : m ≤ n}
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    IsNeretinTriangleConv n (neretinAuxOneParam hm hmn σ ν)
      (neretinAuxOneParam hm hmn τ ν) (neretinAuxOneTheta hm hmn ν θ) := by
  obtain ⟨⟨_, _, hσ, hτ, hθ, hrow⟩, hν0, _, htop⟩ := hconv
  have htop0 := htop (by omega)
  refine ⟨le_trans hm hmn, fun j ↦ ?_, fun j ↦ ?_, fun j α ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j.1 < m - 1
    · rw [neretinAuxOneParam_lt hm hmn σ ν hj, FieldExponent.floor_add,
        FieldExponent.floor_nsmul]
      linarith [hσ ⟨0, by omega⟩, mul_nonneg (Nat.cast_nonneg (m - 1 - j.1)) hν0.le]
    · rw [neretinAuxOneParam_ge hm hmn σ ν (not_lt.mp hj)]; exact hσ _
  · by_cases hj : j.1 < m - 1
    · rw [neretinAuxOneParam_lt hm hmn τ ν hj, FieldExponent.floor_add,
        FieldExponent.floor_nsmul]
      linarith [hτ ⟨0, by omega⟩, mul_nonneg (Nat.cast_nonneg (m - 1 - j.1)) hν0.le]
    · rw [neretinAuxOneParam_ge hm hmn τ ν (not_lt.mp hj)]; exact hτ _
  · rw [neretinAuxOneTheta_def]
    split_ifs with hj
    · exact hν0
    · exact hθ _ _
  · by_cases hj : j.1 < m - 1
    · rw [neretinAuxOneParam_lt hm hmn σ ν hj, neretinAuxOneParam_lt hm hmn τ ν hj,
        sum_prev_neretinAuxOneTheta_lt hm hmn ν θ hj]
      rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul] at htop0
      rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_add,
        FieldExponent.floor_add, FieldExponent.floor_nsmul, FieldExponent.floor_nsmul]
      have hcoef : (2 * ((m - 1 - j.1 : ℕ) : ℝ) + (j.1 : ℝ)) * ν.floor ≤
          ((2 * (m - 1) : ℕ) : ℝ) * ν.floor := by
        refine mul_le_mul_of_nonneg_right ?_ hν0.le
        have hnat : 2 * (m - 1 - j.1) + j.1 ≤ 2 * (m - 1) := by omega
        exact_mod_cast hnat
      linarith
    · let s : Fin (n + 1 - m) := ⟨j.1 - (m - 1), by have := j.isLt; omega⟩
      have hj_eq : j = ⟨m - 1 + s.1, by have := s.isLt; omega⟩ := by
        ext; dsimp [s]; omega
      rw [hj_eq, neretinAuxOneParam_add hm hmn σ ν s, neretinAuxOneParam_add hm hmn τ ν s]
      dsimp only
      rw [sum_prev_neretinAuxOneTheta_ge hm hmn ν θ s]
      by_cases hs0 : s.1 = 0
      · rw [dite_eq_left hs0]
        have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
        change (σ s + τ s + (m - 1) • ν).floor < 1
        rw [hs_eq]
        rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul] at htop0 ⊢
        have hcoef : ((m - 1 : ℕ) : ℝ) * ν.floor ≤ ((2 * (m - 1) : ℕ) : ℝ) * ν.floor :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show m - 1 ≤ 2 * (m - 1) by omega)) hν0.le
        linarith
      · rw [dite_eq_right hs0]
        have hrow_s := hrow ⟨s.1 - 1, by have := s.isLt; omega⟩
        have hs_eq : (⟨s.1 - 1 + 1, by have := s.isLt; omega⟩ : Fin (n + 1 - m)) = s := by
          ext; dsimp; omega
        simpa [hs_eq] using hrow_s

private lemma neretinTriangleRHS_neretinAuxOne_eq_Hnm1 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinTriangleRHS n (neretinAuxOneParam hm hmn σ ν)
      (neretinAuxOneParam hm hmn τ ν) (neretinAuxOneTheta hm hmn ν θ) =
      let sFirst : Fin (n + 1 - m) := ⟨0, by omega⟩
      (-1 : ℂ) ^ (((m * (m - 1) / 2 : ℕ) : ℤ) * ν.diff +
          ∑ j : Fin (n - m), ∑ α : Fin (m + j.1), (θ j α).diff) *
        (π : ℂ) ^ (n * (n + 1) / 2) *
        (∏ j ∈ Finset.Icc 1 n, (j.factorial : ℂ)) *
        (∏ j ∈ Finset.Ico 1 m,
          (gammaC (σ sFirst + (m - j) • ν) * gammaC (τ sFirst + (m - j) • ν)) /
            gammaC (σ sFirst + τ sFirst + (2 * m - j - 1) • ν)) *
        gammaC ν ^ (m * (m - 1) / 2) *
        (∏ j : Fin (n - m), ∏ α : Fin (m + j.1), gammaC (θ j α)) *
        (∏ j : Fin (n + 1 - m), gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
          if hj : j.1 = 0 then (m - 1) • ν
          else ∑ α : Fin (m + (j.1 - 1)), θ ⟨j.1 - 1, by have := j.isLt; omega⟩ α)) := by
  have hn : 1 ≤ n := le_trans hm hmn
  rw [neretinTriangleRHS_def hn]
  have hdiff :
      (∑ j : Fin (n - 1), ∑ α : Fin (1 + j.1),
        (neretinAuxOneTheta hm hmn ν θ j α).diff) =
        ((m * (m - 1) / 2 : ℕ) : ℤ) * ν.diff +
          ∑ s : Fin (n - m), ∑ α : Fin (m + s.1), (θ s α).diff := by
    rw [sum_fin_split (show (m - 1) + (n - m) = n - 1 by omega)]
    congr 1
    · have hl : (∑ r : Fin (m - 1), ∑ α : Fin (1 + r.1),
          (neretinAuxOneTheta hm hmn ν θ ⟨r.1, by have := r.isLt; omega⟩ α).diff) =
          ∑ r : Fin (m - 1), ((1 + r.1 : ℕ) : ℤ) * ν.diff := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hθr : ∀ α : Fin (1 + r.1),
            neretinAuxOneTheta hm hmn ν θ ⟨r.1, by have := r.isLt; omega⟩ α = ν := fun α ↦
          neretinAuxOneTheta_lt hm hmn ν θ (j := ⟨r.1, by have := r.isLt; omega⟩) r.isLt α
        simp_rw [hθr]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hl, ← Finset.sum_mul, ← Nat.cast_sum, sum_fin_one_add]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hθs : ∀ α : Fin (1 + (m - 1 + s.1)),
          neretinAuxOneTheta hm hmn ν θ ⟨m - 1 + s.1, by have := s.isLt; omega⟩ α =
            θ s (Fin.cast (by omega) α) := fun α ↦ neretinAuxOneTheta_ge hm hmn ν θ s α
      simp_rw [hθs]
      let e : Fin (1 + (m - 1 + s.1)) ≃ Fin (m + s.1) := finCongr (by omega)
      exact Finset.sum_bij (fun α _ ↦ e α) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun β _ ↦ ⟨e.symm β, Finset.mem_univ _, e.apply_symm_apply β⟩)
        (fun α _ ↦ congrArg FieldExponent.diff (congrArg (θ s) (Fin.ext rfl)))
  have hgam_theta :
      (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
        gammaC (neretinAuxOneTheta hm hmn ν θ j α)) =
        gammaC ν ^ (m * (m - 1) / 2) *
          ∏ s : Fin (n - m), ∏ α : Fin (m + s.1), gammaC (θ s α) := by
    rw [prod_fin_split (show (m - 1) + (n - m) = n - 1 by omega)]
    congr 1
    · have hl : (∏ r : Fin (m - 1), ∏ α : Fin (1 + r.1),
          gammaC (neretinAuxOneTheta hm hmn ν θ ⟨r.1, by have := r.isLt; omega⟩ α)) =
          ∏ r : Fin (m - 1), gammaC ν ^ (1 + r.1) := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hθr : ∀ α : Fin (1 + r.1),
            neretinAuxOneTheta hm hmn ν θ ⟨r.1, by have := r.isLt; omega⟩ α = ν := fun α ↦
          neretinAuxOneTheta_lt hm hmn ν θ (j := ⟨r.1, by have := r.isLt; omega⟩) r.isLt α
        simp_rw [hθr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hl, Finset.prod_pow_eq_pow_sum, sum_fin_one_add]
    · refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hθs : ∀ α : Fin (1 + (m - 1 + s.1)),
          neretinAuxOneTheta hm hmn ν θ ⟨m - 1 + s.1, by have := s.isLt; omega⟩ α =
            θ s (Fin.cast (by omega) α) := fun α ↦ neretinAuxOneTheta_ge hm hmn ν θ s α
      simp_rw [hθs]
      let e : Fin (1 + (m - 1 + s.1)) ≃ Fin (m + s.1) := finCongr (by omega)
      exact Finset.prod_bij (fun α _ ↦ e α) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun β _ ↦ ⟨e.symm β, Finset.mem_univ _, e.apply_symm_apply β⟩)
        (fun α _ ↦ congrArg gammaC (congrArg (θ s) (Fin.ext rfl)))
  have hgam_row :
      (∏ j : Fin n,
        gammaC (neretinAuxOneParam hm hmn σ ν j) * gammaC (neretinAuxOneParam hm hmn τ ν j) /
          gammaC (neretinAuxOneParam hm hmn σ ν j + neretinAuxOneParam hm hmn τ ν j +
            if hj : j.1 = 0 then 0
            else ∑ α : Fin (1 + (j.1 - 1)),
              neretinAuxOneTheta hm hmn ν θ ⟨j.1 - 1, by have := j.isLt; omega⟩ α)) =
      (∏ j ∈ Finset.Ico 1 m,
        (gammaC (σ ⟨0, by omega⟩ + (m - j) • ν) * gammaC (τ ⟨0, by omega⟩ + (m - j) • ν)) /
          gammaC (σ ⟨0, by omega⟩ + τ ⟨0, by omega⟩ + (2 * m - j - 1) • ν)) *
      (∏ s : Fin (n + 1 - m), gammaC (σ s) * gammaC (τ s) / gammaC (σ s + τ s +
        if hs : s.1 = 0 then (m - 1) • ν
        else ∑ α : Fin (m + (s.1 - 1)), θ ⟨s.1 - 1, by have := s.isLt; omega⟩ α)) := by
    rw [prod_fin_split (show (m - 1) + (n + 1 - m) = n by omega)]
    congr 1
    · refine Finset.prod_bij (fun r _ ↦ r.1 + 1)
        (fun r _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := r.isLt; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Ico] at hk; omega⟩, Finset.mem_univ _,
          by rw [Finset.mem_Ico] at hk; dsimp; omega⟩)
        (fun r _ ↦ ?_)
      have hr : (⟨r.1, by have := r.isLt; omega⟩ : Fin n).1 < m - 1 := r.isLt
      rw [neretinAuxOneParam_lt hm hmn σ ν hr, neretinAuxOneParam_lt hm hmn τ ν hr,
        sum_prev_neretinAuxOneTheta_lt hm hmn ν θ hr]
      dsimp only
      have hsub1 : m - 1 - r.1 = m - (r.1 + 1) := by omega
      have hsum : σ ⟨0, by omega⟩ + (m - 1 - r.1) • ν + (τ ⟨0, by omega⟩ + (m - 1 - r.1) • ν) +
          r.1 • ν = σ ⟨0, by omega⟩ + τ ⟨0, by omega⟩ + (2 * m - (r.1 + 1) - 1) • ν := by
        have hnat : (m - 1 - r.1) + (m - 1 - r.1) + r.1 = 2 * m - (r.1 + 1) - 1 := by
          have := r.isLt; omega
        rw [← hnat, add_nsmul, add_nsmul]; abel
      rw [hsum, hsub1]
    · refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [neretinAuxOneParam_add hm hmn σ ν s, neretinAuxOneParam_add hm hmn τ ν s]
      dsimp only
      rw [sum_prev_neretinAuxOneTheta_ge hm hmn ν θ s]
  rw [hdiff, hgam_theta, hgam_row]
  ring

/-- Equation (`\label{eq:Hnm1}`, `main.tex` lines 1181–1193): closed-form evaluation of the
base-case auxiliary integral $H_n^{m, 1}$ on `IsNeretinTrapezoidConv`. -/
theorem neretinAuxIntegral_one_eq_Hnm1 {m n : ℕ} {σ τ : Fin (n + 1 - m) → FieldExponent}
    {ν : FieldExponent} {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    neretinAuxIntegral m n 1 σ τ ν θ =
      let sFirst : Fin (n + 1 - m) := ⟨0, by have := hconv.1.1; have := hconv.1.2.1; omega⟩
      (-1 : ℂ) ^ (((m * (m - 1) / 2 : ℕ) : ℤ) * ν.diff +
          ∑ j : Fin (n - m), ∑ α : Fin (m + j.1), (θ j α).diff) *
        (π : ℂ) ^ (n * (n + 1) / 2) *
        (∏ j ∈ Finset.Icc 1 n, (j.factorial : ℂ)) *
        (∏ j ∈ Finset.Ico 1 m,
          (gammaC (σ sFirst + (m - j) • ν) * gammaC (τ sFirst + (m - j) • ν)) /
            gammaC (σ sFirst + τ sFirst + (2 * m - j - 1) • ν)) *
        gammaC ν ^ (m * (m - 1) / 2) *
        (∏ j : Fin (n - m), ∏ α : Fin (m + j.1), gammaC (θ j α)) *
        (∏ j : Fin (n + 1 - m), gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
          if hj : j.1 = 0 then (m - 1) • ν
          else ∑ α : Fin (m + (j.1 - 1)), θ ⟨j.1 - 1, by have := j.isLt; omega⟩ α)) := by
  have hm : 1 ≤ m := hconv.1.1
  have hmn : m ≤ n := hconv.1.2.1
  rw [neretinAuxIntegral_one_eq_triangle hm hmn,
    neretinTriangleIntegral_eq (isNeretinTriangleConv_neretinAuxOne hconv),
    neretinTriangleRHS_neretinAuxOne_eq_Hnm1 hm hmn]

/-- On `IsNeretinTrapezoidConv`, `neretinAuxIntegral m n 1` equals `neretinAuxRHS m n 1`. -/
theorem neretinAuxIntegral_one_eq_rhs {m n : ℕ} {σ τ : Fin (n + 1 - m) → FieldExponent}
    {ν : FieldExponent} {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    neretinAuxIntegral m n 1 σ τ ν θ = neretinAuxRHS m n 1 σ τ ν θ := by
  have hm : 1 ≤ m := hconv.1.1
  have hmn : m ≤ n := hconv.1.2.1
  have hν0 : 0 < ν.floor := hconv.2.1
  have hνm : (m • ν).floor < 1 := hconv.2.2.1
  rw [neretinAuxIntegral_one_eq_Hnm1 hconv, neretinAuxRHS_def le_rfl hm hmn,
    neretinTrapezoidRHS_def hm hmn]
  have hpi : (π : ℂ) ^ (n * (n + 1) / 2 - m * (m - 1) / 2) *
      (∏ j ∈ Finset.Ico 1 m, (π : ℂ) ^ j) = (π : ℂ) ^ (n * (n + 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_Ico_one_id, ← pow_add,
      Nat.sub_add_cancel (tri_num_ge hmn)]
  have hfac : (∏ j ∈ Finset.Icc m n, (j.factorial : ℂ)) *
      (∏ j ∈ Finset.Ico 1 m, (j.factorial : ℂ)) = ∏ j ∈ Finset.Icc 1 n, (j.factorial : ℂ) := by
    rw [mul_comm]
    have hdisj : Disjoint (Finset.Ico 1 m) (Finset.Icc m n) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Ico] at hx1; rw [Finset.mem_Icc] at hx2; omega
    have hunion : Finset.Ico 1 m ∪ Finset.Icc m n = Finset.Icc 1 n := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← Finset.prod_union hdisj, hunion]
  have hgam_prod :
      (∏ j ∈ Finset.Ico 1 m,
        (gammaC (σ ⟨0, by omega⟩ + (m - j) • ν) * gammaC (τ ⟨0, by omega⟩ + (m - j) • ν) *
            gammaC ((j + 1) • ν)) /
          (gammaC (σ ⟨0, by omega⟩ + τ ⟨0, by omega⟩ + (2 * m - j - 1) • ν) * gammaC ν)) *
      (∏ j ∈ Finset.Ico 1 m, gammaC ν ^ (j + 1) / gammaC ((j + 1) • ν)) =
      (∏ j ∈ Finset.Ico 1 m,
        (gammaC (σ ⟨0, by omega⟩ + (m - j) • ν) * gammaC (τ ⟨0, by omega⟩ + (m - j) • ν)) /
          gammaC (σ ⟨0, by omega⟩ + τ ⟨0, by omega⟩ + (2 * m - j - 1) • ν)) *
      gammaC ν ^ (m * (m - 1) / 2) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ j ∈ Finset.Ico 1 m,
        ((gammaC (σ ⟨0, by omega⟩ + (m - j) • ν) * gammaC (τ ⟨0, by omega⟩ + (m - j) • ν) *
            gammaC ((j + 1) • ν)) /
          (gammaC (σ ⟨0, by omega⟩ + τ ⟨0, by omega⟩ + (2 * m - j - 1) • ν) * gammaC ν)) *
        (gammaC ν ^ (j + 1) / gammaC ((j + 1) • ν)) =
        ((gammaC (σ ⟨0, by omega⟩ + (m - j) • ν) * gammaC (τ ⟨0, by omega⟩ + (m - j) • ν)) /
          gammaC (σ ⟨0, by omega⟩ + τ ⟨0, by omega⟩ + (2 * m - j - 1) • ν)) *
        gammaC ν ^ j := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hνj1 : ((j + 1) • ν).floor < 1 := by
        rw [FieldExponent.floor_nsmul] at hνm ⊢
        linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2 : ((j + 1 : ℕ) : ℝ) ≤ m)
          hν0.le]
      have hν1 : ν.floor < 1 := by
        rw [FieldExponent.floor_nsmul, Nat.cast_succ] at hνj1
        linarith [le_mul_of_one_le_left hν0.le (by linarith [Nat.cast_nonneg (α := ℝ) j] :
          (1 : ℝ) ≤ (j : ℝ) + 1)]
      have hνj0 : 0 < ((j + 1) • ν).floor := by rw [FieldExponent.floor_nsmul]; positivity
      have hgν : gammaC ν ≠ 0 := gammaC_ne_zero_of_floor_mem_Ioo hν0 hν1
      have hgνj : gammaC ((j + 1) • ν) ≠ 0 := gammaC_ne_zero_of_floor_mem_Ioo hνj0 hνj1
      rw [pow_succ]
      field_simp [hgν, hgνj]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      sum_Ico_one_id]
  have hsplit_aux :
      (∏ j ∈ Finset.Ico 1 m,
        (π : ℂ) ^ j * (j.factorial : ℂ) * (gammaC ν ^ (j + 1) / gammaC ((j + 1) • ν))) =
      (∏ j ∈ Finset.Ico 1 m, (π : ℂ) ^ j) *
        (∏ j ∈ Finset.Ico 1 m, (j.factorial : ℂ)) *
        (∏ j ∈ Finset.Ico 1 m, gammaC ν ^ (j + 1) / gammaC ((j + 1) • ν)) := by
    simp_rw [Finset.prod_mul_distrib]
  rw [hsplit_aux]
  calc _ = (-1 : ℂ) ^ (((m * (m - 1) / 2 : ℕ) : ℤ) * ν.diff +
          ∑ j : Fin (n - m), ∑ α : Fin (m + j.1), (θ j α).diff) *
        ((π : ℂ) ^ (n * (n + 1) / 2)) *
        (∏ j ∈ Finset.Icc 1 n, (j.factorial : ℂ)) *
        ((∏ j ∈ Finset.Ico 1 m,
          (gammaC (σ ⟨0, by omega⟩ + (m - j) • ν) * gammaC (τ ⟨0, by omega⟩ + (m - j) • ν)) /
            gammaC (σ ⟨0, by omega⟩ + τ ⟨0, by omega⟩ + (2 * m - j - 1) • ν)) *
          gammaC ν ^ (m * (m - 1) / 2)) *
        (∏ j : Fin (n - m), ∏ α : Fin (m + j.1), gammaC (θ j α)) *
        (∏ j : Fin (n + 1 - m), gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
          if hj : j.1 = 0 then (m - 1) • ν
          else ∑ α : Fin (m + (j.1 - 1)), θ ⟨j.1 - 1, by have := j.isLt; omega⟩ α)) := by ring
    _ = _ := by rw [← hpi, ← hfac, ← hgam_prod]; ring

/-! ### 2. Sufficient convergence and Theorem 2 -/

/-- Absolute Lebesgue integrability of `neretinAuxIntegrand m n k` (`1 ≤ k ≤ m`) under
`IsNeretinTrapezoidConv`. -/
theorem integrable_neretinAuxIntegrand {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    Integrable (neretinAuxIntegrand m n k σ τ ν θ) volume := by
  have hm : 1 ≤ m := hconv.1.1
  have hmn : m ≤ n := hconv.1.2.1
  have hint1 : Integrable (neretinAuxIntegrand m n 1 σ τ ν θ) volume :=
    (integrable_neretinTriangleIntegrand (isNeretinTriangleConv_neretinAuxOne hconv)).congr
      (neretinAuxIntegrand_one_ae_eq_triangle hm hmn σ τ ν θ).symm
  exact integrable_neretinAuxIntegrand_of_aux_one hk hkm hmn hconv.2.1 hconv.2.2.1 hint1

/-- Sufficiency part of Theorem 2 (`\label{th:2}`, `main.tex` lines 604–613):
`IsNeretinTrapezoidConv m n σ τ ν θ` guarantees absolute Lebesgue integrability of
`neretinTrapezoidIntegrand m n σ τ ν θ` on `NeretinTrapezoidSpace m n`. -/
theorem integrable_neretinTrapezoidIntegrand {m n : ℕ}
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    Integrable (neretinTrapezoidIntegrand m n σ τ ν θ) volume := by
  rw [← funext (neretinAuxIntegrand_self m n σ τ ν θ)]
  exact integrable_neretinAuxIntegrand hconv.1.1 le_rfl hconv

/-- Neretin's Theorem 2: on the convergence domain
`IsNeretinTrapezoidConv m n σ τ ν θ`, the complex trapezoidal Selberg integral $J_n^m$
(`neretinTrapezoidIntegral`) evaluates to `neretinTrapezoidRHS`. -/
theorem neretinTrapezoidIntegral_eq {m n : ℕ}
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    neretinTrapezoidIntegral m n σ τ ν θ = neretinTrapezoidRHS m n σ τ ν θ := by
  have hm : 1 ≤ m := hconv.1.1
  have hmn : m ≤ n := hconv.1.2.1
  have hν0 : 0 < ν.floor := hconv.2.1
  have hνm : (m • ν).floor < 1 := hconv.2.2.1
  have hint1 : Integrable (neretinAuxIntegrand m n 1 σ τ ν θ) volume :=
    integrable_neretinAuxIntegrand le_rfl hm hconv
  have heq := neretinAuxIntegral_one_eq_rhs hconv
  rw [neretinAuxIntegral_one_eq_trapezoid hm hmn hν0 hνm hint1,
    neretinAuxRHS_def le_rfl hm hmn] at heq
  exact mul_right_cancel₀ (neretinAuxGammaProd_ne_zero hν0 hνm) heq

/-- Closed-form evaluation of all auxiliary integrals $H_n^{m, k}$ (`1 ≤ k ≤ m`) on
`IsNeretinTrapezoidConv`. -/
theorem neretinAuxIntegral_eq {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    neretinAuxIntegral m n k σ τ ν θ = neretinAuxRHS m n k σ τ ν θ := by
  have hmn : m ≤ n := hconv.1.2.1
  have hν0 : 0 < ν.floor := hconv.2.1
  have hνm : (m • ν).floor < 1 := hconv.2.2.1
  have hgen : ∀ d r : ℕ, 1 ≤ r → r ≤ m → m - r = d →
      neretinAuxIntegral m n r σ τ ν θ = neretinAuxRHS m n r σ τ ν θ := by
    intro d; induction d with
    | zero =>
      intro r _ hrm hsub; obtain rfl : r = m := by omega
      rw [neretinAuxIntegral_self, neretinAuxRHS_self hconv.1.1 hmn,
        neretinTrapezoidIntegral_eq hconv]
    | succ d ih =>
      intro r hr hrm hsub; have hlt : r < m := by omega
      have hdual : IsNeretinDualLemmaConv r ν := ⟨hν0, by
        rw [FieldExponent.floor_nsmul] at hνm ⊢
        linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : ((r + 1 : ℕ) : ℝ) ≤ m)
          hν0.le]⟩
      rw [neretinAuxIntegral_step hr hlt hmn hdual (integrable_neretinAuxIntegrand hr hrm hconv),
        neretinAuxRHS_step hr hlt hmn, ih (r + 1) (by omega) hlt (by omega)]
  exact hgen (m - k) k hk hkm rfl

/-- On `IsNeretinTrapezoidConv m n σ τ ν θ`, `neretinTrapezoidRHS m n σ τ ν θ ≠ 0`. -/
theorem neretinTrapezoidRHS_ne_zero {m n : ℕ}
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    neretinTrapezoidRHS m n σ τ ν θ ≠ 0 := by
  have hm : 1 ≤ m := hconv.1.1
  have hmn : m ≤ n := hconv.1.2.1
  have haux_ne : neretinAuxRHS m n 1 σ τ ν θ ≠ 0 := by
    rw [← neretinAuxIntegral_one_eq_rhs hconv, neretinAuxIntegral_one_eq_triangle hm hmn]
    exact neretinTriangleIntegral_ne_zero (isNeretinTriangleConv_neretinAuxOne hconv)
  rw [neretinAuxRHS_def le_rfl hm hmn] at haux_ne
  exact left_ne_zero_of_mul haux_ne

/-- On `IsNeretinTrapezoidConv m n σ τ ν θ`, `neretinTrapezoidIntegral m n σ τ ν θ ≠ 0`. -/
theorem neretinTrapezoidIntegral_ne_zero {m n : ℕ}
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv m n σ τ ν θ) :
    neretinTrapezoidIntegral m n σ τ ν θ ≠ 0 := by
  rw [neretinTrapezoidIntegral_eq hconv]
  exact neretinTrapezoidRHS_ne_zero hconv

/-- Concrete nonzero-spin evaluation witness for Theorem 2 at `m = 2`, `n = 3`
($\mathcal{C}_3^2 = \mathbb{C}^2 \times \mathbb{C}^3$) with all spin parameters equal to
`⟨5 / 8, 1⟩` (`diff = 1`). -/
theorem neretinTrapezoidIntegral_two_three_nonzeroSpin_witness :
    let σ : Fin (3 + 1 - 2) → FieldExponent := fun _ ↦ ⟨5 / 8, 1⟩
    let τ : Fin (3 + 1 - 2) → FieldExponent := fun _ ↦ ⟨5 / 8, 1⟩
    let ν : FieldExponent := ⟨5 / 8, 1⟩
    let θ : (j : Fin (3 - 2)) → Fin (2 + j.1) → FieldExponent := fun _ _ ↦ ⟨5 / 8, 1⟩
    Integrable (neretinTrapezoidIntegrand 2 3 σ τ ν θ) volume ∧
      neretinTrapezoidIntegral 2 3 σ τ ν θ = neretinTrapezoidRHS 2 3 σ τ ν θ ∧
      neretinTrapezoidIntegral 2 3 σ τ ν θ ≠ 0 :=
  ⟨integrable_neretinTrapezoidIntegrand isNeretinTrapezoidConv_nonzeroSpin_witness,
    neretinTrapezoidIntegral_eq isNeretinTrapezoidConv_nonzeroSpin_witness,
    neretinTrapezoidIntegral_ne_zero isNeretinTrapezoidConv_nonzeroSpin_witness⟩

end Papers.arxiv_2212_09112
