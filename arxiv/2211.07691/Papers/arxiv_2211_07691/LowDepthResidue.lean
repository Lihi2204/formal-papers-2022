module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.LowDepthDecomp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Low-Depth High Residue and Measure-to-Size Lower Bounds

Formalization of Sections 4.2–4.3 (`sec_low_depth_lb.tex:92-226`) and Appendices C.1–C.2
(`app_low_depth_lb.tex:1-58`) of `arXiv:2211.07691`:

- `lowDepthAlpha`, `lowDepthTau`, `lowDepthK`, and `low_depth_entropy_sub` (Claim 4.3,
  `clm:entropy-sub`).
- `low_depth_formula_high_residue` (Lemma 4.2, `lem:low-k-gamma`).
- `high_residue_sp_size_lb` (Lemma 4.4, `lem:sp-final-lb`) and
  `high_residue_app_size_lb` (Lemma 4.5, `lem:app-final-lb` / `lem:ckt_APP`).
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

/-! ### Alternating-series bounds, Claim 4.3, and Lemma 4.2 (High residue) -/

section HighResidue

/-- Leibniz two-sided alternating-series bound for a nonnegative antitone sequence `a`:
`0 ≤ (-1)^m * ∑ ν ∈ Ico m n, (-1)^ν * a ν ≤ a m`. -/
theorem alternating_sum_Ico_bounds {a : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hanti : Antitone a) :
    ∀ (m n : ℕ),
      0 ≤ (-1 : ℝ) ^ m * ∑ ν ∈ Finset.Ico m n, (-1 : ℝ) ^ ν * a ν ∧
      (-1 : ℝ) ^ m * ∑ ν ∈ Finset.Ico m n, (-1 : ℝ) ^ ν * a ν ≤ a m := by
  intro m n
  suffices h : ∀ len m n, n - m = len →
      0 ≤ (-1 : ℝ) ^ m * ∑ ν ∈ Finset.Ico m n, (-1 : ℝ) ^ ν * a ν ∧
      (-1 : ℝ) ^ m * ∑ ν ∈ Finset.Ico m n, (-1 : ℝ) ^ ν * a ν ≤ a m from
    h (n - m) m n rfl
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro m n hlen
    by_cases hnm : n ≤ m
    · simp [Finset.Ico_eq_empty_of_le hnm, ha0 m]
    · by_cases h1 : n = m + 1
      · subst h1
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton, ← mul_assoc, ← pow_add,
          show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow, one_mul]
        exact ⟨ha0 m, le_rfl⟩
      · have h2 : m + 2 ≤ n := by omega
        have hsplit : Finset.Ico m n = insert m (insert (m + 1) (Finset.Ico (m + 2) n)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hm_not : m ∉ insert (m + 1) (Finset.Ico (m + 2) n) := by simp
        have hm1_not : m + 1 ∉ Finset.Ico (m + 2) n := by simp
        rw [hsplit, Finset.sum_insert hm_not, Finset.sum_insert hm1_not]
        have htail := ih (n - (m + 2)) (by omega) (m + 2) n rfl
        have hsign0 : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * a m) = a m := by
          rw [← mul_assoc, ← pow_add, show m + m = 2 * m by omega, pow_mul, neg_one_sq,
            one_pow, one_mul]
        have hsign1 : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m + 1) * a (m + 1)) = -a (m + 1) := by
          rw [← mul_assoc, ← pow_add, show m + (m + 1) = 2 * m + 1 by omega, pow_succ, pow_mul,
            neg_one_sq, one_pow, one_mul, neg_one_mul]
        have hsign2 : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m + 2) := by
          rw [pow_add, neg_one_sq, mul_one]
        have hexpand : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * a m + ((-1 : ℝ) ^ (m + 1) * a (m + 1) +
            ∑ ν ∈ Finset.Ico (m + 2) n, (-1 : ℝ) ^ ν * a ν)) =
            a m - a (m + 1) +
              (-1 : ℝ) ^ (m + 2) * ∑ ν ∈ Finset.Ico (m + 2) n, (-1 : ℝ) ^ ν * a ν := by
          rw [mul_add, mul_add, hsign0, hsign1, ← hsign2]
          ring
        rw [hexpand]
        have hle1 : a (m + 1) ≤ a m := hanti (Nat.le_succ m)
        have hle2 : a (m + 2) ≤ a (m + 1) := hanti (Nat.le_succ (m + 1))
        exact ⟨by linarith [htail.1], by linarith [htail.2]⟩

theorem abs_alternating_sum_Ico_le {a : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hanti : Antitone a)
    (m n : ℕ) :
    |∑ ν ∈ Finset.Ico m n, (-1 : ℝ) ^ ν * a ν| ≤ a m := by
  have h := alternating_sum_Ico_bounds ha0 hanti m n
  have habs : |(-1 : ℝ) ^ m * ∑ ν ∈ Finset.Ico m n, (-1 : ℝ) ^ ν * a ν| =
      |∑ ν ∈ Finset.Ico m n, (-1 : ℝ) ^ ν * a ν| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg h.1]
  exact h.2

/-- Parameter `τ = ⌊d^{2^{1 - Δ}}⌋` of Lemma 4.2 (`sec_low_depth_lb.tex:99`). -/
noncomputable def lowDepthTau (d Δ : ℕ) : ℕ :=
  ⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋.toNat

/-- Parameter `α = ∑_{ν = 0}^{Δ - 1} (-1)^ν / τ^{2^ν - 1}` of Lemma 4.2
(`sec_low_depth_lb.tex:99`). -/
noncomputable def lowDepthAlpha (τ Δ : ℕ) : ℝ :=
  ∑ ν ∈ Finset.range Δ, (-1 : ℝ) ^ ν / (τ : ℝ) ^ (2 ^ ν - 1)

/-- Derivative order `k = ⌊α d / (1 + α)⌋` of Lemma 4.2 (`sec_low_depth_lb.tex:99`). -/
noncomputable def lowDepthK (d Δ : ℕ) : ℕ :=
  let α := lowDepthAlpha (lowDepthTau d Δ) Δ
  ⌊α * (d : ℝ) / (1 + α)⌋.toNat

theorem lowDepthTau_le (d Δ : ℕ) :
    (lowDepthTau d Δ : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) := by
  unfold lowDepthTau
  have hfl : 0 ≤ ⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋ := Int.floor_nonneg.mpr (by positivity)
  have hcast : ((⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋.toNat : ℕ) : ℝ) =
      (⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl
  rw [hcast]
  exact Int.floor_le _

private theorem inv_pow_two_sub_one_antitone {τ : ℕ} (hτ : 1 ≤ τ) :
    Antitone (fun ν : ℕ => ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹) := by
  intro i j hij
  have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hexp : 2 ^ i - 1 ≤ 2 ^ j - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hij) 1
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hτ1 hexp)

/-- For `Δ ≥ 2` and `2 ≤ τ`, `lowDepthAlpha τ Δ ≤ 1 - 1 / (2 * τ)`. -/
theorem lowDepthAlpha_le_one_sub_half_inv {τ Δ : ℕ} (hτ : 2 ≤ τ) (hΔ : 2 ≤ Δ) :
    lowDepthAlpha τ Δ ≤ 1 - 1 / (2 * (τ : ℝ)) := by
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast (show 0 < τ by omega)
  have hτ2 : (2 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hanti := inv_pow_two_sub_one_antitone (by omega : 1 ≤ τ)
  have ha0 : ∀ ν, 0 ≤ ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ := fun _ => by positivity
  have hsplit : Finset.range Δ = insert 0 (insert 1 (Finset.Ico 2 Δ)) := by
    ext ν; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 Δ) := by simp
  have h1_not : (1 : ℕ) ∉ Finset.Ico 2 Δ := by simp
  have hα : lowDepthAlpha τ Δ =
      1 - 1 / (τ : ℝ) + ∑ ν ∈ Finset.Ico 2 Δ, (-1 : ℝ) ^ ν * ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ := by
    rw [lowDepthAlpha, hsplit, Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    have hsum_eq : ∑ ν ∈ Finset.Ico 2 Δ, (-1 : ℝ) ^ ν / (τ : ℝ) ^ (2 ^ ν - 1) =
        ∑ ν ∈ Finset.Ico 2 Δ, (-1 : ℝ) ^ ν * ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ :=
      Finset.sum_congr rfl fun ν _ => div_eq_mul_inv _ _
    rw [hsum_eq]; norm_num; ring
  have htail := alternating_sum_Ico_bounds ha0 hanti 2 Δ
  have htail_ub : ∑ ν ∈ Finset.Ico 2 Δ, (-1 : ℝ) ^ ν * ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ ≤
      ((τ : ℝ) ^ (3 : ℕ))⁻¹ := by simpa using htail.2
  have hτ3 : ((τ : ℝ) ^ (3 : ℕ))⁻¹ ≤ 1 / (2 * (τ : ℝ)) := by
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have hτsq : (4 : ℝ) ≤ (τ : ℝ) ^ 2 := by nlinarith
    have : (τ : ℝ) ^ 3 = (τ : ℝ) ^ 2 * (τ : ℝ) := by ring
    nlinarith
  have hhalf : (1 : ℝ) / (τ : ℝ) = 2 * (1 / (2 * (τ : ℝ))) := by field_simp [hτ_pos.ne']
  linarith

theorem lowDepthK_le {d Δ : ℕ} (hτ : 1 ≤ lowDepthTau d Δ) :
    (lowDepthK d Δ : ℝ) ≤
      lowDepthAlpha (lowDepthTau d Δ) Δ * (d : ℝ) /
        (1 + lowDepthAlpha (lowDepthTau d Δ) Δ) := by
  unfold lowDepthK
  set α := lowDepthAlpha (lowDepthTau d Δ) Δ
  have hα_nn : 0 ≤ α := by
    have hanti := inv_pow_two_sub_one_antitone hτ
    have ha0 : ∀ ν, 0 ≤ (((lowDepthTau d Δ : ℕ) : ℝ) ^ (2 ^ ν - 1))⁻¹ := fun _ => by positivity
    have hα_eq : α = ∑ ν ∈ Finset.Ico 0 Δ,
        (-1 : ℝ) ^ ν * (((lowDepthTau d Δ : ℕ) : ℝ) ^ (2 ^ ν - 1))⁻¹ := by
      dsimp only [α, lowDepthAlpha]
      rw [Nat.Ico_zero_eq_range]
      exact Finset.sum_congr rfl fun ν _ => div_eq_mul_inv _ _
    rw [hα_eq]
    simpa using (alternating_sum_Ico_bounds ha0 hanti 0 Δ).1
  have hfl : 0 ≤ ⌊α * (d : ℝ) / (1 + α)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hcast : ((⌊α * (d : ℝ) / (1 + α)⌋.toNat : ℕ) : ℝ) = (⌊α * (d : ℝ) / (1 + α)⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl
  dsimp only
  rw [hcast]
  exact Int.floor_le _

/-- Range bounds for `lowDepthAlpha τ Δ`: `1 - 1/τ ≤ α ≤ 1` when `Δ ≥ 1, τ ≥ 1`, and
`α ≤ 1 - 1/τ + 1/τ^3` when `Δ ≥ 2`. -/
theorem lowDepthAlpha_bounds {τ Δ : ℕ} (hτ : 1 ≤ τ) (hΔ : 1 ≤ Δ) :
    1 - 1 / (τ : ℝ) ≤ lowDepthAlpha τ Δ ∧ lowDepthAlpha τ Δ ≤ 1 := by
  have hanti := inv_pow_two_sub_one_antitone hτ
  have ha0 : ∀ ν, 0 ≤ ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ := fun _ => by positivity
  have hα_eq : lowDepthAlpha τ Δ =
      ∑ ν ∈ Finset.Ico 0 Δ, (-1 : ℝ) ^ ν * ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ := by
    simp only [lowDepthAlpha, Nat.Ico_zero_eq_range, div_eq_mul_inv]
  rw [hα_eq]
  have h0 := alternating_sum_Ico_bounds ha0 hanti 0 Δ
  simp only [pow_zero, one_mul, Nat.sub_self, inv_one] at h0
  refine ⟨?_, h0.2⟩
  rcases eq_or_lt_of_le hΔ with rfl | hΔ2
  · simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.sub_self, inv_one, one_mul]
    have : (0 : ℝ) ≤ 1 / (τ : ℝ) := by positivity
    linarith
  · have hsplit : Finset.Ico 0 Δ = insert 0 (Finset.Ico 1 Δ) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.sub_self, inv_one, one_mul]
    have h1 := alternating_sum_Ico_bounds ha0 hanti 1 Δ
    simp only [pow_one, neg_one_mul] at h1
    have hτ1 : ((τ : ℝ) ^ (2 ^ 1 - 1))⁻¹ = 1 / (τ : ℝ) := by simp
    linarith

theorem lowDepthAlpha_le_of_ge_two {τ Δ : ℕ} (hτ : 1 ≤ τ) (hΔ : 2 ≤ Δ) :
    lowDepthAlpha τ Δ ≤ 1 - 1 / (τ : ℝ) + 1 / (τ : ℝ) ^ 3 := by
  have hanti := inv_pow_two_sub_one_antitone hτ
  have ha0 : ∀ ν, 0 ≤ ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ := fun _ => by positivity
  have hsplit : Finset.range Δ = insert 0 (insert 1 (Finset.Ico 2 Δ)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [lowDepthAlpha, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h2 := alternating_sum_Ico_bounds ha0 hanti 2 Δ
  have hsign : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
  simp only [hsign, one_mul] at h2
  have htail : ∑ ν ∈ Finset.Ico 2 Δ, (-1 : ℝ) ^ ν / (τ : ℝ) ^ (2 ^ ν - 1) ≤
      1 / (τ : ℝ) ^ 3 := by
    simpa [div_eq_mul_inv] using h2.2
  have h0 : (-1 : ℝ) ^ (0 : ℕ) / (τ : ℝ) ^ (2 ^ (0 : ℕ) - 1) = 1 := by norm_num
  have h1 : (-1 : ℝ) ^ (1 : ℕ) / (τ : ℝ) ^ (2 ^ (1 : ℕ) - 1) = -(1 / (τ : ℝ)) := by
    norm_num; ring
  rw [h0, h1]
  linarith

/-- **Claim 4.3** (`clm:entropy-sub`, `sec_low_depth_lb.tex:136-139`, `app_low_depth_lb.tex:2-41`):
for `τ ≥ 14`, `δ + 2 ≤ Δ`, `d_j ≈_2 τ^{2^δ}`, `k_j + m_j = d_j`,
`η := τ^{2^δ - 1} * |k_j - α * m_j| ≥ 1/7 - 1 / τ^2`. -/
theorem low_depth_entropy_sub {τ Δ δ dj kj mj : ℕ} (hτ : 14 ≤ τ) (hδΔ : δ + 2 ≤ Δ)
    (hdj : approxFactor 2 (dj : ℝ) ((τ : ℝ) ^ (2 ^ δ))) (hsum : kj + mj = dj) :
    (1 / 7 : ℝ) - 1 / (τ : ℝ) ^ 2 ≤
      (τ : ℝ) ^ (2 ^ δ - 1) * |(kj : ℝ) - lowDepthAlpha τ Δ * (mj : ℝ)| := by
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast (show 0 < τ by omega)
  have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast (show 1 ≤ τ by omega)
  have hα_bds := lowDepthAlpha_bounds (by omega : 1 ≤ τ) (by omega : 1 ≤ Δ)
  have hdj_lo : ((τ : ℝ) ^ (2 ^ δ)) / 2 ≤ (dj : ℝ) := (approxFactor_iff.mp hdj).1
  have hdj_hi : (dj : ℝ) ≤ (τ : ℝ) ^ (2 ^ δ) := (approxFactor_iff.mp hdj).2
  have hmj_le_dj : (mj : ℝ) ≤ (dj : ℝ) := by exact_mod_cast (show mj ≤ dj by omega)
  -- Case (i): `mj < kj`.
  by_cases hcase1 : mj < kj
  · have hdiff : (1 : ℝ) ≤ (kj : ℝ) - lowDepthAlpha τ Δ * (mj : ℝ) := by
      have h1 : (mj : ℝ) + 1 ≤ (kj : ℝ) := by exact_mod_cast hcase1
      have h2 : lowDepthAlpha τ Δ * (mj : ℝ) ≤ (mj : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) hα_bds.2
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ (τ : ℝ) ^ (2 ^ δ - 1) := one_le_pow₀ hτ1
    have hge1 : (1 : ℝ) ≤ (τ : ℝ) ^ (2 ^ δ - 1) * |(kj : ℝ) - lowDepthAlpha τ Δ * (mj : ℝ)| := by
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    have hinv : (0 : ℝ) ≤ 1 / (τ : ℝ) ^ 2 := by positivity
    linarith
  · push Not at hcase1
    -- Split `α = α₁ + α₂ + α₃`.
    let α₁ : ℝ := ∑ ν ∈ Finset.range (δ + 1), (-1 : ℝ) ^ ν / (τ : ℝ) ^ (2 ^ ν - 1)
    let α₂ : ℝ := (-1 : ℝ) ^ (δ + 1) / (τ : ℝ) ^ (2 ^ (δ + 1) - 1)
    let α₃ : ℝ := ∑ ν ∈ Finset.Ico (δ + 2) Δ, (-1 : ℝ) ^ ν / (τ : ℝ) ^ (2 ^ ν - 1)
    have hα_split : lowDepthAlpha τ Δ = α₁ + α₂ + α₃ := by
      have hset : Finset.range Δ =
          Finset.range (δ + 1) ∪ insert (δ + 1) (Finset.Ico (δ + 2) Δ) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (δ + 1)) (insert (δ + 1) (Finset.Ico (δ + 2) Δ)) := by
        rw [Finset.disjoint_left]
        intro x hx
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hx ⊢
        omega
      rw [lowDepthAlpha, hset, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      ring
    -- `α₄ = τ^{2^δ - 1} * (kj - mj * α₁)` is an integer `z₄ : ℤ`.
    let z₁ : ℤ := ∑ ν ∈ Finset.range (δ + 1), (-1 : ℤ) ^ ν * (τ : ℤ) ^ (2 ^ δ - 2 ^ ν)
    have hα₁_int : (τ : ℝ) ^ (2 ^ δ - 1) * α₁ = (z₁ : ℝ) := by
      simp only [α₁, z₁, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast]
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hνle : ν ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
      have h2ν : 2 ^ ν ≤ 2 ^ δ := Nat.pow_le_pow_right two_pos hνle
      have h2ν1 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
      have hexp : (2 ^ δ - 2 ^ ν) + (2 ^ ν - 1) = 2 ^ δ - 1 := by omega
      rw [mul_div_assoc', div_eq_iff (pow_ne_zero _ hτpos.ne')]
      calc (τ : ℝ) ^ (2 ^ δ - 1) * (-1 : ℝ) ^ ν
          = (-1 : ℝ) ^ ν * (τ : ℝ) ^ ((2 ^ δ - 2 ^ ν) + (2 ^ ν - 1)) := by rw [hexp, mul_comm]
        _ = (-1 : ℝ) ^ ν * (τ : ℝ) ^ (2 ^ δ - 2 ^ ν) * (τ : ℝ) ^ (2 ^ ν - 1) := by
            rw [pow_add, mul_assoc]
    let z₄ : ℤ := (τ : ℤ) ^ (2 ^ δ - 1) * (kj : ℤ) - (mj : ℤ) * z₁
    have hα₄_eq : (τ : ℝ) ^ (2 ^ δ - 1) * ((kj : ℝ) - (mj : ℝ) * α₁) = (z₄ : ℝ) := by
      simp only [z₄, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hα₁_int]
      ring
    -- Term `α₂`: `|τ^{2^δ - 1} * mj * α₂| = mj / τ^{2^δ}`.
    have hα₂_abs : |(τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * α₂| = (mj : ℝ) / (τ : ℝ) ^ (2 ^ δ) := by
      have hexp : (2 ^ δ - 1) + 2 ^ δ = 2 ^ (δ + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
        have h2 : 2 ^ (δ + 1) = 2 ^ δ + 2 ^ δ := by rw [pow_succ, mul_two]
        omega
      have hmul : (τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * α₂ =
          (-1 : ℝ) ^ (δ + 1) * ((mj : ℝ) / (τ : ℝ) ^ (2 ^ δ)) := by
        dsimp only [α₂]
        rw [← hexp, pow_add]
        field_simp [pow_ne_zero _ hτpos.ne']
        ring
      rw [hmul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    -- Tail `α₃`: `|τ^{2^δ - 1} * mj * α₃| ≤ 1 / τ^2`.
    have hα₃_le : |(τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * α₃| ≤ 1 / (τ : ℝ) ^ 2 := by
      have hanti := inv_pow_two_sub_one_antitone (by omega : 1 ≤ τ)
      have ha0 : ∀ ν, 0 ≤ ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ := fun _ => by positivity
      have htail : |α₃| ≤ ((τ : ℝ) ^ (2 ^ (δ + 2) - 1))⁻¹ := by
        simpa [α₃, div_eq_mul_inv] using abs_alternating_sum_Ico_le ha0 hanti (δ + 2) Δ
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
      have hmj_le : (mj : ℝ) ≤ (τ : ℝ) ^ (2 ^ δ) := hmj_le_dj.trans hdj_hi
      have hstep : (τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * |α₃| ≤
          (τ : ℝ) ^ (2 ^ δ - 1) * (τ : ℝ) ^ (2 ^ δ) * ((τ : ℝ) ^ (2 ^ (δ + 2) - 1))⁻¹ := by
        gcongr
      refine hstep.trans ?_
      have hexp1 : (2 ^ δ - 1) + 2 ^ δ = 2 ^ (δ + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
        have h2 : 2 ^ (δ + 1) = 2 ^ δ + 2 ^ δ := by rw [pow_succ, mul_two]
        omega
      have hexp2 : (2 ^ (δ + 1) - 1) + 2 ^ (δ + 1) = 2 ^ (δ + 2) - 1 := by
        have h1 : 1 ≤ 2 ^ (δ + 1) := Nat.one_le_two_pow
        have h2 : 2 ^ (δ + 2) = 2 ^ (δ + 1) + 2 ^ (δ + 1) := by rw [pow_succ, mul_two]
        omega
      rw [← pow_add (τ : ℝ) (2 ^ δ - 1), hexp1, ← hexp2,
        pow_add (τ : ℝ) (2 ^ (δ + 1) - 1), mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hτpos.ne'), one_mul, one_div]
      refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hτ1 ?_)
      have : 2 ^ 1 ≤ 2 ^ (δ + 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    -- Core lower bound: `η ≥ | |(z₄ : ℝ)| - mj / τ^{2^δ} | - 1 / τ^2`.
    have hη_ge :
        abs (|(z₄ : ℝ)| - (mj : ℝ) / (τ : ℝ) ^ (2 ^ δ)) - 1 / (τ : ℝ) ^ 2 ≤
          (τ : ℝ) ^ (2 ^ δ - 1) * |(kj : ℝ) - lowDepthAlpha τ Δ * (mj : ℝ)| := by
      have heq : (τ : ℝ) ^ (2 ^ δ - 1) * ((kj : ℝ) - lowDepthAlpha τ Δ * (mj : ℝ)) =
          ((z₄ : ℝ) - (τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * α₂) -
            (τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * α₃ := by
        rw [hα_split, ← hα₄_eq]
        ring
      have h1 : |(τ : ℝ) ^ (2 ^ δ - 1) * ((kj : ℝ) - lowDepthAlpha τ Δ * (mj : ℝ))| =
          (τ : ℝ) ^ (2 ^ δ - 1) * |(kj : ℝ) - lowDepthAlpha τ Δ * (mj : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      rw [← h1, heq]
      have htri1 := abs_sub_abs_le_abs_sub
        ((z₄ : ℝ) - (τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * α₂)
        ((τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * α₃)
      have htri2 := abs_abs_sub_abs_le_abs_sub (z₄ : ℝ) ((τ : ℝ) ^ (2 ^ δ - 1) * (mj : ℝ) * α₂)
      rw [hα₂_abs] at htri2
      linarith
    -- Now split Case (ii): `mj ≤ 6 * kj` vs Case (iii): `6 * kj < mj`.
    by_cases hcase2 : mj ≤ 6 * kj
    · have hmj_hi' : (mj : ℝ) / (τ : ℝ) ^ (2 ^ δ) ≤ 6 / 7 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 7 * (mj : ℝ) ≤ 6 * (dj : ℝ) := by
          have : 7 * mj ≤ 6 * dj := by omega
          exact_mod_cast this
        linarith
      have hmj_lo' : (1 / 4 : ℝ) ≤ (mj : ℝ) / (τ : ℝ) ^ (2 ^ δ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (dj : ℝ) ≤ 2 * (mj : ℝ) := by
          have : dj ≤ 2 * mj := by omega
          exact_mod_cast this
        linarith
      -- `|(z₄ : ℝ)| = (z₄.natAbs : ℝ)` is a natural number, so `| |(z₄ : ℝ)| - x | ≥ 1/7`.
      have hdist : (1 / 7 : ℝ) ≤ abs (|(z₄ : ℝ)| - (mj : ℝ) / (τ : ℝ) ^ (2 ^ δ)) := by
        have hnat : |(z₄ : ℝ)| = (z₄.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [hnat]
        rcases Nat.eq_zero_or_pos z₄.natAbs with h0 | hpos
        · rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
          linarith
        · have hge1 : (1 : ℝ) ≤ (z₄.natAbs : ℝ) := by exact_mod_cast hpos
          rw [abs_of_nonneg (by linarith)]
          linarith
      linarith
    · -- Case (iii): `6 * kj < mj`.
      push Not at hcase2
      have hanti := inv_pow_two_sub_one_antitone (by omega : 1 ≤ τ)
      have ha0 : ∀ ν, 0 ≤ ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ := fun _ => by positivity
      have hα₁_ge : 1 - 1 / (τ : ℝ) ≤ α₁ := by
        have hsplit : Finset.range (δ + 1) = insert 0 (Finset.Ico 1 (δ + 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [show α₁ = ∑ ν ∈ Finset.range (δ + 1), (-1 : ℝ) ^ ν / (τ : ℝ) ^ (2 ^ ν - 1) from rfl,
          hsplit, Finset.sum_insert (by simp)]
        simp only [pow_zero, Nat.sub_self, div_one]
        have h1 := alternating_sum_Ico_bounds ha0 hanti 1 (δ + 1)
        simp only [pow_one, neg_one_mul] at h1
        have hsum_eq : ∑ ν ∈ Finset.Ico 1 (δ + 1), (-1 : ℝ) ^ ν / (τ : ℝ) ^ (2 ^ ν - 1) =
            ∑ ν ∈ Finset.Ico 1 (δ + 1), (-1 : ℝ) ^ ν * ((τ : ℝ) ^ (2 ^ ν - 1))⁻¹ := by
          simp only [div_eq_mul_inv]
        rw [hsum_eq]
        have hτinv : ((τ : ℝ) ^ (2 ^ 1 - 1))⁻¹ = 1 / (τ : ℝ) := by simp
        linarith
      have hinner : (2 : ℝ) ≤ (mj : ℝ) * α₁ - (kj : ℝ) := by
        have hτ14 : (14 : ℝ) ≤ τ := by exact_mod_cast hτ
        have hinv14 : 1 / (τ : ℝ) ≤ 1 / 14 := by
          rw [div_le_div_iff₀ hτpos (by norm_num)]; linarith
        have hkj_lt : 6 * (kj : ℝ) ≤ (mj : ℝ) := by
          have : 6 * kj ≤ mj := by omega
          exact_mod_cast this
        have hdj_eq : (kj : ℝ) + (mj : ℝ) = (dj : ℝ) := by exact_mod_cast hsum
        have hpow_ge : (τ : ℝ) ≤ (τ : ℝ) ^ (2 ^ δ) := by
          have h1 : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
          simpa using pow_le_pow_right₀ hτ1 h1
        have h1 : (mj : ℝ) * α₁ ≥ (13 / 14 : ℝ) * (mj : ℝ) := by
          have : (13 / 14 : ℝ) ≤ α₁ := by linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) mj]
        have h2 : (13 / 14 : ℝ) * (mj : ℝ) - (kj : ℝ) ≥ (2 / 7 : ℝ) * (dj : ℝ) := by
          linarith
        linarith
      have hz₄_ge : (2 : ℝ) ≤ |(z₄ : ℝ)| := by
        have hneg : (2 : ℝ) ≤ -(z₄ : ℝ) := by
          rw [← hα₄_eq]
          have hpow1 : (1 : ℝ) ≤ (τ : ℝ) ^ (2 ^ δ - 1) := one_le_pow₀ hτ1
          nlinarith
        exact hneg.trans (neg_le_abs (z₄ : ℝ))
      have hmj_le1 : (mj : ℝ) / (τ : ℝ) ^ (2 ^ δ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hmj_le_dj.trans hdj_hi
      have hdist : (1 : ℝ) ≤ abs (|(z₄ : ℝ)| - (mj : ℝ) / (τ : ℝ) ^ (2 ^ δ)) := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      linarith

/-- Helper: `lowDepthK d Δ` lies in `[d / 4, d / 2]` when `20 ≤ lowDepthTau d Δ`, and when
`Δ ≥ 2`, `lowDepthK d Δ < d / 2` (in fact `≤ d / 2 - √d / 8` when `120 ≤ d`). -/
theorem lowDepthK_bounds {d Δ : ℕ} (hΔ : 1 ≤ Δ) (hτ : 20 ≤ lowDepthTau d Δ) :
    (d : ℝ) / 4 ≤ (lowDepthK d Δ : ℝ) ∧ (lowDepthK d Δ : ℝ) ≤ (d : ℝ) / 2 := by
  set τ := lowDepthTau d Δ
  set α := lowDepthAlpha τ Δ
  have hτ_le_pow : (τ : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) := by
    have hnn : 0 ≤ (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) := by positivity
    have hfl : 0 ≤ ⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋ := Int.floor_nonneg.mpr hnn
    have hcast : (τ : ℝ) = (⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋ : ℝ) := by
      dsimp only [τ, lowDepthTau]
      exact_mod_cast Int.toNat_of_nonneg hfl
    rw [hcast]
    exact Int.floor_le _
  have hd_ge20 : (20 : ℝ) ≤ (d : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hd_pos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hexp_le1 : (2 : ℝ) ^ (1 - (Δ : ℤ)) ≤ 1 := by
      have h0 : 1 - (Δ : ℤ) ≤ 0 := by omega
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h0
      simpa using this
    have hpow_le : (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) ≤ max 1 (d : ℝ) := by
      rcases le_or_gt (d : ℝ) 1 with hle1 | hgt1
      · exact (Real.rpow_le_one hd_pos hle1 (by positivity)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le hexp_le1).trans
          (by rw [Real.rpow_one]; exact le_max_right _ _)
    have hτ20 : (20 : ℝ) ≤ τ := by exact_mod_cast hτ
    have : max 1 (d : ℝ) < 20 := max_lt (by norm_num) hlt
    linarith
  have hα_bds := lowDepthAlpha_bounds (by omega : 1 ≤ τ) hΔ
  have hτ20 : (20 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hα_lo : (19 / 20 : ℝ) ≤ α := by
    have : 1 / (τ : ℝ) ≤ 1 / 20 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [hα_bds.1]
  have hα_hi : α ≤ 1 := hα_bds.2
  have hratio_lo : (19 / 39 : ℝ) ≤ α / (1 + α) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hratio_hi : α / (1 + α) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hx_nn : 0 ≤ α * (d : ℝ) / (1 + α) := by positivity
  have hk_cast : (lowDepthK d Δ : ℝ) = (⌊α * (d : ℝ) / (1 + α)⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx_nn)
  rw [hk_cast]
  constructor
  · have hlt := Int.sub_one_lt_floor (α * (d : ℝ) / (1 + α))
    have hmul : (19 / 39 : ℝ) * (d : ℝ) ≤ α * (d : ℝ) / (1 + α) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hratio_lo (by linarith)
    linarith
  · have hle := Int.floor_le (α * (d : ℝ) / (1 + α))
    have hmul : α * (d : ℝ) / (1 + α) ≤ (d : ℝ) / 2 := by
      rw [mul_div_right_comm]
      nlinarith
    linarith

/-- **Lemma 4.2 (Low-depth formulas have high residue)** (`lem:low-k-gamma`,
`sec_low_depth_lb.tex:96-151`): for any `Δ ≥ 1`, degree `d`, and homogeneous formula
`C : SPFormula K n` of product-depth `≤ Δ` computing a degree-`d` homogeneous polynomial, if
`20 ≤ lowDepthTau d Δ` (equivalently `20 ≤ d^{2^{1 - Δ}}`), then there is a decomposition
`C.polynomial = ∑_{i : Fin s} ∏_{j : Fin (ts i)} Q i j` with `s ≤ C.nodeCount`, positive
factor degrees `ds i j` summing to `d`, and
`residue (lowDepthK d Δ) (ds i) ≥ (d : ℝ) ^ (2 : ℝ) ^ (1 - (Δ : ℤ)) / 120` for all `i : Fin s`. -/
theorem low_depth_formula_high_residue {n d Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hτ : 20 ≤ lowDepthTau d Δ)
    (C : SPFormula K n) (hhom : IsHomogeneousFormula C)
    (hpd : C.productDepth ≤ Δ) (hD : C.polynomial.IsHomogeneous d) :
    ∃ (s : ℕ) (ts : Fin s → ℕ) (ds : (i : Fin s) → Fin (ts i) → ℕ)
      (Q : (i : Fin s) → Fin (ts i) → MvPolynomial (Fin n) K),
      s ≤ C.nodeCount ∧
      C.polynomial = ∑ i : Fin s, ∏ j : Fin (ts i), Q i j ∧
      ∀ i : Fin s,
        (∀ j, (Q i j).IsHomogeneous (ds i j)) ∧
        (∀ j, 1 ≤ ds i j) ∧
        (∑ j, ds i j = d) ∧
        (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) / 120 ≤ residue (lowDepthK d Δ) (ds i) := by
  classical
  set τ := lowDepthTau d Δ with hτ_def
  set α := lowDepthAlpha τ Δ
  set k := lowDepthK d Δ
  have hτ20 : (20 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hτ_le : (τ : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) := by
    have hfl : 0 ≤ ⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋ :=
      Int.floor_nonneg.mpr (by positivity)
    have hcast : (τ : ℝ) = (⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋ : ℝ) := by
      dsimp only [τ, lowDepthTau]
      exact_mod_cast Int.toNat_of_nonneg hfl
    rw [hcast]
    exact Int.floor_le _
  have hpow_lt : (d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ))) < (τ : ℝ) + 1 := by
    have hfl : 0 ≤ ⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋ :=
      Int.floor_nonneg.mpr (by positivity)
    have hcast : (τ : ℝ) = (⌊(d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))⌋ : ℝ) := by
      dsimp only [τ, lowDepthTau]
      exact_mod_cast Int.toNat_of_nonneg hfl
    rw [hcast]
    exact Int.lt_floor_add_one _
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (Δ : ℤ)) := by positivity
    rw [hd0, Nat.cast_zero, Real.zero_rpow hexp_pos.ne'] at hτ_le
    linarith
  have hd_ge_r : ((τ : ℝ) ^ (2 ^ (Δ - 1))) ≤ (d : ℝ) := by
    calc (τ : ℝ) ^ (2 ^ (Δ - 1))
        ≤ ((d : ℝ) ^ ((2 : ℝ) ^ (1 - (Δ : ℤ)))) ^ (2 ^ (Δ - 1)) :=
          pow_le_pow_left₀ (by positivity) hτ_le _
      _ = (d : ℝ) ^ (((2 : ℝ) ^ (1 - (Δ : ℤ))) * ((2 ^ (Δ - 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
      _ = (d : ℝ) ^ (1 : ℝ) := by
          congr 1
          have h1 : ((2 ^ (Δ - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((Δ - 1 : ℕ) : ℤ) := by
            simp [zpow_natCast]
          rw [h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have h0 : 1 - (Δ : ℤ) + ((Δ - 1 : ℕ) : ℤ) = 0 := by omega
          rw [h0, zpow_zero]
      _ = (d : ℝ) := Real.rpow_one _
  have hr_ge1 : (1 : ℝ) ≤ (τ : ℝ) ^ (2 ^ (Δ - 1)) := one_le_pow₀ (by linarith)
  obtain ⟨s, ts, ds, Q, hs_le, hpoly, hspec⟩ :=
    low_depth_formula_decomp Δ hΔ ((τ : ℝ) ^ (2 ^ (Δ - 1))) hr_ge1 hd_ge_r C hhom hpd hD
  have hk_bds := lowDepthK_bounds hΔ hτ
  have hk_le_d : k ≤ d := by
    have : (k : ℝ) ≤ (d : ℝ) := by linarith [hk_bds.2, Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast this
  have hα_bds := lowDepthAlpha_bounds (by omega : 1 ≤ τ) hΔ
  refine ⟨s, ts, ds, Q, hs_le, hpoly, fun i => ?_⟩
  obtain ⟨hQi, hdsi_pos, hdsi_sum, hlow⟩ := hspec i
  refine ⟨hQi, hdsi_pos, hdsi_sum, ?_⟩
  -- It suffices to prove `residue k (ds i) ≥ (19 / 2000) * τ`, since `(19/2000) * τ ≥ (τ + 1)/120`.
  suffices hτ_res : (19 / 2000 : ℝ) * (τ : ℝ) ≤ residue k (ds i) by linarith
  -- Simplify `(τ ^ (2 ^ (Δ - 1))) ^ (2 ^ (1 - δ)) = τ ^ (2 ^ (Δ - δ))`.
  have hpow_simp : ∀ δ : ℕ, δ ≤ Δ →
      ((τ : ℝ) ^ (2 ^ (Δ - 1))) ^ ((2 : ℝ) ^ (1 - (δ : ℤ))) = (τ : ℝ) ^ (2 ^ (Δ - δ)) := by
    intro δ hδΔ
    rw [← Real.rpow_natCast (τ : ℝ), ← Real.rpow_mul (by positivity)]
    have h1 : ((2 ^ (Δ - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((Δ - 1 : ℕ) : ℤ) := by
      simp [zpow_natCast]
    rw [h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : ((Δ - 1 : ℕ) : ℤ) + (1 - (δ : ℤ)) = ((Δ - δ : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    exact_mod_cast Real.rpow_natCast (τ : ℝ) (2 ^ (Δ - δ))
  rcases hlow with hcase1 | ⟨δ, hδIcc, hcase2⟩
  · -- Case 1: at least `τ` factors have degree `1`.
    rw [hpow_simp Δ le_rfl, Nat.sub_self, pow_zero, pow_one] at hcase1
    have hdist_kd : (1 / 4 : ℝ) ≤ distToInt ((k : ℝ) / (d : ℝ)) := by
      have hkd_lo : (1 / 4 : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hd_pos)]; linarith [hk_bds.1]
      have hkd_hi : (k : ℝ) / (d : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by exact_mod_cast hd_pos)]; linarith [hk_bds.2]
      obtain ⟨z, hz⟩ := distToInt_eq_abs_sub_round ((k : ℝ) / (d : ℝ))
      rw [hz]
      rcases le_or_gt z 0 with hz0 | hz1
      · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hres_ge : (τ : ℝ) / 8 ≤ residue k (ds i) := by
      obtain ⟨ks, _, hks_eq⟩ :=
        exists_residue_minimizer (k := k) (ds := ds i) (by rw [hdsi_sum]; exact hk_le_d)
      rw [hks_eq, hdsi_sum]
      let S1 : Finset (Fin (ts i)) := Finset.univ.filter fun j => ds i j = 1
      have hsum_sub :
          ∑ j ∈ S1, |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| ≤
            ∑ j : Fin (ts i), |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
      have hS1_ge : (S1.card : ℝ) * (1 / 4 : ℝ) ≤
          ∑ j ∈ S1, |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| := by
        calc (S1.card : ℝ) * (1 / 4 : ℝ) = ∑ _j ∈ S1, (1 / 4 : ℝ) := by simp
          _ ≤ ∑ j ∈ S1, |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj1 : ds i j = 1 := (Finset.mem_filter.mp hj).2
            rw [hj1, Nat.cast_one, mul_one]
            exact hdist_kd.trans (distToInt_le_abs_sub_int _ (ks j : ℤ))
      nlinarith
    linarith
  · -- Case 2: `δ ∈ [2..Δ]`; set `δ' = Δ - δ ≤ Δ - 2`.
    rw [Finset.mem_Icc] at hδIcc
    set δ' := Δ - δ with hδ'_def
    have hδ'Δ : δ' + 2 ≤ Δ := by omega
    rw [hpow_simp δ hδIcc.2] at hcase2
    obtain ⟨ks, hks_le, hks_eq⟩ :=
      exists_residue_minimizer (k := k) (ds := ds i) (by rw [hdsi_sum]; exact hk_le_d)
    rw [hks_eq, hdsi_sum]
    let Sδ : Finset (Fin (ts i)) :=
      Finset.univ.filter fun j => approxFactor 2 (ds i j : ℝ) ((τ : ℝ) ^ (2 ^ δ'))
    have hterm_ge : ∀ j ∈ Sδ,
        (1 / 50 : ℝ) / (τ : ℝ) ^ (2 ^ δ' - 1) ≤
          |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| := by
      intro j hj
      have hdj_approx : approxFactor 2 (ds i j : ℝ) ((τ : ℝ) ^ (2 ^ δ')) :=
        (Finset.mem_filter.mp hj).2
      set mj := ds i j - ks j
      have hsum_jm : ks j + mj = ds i j := Nat.add_sub_of_le (hks_le j)
      have hη := low_depth_entropy_sub (by omega : 14 ≤ τ) hδ'Δ hdj_approx hsum_jm
      have hα_pos : (0 : ℝ) < α := by
        have hinv : 1 / (τ : ℝ) ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith [hα_bds.1]
      -- Relate `|ks j - (k/d) ds_j|` to `|ks j - (α/(1+α)) ds_j|`.
      have hk_diff : |(k : ℝ) - α * (d : ℝ) / (1 + α)| ≤ 1 := by
        have hx_nn : 0 ≤ α * (d : ℝ) / (1 + α) := by positivity
        have hk_cast : (k : ℝ) = (⌊α * (d : ℝ) / (1 + α)⌋ : ℝ) := by
          dsimp only [k, lowDepthK]
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx_nn)
        rw [hk_cast]
        have h1 := Int.floor_le (α * (d : ℝ) / (1 + α))
        have h2 := Int.sub_one_lt_floor (α * (d : ℝ) / (1 + α))
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hdR_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have herr_le : (τ : ℝ) ^ (2 ^ δ' - 1) * ((ds i j : ℝ) / (d : ℝ)) ≤ 1 / (τ : ℝ) := by
        have hnum : (τ : ℝ) ^ (2 ^ δ' - 1) * (ds i j : ℝ) ≤ (τ : ℝ) ^ (2 ^ (δ' + 1) - 1) := by
          have hexp : (2 ^ δ' - 1) + 2 ^ δ' = 2 ^ (δ' + 1) - 1 := by
            have h1 : 1 ≤ 2 ^ δ' := Nat.one_le_two_pow
            have h2 : 2 ^ (δ' + 1) = 2 ^ δ' + 2 ^ δ' := by rw [pow_succ, mul_two]
            omega
          calc (τ : ℝ) ^ (2 ^ δ' - 1) * (ds i j : ℝ)
              ≤ (τ : ℝ) ^ (2 ^ δ' - 1) * (τ : ℝ) ^ (2 ^ δ') :=
                mul_le_mul_of_nonneg_left (approxFactor_iff.mp hdj_approx).2 (by positivity)
            _ = (τ : ℝ) ^ (2 ^ (δ' + 1) - 1) := by rw [← pow_add, hexp]
        have hden : (τ : ℝ) ^ (2 ^ (δ' + 1)) ≤ (d : ℝ) := by
          refine (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ τ) ?_).trans hd_ge_r
          exact Nat.pow_le_pow_right two_pos (by omega)
        have h1 : 1 ≤ 2 ^ (δ' + 1) := Nat.one_le_two_pow
        have hτ_pos : (0 : ℝ) < τ := by linarith
        rw [mul_div_assoc', div_le_div_iff₀ hdR_pos hτ_pos]
        calc (τ : ℝ) ^ (2 ^ δ' - 1) * (ds i j : ℝ) * (τ : ℝ)
            ≤ (τ : ℝ) ^ (2 ^ (δ' + 1) - 1) * (τ : ℝ) :=
              mul_le_mul_of_nonneg_right hnum hτ_pos.le
          _ = (τ : ℝ) ^ (2 ^ (δ' + 1)) := by
              rw [← pow_succ, Nat.sub_add_cancel h1]
          _ ≤ 1 * (d : ℝ) := by linarith
      have hhalf_eq : (ks j : ℝ) - α / (1 + α) * (ds i j : ℝ) =
          ((ks j : ℝ) - α * (mj : ℝ)) / (1 + α) := by
        have hdj_cast : (ds i j : ℝ) = (ks j : ℝ) + (mj : ℝ) := by exact_mod_cast hsum_jm.symm
        have h1α : (1 : ℝ) + α ≠ 0 := by linarith
        rw [hdj_cast]
        field_simp [h1α]
        ring
      have hα_ge : (1 / 2 : ℝ) * ((τ : ℝ) ^ (2 ^ δ' - 1) * |(ks j : ℝ) - α * (mj : ℝ)|) ≤
          (τ : ℝ) ^ (2 ^ δ' - 1) * |(ks j : ℝ) - α / (1 + α) * (ds i j : ℝ)| := by
        rw [hhalf_eq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + α)]
        have h1α_le2 : 1 + α ≤ 2 := by linarith [hα_bds.2]
        have hmul : (1 / 2 : ℝ) * |(ks j : ℝ) - α * (mj : ℝ)| ≤
            |(ks j : ℝ) - α * (mj : ℝ)| / (1 + α) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith [abs_nonneg ((ks j : ℝ) - α * (mj : ℝ))]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ τ by linarith) (2 ^ δ' - 1)]
      have htri : |(ks j : ℝ) - α / (1 + α) * (ds i j : ℝ)| - (ds i j : ℝ) / (d : ℝ) ≤
          |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| := by
        have hdiff_eq : ((ks j : ℝ) - α / (1 + α) * (ds i j : ℝ)) -
            ((ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)) =
            ((k : ℝ) - α * (d : ℝ) / (1 + α)) * ((ds i j : ℝ) / (d : ℝ)) := by
          have h1α : (1 : ℝ) + α ≠ 0 := by linarith
          field_simp [hdR_pos.ne', h1α]
          ring
        have hsub_le :
            |((ks j : ℝ) - α / (1 + α) * (ds i j : ℝ)) -
              ((ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ))| ≤ (ds i j : ℝ) / (d : ℝ) := by
          rw [hdiff_eq, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ (ds i j : ℝ) / (d : ℝ) by positivity)]
          exact mul_le_of_le_one_left (by positivity) hk_diff
        have htri' := abs_sub_abs_le_abs_sub
          ((ks j : ℝ) - α / (1 + α) * (ds i j : ℝ))
          ((ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ))
        linarith
      have hscaled : (1 / 50 : ℝ) ≤
          (τ : ℝ) ^ (2 ^ δ' - 1) * |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| := by
        have h1 : (1 / 2 : ℝ) * ((1 / 7 : ℝ) - 1 / (τ : ℝ) ^ 2) - 1 / (τ : ℝ) ≤
            (τ : ℝ) ^ (2 ^ δ' - 1) * |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| := by
          have hm := mul_le_mul_of_nonneg_left htri
            (pow_nonneg (show (0 : ℝ) ≤ τ by linarith) (2 ^ δ' - 1))
          rw [mul_sub] at hm
          linarith
        have hinv20 : 1 / (τ : ℝ) ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hinv400 : 1 / (τ : ℝ) ^ 2 ≤ 1 / 400 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsum_sub :
        ∑ j ∈ Sδ, |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| ≤
          ∑ j : Fin (ts i), |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    have hSδ_ge : (Sδ.card : ℝ) * ((1 / 50 : ℝ) / (τ : ℝ) ^ (2 ^ δ' - 1)) ≤
        ∑ j ∈ Sδ, |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| := by
      calc (Sδ.card : ℝ) * ((1 / 50 : ℝ) / (τ : ℝ) ^ (2 ^ δ' - 1))
          = ∑ _j ∈ Sδ, ((1 / 50 : ℝ) / (τ : ℝ) ^ (2 ^ δ' - 1)) := by simp
        _ ≤ ∑ j ∈ Sδ, |(ks j : ℝ) - (k : ℝ) / (d : ℝ) * (ds i j : ℝ)| :=
            Finset.sum_le_sum hterm_ge
    have hpow_ge20 : (20 : ℝ) ≤ (τ : ℝ) ^ (2 ^ δ') := by
      have h1 : 1 ≤ 2 ^ δ' := Nat.one_le_two_pow
      calc (20 : ℝ) ≤ (τ : ℝ) ^ 1 := by simpa using hτ20
        _ ≤ (τ : ℝ) ^ (2 ^ δ') := pow_le_pow_right₀ (by linarith) h1
    have hcard_ge : (19 / 20 : ℝ) * (τ : ℝ) ^ (2 ^ δ') ≤ (Sδ.card : ℝ) := by
      linarith [hcase2]
    have hpow_ratio : (τ : ℝ) ^ (2 ^ δ') / (τ : ℝ) ^ (2 ^ δ' - 1) = (τ : ℝ) := by
      have h1 : 1 ≤ 2 ^ δ' := Nat.one_le_two_pow
      have hnum : (τ : ℝ) ^ (2 ^ δ') = (τ : ℝ) ^ (2 ^ δ' - 1) * (τ : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel h1]
        rw [pow_succ]
      rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero _ (by linarith : (τ : ℝ) ≠ 0))]
    have hprod_ge : (19 / 1000 : ℝ) * (τ : ℝ) ≤
        (Sδ.card : ℝ) * ((1 / 50 : ℝ) / (τ : ℝ) ^ (2 ^ δ' - 1)) := by
      have h1 : (19 / 20 : ℝ) * (τ : ℝ) ^ (2 ^ δ') * ((1 / 50 : ℝ) / (τ : ℝ) ^ (2 ^ δ' - 1)) =
          (19 / 1000 : ℝ) * (τ : ℝ) := by
        calc (19 / 20 : ℝ) * (τ : ℝ) ^ (2 ^ δ') * ((1 / 50 : ℝ) / (τ : ℝ) ^ (2 ^ δ' - 1))
            = (19 / 1000 : ℝ) * ((τ : ℝ) ^ (2 ^ δ') / (τ : ℝ) ^ (2 ^ δ' - 1)) := by ring
          _ = (19 / 1000 : ℝ) * (τ : ℝ) := by rw [hpow_ratio]
      rw [← h1]
      exact mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    linarith

end HighResidue

/-! ### Lemmas 4.4 and 4.5: High residue implies size lower bounds via `SP` and `APP` -/

section ResidueToLowerBound

/-- Elementary entropy inequality: `(D / a)^a ≤ 3^D` for `1 ≤ a ≤ D`. -/
private theorem div_pow_le_three_pow {a D : ℕ} (ha : 1 ≤ a) (haD : a ≤ D) :
    ((D : ℝ) / (a : ℝ)) ^ a ≤ (3 : ℝ) ^ D := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le ha haD)
  have hlog : Real.log ((D : ℝ) / (a : ℝ)) ≤ (D : ℝ) / (a : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hmul : (a : ℝ) * Real.log ((D : ℝ) / (a : ℝ)) ≤ (D : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog ha_pos.le
    rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at h1
    linarith
  calc ((D : ℝ) / (a : ℝ)) ^ a
      = Real.exp ((a : ℝ) * Real.log ((D : ℝ) / (a : ℝ))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    _ ≤ Real.exp (D : ℝ) := Real.exp_le_exp.mpr hmul
    _ = (Real.exp 1) ^ D := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ D := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) D

/-- Core combinatorial ratio bound shared by Lemmas 4.4 and 4.5 (`sec_low_depth_lb.tex:194-210`):
for `1 ≤ k < d ≤ n`, `γ ≥ 0`, `B ≥ 1`, `c₀ ≥ 1`, `k₀ ≤ k`, `ℓ₀ ≤ d - k`,
`k₀ + (k / (d - k)) * ℓ₀ ≤ k - γ`, and `n₀ ≤ B * (d - k) * (n / k)^{k / (d - k)}`, we have
`M(n, k₀) * (if ℓ₀ = 0 then 1 else (c₀ * n₀ / ℓ₀)^ℓ₀) * (n / d)^γ ≤ (54 * c₀ * B)^d * M(n, k)`. -/
private theorem feasible_pair_bound {n d k k₀ ℓ₀ : ℕ} {n₀ B c₀ γ : ℝ}
    (hk : 1 ≤ k) (hkd : k < d) (hdn : d ≤ n) (hB : 1 ≤ B) (hc₀ : 1 ≤ c₀) (hγ : 0 ≤ γ)
    (hn₀_nn : 0 ≤ n₀)
    (hn₀_le : n₀ ≤ B * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)))
    (hk₀_le : k₀ ≤ k) (hℓ₀_le : ℓ₀ ≤ d - k)
    (hfeas : (k₀ : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) ≤ (k : ℝ) - γ) :
    (monomialCount n k₀ : ℝ) * (if ℓ₀ = 0 then (1 : ℝ) else (c₀ * n₀ / (ℓ₀ : ℝ)) ^ ℓ₀) *
        ((n : ℝ) / (d : ℝ)) ^ γ ≤
      (54 * c₀ * B) ^ d * (monomialCount n k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hdk_pos : (0 : ℝ) < (d - k : ℕ) := by exact_mod_cast (show 0 < d - k by omega)
  have hnk_ge1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [one_le_div hk_pos]; exact_mod_cast (show k ≤ n by omega)
  have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    rw [one_le_div hd_pos]; exact_mod_cast hdn
  -- Bound 1: `M(n, k₀) ≤ 18^d * (n / k)^{k₀}`.
  have hM_k₀ : (monomialCount n k₀ : ℝ) ≤ (18 : ℝ) ^ d * ((n : ℝ) / (k : ℝ)) ^ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀_pos
    · simp only [monomialCount_zero_right, Nat.cast_one, pow_zero, mul_one]
      exact one_le_pow₀ (by norm_num)
    · have h1 := (monomialCount_bounds (show 0 < n by omega) hk₀_pos (by omega : k₀ ≤ n)).2
      have hsplit : 6 * (n : ℝ) / (k₀ : ℝ) =
          6 * ((n : ℝ) / (k : ℝ)) * ((k : ℝ) / (k₀ : ℝ)) := by
        field_simp [hk_pos.ne', (show (k₀ : ℝ) ≠ 0 by positivity)]
      rw [hsplit, mul_pow, mul_pow] at h1
      have h6 : (6 : ℝ) ^ k₀ ≤ (6 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have hkk₀ : ((k : ℝ) / (k₀ : ℝ)) ^ k₀ ≤ (3 : ℝ) ^ d := by
        calc ((k : ℝ) / (k₀ : ℝ)) ^ k₀
            ≤ ((d : ℝ) / (k₀ : ℝ)) ^ k₀ :=
              pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (by exact_mod_cast hkd.le) (by positivity)) k₀
          _ ≤ (3 : ℝ) ^ d := div_pow_le_three_pow hk₀_pos (by omega)
      calc (monomialCount n k₀ : ℝ)
          ≤ (6 : ℝ) ^ k₀ * ((n : ℝ) / (k : ℝ)) ^ k₀ * ((k : ℝ) / (k₀ : ℝ)) ^ k₀ := h1
        _ ≤ (6 : ℝ) ^ d * ((n : ℝ) / (k : ℝ)) ^ k₀ * (3 : ℝ) ^ d := by gcongr
        _ = (6 * 3 : ℝ) ^ d * ((n : ℝ) / (k : ℝ)) ^ k₀ := by rw [mul_pow]; ring
        _ = (18 : ℝ) ^ d * ((n : ℝ) / (k : ℝ)) ^ k₀ := by norm_num
  -- Bound 2: `ℓ₀`-factor `≤ (3 * c₀ * B)^d * (n / k)^{(k / (d - k)) * ℓ₀}`.
  have hL_fac : (if ℓ₀ = 0 then (1 : ℝ) else (c₀ * n₀ / (ℓ₀ : ℝ)) ^ ℓ₀) ≤
      (3 * c₀ * B) ^ d * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ)) := by
    rcases Nat.eq_zero_or_pos ℓ₀ with rfl | hℓ₀_pos
    · simp only [↓reduceIte, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      exact one_le_pow₀ (by nlinarith)
    · simp only [hℓ₀_pos.ne', ↓reduceIte]
      have hℓ₀_Rpos : (0 : ℝ) < ℓ₀ := by exact_mod_cast hℓ₀_pos
      have hstep1 : (c₀ * n₀ / (ℓ₀ : ℝ)) ^ ℓ₀ ≤
          (c₀ * B * (((d - k : ℕ) : ℝ) / (ℓ₀ : ℝ)) *
            ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))) ^ ℓ₀ := by
        refine pow_le_pow_left₀ (by positivity) ?_ ℓ₀
        rw [div_le_iff₀ hℓ₀_Rpos]
        have := mul_le_mul_of_nonneg_left hn₀_le (by linarith : (0 : ℝ) ≤ c₀)
        have hrew : c₀ * B * (((d - k : ℕ) : ℝ) / (ℓ₀ : ℝ)) *
            ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) * (ℓ₀ : ℝ) =
            c₀ * (B * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))) := by
          field_simp [hℓ₀_Rpos.ne']
        linarith
      rw [mul_pow, mul_pow] at hstep1
      have hrpow :
          (((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))) ^ ℓ₀ =
            ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [hrpow] at hstep1
      have hcB : (c₀ * B) ^ ℓ₀ ≤ (c₀ * B) ^ d :=
        pow_le_pow_right₀ (by nlinarith) (by omega)
      have hdk_ent : (((d - k : ℕ) : ℝ) / (ℓ₀ : ℝ)) ^ ℓ₀ ≤ (3 : ℝ) ^ d := by
        calc (((d - k : ℕ) : ℝ) / (ℓ₀ : ℝ)) ^ ℓ₀
            ≤ ((d : ℝ) / (ℓ₀ : ℝ)) ^ ℓ₀ :=
              pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le d k) hℓ₀_Rpos.le) ℓ₀
          _ ≤ (3 : ℝ) ^ d := div_pow_le_three_pow hℓ₀_pos (by omega)
      calc (c₀ * n₀ / (ℓ₀ : ℝ)) ^ ℓ₀
          ≤ (c₀ * B) ^ ℓ₀ * (((d - k : ℕ) : ℝ) / (ℓ₀ : ℝ)) ^ ℓ₀ *
              ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ)) := hstep1
        _ ≤ (c₀ * B) ^ d * (3 : ℝ) ^ d *
              ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ)) := by gcongr
        _ = (3 * c₀ * B) ^ d *
              ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ)) := by
            rw [← mul_pow]; congr 1; ring
  -- Bound 3: combine exponents using `k₀ + (k / (d - k)) * ℓ₀ + γ ≤ k` and `M(n, k) ≥ (n / k)^k`.
  have hM_k : ((n : ℝ) / (k : ℝ)) ^ k ≤ (monomialCount n k : ℝ) :=
    (monomialCount_bounds (show 0 < n by omega) hk (by omega : k ≤ n)).1
  have hnd_le_nk : ((n : ℝ) / (d : ℝ)) ^ γ ≤ ((n : ℝ) / (k : ℝ)) ^ γ :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hk_pos (by exact_mod_cast hkd.le)) hγ
  have hexp_comb :
      ((n : ℝ) / (k : ℝ)) ^ k₀ *
        ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ)) *
        ((n : ℝ) / (k : ℝ)) ^ γ ≤ ((n : ℝ) / (k : ℝ)) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) / (k : ℝ)) k₀,
      ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      ← Real.rpow_natCast ((n : ℝ) / (k : ℝ)) k]
    exact Real.rpow_le_rpow_of_exponent_le hnk_ge1 (by linarith)
  calc (monomialCount n k₀ : ℝ) * (if ℓ₀ = 0 then (1 : ℝ) else (c₀ * n₀ / (ℓ₀ : ℝ)) ^ ℓ₀) *
          ((n : ℝ) / (d : ℝ)) ^ γ
      ≤ ((18 : ℝ) ^ d * ((n : ℝ) / (k : ℝ)) ^ k₀) *
          ((3 * c₀ * B) ^ d * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ))) *
          ((n : ℝ) / (k : ℝ)) ^ γ := by gcongr
    _ = ((18 : ℝ) ^ d * (3 * c₀ * B) ^ d) *
          (((n : ℝ) / (k : ℝ)) ^ k₀ *
            ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ)) *
            ((n : ℝ) / (k : ℝ)) ^ γ) := by ring
    _ ≤ (54 * c₀ * B) ^ d * ((n : ℝ) / (k : ℝ)) ^ k := by
        have hconst : (18 : ℝ) ^ d * (3 * c₀ * B) ^ d = (54 * c₀ * B) ^ d := by
          rw [← mul_pow]; congr 1; ring
        rw [hconst]
        exact mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ ≤ (54 * c₀ * B) ^ d * (monomialCount n k : ℝ) :=
        mul_le_mul_of_nonneg_left hM_k (by positivity)

/-- **Lemma 4.4 (High residue implies lower bounds, via `SP`)** (`lem:sp-final-lb`,
`sec_low_depth_lb.tex:175-211`): given `P = ∑_{i : Fin s} ∏_{j : Fin (ts i)} Q i j` of degree `d`
with `1 ≤ k < d ≤ n₀ ≤ n`, `ℓ = ⌊n d / n₀⌋`, `n₀ ≤ B * (d - k) * (n / k)^{k / (d - k)}` (`B ≥ 1`),
`SP_{k, ℓ}(P) ≥ c_sp * M(n, k) * M(n, ℓ)`, and `residue k (ds i) ≥ γ ≥ 0` for all `i`,
we have `c_sp * ((1728 * B) ^ d)⁻¹ * (n / d)^γ ≤ s`. -/
theorem high_residue_sp_size_lb {n d k s : ℕ} {n₀ B c_sp γ : ℝ}
    (hk : 1 ≤ k) (hkd : k < d) (hdn₀ : (d : ℝ) ≤ n₀) (hn₀n : n₀ ≤ (n : ℝ))
    (hB : 1 ≤ B) (hc_sp : 0 < c_sp) (hγ : 0 ≤ γ)
    (hn₀_le : n₀ ≤ B * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)))
    {ts : Fin s → ℕ} {ds : (i : Fin s) → Fin (ts i) → ℕ}
    {Q : (i : Fin s) → Fin (ts i) → MvPolynomial (Fin n) K}
    (hQ : ∀ i j, (Q i j).IsHomogeneous (ds i j))
    (hpos : ∀ i j, 1 ≤ ds i j)
    (hsum : ∀ i, ∑ j, ds i j = d)
    (hres : ∀ i, γ ≤ residue k (ds i))
    {P : MvPolynomial (Fin n) K}
    (hP : P = ∑ i : Fin s, ∏ j : Fin (ts i), Q i j)
    (hSP : c_sp * (monomialCount n k : ℝ) * (monomialCount n ⌊(n : ℝ) * (d : ℝ) / n₀⌋.toNat : ℝ) ≤
      (shiftedPartialDim k ⌊(n : ℝ) * (d : ℝ) / n₀⌋.toNat P : ℝ)) :
    c_sp * ((1728 * B) ^ d)⁻¹ * ((n : ℝ) / (d : ℝ)) ^ γ ≤ (s : ℝ) := by
  classical
  set ℓ := ⌊(n : ℝ) * (d : ℝ) / n₀⌋.toNat with hℓ_def
  have hd_pos : 0 < d := by omega
  have hdn : d ≤ n := by exact_mod_cast (hdn₀.trans hn₀n)
  have hn_pos : 0 < n := by omega
  have hn₀_pos : (0 : ℝ) < n₀ := lt_of_lt_of_le (by exact_mod_cast hd_pos) hdn₀
  have hℓ_cast : (ℓ : ℝ) = (⌊(n : ℝ) * (d : ℝ) / n₀⌋ : ℝ) := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) / n₀ := by positivity
    dsimp only [ℓ]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
  have hℓ_ge_d : d ≤ ℓ := by
    have h1 : (d : ℝ) ≤ (n : ℝ) * (d : ℝ) / n₀ := by
      rw [le_div_iff₀ hn₀_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have h2 : (d : ℝ) ≤ (ℓ : ℝ) := by
      rw [hℓ_cast]
      exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast h1))
    exact_mod_cast h2
  have hℓ_le_n : ℓ ≤ n := by
    have h1 : (n : ℝ) * (d : ℝ) / n₀ ≤ (n : ℝ) := by
      rw [div_le_iff₀ hn₀_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (ℓ : ℝ) ≤ (n : ℝ) := by
      rw [hℓ_cast]; exact (Int.floor_le _).trans h1
    exact_mod_cast h2
  change c_sp * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) ≤
    (shiftedPartialDim k ℓ P : ℝ) at hSP
  -- Show `s > 0` from `hSP`.
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hP
    rw [hP, shiftedPartialDim_zero, Nat.cast_zero] at hSP
    have hmk : (0 : ℝ) < monomialCount n k := by exact_mod_cast monomialCount_pos hn_pos k
    have hmℓ : (0 : ℝ) < monomialCount n ℓ := by exact_mod_cast monomialCount_pos hn_pos ℓ
    have hprod_pos : 0 < c_sp * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) := by positivity
    linarith
  -- Upper bound `SP_{k, ℓ}(P)` term by term via Proposition 2.6 + Lemma 3.4.
  have hterm_ub : ∀ i : Fin s,
      (shiftedPartialDim k ℓ (∏ j : Fin (ts i), Q i j) : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ ≤
        (1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) := by
    intro i
    have hts_le : ts i ≤ d := by
      have : ts i = ∑ _j : Fin (ts i), 1 := by simp
      rw [this, ← hsum i]
      exact Finset.sum_le_sum fun j _ => hpos i j
    have h34 := shiftedPartialDim_prod_le (hQ i) (by rw [hsum i]; omega)
      (by rw [hsum i]; exact hkd) ℓ
    rw [hsum i] at h34
    -- Bound the `sup` over feasible `(k₀, ℓ₀)` pairs.
    have hsup_le :
        (((feasibleShiftFinset k (ds i)).sup
            (fun p => monomialCount n p.1 * monomialCount n (p.2 + ℓ)) : ℕ) : ℝ) *
            ((n : ℝ) / (d : ℝ)) ^ γ ≤
          (216 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) := by
      have hne : (feasibleShiftFinset k (ds i)).Nonempty :=
        ⟨(0, 0), mem_feasibleShiftFinset_iff.mpr
          (feasibleShiftPair_zero (by rw [hsum i]; exact hkd))⟩
      obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup _ hne
        (fun p => monomialCount n p.1 * monomialCount n (p.2 + ℓ))
      rw [hp_eq]
      have hp_feas := mem_feasibleShiftFinset_iff.mp hp_mem
      have hk₀_le := hp_feas.fst_le
      have hℓ₀_le := hp_feas.snd_le
      have hfeas_res := hp_feas.residue_bound
      rw [hsum i] at hℓ₀_le hfeas_res
      have hfeas : (p.1 : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (p.2 : ℝ) ≤ (k : ℝ) - γ :=
        hfeas_res.trans (by linarith [hres i])
      -- Bound `M(n, p.2 + ℓ) ≤ (if p.2 = 0 then 1 else (4 * n₀ / p.2)^p.2) * M(n, ℓ)`.
      have hM_shift : (monomialCount n (p.2 + ℓ) : ℝ) ≤
          (if p.2 = 0 then (1 : ℝ) else (4 * n₀ / (p.2 : ℝ)) ^ p.2) *
            (monomialCount n ℓ : ℝ) := by
        rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
        · simp [hp2]
        · simp only [hp2.ne', ↓reduceIte]
          rw [Nat.add_comm]
          have hmℓ_pos : (0 : ℝ) < monomialCount n ℓ := by exact_mod_cast monomialCount_pos hn_pos ℓ
          have hrat := (monomialCount_ratio_bounds hp2 (by omega : p.2 ≤ ℓ) hℓ_le_n).2
          have h2n_le : 2 * (n : ℝ) / (ℓ : ℝ) ≤ 4 * n₀ / (p.2 : ℝ) := by
            have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
            have hp2_pos : (0 : ℝ) < p.2 := by exact_mod_cast hp2
            have hfloor : (n : ℝ) * (d : ℝ) / n₀ < (ℓ : ℝ) + 1 := by
              rw [hℓ_cast]; exact Int.lt_floor_add_one _
            have h2ℓ : (n : ℝ) * (d : ℝ) / n₀ ≤ 2 * (ℓ : ℝ) := by
              have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
              linarith
            have hnd_le : (n : ℝ) * (d : ℝ) ≤ 2 * (ℓ : ℝ) * n₀ := by
              rwa [div_le_iff₀ hn₀_pos] at h2ℓ
            have hp2_le_d : (p.2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show p.2 ≤ d by omega)
            rw [div_le_div_iff₀ hℓ_pos hp2_pos]
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hpow : (2 * (n : ℝ) / (ℓ : ℝ)) ^ p.2 ≤ (4 * n₀ / (p.2 : ℝ)) ^ p.2 :=
            pow_le_pow_left₀ (by positivity) h2n_le p.2
          have hdiv : (monomialCount n (ℓ + p.2) : ℝ) / (monomialCount n ℓ : ℝ) ≤
              (4 * n₀ / (p.2 : ℝ)) ^ p.2 := hrat.trans hpow
          rwa [div_le_iff₀ hmℓ_pos] at hdiv
      have hcore := feasible_pair_bound hk hkd hdn hB (by norm_num : (1 : ℝ) ≤ 4) hγ
        hn₀_pos.le hn₀_le hk₀_le hℓ₀_le hfeas
      push_cast
      calc (monomialCount n p.1 : ℝ) * (monomialCount n (p.2 + ℓ) : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ
          ≤ (monomialCount n p.1 : ℝ) *
              ((if p.2 = 0 then (1 : ℝ) else (4 * n₀ / (p.2 : ℝ)) ^ p.2) *
                (monomialCount n ℓ : ℝ)) * ((n : ℝ) / (d : ℝ)) ^ γ := by gcongr
        _ = (monomialCount n p.1 : ℝ) *
              (if p.2 = 0 then (1 : ℝ) else (4 * n₀ / (p.2 : ℝ)) ^ p.2) *
              ((n : ℝ) / (d : ℝ)) ^ γ * (monomialCount n ℓ : ℝ) := by ring
        _ ≤ (54 * 4 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hcore (Nat.cast_nonneg _)
        _ = (216 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) := by ring
    have h2td2 : ((2 ^ ts i * d ^ 2 : ℕ) : ℝ) ≤ (8 : ℝ) ^ d := by
      have hd_le_2d : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
      have h1 : 2 ^ ts i * d ^ 2 ≤ 2 ^ d * (2 ^ d) ^ 2 := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hts_le) (Nat.pow_le_pow_left hd_le_2d 2)
      have h2 : 2 ^ d * (2 ^ d) ^ 2 = 8 ^ d := by
        calc 2 ^ d * (2 ^ d) ^ 2 = (2 * 2 ^ 2) ^ d := by
              rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]
          _ = 8 ^ d := by norm_num
      exact_mod_cast h2 ▸ h1
    have h34R : (shiftedPartialDim k ℓ (∏ j : Fin (ts i), Q i j) : ℝ) ≤
        ((2 ^ ts i * d ^ 2 : ℕ) : ℝ) *
          (((feasibleShiftFinset k (ds i)).sup
            (fun p => monomialCount n p.1 * monomialCount n (p.2 + ℓ)) : ℕ) : ℝ) := by
      exact_mod_cast h34
    calc (shiftedPartialDim k ℓ (∏ j : Fin (ts i), Q i j) : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ
        ≤ ((2 ^ ts i * d ^ 2 : ℕ) : ℝ) *
            ((((feasibleShiftFinset k (ds i)).sup
              (fun p => monomialCount n p.1 * monomialCount n (p.2 + ℓ)) : ℕ) : ℝ) *
              ((n : ℝ) / (d : ℝ)) ^ γ) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h34R (by positivity)
      _ ≤ (8 : ℝ) ^ d * ((216 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) := by
            gcongr
      _ = (1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) := by
            have hconst : (8 : ℝ) ^ d * (216 * B) ^ d = (1728 * B) ^ d := by
              rw [← mul_pow]; congr 1; ring
            rw [← mul_assoc, ← mul_assoc, hconst]
  -- Sum over `i : Fin s` using subadditivity of `SP`.
  have hsum_sp : (shiftedPartialDim k ℓ P : ℝ) ≤
      ∑ i : Fin s, (shiftedPartialDim k ℓ (∏ j : Fin (ts i), Q i j) : ℝ) := by
    rw [hP]
    exact_mod_cast shiftedPartialDim_sum_le k ℓ Finset.univ fun i => ∏ j : Fin (ts i), Q i j
  have htotal :
      c_sp * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ ≤
        (s : ℝ) * ((1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) := by
    calc c_sp * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ
        ≤ (shiftedPartialDim k ℓ P : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ :=
          mul_le_mul_of_nonneg_right hSP (by positivity)
      _ ≤ (∑ i : Fin s, (shiftedPartialDim k ℓ (∏ j : Fin (ts i), Q i j) : ℝ)) *
            ((n : ℝ) / (d : ℝ)) ^ γ :=
          mul_le_mul_of_nonneg_right hsum_sp (by positivity)
      _ = ∑ i : Fin s, (shiftedPartialDim k ℓ (∏ j : Fin (ts i), Q i j) : ℝ) *
            ((n : ℝ) / (d : ℝ)) ^ γ := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : Fin s, ((1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) :=
          Finset.sum_le_sum fun i _ => hterm_ub i
      _ = (s : ℝ) * ((1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) := by
          simp
  have hden_pos : (0 : ℝ) < (1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) := by
    have hmk : (0 : ℝ) < monomialCount n k := by exact_mod_cast monomialCount_pos hn_pos k
    have hmℓ : (0 : ℝ) < monomialCount n ℓ := by exact_mod_cast monomialCount_pos hn_pos ℓ
    positivity
  have h1 : c_sp * ((1728 * B) ^ d)⁻¹ * ((n : ℝ) / (d : ℝ)) ^ γ *
      ((1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) ≤
      (s : ℝ) * ((1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) := by
    have hrew : c_sp * ((1728 * B) ^ d)⁻¹ * ((n : ℝ) / (d : ℝ)) ^ γ *
        ((1728 * B) ^ d * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) =
        c_sp * (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ := by
      have hne : (1728 * B) ^ d ≠ 0 := by positivity
      field_simp [hne]
    rw [hrew]
    exact htotal
  exact le_of_mul_le_mul_right h1 hden_pos

/-- **Lemma 4.5 (High residue implies lower bounds, via `APP`)** (`lem:app-final-lb` /
`lem:ckt_APP`, `sec_low_depth_lb.tex:214-219`, `app_low_depth_lb.tex:43-58`): given
`P = ∑_{i : Fin s} ∏_{j : Fin (ts i)} Q i j` of degree `d` with `1 ≤ k < d ≤ n₀ ≤ n`,
`(n₀ : ℝ) ≤ B * (d - k) * (n / k)^{k / (d - k)}` (`B ≥ 1`), `APP_{k, n₀}(P) ≥ c_app * M(n, k)`,
and `residue k (ds i) ≥ γ ≥ 0` for all `i`, we have
`c_app * ((2592 * B) ^ d)⁻¹ * (n / d)^γ ≤ s`. -/
theorem high_residue_app_size_lb {n d k n₀ s : ℕ} {B c_app γ : ℝ}
    (hk : 1 ≤ k) (hkd : k < d) (hdn₀ : d ≤ n₀) (hn₀n : n₀ ≤ n)
    (hB : 1 ≤ B) (hc_app : 0 < c_app) (hγ : 0 ≤ γ)
    (hn₀_le : (n₀ : ℝ) ≤
      B * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)))
    {ts : Fin s → ℕ} {ds : (i : Fin s) → Fin (ts i) → ℕ}
    {Q : (i : Fin s) → Fin (ts i) → MvPolynomial (Fin n) K}
    (hQ : ∀ i j, (Q i j).IsHomogeneous (ds i j))
    (hpos : ∀ i j, 1 ≤ ds i j)
    (hsum : ∀ i, ∑ j, ds i j = d)
    (hres : ∀ i, γ ≤ residue k (ds i))
    {P : MvPolynomial (Fin n) K}
    (hP : P = ∑ i : Fin s, ∏ j : Fin (ts i), Q i j)
    (hAPP : c_app * (monomialCount n k : ℝ) ≤ (affineProjPartialDim k n₀ P : ℝ)) :
    c_app * ((2592 * B) ^ d)⁻¹ * ((n : ℝ) / (d : ℝ)) ^ γ ≤ (s : ℝ) := by
  classical
  have hd_pos : 0 < d := by omega
  have hdn : d ≤ n := hdn₀.trans hn₀n
  have hn_pos : 0 < n := by omega
  have hn₀_pos : 0 < n₀ := lt_of_lt_of_le hd_pos hdn₀
  have hterm_ub : ∀ i : Fin s,
      (affineProjPartialDim k n₀ (∏ j : Fin (ts i), Q i j) : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ ≤
        (2592 * B) ^ d * (monomialCount n k : ℝ) := by
    intro i
    have hts_le : ts i ≤ d := by
      have : ts i = ∑ _j : Fin (ts i), 1 := by simp
      rw [this, ← hsum i]
      exact Finset.sum_le_sum fun j _ => hpos i j
    have h34 := affineProjPartialDim_prod_le (hQ i) (by rw [hsum i]; omega)
      (by rw [hsum i]; exact hkd) n₀
    rw [hsum i] at h34
    have hsup_le :
        (((feasibleShiftFinset k (ds i)).sup
            (fun p => monomialCount n p.1 * monomialCount n₀ p.2) : ℕ) : ℝ) *
            ((n : ℝ) / (d : ℝ)) ^ γ ≤
          (324 * B) ^ d * (monomialCount n k : ℝ) := by
      have hne : (feasibleShiftFinset k (ds i)).Nonempty :=
        ⟨(0, 0), mem_feasibleShiftFinset_iff.mpr
          (feasibleShiftPair_zero (by rw [hsum i]; exact hkd))⟩
      obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup _ hne
        (fun p => monomialCount n p.1 * monomialCount n₀ p.2)
      rw [hp_eq]
      have hp_feas := mem_feasibleShiftFinset_iff.mp hp_mem
      have hk₀_le := hp_feas.fst_le
      have hℓ₀_le := hp_feas.snd_le
      have hfeas_res := hp_feas.residue_bound
      rw [hsum i] at hℓ₀_le hfeas_res
      have hfeas : (p.1 : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (p.2 : ℝ) ≤ (k : ℝ) - γ :=
        hfeas_res.trans (by linarith [hres i])
      have hMn₀ : (monomialCount n₀ p.2 : ℝ) ≤
          (if p.2 = 0 then (1 : ℝ) else (6 * (n₀ : ℝ) / (p.2 : ℝ)) ^ p.2) := by
        rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
        · simp [hp2]
        · simp only [hp2.ne', ↓reduceIte]
          exact (monomialCount_bounds hn₀_pos hp2 (by omega : p.2 ≤ n₀)).2
      have hcore := feasible_pair_bound hk hkd hdn hB (by norm_num : (1 : ℝ) ≤ 6) hγ
        (Nat.cast_nonneg n₀) hn₀_le hk₀_le hℓ₀_le hfeas
      push_cast
      calc (monomialCount n p.1 : ℝ) * (monomialCount n₀ p.2 : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ
          ≤ (monomialCount n p.1 : ℝ) *
              (if p.2 = 0 then (1 : ℝ) else (6 * (n₀ : ℝ) / (p.2 : ℝ)) ^ p.2) *
              ((n : ℝ) / (d : ℝ)) ^ γ := by gcongr
        _ ≤ (54 * 6 * B) ^ d * (monomialCount n k : ℝ) := hcore
        _ = (324 * B) ^ d * (monomialCount n k : ℝ) := by ring
    have h2td2 : ((2 ^ ts i * d ^ 2 : ℕ) : ℝ) ≤ (8 : ℝ) ^ d := by
      have hd_le_2d : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
      have h1 : 2 ^ ts i * d ^ 2 ≤ 2 ^ d * (2 ^ d) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hts_le) (Nat.pow_le_pow_left hd_le_2d 2)
      have h2 : 2 ^ d * (2 ^ d) ^ 2 = 8 ^ d := by
        calc 2 ^ d * (2 ^ d) ^ 2 = (2 * 2 ^ 2) ^ d := by
              rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]
          _ = 8 ^ d := by norm_num
      exact_mod_cast h2 ▸ h1
    have h34R : (affineProjPartialDim k n₀ (∏ j : Fin (ts i), Q i j) : ℝ) ≤
        ((2 ^ ts i * d ^ 2 : ℕ) : ℝ) *
          (((feasibleShiftFinset k (ds i)).sup
            (fun p => monomialCount n p.1 * monomialCount n₀ p.2) : ℕ) : ℝ) := by
      exact_mod_cast h34
    calc (affineProjPartialDim k n₀ (∏ j : Fin (ts i), Q i j) : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ
        ≤ ((2 ^ ts i * d ^ 2 : ℕ) : ℝ) *
            ((((feasibleShiftFinset k (ds i)).sup
              (fun p => monomialCount n p.1 * monomialCount n₀ p.2) : ℕ) : ℝ) *
              ((n : ℝ) / (d : ℝ)) ^ γ) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h34R (by positivity)
      _ ≤ (8 : ℝ) ^ d * ((324 * B) ^ d * (monomialCount n k : ℝ)) := by gcongr
      _ = (2592 * B) ^ d * (monomialCount n k : ℝ) := by
            have hconst : (8 : ℝ) ^ d * (324 * B) ^ d = (2592 * B) ^ d := by
              rw [← mul_pow]; congr 1; ring
            rw [← mul_assoc, hconst]
  have hsum_app : (affineProjPartialDim k n₀ P : ℝ) ≤
      ∑ i : Fin s, (affineProjPartialDim k n₀ (∏ j : Fin (ts i), Q i j) : ℝ) := by
    rw [hP]
    exact_mod_cast affineProjPartialDim_sum_le k n₀ Finset.univ fun i => ∏ j : Fin (ts i), Q i j
  have htotal :
      c_app * (monomialCount n k : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ ≤
        (s : ℝ) * ((2592 * B) ^ d * (monomialCount n k : ℝ)) := by
    calc c_app * (monomialCount n k : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ
        ≤ (affineProjPartialDim k n₀ P : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ :=
          mul_le_mul_of_nonneg_right hAPP (by positivity)
      _ ≤ (∑ i : Fin s, (affineProjPartialDim k n₀ (∏ j : Fin (ts i), Q i j) : ℝ)) *
            ((n : ℝ) / (d : ℝ)) ^ γ :=
          mul_le_mul_of_nonneg_right hsum_app (by positivity)
      _ = ∑ i : Fin s, (affineProjPartialDim k n₀ (∏ j : Fin (ts i), Q i j) : ℝ) *
            ((n : ℝ) / (d : ℝ)) ^ γ := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : Fin s, ((2592 * B) ^ d * (monomialCount n k : ℝ)) :=
          Finset.sum_le_sum fun i _ => hterm_ub i
      _ = (s : ℝ) * ((2592 * B) ^ d * (monomialCount n k : ℝ)) := by simp
  have hden_pos : (0 : ℝ) < (2592 * B) ^ d * (monomialCount n k : ℝ) := by
    have hmk : (0 : ℝ) < monomialCount n k := by exact_mod_cast monomialCount_pos hn_pos k
    positivity
  have h1 : c_app * ((2592 * B) ^ d)⁻¹ * ((n : ℝ) / (d : ℝ)) ^ γ *
      ((2592 * B) ^ d * (monomialCount n k : ℝ)) ≤
      (s : ℝ) * ((2592 * B) ^ d * (monomialCount n k : ℝ)) := by
    have hrew : c_app * ((2592 * B) ^ d)⁻¹ * ((n : ℝ) / (d : ℝ)) ^ γ *
        ((2592 * B) ^ d * (monomialCount n k : ℝ)) =
        c_app * (monomialCount n k : ℝ) * ((n : ℝ) / (d : ℝ)) ^ γ := by
      have hne : (2592 * B) ^ d ≠ 0 := by positivity
      field_simp [hne]
    rw [hrew]
    exact htotal
  exact le_of_mul_le_mul_right h1 hden_pos

end ResidueToLowerBound

end Papers.arxiv_2211_07691
