module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Antoine Maillard, Nikita
   Zhivotovskiy, "A remark on Kashin's discrepancy argument and partial coloring in the Komlós
   conjecture", arXiv:2206.08734, https://arxiv.org/abs/2206.08734. Original paper copyright (c)
   2022 Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy (retained under CC BY 4.0),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08734.KashinPartial

/-!
# Proof-Step Counterexamples and Repaired Bounds for arXiv:2206.08734

Machine-checked Lean 4 counterexamples on genuine carriers satisfying all standing and local
assumptions for the nonzero integer-point counting step at line 176 of
`main.tex` (in the proof of Theorem 1), paired with the
repaired floor-adjusted bound from `Papers.arxiv_2206_08734.KashinPartial`.

## Main declarations

- `Papers.arxiv_2206_08734.kashin_erratum_nonzero_int_count_counterexample`: counterexample at
  $n = 1$, $m = 1$, $x_1 = 0$, showing all hypotheses of Theorem 1 and the dilated
  volume lower bound hold, yet $(2 - \delta) E_\lambda$ contains only $2$ nonzero integer points
  ($\pm 1$), strictly fewer than $2(2 - \delta)^1 (1 - \delta)^1 = 3.9402$.
- `Papers.arxiv_2206_08734.vanDerCorput_real_factor_rect_counterexample`: planar counterexample
  $K = [-0.99, 0.99] \times [-3.94, 3.94] \subseteq \mathbb{R}^2$ showing that the real-factor
  version of Van der Corput's convex body theorem likewise requires the floor $\lfloor \alpha
  \rfloor$: $\mathrm{vol}(K) = 15.6024 > 2^2 (2 - \delta)^2 (1 - \delta)^2 = 15.52517604$, yet
  $K \cap (\mathbb{Z}^2 \setminus \{0\})$ has cardinality $6 < 7.76258802 = 2(2 - \delta)^2 (1 -
  \delta)^2$ (attaining $2 \lfloor (2 - \delta)^2 (1 - \delta)^2 \rfloor = 6$).
- `Papers.arxiv_2206_08734.kashin_erratum_repaired_step`: verification that replacing
  $2(2 - \delta)^n (1 - \delta)^n$ by $2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$ holds for
  all $m, n \ge 1$ with $\sum_{i=1}^m \|x_i\|_2^2 \le m$, strictly exceeds $(12 e)^{n/6}$ for all
  $n \ge 1$ (completing the counting comparison), and attains exact equality $2 = 2$ at $n = 1$.

## Source correspondence

Corresponds to `main.tex` (lines 172–180, proof of Theorem 1):
- Line 176 (unfloored lower bound $2(2 - \delta)^n (1 - \delta)^n$):
  `Papers.arxiv_2206_08734.kashin_erratum_nonzero_int_count_counterexample`,
  `Papers.arxiv_2206_08734.vanDerCorput_real_factor_rect_counterexample`.
- Lines 176–180 (repaired floor-adjusted count and exponential comparison):
  `Papers.arxiv_2206_08734.kashin_erratum_repaired_step`.

See `Papers/arxiv_2206_08734/README.md` (`## Formalization Notes`) for full discussion.
-/

public section

namespace Papers.arxiv_2206_08734

open scoped Pointwise

/-- Counterexample at $n = 1$, $m = 1$, $x_1 = 0$ to the unfloored nonzero integer-point lower
bound $2(2 - \delta)^n (1 - \delta)^n$ in the proof of Kashin's partial coloring theorem: all
hypotheses on $x$, $\delta = 1/100$, $\lambda = 1/10$, convexity, symmetry, compactness, and the
dilated volume bound $\mathrm{vol}((2 - \delta) E_\lambda) > 2(2 - \delta)(1 - \delta)$ hold, yet
$(2 - \delta) E_\lambda \cap (\mathbb{Z} \setminus \{0\}) = \{-1, 1\}$ has cardinality
$2 < 3.9402 = 2(2 - \delta)(1 - \delta)$. -/
theorem kashin_erratum_nonzero_int_count_counterexample :
    let x : Fin 1 → Fin 1 → ℝ := 0
    let S₁ : Set (Fin 1 → ℤ) :=
      {z : Fin 1 → ℤ | z ≠ 0 ∧
        (fun j ↦ (z j : ℝ)) ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda}
    (∑ i : Fin 1, ‖WithLp.toLp 2 (x i)‖ ^ 2 ≤ (1 : ℝ)) ∧
      (1 - kashinDelta < (1 + kashinLambda ^ 2) ^ (-(1 : ℝ) / 2)) ∧
      Convex ℝ ((2 - kashinDelta) • kashinLevelSet x kashinLambda) ∧
      (∀ y ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda,
        -y ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda) ∧
      IsCompact ((2 - kashinDelta) • kashinLevelSet x kashinLambda) ∧
      ((2 : ℝ) ^ 1 * (2 - kashinDelta) ^ 1 * (1 - kashinDelta) ^ 1 <
        MeasureTheory.volume.real ((2 - kashinDelta) • kashinLevelSet x kashinLambda)) ∧
      S₁ = ({![-1], ![1]} : Set (Fin 1 → ℤ)) ∧
      S₁.Finite ∧
      S₁.ncard = 2 ∧
      (S₁.ncard : ℝ) < 2 * (2 - kashinDelta) ^ 1 * (1 - kashinDelta) ^ 1 := by
  intro x S₁
  have hx : ∑ i : Fin 1, ‖WithLp.toLp 2 (x i)‖ ^ 2 ≤ (1 : ℝ) := by
    simp [x]
  have hdelta_pos : 0 < 1 - kashinDelta := by norm_num [kashinDelta_def]
  have hlam_cond : 1 - kashinDelta < (1 + kashinLambda ^ 2) ^ (-(1 : ℝ) / 2) := by
    have hsqrt_pos : 0 < Real.sqrt (1 + kashinLambda ^ 2) := by positivity
    have hsqrt_lt : Real.sqrt (1 + kashinLambda ^ 2) < (1 - kashinDelta)⁻¹ := by
      rw [Real.sqrt_lt' (by positivity)]
      norm_num [kashinDelta_def, kashinLambda_def]
    have hrpow :
        (1 + kashinLambda ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + kashinLambda ^ 2))⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
    rw [hrpow, inv_eq_one_div, lt_div_iff₀ hsqrt_pos]
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hdelta_pos
    rwa [mul_inv_cancel₀ hdelta_pos.ne'] at hmul
  have hconv : Convex ℝ ((2 - kashinDelta) • kashinLevelSet x kashinLambda) :=
    (convex_kashinLevelSet x kashinLambda).smul (2 - kashinDelta)
  have hsymm :
      ∀ y ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda,
        -y ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda := by
    rintro y ⟨w, hw, rfl⟩
    exact ⟨-w, neg_mem_kashinLevelSet hw, smul_neg _ w⟩
  have hcpt : IsCompact ((2 - kashinDelta) • kashinLevelSet x kashinLambda) :=
    (isCompact_kashinLevelSet x kashinLambda).smul (2 - kashinDelta)
  have hvol :
      (2 : ℝ) ^ 1 * (2 - kashinDelta) ^ 1 * (1 - kashinDelta) ^ 1 <
        MeasureTheory.volume.real ((2 - kashinDelta) • kashinLevelSet x kashinLambda) := by
    simpa [mul_assoc] using
      two_pow_mul_dilated_lt_volume_real_dilated_kashinLevelSet
        (m := 1) (n := 1) le_rfl le_rfl x (by simpa using hx)
  have hc_pos : 0 < 2 - kashinDelta := by norm_num [kashinDelta_def]
  have hS₁_eq : S₁ = ({![-1], ![1]} : Set (Fin 1 → ℤ)) := by
    ext z
    simp only [S₁, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_ne, w, hw, hwz⟩
      have hw0 : |w 0| ≤ 1 := (mem_kashinLevelSet_iff.mp hw).1 0
      have hz0_eq : (2 - kashinDelta) * w 0 = (z 0 : ℝ) := congrFun hwz 0
      have habs_lt : |(z 0 : ℝ)| < 2 := by
        calc
          |(z 0 : ℝ)| = |(2 - kashinDelta) * w 0| := by rw [hz0_eq]
          _ = (2 - kashinDelta) * |w 0| := by rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ (2 - kashinDelta) * 1 := by gcongr
          _ < 2 := by norm_num [kashinDelta_def]
      have habs_int : |z 0| < 2 := by exact_mod_cast habs_lt
      rw [abs_lt] at habs_int
      have hz0_ne : z 0 ≠ 0 := fun h0 ↦ hz_ne (by ext j; fin_cases j; exact h0)
      have hz0_cases : z 0 = -1 ∨ z 0 = 1 := by omega
      rcases hz0_cases with h | h
      · exact Or.inl (by ext j; fin_cases j; exact h)
      · exact Or.inr (by ext j; fin_cases j; exact h)
    · rintro (rfl | rfl)
      · refine ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0,
          fun j ↦ (-(1 : ℝ)) / (2 - kashinDelta), ?_, ?_⟩
        · rw [mem_kashinLevelSet_iff]
          refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
          · fin_cases j
            rw [abs_div, abs_neg, abs_one, abs_of_pos hc_pos]
            norm_num [kashinDelta_def]
          · simp only [x, Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
            have hlam_nonneg : 0 ≤ 1 / kashinLambda := by norm_num [kashinLambda_def]
            exact mul_nonneg hlam_nonneg (Real.sqrt_nonneg _)
        · ext j
          fin_cases j
          change (2 - kashinDelta) * (-(1 : ℝ) / (2 - kashinDelta)) = ((-1 : ℤ) : ℝ)
          rw [mul_div_cancel₀ _ hc_pos.ne']
          norm_num
      · refine ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0,
          fun j ↦ (1 : ℝ) / (2 - kashinDelta), ?_, ?_⟩
        · rw [mem_kashinLevelSet_iff]
          refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
          · fin_cases j
            rw [abs_div, abs_one, abs_of_pos hc_pos]
            norm_num [kashinDelta_def]
          · simp only [x, Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
            have hlam_nonneg : 0 ≤ 1 / kashinLambda := by norm_num [kashinLambda_def]
            exact mul_nonneg hlam_nonneg (Real.sqrt_nonneg _)
        · ext j
          fin_cases j
          change (2 - kashinDelta) * ((1 : ℝ) / (2 - kashinDelta)) = ((1 : ℤ) : ℝ)
          rw [mul_div_cancel₀ _ hc_pos.ne']
          norm_num
  have hS₁_fin : S₁.Finite := hS₁_eq ▸ Set.toFinite _
  have hS₁_ncard : S₁.ncard = 2 := by
    rw [hS₁_eq, Set.ncard_pair]
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hS₁_lt : (S₁.ncard : ℝ) < 2 * (2 - kashinDelta) ^ 1 * (1 - kashinDelta) ^ 1 := by
    rw [hS₁_ncard]
    norm_num [kashinDelta_def]
  exact ⟨hx, hlam_cond, hconv, hsymm, hcpt, hvol, hS₁_eq, hS₁_fin, hS₁_ncard, hS₁_lt⟩

/-- Planar counterexample showing that the general real-factor version of Van der Corput's convex
body theorem requires the floor $\lfloor \alpha \rfloor$ rather than $\alpha$: the compact,
convex, origin-symmetric rectangle
$K = [-99/100, 99/100] \times [-394/100, 394/100] \subseteq \mathbb{R}^2$ satisfies
$2^2 (2 - \delta)^2 (1 - \delta)^2 < \mathrm{vol}(K)$ ($15.52517604 < 15.6024$), yet its nonzero
integer point set $\{(0, \pm 1), (0, \pm 2), (0, \pm 3)\}$ has cardinality $6$, strictly less than
$2 (2 - \delta)^2 (1 - \delta)^2 = 7.76258802$ (and matching
$2 \lfloor (2 - \delta)^2 (1 - \delta)^2 \rfloor = 6$). -/
theorem vanDerCorput_real_factor_rect_counterexample :
    let K : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | |y 0| ≤ 99 / 100 ∧ |y 1| ≤ 394 / 100}
    let S₂ : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | z ≠ 0 ∧ (fun j ↦ (z j : ℝ)) ∈ K}
    IsCompact K ∧
      Convex ℝ K ∧
      (∀ y ∈ K, -y ∈ K) ∧
      ((2 : ℝ) ^ 2 * ((2 - kashinDelta) ^ 2 * (1 - kashinDelta) ^ 2) <
        MeasureTheory.volume.real K) ∧
      S₂ = ({![0, -3], ![0, -2], ![0, -1], ![0, 1], ![0, 2], ![0, 3]} : Set (Fin 2 → ℤ)) ∧
      S₂.Finite ∧
      S₂.ncard = 6 ∧
      (S₂.ncard : ℝ) < 2 * (2 - kashinDelta) ^ 2 * (1 - kashinDelta) ^ 2 ∧
      2 * Nat.floor ((2 - kashinDelta) ^ 2 * (1 - kashinDelta) ^ 2) = S₂.ncard := by
  intro K S₂
  let a : Fin 2 → ℝ := ![-(99 / 100), -(394 / 100)]
  let b : Fin 2 → ℝ := ![99 / 100, 394 / 100]
  have hK_pi : K = Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (a i) (b i) := by
    ext y
    simp only [K, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Icc, a, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_le]
  have hcpt : IsCompact K := by
    rw [hK_pi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hconv : Convex ℝ K := by
    rw [hK_pi]
    exact convex_pi fun _ _ ↦ convex_Icc _ _
  have hsymm : ∀ y ∈ K, -y ∈ K := fun y hy ↦ ⟨by simpa using hy.1, by simpa using hy.2⟩
  have hK_Icc : K = Set.Icc a b := hK_pi.trans (Set.pi_univ_Icc a b)
  have hvol_K : MeasureTheory.volume.real K = 156024 / 10000 := by
    rw [MeasureTheory.measureReal_def, hK_Icc, Real.volume_Icc_pi, Fin.prod_univ_two]
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_neg_eq_add]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hvol :
      (2 : ℝ) ^ 2 * ((2 - kashinDelta) ^ 2 * (1 - kashinDelta) ^ 2) <
        MeasureTheory.volume.real K := by
    rw [hvol_K]
    norm_num [kashinDelta_def]
  let vals : Finset ℤ := {-3, -2, -1, 1, 2, 3}
  let f : ℤ → (Fin 2 → ℤ) := fun k ↦ ![0, k]
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by simpa [f] using congrFun h 1
  have hS₂_finset : S₂ = ((vals.image f : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    ext z
    simp only [S₂, Set.mem_ofPred_eq, K, Finset.coe_image, Set.mem_image, Finset.mem_coe, vals,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz_ne, hz0, hz1⟩
      have h0_int : |z 0| < 1 := by
        exact_mod_cast (lt_of_le_of_lt hz0 (by norm_num : (99 / 100 : ℝ) < 1))
      have h1_int : |z 1| < 4 := by
        exact_mod_cast (lt_of_le_of_lt hz1 (by norm_num : (394 / 100 : ℝ) < 4))
      rw [abs_lt] at h0_int h1_int
      have hz0_eq : z 0 = 0 := by omega
      have hz1_ne : z 1 ≠ 0 := fun h1 ↦ hz_ne (by ext j; fin_cases j <;> simp [hz0_eq, h1])
      refine ⟨z 1, by omega, ?_⟩
      ext j
      fin_cases j <;> simp [f, hz0_eq]
    · rintro ⟨k, hk, rfl⟩
      have hk_ne : k ≠ 0 := by omega
      have hk_abs : |k| ≤ 3 := abs_le.mpr (by omega)
      refine ⟨fun h ↦ hk_ne (by simpa [f] using congrFun h 1), ?_, ?_⟩
      · simp [f]
        norm_num
      · simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hk_real : |(k : ℝ)| ≤ 3 := by exact_mod_cast hk_abs
        linarith
  have hS₂_eq :
      S₂ = ({![0, -3], ![0, -2], ![0, -1], ![0, 1], ![0, 2], ![0, 3]} : Set (Fin 2 → ℤ)) := by
    rw [hS₂_finset]
    simp only [vals, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton, f]
  have hS₂_fin : S₂.Finite := hS₂_finset ▸ Finset.finite_toSet _
  have hS₂_ncard : S₂.ncard = 6 := by
    rw [hS₂_finset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj]
    decide
  have hS₂_lt : (S₂.ncard : ℝ) < 2 * (2 - kashinDelta) ^ 2 * (1 - kashinDelta) ^ 2 := by
    rw [hS₂_ncard]
    norm_num [kashinDelta_def]
  have hfloor_val : Nat.floor ((2 - kashinDelta) ^ 2 * (1 - kashinDelta) ^ 2) = 3 :=
    (Nat.floor_eq_iff (by positivity)).mpr
      ⟨by norm_num [kashinDelta_def], by norm_num [kashinDelta_def]⟩
  have hfloor_eq :
      2 * Nat.floor ((2 - kashinDelta) ^ 2 * (1 - kashinDelta) ^ 2) = S₂.ncard := by
    rw [hfloor_val, hS₂_ncard]
  exact ⟨hcpt, hconv, hsymm, hvol, hS₂_eq, hS₂_fin, hS₂_ncard, hS₂_lt, hfloor_eq⟩

/-- Repaired counting step for Kashin's partial coloring theorem: for all $m, n \ge 1$ and
$x_1, \dots, x_m \in \mathbb{R}^n$ with $\sum_{i=1}^m \|x_i\|_2^2 \le m$, the nonzero integer
points in $(2 - \delta) E_\lambda$ form a finite set of cardinality at least
$2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$ (exceeding $|\{z \in \{-1, 0, 1\}^n : \|z\|_1 \le
n / 6\}|$), for all $n \ge 1$ the exponential upper bound satisfies
$(12 e)^{n/6} < 2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$, and at $n = 1$, $m = 1$,
$x_1 = 0$ the repaired lower bound achieves exact equality $2 = 2$. -/
theorem kashin_erratum_repaired_step :
    (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ x : Fin m → Fin n → ℝ,
      (∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2 ≤ (m : ℝ)) →
      let S : Set (Fin n → ℤ) :=
        {z : Fin n → ℤ | z ≠ 0 ∧
          (fun j ↦ (z j : ℝ)) ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda}
      S.Finite ∧
        2 * Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) ≤ S.ncard ∧
        (smallL1PartialSignVecs n).card < S.ncard) ∧
      (∀ (n : ℕ), 1 ≤ n →
        (12 * Real.exp 1) ^ ((n : ℝ) / 6) <
          (2 * Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) : ℝ)) ∧
      (let S₁ : Set (Fin 1 → ℤ) :=
        {z : Fin 1 → ℤ | z ≠ 0 ∧
          (fun j ↦ (z j : ℝ)) ∈
            (2 - kashinDelta) • kashinLevelSet (0 : Fin 1 → Fin 1 → ℝ) kashinLambda}
      2 * Nat.floor ((2 - kashinDelta) ^ 1 * (1 - kashinDelta) ^ 1) = 2 ∧
        S₁.ncard = 2 ∧
        2 * Nat.floor ((2 - kashinDelta) ^ 1 * (1 - kashinDelta) ^ 1) = S₁.ncard) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hm hn x hx S
    obtain ⟨hfin, hle⟩ := two_mul_floor_le_ncard_nonzero_int_mem_dilated_kashinLevelSet hm hn x hx
    refine ⟨hfin, hle, ?_⟩
    have h1 := card_smallL1PartialSignVecs_le_twelve_exp n
    have h2 := twelve_mul_exp_rpow_lt_two_mul_floor hn
    have h3 : (2 * Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) : ℝ) ≤
        (S.ncard : ℝ) := by
      exact_mod_cast hle
    exact_mod_cast (h1.trans_lt (h2.trans_le h3))
  · intro n hn
    exact twelve_mul_exp_rpow_lt_two_mul_floor hn
  · have hfloor1 : 2 * Nat.floor ((2 - kashinDelta) ^ 1 * (1 - kashinDelta) ^ 1) = 2 := by
      have h1 : Nat.floor ((2 - kashinDelta) ^ 1 * (1 - kashinDelta) ^ 1) = 1 :=
        (Nat.floor_eq_iff (by norm_num [kashinDelta_def])).mpr
          ⟨by norm_num [kashinDelta_def], by norm_num [kashinDelta_def]⟩
      rw [h1]
    obtain ⟨-, -, -, -, -, -, -, -, hncard1, -⟩ :=
      kashin_erratum_nonzero_int_count_counterexample
    refine ⟨hfloor1, hncard1, ?_⟩
    rw [hfloor1, hncard1]

end Papers.arxiv_2206_08734
