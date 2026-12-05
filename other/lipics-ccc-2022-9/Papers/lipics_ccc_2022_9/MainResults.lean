module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors",
   lipics-ccc-2022-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.9. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_9.Defs
public import Papers.lipics_ccc_2022_9.UpperBounds
public import Papers.lipics_ccc_2022_9.Differential
public import Papers.lipics_ccc_2022_9.RecursiveDecomp
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.AlgebraicGeometry.Variety.Constructible

/-!
# Main Asymptotic, Lower-Bound, and Non-Additivity Theorems

Assembly of Theorems 1, 3, 4, 6, 24, 28, and 29 plus non-degenerate joint-hypothesis witnesses
for Harm Derksen, Visu Makam, and Jeroen Zuiddam,
*Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors*
(LIPIcs CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.9`).
-/

public section

namespace Papers.lipics_ccc_2022_9

open PiTensorProduct

/-! ### Explicit generic subrank lower bounds (Theorems 24 and 3) -/

section LowerBounds

/-- **Theorem 24**: If `d ≥ 1` and `n - 3d ≥ 3d²`, then `Q(n, n, n) ≥ 3d` (`paper.md:637`). -/
theorem theorem_24 {K : Type*} [Field K] [Infinite K] {d n : ℕ} (hd : 0 < d)
    (hn : 3 * d ^ 2 ≤ n - 3 * d) :
    3 * d ≤ genericSubrank K (cubeDims 3 n) := by
  let m : ℕ := 3 * d + 3 * d ^ 2
  have hsq_pos : 1 ≤ 3 * d ^ 2 := by nlinarith
  have hm_le : m ≤ n := by omega
  have hr : ∀ i : Fin 3, 3 * d ≤ threeDims m m m i := fun i ↦ by
    fin_cases i <;> simp [m]
  have hdim : ∀ i : Fin 3, threeDims m m m i - 3 * d ≤ (3 * d) ^ 2 := fun i ↦ by
    fin_cases i <;> change m - 3 * d ≤ (3 * d) ^ 2 <;>
      simp only [m, Nat.add_sub_cancel_left] <;> nlinarith
  have hcov_eq : (fun i : Fin 3 ↦ threeDims m m m i - 3 * d) = fun _ ↦ 3 * d ^ 2 := by
    ext i; fin_cases i <;> simp [m]
  have hcov : HasGenericSliceCover K (cubeDims 3 (3 * d))
      (fun i ↦ threeDims m m m i - 3 * d) := by
    rw [hcov_eq]
    exact lemma_23 hd
  have hm_sub : 3 * d ≤ genericSubrank K (threeDims m m m) := theorem_13 hr hdim hcov
  have hmono : genericSubrank K (threeDims m m m) ≤ genericSubrank K (cubeDims 3 n) :=
    genericSubrank_mono_of_le (by decide) fun i ↦ by
      fin_cases i <;> simpa using hm_le
  exact hm_sub.trans hmono

/-- Higher-order analogue of Theorem 24 (`paper.md:643`): if `k ≥ 3`, `d ≥ 1`, and
`k * d + k ^ (k - 2) * d ^ (k - 1) ≤ n`, then `Q(n, ..., n) ≥ k * d`. -/
theorem theorem_24_general {K : Type*} [Field K] [Infinite K] {k d n : ℕ} (hk : 3 ≤ k)
    (hd : 0 < d) (hn : k * d + k ^ (k - 2) * d ^ (k - 1) ≤ n) :
    k * d ≤ genericSubrank K (cubeDims k n) := by
  have hblow := lemma_23_general (cubeDims k k) (fun _ ↦ k ^ (k - 2)) hd (lemma_27 (K := K) hk)
  have hcover : HasGenericSliceCover K (cubeDims k (k * d))
      (fun _ ↦ k ^ (k - 2) * d ^ (k - 1)) := by
    have hmul : (fun _ : Fin k ↦ d * k) = cubeDims k (k * d) := by
      ext _; simp [mul_comm]
    have ha : (fun _ : Fin k ↦ d ^ (k - 1) * k ^ (k - 2)) =
        fun _ ↦ k ^ (k - 2) * d ^ (k - 1) := by
      ext _; ring
    rw [← hmul, ← ha]
    exact (hasGenericTensorDecomp_iff.mp hblow).2
  let m : ℕ := k * d + k ^ (k - 2) * d ^ (k - 1)
  have hm_le : m ≤ n := hn
  have hr : ∀ _ : Fin k, k * d ≤ cubeDims k m ‹_› := fun _ ↦ by simp [m]
  have hdim : ∀ i : Fin k, cubeDims k m i - k * d ≤ (k * d) ^ (k - 1) := fun _ ↦ by
    have hm_sub : m - k * d = k ^ (k - 2) * d ^ (k - 1) := by simp [m]
    change m - k * d ≤ (k * d) ^ (k - 1)
    rw [hm_sub, mul_pow]
    refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hcov_eq : (fun i : Fin k ↦ cubeDims k m i - k * d) =
      fun _ ↦ k ^ (k - 2) * d ^ (k - 1) := by
    ext _; simp [m]
  have hm_sub : k * d ≤ genericSubrank K (cubeDims k m) :=
    theorem_13_general (by omega) hr hdim (by rwa [hcov_eq])
  exact hm_sub.trans (genericSubrank_mono_of_le (by rw [Fintype.card_fin]; omega) fun _ ↦ hm_le)

/-- **Theorem 3**: `Q(n) ≥ 3 ⌊√(n / 3 + 1 / 4) - 1 / 2⌋` for all `n : ℕ` (`paper.md:106`). -/
theorem theorem_3 {K : Type*} [Field K] [Infinite K] (n : ℕ) :
    3 * Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) ≤
      genericSubrank K (cubeDims 3 n) := by
  set d : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2)
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · simp [hd0]
  · have hnonneg : 0 ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2 := by
      by_contra hneg
      push Not at hneg
      have hfl : d = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have hd_le : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2 :=
      Nat.floor_le hnonneg
    have hsq_in : (d : ℝ) + 1 / 2 ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) := by linarith
    have hsq : ((d : ℝ) + 1 / 2) ^ 2 ≤ (n : ℝ) / 3 + 1 / 4 := by
      calc ((d : ℝ) + 1 / 2) ^ 2
          ≤ (Real.sqrt ((n : ℝ) / 3 + 1 / 4)) ^ 2 := by gcongr
        _ = (n : ℝ) / 3 + 1 / 4 := Real.sq_sqrt (by positivity)
    have hreal : 3 * (d : ℝ) ^ 2 + 3 * (d : ℝ) ≤ (n : ℝ) := by linarith
    have hnat : 3 * d ^ 2 + 3 * d ≤ n := by exact_mod_cast hreal
    exact theorem_24 hdpos (by omega)

/-- The gap between the upper bound of Theorem 2 and the lower bound of Theorem 3 is at most a
small additive constant (`≤ 4`) (`paper.md:108`). -/
theorem upper_lower_additive_gap (n : ℕ) :
    Nat.floor (Real.sqrt (3 * (n : ℝ) - 2)) ≤
      3 * Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) + 4 := by
  set d : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2)
  have hlt : Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have : 3 * Real.sqrt ((n : ℝ) / 3 + 1 / 4) < 3 * (d : ℝ) + 9 / 2 := by linarith
  have hcmp : Real.sqrt (3 * (n : ℝ) - 2) ≤ 3 * Real.sqrt ((n : ℝ) / 3 + 1 / 4) := by
    rcases le_or_gt (3 * (n : ℝ) - 2) 0 with hle | hpos
    · rw [Real.sqrt_eq_zero_of_nonpos hle]
      positivity
    · have hsq : (Real.sqrt (3 * (n : ℝ) - 2)) ^ 2 ≤
          (3 * Real.sqrt ((n : ℝ) / 3 + 1 / 4)) ^ 2 := by
        rw [Real.sq_sqrt hpos.le, mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      nlinarith [Real.sqrt_nonneg (3 * (n : ℝ) - 2), Real.sqrt_nonneg ((n : ℝ) / 3 + 1 / 4)]
  have hlt_floor : Real.sqrt (3 * (n : ℝ) - 2) < ((3 * d + 4 : ℕ).succ : ℝ) := by
    push_cast
    linarith
  exact Nat.le_of_lt_succ ((Nat.floor_lt (Real.sqrt_nonneg _)).mpr hlt_floor)

end LowerBounds

/-! ### Asymptotics (Theorems 6, 4, and 1) -/

section AsymptoticsTheorems

/-- Explicit positive-constant lower bound for order `k ≥ 3` (`paper.md:126`). -/
theorem theorem_6_explicit {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤ (genericSubrank K (cubeDims k n) : ℝ) := by
  let C : ℕ := k + k ^ (k - 2)
  have hC_pos : 0 < (C : ℝ) := by positivity
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let exp : ℝ := (1 : ℝ) / ((k : ℝ) - 1)
  have hexp_pos : 0 < exp := by positivity
  refine ⟨(k : ℝ) / (2 * (C : ℝ) ^ exp), by positivity, C, fun n hn ↦ ?_⟩
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) / (C : ℝ) := by
    rw [one_le_div hC_pos]
    exact_mod_cast hn
  let x : ℝ := ((n : ℝ) / (C : ℝ)) ^ exp
  have hx_ge_one : 1 ≤ x := Real.one_le_rpow hn_ge_one hexp_pos.le
  let d : ℕ := Nat.floor x
  have hd_pos : 0 < d := Nat.floor_pos.mpr hx_ge_one
  have hd_le_x : (d : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hx_lt : x < (d : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_pow : x ^ (k - 1) = (n : ℝ) / (C : ℝ) := by
    dsimp only [x, exp]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk_cast, one_div_mul_cancel hk_sub_pos.ne', Real.rpow_one]
  have hd_pow_real : (d : ℝ) ^ (k - 1) ≤ (n : ℝ) / (C : ℝ) := by
    calc (d : ℝ) ^ (k - 1) ≤ x ^ (k - 1) := by gcongr
      _ = (n : ℝ) / (C : ℝ) := hx_pow
  have hCd_real : (C : ℝ) * (d : ℝ) ^ (k - 1) ≤ (n : ℝ) :=
    (le_div_iff₀' hC_pos).mp hd_pow_real
  have hCd_nat : C * d ^ (k - 1) ≤ n := by exact_mod_cast hCd_real
  have hd_le_pow : d ≤ d ^ (k - 1) :=
    Nat.le_self_pow (by omega : k - 1 ≠ 0) d
  have hbound : k * d + k ^ (k - 2) * d ^ (k - 1) ≤ n := by
    calc k * d + k ^ (k - 2) * d ^ (k - 1)
        ≤ k * d ^ (k - 1) + k ^ (k - 2) * d ^ (k - 1) := by gcongr
      _ = C * d ^ (k - 1) := by simp [C, add_mul]
      _ ≤ n := hCd_nat
  have hsub : ((k * d : ℕ) : ℝ) ≤ (genericSubrank K (cubeDims k n) : ℝ) := by
    exact_mod_cast theorem_24_general (K := K) hk hd_pos hbound
  have hx_eq_split : x = (n : ℝ) ^ exp / (C : ℝ) ^ exp :=
    Real.div_rpow (by positivity) (by positivity) exp
  have h2d : x ≤ 2 * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    linarith
  calc ((k : ℝ) / (2 * (C : ℝ) ^ exp)) * (n : ℝ) ^ exp
      = (k : ℝ) * (x / 2) := by rw [hx_eq_split]; ring
    _ ≤ (k : ℝ) * (d : ℝ) := by gcongr; linarith
    _ = ((k * d : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (genericSubrank K (cubeDims k n) : ℝ) := hsub

/-- **Theorem 6**: `Q(n, ..., n) = Ω(n^{1/(k-1)})` for `k ≥ 3` (`paper.md:126`). -/
theorem theorem_6 {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1))) =O[Filter.atTop]
      fun n : ℕ ↦ (genericSubrank K (cubeDims k n) : ℝ) := by
  obtain ⟨c, hc, N, hN⟩ := theorem_6_explicit (K := K) hk
  rw [Asymptotics.isBigO_iff]
  refine ⟨c⁻¹, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  have hle := hN n hn
  have hrhs_nonneg : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by positivity
  have hlhs_nonneg : 0 ≤ (genericSubrank K (cubeDims k n) : ℝ) := by positivity
  rw [Real.norm_of_nonneg hrhs_nonneg, Real.norm_of_nonneg hlhs_nonneg]
  calc (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1))
      = c⁻¹ * (c * (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * (genericSubrank K (cubeDims k n) : ℝ) := by gcongr

/-- **Theorem 4**: `Q(n, ..., n) = Θ(n^{1/(k-1)})` for `k ≥ 3` (`paper.md:116`). -/
theorem theorem_4 {K : Type*} [Field K] [IsAlgClosed K] {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (genericSubrank K (cubeDims k n) : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by
  refine ⟨?_, theorem_6 hk⟩
  rw [Asymptotics.isBigO_iff]
  let exp : ℝ := (1 : ℝ) / ((k : ℝ) - 1)
  have hk_sub_pos : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp_nonneg : 0 ≤ exp := div_nonneg zero_le_one hk_sub_pos
  refine ⟨(k : ℝ) ^ exp, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hub := theorem_5 (K := K) (by omega : 2 ≤ k) (cubeDims k n) (fun _ ↦ hn)
  have hsum : ∑ i : Fin k, (cubeDims k n i : ℝ) = (k : ℝ) * (n : ℝ) := by
    change ∑ _i : Fin k, (n : ℝ) = _
    simp
  have hsub_le : (k : ℝ) * (n : ℝ) - ((k : ℝ) - 1) ≤ (k : ℝ) * (n : ℝ) := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbase_nonneg : 0 ≤ (k : ℝ) * (n : ℝ) - ((k : ℝ) - 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (genericSubrank K (cubeDims k n) : ℝ)
      ≤ ((∑ i : Fin k, (cubeDims k n i : ℝ)) - ((k : ℝ) - 1)) ^ exp := hub
    _ = ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ exp := by rw [hsum]
    _ ≤ ((k : ℝ) * (n : ℝ)) ^ exp := Real.rpow_le_rpow hbase_nonneg hsub_le hexp_nonneg
    _ = (k : ℝ) ^ exp * (n : ℝ) ^ exp :=
        Real.mul_rpow (by positivity) (by positivity)

/-- **Theorem 1**: `Q(n) = Θ(√n)` for order-3 cubic tensors (`paper.md:90`). -/
theorem theorem_1 {K : Type*} [Field K] [IsAlgClosed K] :
    (fun n : ℕ ↦ (genericSubrank K (cubeDims 3 n) : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
  have h4 := theorem_4 (K := K) (k := 3) (by decide)
  have hfun : (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (((3 : ℕ) : ℝ) - 1))) =
      fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
    ext n
    rw [Real.sqrt_eq_rpow]
    norm_num
  rwa [hfun] at h4

end AsymptoticsTheorems

/-! ### Non-additivity of subrank under direct sum (Theorems 28 and 29) -/

section NonAdditivity

/-- General order-`k` non-additivity (**Theorem 29**, `paper.md:844`):
for every `k ≥ 2` and `n ≥ 1`, there exist `k`-tensors `S, T ∈ K^{n,...,n}` such that
`Q(T), Q(S) ≤ (k n - (k - 1))^{1/(k-1)}` while `Q(T ⊕ S) ≥ n`. -/
theorem theorem_29 {K : Type*} [Field K] [IsAlgClosed K] {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ S T : (∀ _ : Fin k, Fin n) → K,
      (coordSubrank K T : ℝ) ≤
        ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ∧
      (coordSubrank K S : ℝ) ≤
        ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ∧
      n ≤ coordSubrank K (coordDirectSum T S) := by
  classical
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  obtain ⟨⟨U, hUopen, hUne, hUval⟩, _⟩ := proposition_9_general (K := K) hcard (cubeDims k n)
  let I_n : (∀ _ : Fin k, Fin n) → K :=
    piFunEquiv (R := K) (fun _ : Fin k ↦ Fin n) (diagTensor K (Fin k) n)
  let P : (∀ _ : Fin k, Fin n) → MvPolynomial (∀ _ : Fin k, Fin n) K :=
    fun x ↦ MvPolynomial.C (I_n x) - MvPolynomial.X x
  let _ : TopologicalSpace ((∀ _ : Fin k, Fin n) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (∀ _ : Fin k, Fin n)
  have hcont : Continuous (fun (T : (∀ _ : Fin k, Fin n) → K) x ↦ I_n x - T x) := by
    have heq : (fun (T : (∀ _ : Fin k, Fin n) → K) x ↦ I_n x - T x) =
        fun T x ↦ MvPolynomial.aeval T (P x) := by
      ext T x
      simp [P]
    rw [heq]
    exact AlgebraicGeometry.continuous_polynomialMap_affineZariski P
  let V : Set ((∀ _ : Fin k, Fin n) → K) := (fun T x ↦ I_n x - T x) ⁻¹' U
  have hVopen : IsOpen V := hUopen.preimage hcont
  have hVne : V.Nonempty := by
    obtain ⟨T₀, hT₀⟩ := hUne
    refine ⟨fun x ↦ I_n x - T₀ x, ?_⟩
    change (fun x ↦ I_n x - (I_n x - T₀ x)) ∈ U
    have heq : (fun x ↦ I_n x - (I_n x - T₀ x)) = T₀ := by ext x; ring
    rwa [heq]
  have hirr : IsIrreducible (Set.univ : Set ((∀ _ : Fin k, Fin n) → K)) := by
    simpa using AlgebraicGeometry.isIrreducible_affineZariski_submodule
      (K := K) (σ := ∀ _ : Fin k, Fin n) ⊤
  obtain ⟨T, -, hTU, hTV⟩ :=
    hirr.isPreirreducible U V hUopen hVopen (by simpa using hUne) (by simpa using hVne)
  let S : (∀ _ : Fin k, Fin n) → K := fun x ↦ I_n x - T x
  have hSU : S ∈ U := hTV
  have hub := theorem_5 (K := K) hk (cubeDims k n) (fun _ ↦ hn)
  have hsum : ∑ i : Fin k, (cubeDims k n i : ℝ) = (k : ℝ) * (n : ℝ) := by
    change ∑ _i : Fin k, (n : ℝ) = _
    simp
  rw [hsum] at hub
  have hT_bd : (coordSubrank K T : ℝ) ≤
      ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by
    simpa [hUval T hTU] using hub
  have hS_bd : (coordSubrank K S : ℝ) ≤
      ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by
    simpa [hUval S hSU] using hub
  have hTS : T + S = I_n := by
    ext x
    simp [S]
  have hI_sub : coordSubrank K I_n = n := by
    simp only [coordSubrank, I_n, LinearEquiv.symm_apply_apply]
    exact subrank_diagTensor hcard n
  have hdir : n ≤ coordSubrank K (coordDirectSum T S) := by
    calc n = coordSubrank K I_n := hI_sub.symm
      _ = coordSubrank K (T + S) := by rw [hTS]
      _ ≤ coordSubrank K (coordDirectSum T S) := coordSubrank_add_le_coordDirectSum hcard T S
  exact ⟨S, T, hT_bd, hS_bd, hdir⟩

/-- **Theorem 28**: For every `n : ℕ`, there exist 3-tensors `S, T ∈ K^{n, n, n}` such that
`Q(T), Q(S) ≤ √(3n - 2)` and `Q(T ⊕ S) ≥ n` (`paper.md:838`). -/
theorem theorem_28 {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ) :
    ∃ S T : (∀ _ : Fin 3, Fin n) → K,
      (coordSubrank K T : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) ∧
      (coordSubrank K S : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) ∧
      n ≤ coordSubrank K (coordDirectSum T S) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, ?_, ?_, Nat.zero_le _⟩
    · simp [Real.sqrt_nonneg]
    · simp [Real.sqrt_nonneg]
  · obtain ⟨S, T, hT, hS, hdir⟩ := theorem_29 (K := K) (k := 3) (n := n) (by decide) hn
    have hrt : (((3 : ℕ) : ℝ) * (n : ℝ) - (((3 : ℕ) : ℝ) - 1)) ^
        ((1 : ℝ) / (((3 : ℕ) : ℝ) - 1)) = Real.sqrt (3 * (n : ℝ) - 2) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [hrt] at hT hS
    exact ⟨S, T, hT, hS, hdir⟩

/-- Subrank is not additive under direct sum (`paper.md:836`): for all `n ≥ 12`, there exist
3-tensors `S, T ∈ K^{n, n, n}` with `Q(T) + Q(S) < Q(T ⊕ S)`. -/
theorem subrank_not_additive {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 12 ≤ n) :
    ∃ S T : (∀ _ : Fin 3, Fin n) → K,
      coordSubrank K T + coordSubrank K S < coordSubrank K (coordDirectSum T S) := by
  obtain ⟨S, T, hT, hS, hdir⟩ := theorem_28 (K := K) n
  have hreal_sq : 4 * (3 * (n : ℝ) - 2) < (n : ℝ) ^ 2 := by
    have hn_r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hsqrt : 2 * Real.sqrt (3 * (n : ℝ) - 2) < (n : ℝ) := by
    have hsq : (2 * Real.sqrt (3 * (n : ℝ) - 2)) ^ 2 < (n : ℝ) ^ 2 := by
      have h3n2 : 0 ≤ 3 * (n : ℝ) - 2 := by
        have hn_r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc (2 * Real.sqrt (3 * (n : ℝ) - 2)) ^ 2
          = 4 * (Real.sqrt (3 * (n : ℝ) - 2)) ^ 2 := by ring
        _ = 4 * (3 * (n : ℝ) - 2) := by rw [Real.sq_sqrt h3n2]
        _ < (n : ℝ) ^ 2 := hreal_sq
    nlinarith [Real.sqrt_nonneg (3 * (n : ℝ) - 2)]
  have hsum_real : ((coordSubrank K T + coordSubrank K S : ℕ) : ℝ) < (n : ℝ) := by
    push_cast
    linarith
  have hsum_nat : coordSubrank K T + coordSubrank K S < n := by exact_mod_cast hsum_real
  exact ⟨S, T, lt_of_lt_of_le hsum_nat hdir⟩

end NonAdditivity

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

section Witnesses

/-- Unconditional non-degenerate witness on `ℂ` (`n = 12, k = 3` and `k = 4, n = 20`) verifying
joint satisfiability of the main theorem hypotheses. -/
theorem witness_main_complex :
    (3 ≤ genericSubrank ℂ (cubeDims 3 6) ∧
      genericSubrank ℂ (cubeDims 3 12) ≤ 5 ∧
      ∃ S T : (∀ _ : Fin 3, Fin 12) → ℂ,
        coordSubrank ℂ T + coordSubrank ℂ S < coordSubrank ℂ (coordDirectSum T S)) ∧
    (4 ≤ genericSubrank ℂ (cubeDims 4 20) ∧
      (genericSubrank ℂ (cubeDims 4 20) : ℝ) ≤ 77 ^ ((1 : ℝ) / 3)) := by
  refine ⟨⟨?_, ?_, subrank_not_additive (by decide)⟩, ⟨?_, ?_⟩⟩
  · simpa using theorem_24 (K := ℂ) (d := 1) (n := 6) (by decide) (by decide)
  · have h2 := theorem_2 (K := ℂ) 12
    have hfloor : Nat.floor (Real.sqrt (3 * (12 : ℝ) - 2)) ≤ 5 := by
      have hlt : Real.sqrt (3 * (12 : ℝ) - 2) < 6 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      exact Nat.le_of_lt_succ ((Nat.floor_lt (Real.sqrt_nonneg _)).mpr (by simpa using hlt))
    exact h2.trans hfloor
  · simpa using theorem_24_general (K := ℂ) (k := 4) (d := 1) (n := 20) (by decide) (by decide)
      (by decide)
  · have h5 := theorem_5 (K := ℂ) (k := 4) (by decide : 2 ≤ 4) (cubeDims 4 20)
      (fun _ ↦ by norm_num)
    have heq : (((∑ i : Fin 4, (cubeDims 4 20 i : ℝ)) - (((4 : ℕ) : ℝ) - 1)) ^
        ((1 : ℝ) / (((4 : ℕ) : ℝ) - 1))) = 77 ^ ((1 : ℝ) / 3) := by
      change ((∑ _i : Fin 4, (20 : ℝ)) - (((4 : ℕ) : ℝ) - 1)) ^
        ((1 : ℝ) / (((4 : ℕ) : ℝ) - 1)) = 77 ^ ((1 : ℝ) / 3)
      norm_num
    rwa [heq] at h5

end Witnesses

end Papers.lipics_ccc_2022_9
