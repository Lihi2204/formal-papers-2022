module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation",
arXiv:2209.12012 (v1), https://arxiv.org/abs/2209.12012. Original paper copyright (c) 2022
K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2209_12012.SzNagyDilation

/-!
# p-adic von Neumann Mean Ergodic Theorem and Ultrametric Cesàro Rigidity

Formalization of Theorem 2.10 (, lines 323–338 of `pADIC_DILATIONS.tex`)
from K. Mahesh Krishna, *p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic
Sz.-Nagy Dilation* (`arXiv:2209.12012v1`), together with ultrametric Cesàro rigidity for
`1`-indexed sums and non-vacuity witnesses on `ℚ_[p]` and `ℚ_[p] × ℚ_[p]` for `0`-indexed sums.

## Main declarations

- **p-adic von Neumann mean ergodic theorem (Theorem 2.10, `1`-indexed and `0`-indexed)**:
  - `IsMagicDefectPair.tendsto_cesaro_icc_of_szNagyDilation`,
    `IsMagicDefectPair.padic_vonNeumann_mean_ergodic`,
    `IsMagicDefectPair.tendsto_cesaro_range_of_szNagyDilation`,
    `IsMagicDefectPair.padic_vonNeumann_mean_ergodic_range`
  - `IsMagicContraction.tendsto_cesaro_icc_of_szNagyDilation`,
    `IsMagicContraction.padic_vonNeumann_mean_ergodic`,
    `IsMagicContraction.tendsto_cesaro_range_of_szNagyDilation`,
    `IsMagicContraction.padic_vonNeumann_mean_ergodic_range`
- **Ultrametric Cesàro rigidity (`1`-indexed global convergence forces `Subsingleton X`)**:
  - `IsMagicContraction.subsingleton_of_forall_tendsto_cesaro_icc_szNagyDilation`
- **Non-vacuity witnesses on nontrivial p-adic Hilbert spaces (`0`-indexed Cesàro averages)**:
  - `forall_tendsto_cesaro_range_szNagyDilation_one_padic`,
    `isMagicContraction_prodMap_padic`, `not_isPadicUnitary_prodMap_padic`,
    `tendsto_cesaro_range_szNagyDilation_prodMap_padic`, `tendsto_cesaro_range_prodMap_padic`
-/

public section

namespace Papers.arxiv_2209_12012

open Filter Topology NormedSpace ContinuousLinearMap
open scoped ZeroAtInfty

/-! ### Ultrametric bounds on natural-number norms and fixed-vector Cesàro limits -/

section UltrametricHelpers

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma norm_natCast_le_one_ultrametric (m : ℕ) : ‖(m : K)‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max (m : K) 1).trans (max_le ih (by simp))

private lemma one_le_norm_natCast_inv_ultrametric [CharZero K] {m : ℕ} (hm : m ≠ 0) :
    1 ≤ ‖(m : K)⁻¹‖ := by
  have hpos : 0 < ‖(m : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hm)
  have hle : ‖(m : K)‖ ≤ 1 := norm_natCast_le_one_ultrametric m
  rw [norm_inv]
  calc
    (1 : ℝ) = ‖(m : K)‖ * ‖(m : K)‖⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ 1 * ‖(m : K)‖⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)
    _ = ‖(m : K)‖⁻¹ := one_mul _

omit [IsUltrametricDist K] in
private lemma tendsto_cesaro_range_of_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]
    [CharZero K] {U : V →L[K] V} {v : V} (hv : U v = v) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1), (U ^ n) v)
      atTop (nhds v) := by
  have hpow : ∀ n : ℕ, (U ^ n) v = v := fun n ↦ by
    induction n with
    | zero => simp [one_def]
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hv]
  refine tendsto_const_nhds.congr fun N ↦ ?_
  have hN : ((N : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  symm; simp_rw [hpow]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, Nat.cast_succ,
    inv_smul_smul₀ hN]

end UltrametricHelpers

/-! ### Theorem 2.10: p-adic von Neumann mean ergodic theorem -/

section MeanErgodic

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

private lemma IsMagicContraction.isMagicDefectPair_adjoint_eq {T : X →L[K] X}
    (hT : IsMagicContraction T) :
    hT.isMagicDefectPair.isPadicAdjointable.adjoint = hT.adjoint :=
  hT.isPadicAdjointPair.adjoint_eq hT.isMagicDefectPair.isPadicAdjointable

variable [CharZero K]

private lemma tendsto_eval_zero_cesaro_of_szNagyDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) (s : ℕ → Finset ℕ) {x : X} {L : C₀(ℤ, X)}
    (hL : Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ s N,
      ((szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ n)
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ s N, (T ^ n) x)
      atTop (nhds (ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L)) := by
  let P := ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)
  refine ((P.continuous.tendsto L).comp hL).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  have hN : ((N : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  symm
  rw [inv_smul_eq_iff₀ hN, ← map_smul, smul_inv_smul₀ hN, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦
    (DFunLike.congr_fun (h.eval_zero_szNagyDilation_pow_single_zero n) x).symm

/-- Pointwise `1`-indexed Cesàro transfer for a magic defect pair: if
`(N + 1)⁻¹ • ∑_{n=1}^N U^n (ι₀ x)` converges to `L ∈ C₀(ℤ, X)`, then
`(N + 1)⁻¹ • ∑_{n=1}^N T^n x` converges to `L 0` in `X`. -/
theorem IsMagicDefectPair.tendsto_cesaro_icc_of_szNagyDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {x : X} {L : C₀(ℤ, X)}
    (hL : Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N,
      ((szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ n)
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N, (T ^ n) x)
      atTop (nhds (ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L)) :=
  tendsto_eval_zero_cesaro_of_szNagyDilation h (fun N ↦ Finset.Icc 1 N) hL

/-- **Theorem 2.10** for a magic defect pair (`1`-indexed summation
matching the source formula): if `(N + 1)⁻¹ • ∑_{n=1}^N U^n (ι₀ x)` converges in `C₀(ℤ, X)`
for every `x : X`, then `(N + 1)⁻¹ • ∑_{n=1}^N T^n x` converges in `X` for every `x : X`. -/
theorem IsMagicDefectPair.padic_vonNeumann_mean_ergodic {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar)
    (hLim : ∀ x : X, ∃ L : C₀(ℤ, X),
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N,
        ((szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ n)
          (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) atTop (nhds L)) :
    ∀ x : X, ∃ l : X,
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N, (T ^ n) x)
        atTop (nhds l) := fun x ↦
  let ⟨L, hL⟩ := hLim x
  ⟨ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L, h.tendsto_cesaro_icc_of_szNagyDilation hL⟩

/-- Pointwise `0`-indexed Cesàro transfer for a magic defect pair: if
`(N + 1)⁻¹ • ∑_{n=0}^N U^n (ι₀ x)` converges to `L ∈ C₀(ℤ, X)`, then
`(N + 1)⁻¹ • ∑_{n=0}^N T^n x` converges to `L 0` in `X`. -/
theorem IsMagicDefectPair.tendsto_cesaro_range_of_szNagyDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {x : X} {L : C₀(ℤ, X)}
    (hL : Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1),
      ((szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ n)
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1), (T ^ n) x)
      atTop (nhds (ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L)) :=
  tendsto_eval_zero_cesaro_of_szNagyDilation h (fun N ↦ Finset.range (N + 1)) hL

/-- Global `0`-indexed p-adic von Neumann mean ergodic theorem for a magic defect pair: if
`(N + 1)⁻¹ • ∑_{n=0}^N U^n (ι₀ x)` converges in `C₀(ℤ, X)` for every `x : X`, then
`(N + 1)⁻¹ • ∑_{n=0}^N T^n x` converges in `X` for every `x : X`. -/
theorem IsMagicDefectPair.padic_vonNeumann_mean_ergodic_range {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar)
    (hLim : ∀ x : X, ∃ L : C₀(ℤ, X),
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1),
        ((szNagyDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) ^ n)
          (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) atTop (nhds L)) :
    ∀ x : X, ∃ l : X,
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1), (T ^ n) x)
        atTop (nhds l) := fun x ↦
  let ⟨L, hL⟩ := hLim x
  ⟨ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L, h.tendsto_cesaro_range_of_szNagyDilation hL⟩

/-- Pointwise `1`-indexed Cesàro transfer for a magic contraction `T`: if
`(N + 1)⁻¹ • ∑_{n=1}^N hT.szNagyDilation^n (ι₀ x)` converges to `L ∈ C₀(ℤ, X)`, then
`(N + 1)⁻¹ • ∑_{n=1}^N T^n x` converges to `L 0` in `X`. -/
theorem IsMagicContraction.tendsto_cesaro_icc_of_szNagyDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) {x : X} {L : C₀(ℤ, X)}
    (hL : Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N,
      (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x))
      atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N, (T ^ n) x)
      atTop (nhds (ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L)) := by
  rw [hT.szNagyDilation_def, ← hT.isMagicDefectPair_adjoint_eq] at hL
  exact hT.isMagicDefectPair.tendsto_cesaro_icc_of_szNagyDilation hL

/-- **Theorem 2.10** for a magic contraction (`1`-indexed summation): if
`(N + 1)⁻¹ • ∑_{n=1}^N hT.szNagyDilation^n (ι₀ x)` converges in `C₀(ℤ, X)` for every `x : X`,
then `(N + 1)⁻¹ • ∑_{n=1}^N T^n x` converges in `X` for every `x : X`. -/
theorem IsMagicContraction.padic_vonNeumann_mean_ergodic {T : X →L[K] X}
    (hT : IsMagicContraction T)
    (hLim : ∀ x : X, ∃ L : C₀(ℤ, X),
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N,
        (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x))
        atTop (nhds L)) :
    ∀ x : X, ∃ l : X,
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N, (T ^ n) x)
        atTop (nhds l) := fun x ↦
  let ⟨L, hL⟩ := hLim x
  ⟨ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L, hT.tendsto_cesaro_icc_of_szNagyDilation hL⟩

/-- Pointwise `0`-indexed Cesàro transfer for a magic contraction `T`: if
`(N + 1)⁻¹ • ∑_{n=0}^N hT.szNagyDilation^n (ι₀ x)` converges to `L ∈ C₀(ℤ, X)`, then
`(N + 1)⁻¹ • ∑_{n=0}^N T^n x` converges to `L 0` in `X`. -/
theorem IsMagicContraction.tendsto_cesaro_range_of_szNagyDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) {x : X} {L : C₀(ℤ, X)}
    (hL : Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1),
      (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x))
      atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1), (T ^ n) x)
      atTop (nhds (ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L)) := by
  rw [hT.szNagyDilation_def, ← hT.isMagicDefectPair_adjoint_eq] at hL
  exact hT.isMagicDefectPair.tendsto_cesaro_range_of_szNagyDilation hL

/-- Global `0`-indexed p-adic von Neumann mean ergodic theorem for a magic contraction `T`: if
`(N + 1)⁻¹ • ∑_{n=0}^N hT.szNagyDilation^n (ι₀ x)` converges in `C₀(ℤ, X)` for every `x : X`,
then `(N + 1)⁻¹ • ∑_{n=0}^N T^n x` converges in `X` for every `x : X`. -/
theorem IsMagicContraction.padic_vonNeumann_mean_ergodic_range {T : X →L[K] X}
    (hT : IsMagicContraction T)
    (hLim : ∀ x : X, ∃ L : C₀(ℤ, X),
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1),
        (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x))
        atTop (nhds L)) :
    ∀ x : X, ∃ l : X,
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.range (N + 1), (T ^ n) x)
        atTop (nhds l) := fun x ↦
  let ⟨L, hL⟩ := hLim x
  ⟨ZeroAtInftyContinuousMap.evalCLM K (0 : ℤ) L, hT.tendsto_cesaro_range_of_szNagyDilation hL⟩

private lemma tendsto_pow_succ_of_tendsto_cesaro_icc {T : X →L[K] X}
    (hT : IsMagicContraction T) {x : X} {L : C₀(ℤ, X)}
    (hL : Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N,
      (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x))
      atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ (hT.szNagyDilation ^ (N + 1))
      (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) atTop (nhds L) := by
  let A : ℕ → C₀(ℤ, X) := fun N ↦ ((N : K) + 1)⁻¹ • ∑ n ∈ Finset.Icc 1 N,
    (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)
  have hA1 : Tendsto (fun N ↦ A (N + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun N ↦ ‖A (N + 1) - A N‖) atTop (𝓝 0) := by
    simpa only [A, Function.comp_def, sub_self, norm_zero] using (hA1.sub hL).norm
  have hsmul : Tendsto (fun N : ℕ ↦ ((N : K) + 1) • (A (N + 1) - A N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) hdiff
    rw [norm_smul]
    have hle : ‖(N : K) + 1‖ ≤ 1 := by
      simpa only [Nat.cast_succ] using norm_natCast_le_one_ultrametric (K := K) (N + 1)
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (by simp)
  have hsum : Tendsto (fun N : ℕ ↦ ((N : K) + 1) • (A (N + 1) - A N) + A (N + 1)) atTop (𝓝 L) := by
    simpa only [zero_add] using hsmul.add hA1
  refine hsum.congr fun N ↦ ?_
  have hN1 : (N : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hN2 : (N : K) + 1 + 1 ≠ 0 := by
    simpa only [Nat.cast_succ] using (Nat.cast_ne_zero (R := K)).mpr (Nat.succ_ne_zero (N + 1))
  have hSA : ((N : K) + 1) • A N = ∑ n ∈ Finset.Icc 1 N, (hT.szNagyDilation ^ n)
      (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x) := smul_inv_smul₀ hN1 _
  have hSA1 : ((N : K) + 1 + 1) • A (N + 1) = ∑ n ∈ Finset.Icc 1 (N + 1), (hT.szNagyDilation ^ n)
      (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x) := by
    dsimp only [A]; rw [Nat.cast_succ, smul_inv_smul₀ hN2]
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  calc
    ((N : K) + 1) • (A (N + 1) - A N) + A (N + 1)
        = ((N : K) + 1 + 1) • A (N + 1) - ((N : K) + 1) • A N := by module
    _ = ∑ n ∈ Finset.Icc 1 (N + 1), (hT.szNagyDilation ^ n)
            (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x) -
          ∑ n ∈ Finset.Icc 1 N, (hT.szNagyDilation ^ n)
            (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x) := by rw [hSA1, hSA]
    _ = (hT.szNagyDilation ^ (N + 1)) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x) := by
          rw [hIcc, Finset.sum_insert (by simp), add_sub_cancel_right]

omit [CharZero K] in
private lemma limit_eq_single_zero_and_defect_eq_zero {T : X →L[K] X}
    (hT : IsMagicContraction T) {x : X} {L : C₀(ℤ, X)}
    (hpow : Tendsto (fun N : ℕ ↦ (hT.szNagyDilation ^ (N + 1))
      (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) atTop (nhds L)) :
    hT.szNagyDilation L = L ∧
      L = ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) (L 0) ∧ hT.defect x = 0 := by
  have hUL : hT.szNagyDilation L = L := by
    have h1 := (hT.szNagyDilation.continuous.tendsto L).comp hpow
    have h2 : Tendsto (fun N : ℕ ↦ hT.szNagyDilation ((hT.szNagyDilation ^ (N + 1))
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x))) atTop (𝓝 L) := by
      refine (hpow.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
      dsimp only [Function.comp_def]; rw [pow_succ', mul_apply_eq_comp]
    exact tendsto_nhds_unique h1 h2
  have hpos : ∀ m : ℤ, 1 ≤ m → L m = 0 := fun m hm ↦ by
    have hev : Tendsto (fun N : ℕ ↦ ((hT.szNagyDilation ^ (N + 1))
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) m) atTop (𝓝 (L m)) := by
      simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
        ((ZeroAtInftyContinuousMap.evalCLM K (β := X) m).continuous.tendsto L).comp hpow
    refine tendsto_nhds_unique (hev.congr fun N ↦ ?_) tendsto_const_nhds
    rw [hT.szNagyDilation_def, ZeroAtInftyContinuousMap.singleCLM_apply]
    exact szNagyDilationOfPair_pow_single_zero_of_pos T hT.adjoint hT.defect hT.defectStar x
      (N + 1) hm
  have hneg_const : ∀ k : ℕ, L (-((k + 1 : ℕ) : ℤ)) = L (-1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : L (-((k + 1 + 1 : ℕ) : ℤ)) = L (-((k + 1 + 1 : ℕ) : ℤ) + 1) := by
        conv_lhs => rw [← hUL, hT.szNagyDilation_def]
        exact szNagyDilationOfPair_apply_of_ne _ _ _ _ L (by omega) (by omega)
      have hidx : -((k + 1 + 1 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
      rw [hstep, hidx, ih]
  have hLm1 : L (-1) = 0 := by
    have hinj : Function.Injective (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ)) := fun a b hab ↦
      Nat.succ_injective (Nat.cast_injective (neg_inj.mp hab))
    have hto0 : Tendsto (fun k : ℕ ↦ L (-((k + 1 : ℕ) : ℤ))) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]; exact L.tendsto_cofinite.comp hinj.tendsto_cofinite
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hneg_const k).symm) hto0
  have hLsingle : L = ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) (L 0) := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp [ZeroAtInftyContinuousMap.single_eq_same]
    · rw [ZeroAtInftyContinuousMap.singleCLM_apply,
        ZeroAtInftyContinuousMap.single_eq_of_ne hm0]
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · have hk : m = -(((-m - 1).toNat + 1 : ℕ) : ℤ) := by omega
        rw [hk, hneg_const, hLm1]
      · exact hpos m (by omega)
  have hdef : hT.defect x = 0 := by
    have hnorm0 : Tendsto (fun N : ℕ ↦ ‖(hT.szNagyDilation ^ (N + 1))
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x) - L‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hpow.sub_const L).norm
    have hle : ∀ N : ℕ, ‖hT.defect x‖ ≤ ‖(hT.szNagyDilation ^ (N + 1))
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x) - L‖ := fun N ↦ by
      have hcoord : (((hT.szNagyDilation ^ (N + 1))
          (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x) - L) (-((N + 1 : ℕ) : ℤ))) =
          hT.defect x := by
        rw [FunLike.coe_sub, Pi.sub_apply]
        have h1 : ((hT.szNagyDilation ^ (N + 1))
            (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x)) (-((N + 1 : ℕ) : ℤ)) =
            hT.defect x := by
          rw [hT.szNagyDilation_def, ZeroAtInftyContinuousMap.singleCLM_apply]
          simpa [one_def] using szNagyDilationOfPair_pow_single_zero_neg T hT.adjoint hT.defect
            hT.defectStar x (Nat.succ_le_succ (Nat.zero_le N)) le_rfl
        rw [h1, hneg_const, hLm1, sub_zero]
      rw [← hcoord]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm _ _
    exact norm_le_zero_iff.mp (ge_of_tendsto' hnorm0 hle)
  exact ⟨hUL, hLsingle, hdef⟩

/-- **Ultrametric Cesàro rigidity**: over any characteristic-zero ultrametric field `K`, if the
`1`-indexed sequence `(N + 1)⁻¹ • ∑_{n=1}^N U^n (ι₀ x)` converges in `C₀(ℤ, X)` for every
`x : X`, then `X` is a subsingleton. -/
theorem IsMagicContraction.subsingleton_of_forall_tendsto_cesaro_icc_szNagyDilation
    {T : X →L[K] X} (hT : IsMagicContraction T)
    (hLim : ∀ x : X, ∃ L : C₀(ℤ, X),
      Tendsto (fun N : ℕ ↦ ((N + 1 : K)⁻¹) • ∑ n ∈ Finset.Icc 1 N,
        (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) x))
        atTop (nhds L)) :
    Subsingleton X := by
  have hdef_zero : hT.defect = 0 := by
    ext x
    obtain ⟨L, hL⟩ := hLim x
    exact (limit_eq_single_zero_and_defect_eq_zero hT
      (tendsto_pow_succ_of_tendsto_cesaro_icc hT hL)).2.2
  have hisom : hT.adjoint * T = 1 := by
    have hsq := hT.defect_sq
    rw [hdef_zero, sq, zero_mul, eq_comm, sub_eq_zero] at hsq
    exact hsq.symm
  have hpow_inner : ∀ (n : ℕ) (x y : X),
      padicInner K ((T ^ n) x) ((T ^ n) y) = padicInner K x y := fun n ↦ by
    induction n with
    | zero => simp [one_def]
    | succ n ih =>
      intro x y
      simp only [pow_succ', mul_apply_eq_comp]
      rw [isPadicAdjointPair_iff.mp hT.isPadicAdjointPair, ← mul_apply_eq_comp, hisom, one_def,
        id_apply, ih]
  have hfixed_zero : ∀ z : X,
      hT.szNagyDilation (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) z) =
        ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) z → z = 0 := fun z hz ↦ by
    have hUpow : ∀ n : ℕ,
        (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) z) =
          ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) z := fun n ↦ by
      induction n with
      | zero => simp [one_def]
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hz]
    obtain ⟨Lz, hLz⟩ := hLim z
    let Az : ℕ → C₀(ℤ, X) := fun N ↦ ((N : K) + 1)⁻¹ • ∑ n ∈ Finset.Icc 1 N,
      (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) z)
    have hAz_diff : Tendsto (fun N ↦ ‖Az (N + 1) - Az N‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ Az (N + 1)) atTop (𝓝 Lz) := hLz.comp (tendsto_add_atTop_nat 1)
      simpa only [sub_self, norm_zero] using (h1.sub hLz).norm
    have hAz_eq : ∀ N : ℕ, Az N =
        ((N : K) * ((N : K) + 1)⁻¹) • ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) z := fun N ↦ by
      dsimp only [Az]; simp_rw [hUpow]
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul K,
        smul_smul, mul_comm]
    have hbound : ∀ N : ℕ, ‖z‖ ≤ ‖Az (N + 1) - Az N‖ := fun N ↦ by
      have hN1 : (N : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have hN2 : (N : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
      have hprod : (((N + 1) * (N + 2) : ℕ) : K)⁻¹ =
          ((N : K) + 1) * ((N : K) + 1 + 1)⁻¹ - (N : K) * ((N : K) + 1)⁻¹ := by
        have hN2' : (N : K) + 1 + 1 = (N : K) + 2 := by ring
        rw [hN2']; push_cast; field_simp [hN1, hN2]; ring
      have hdiff_eq : Az (N + 1) - Az N = ((((N + 1) * (N + 2) : ℕ) : K)⁻¹) •
          ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) z := by
        rw [hAz_eq (N + 1), hAz_eq N, Nat.cast_succ, ← sub_smul, hprod]
      have h1le : 1 ≤ ‖(((N + 1) * (N + 2) : ℕ) : K)⁻¹‖ :=
        one_le_norm_natCast_inv_ultrametric (by positivity)
      rw [hdiff_eq, norm_smul, ZeroAtInftyContinuousMap.singleCLM_apply,
        ZeroAtInftyContinuousMap.norm_single]
      calc
        ‖z‖ = 1 * ‖z‖ := (one_mul _).symm
        _ ≤ ‖(((N + 1) * (N + 2) : ℕ) : K)⁻¹‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right h1le (norm_nonneg z)
    exact norm_le_zero_iff.mp (ge_of_tendsto' hAz_diff hbound)
  have hTpow : ∀ w : X, Tendsto (fun N : ℕ ↦ ‖(T ^ (N + 1)) w‖) atTop (𝓝 0) := fun w ↦ by
    obtain ⟨Lw, hLw⟩ := hLim w
    have hpoww := tendsto_pow_succ_of_tendsto_cesaro_icc hT hLw
    obtain ⟨hULw, hLw_single, _⟩ := limit_eq_single_zero_and_defect_eq_zero hT hpoww
    have hLw0 : Lw 0 = 0 := hfixed_zero (Lw 0) (by rwa [← hLw_single])
    have hev0 : Tendsto (fun N : ℕ ↦ ((hT.szNagyDilation ^ (N + 1))
        (ZeroAtInftyContinuousMap.singleCLM K (0 : ℤ) w)) 0) atTop (𝓝 (Lw 0)) := by
      simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
        ((ZeroAtInftyContinuousMap.evalCLM K (β := X) (0 : ℤ)).continuous.tendsto Lw).comp hpoww
    rw [hLw0] at hev0
    have hTto0 : Tendsto (fun N : ℕ ↦ (T ^ (N + 1)) w) atTop (𝓝 0) :=
      hev0.congr fun N ↦ by
        rw [hT.szNagyDilation_def, ZeroAtInftyContinuousMap.singleCLM_apply]
        exact szNagyDilationOfPair_pow_single_zero_zero T hT.adjoint hT.defect hT.defectStar w
          (N + 1)
    simpa only [norm_zero] using hTto0.norm
  have hall_zero : ∀ x : X, x = 0 := fun x ↦
    PadicInnerProductSpace.eq_zero_of_forall_padicInner_eq_zero_left fun y ↦ by
      have hmul0 : Tendsto (fun N : ℕ ↦ ‖(T ^ (N + 1)) x‖ * ‖(T ^ (N + 1)) y‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hTpow x).mul (hTpow y)
      have hinner_le : ∀ N : ℕ,
          ‖padicInner K x y‖ ≤ ‖(T ^ (N + 1)) x‖ * ‖(T ^ (N + 1)) y‖ := fun N ↦ by
        rw [← hpow_inner (N + 1) x y]; exact PadicInnerProductSpace.norm_padicInner_le _ _
      exact norm_le_zero_iff.mp (ge_of_tendsto' hmul0 hinner_le)
  exact Subsingleton.intro fun x y ↦ (hall_zero x).trans (hall_zero y).symm

end MeanErgodic

/-! ### Non-vacuity witnesses on nontrivial p-adic Hilbert spaces (`0`-indexed sums) -/

section PadicErgodicWitness

variable {p : ℕ} [Fact p.Prime]

/-- Global `0`-indexed non-vacuity witness on nontrivial `ℚ_[p]`: for `T = 1` with
`M_T = M_{T*} = 0`, `szNagyDilationOfPair 1 1 0 0` fixes `singleCLM ℚ_[p] 0 x` for every
`x : ℚ_[p]`, so the `0`-indexed Cesàro averages converge for every `x : ℚ_[p]`. -/
theorem forall_tendsto_cesaro_range_szNagyDilation_one_padic :
    Nontrivial ℚ_[p] ∧
      IsMagicDefectPair (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) 0 0 ∧
      ∀ x : ℚ_[p], ∃ L : C₀(ℤ, ℚ_[p]),
        Tendsto (fun N : ℕ ↦ ((N + 1 : ℚ_[p])⁻¹) • ∑ n ∈ Finset.range (N + 1),
          ((szNagyDilationOfPair (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) 1 0 0) ^ n)
            (ZeroAtInftyContinuousMap.singleCLM ℚ_[p] (0 : ℤ) x)) atTop (nhds L) := by
  refine ⟨inferInstance, IsMagicDefectPair.of_isPadicAdjointPair isPadicAdjointPair_one
    isPadicSelfAdjoint_zero isPadicSelfAdjoint_zero (by simp) (by simp) (by simp), fun x ↦ ?_⟩
  refine ⟨ZeroAtInftyContinuousMap.singleCLM ℚ_[p] (0 : ℤ) x, tendsto_cesaro_range_of_fixed ?_⟩
  apply DFunLike.ext; intro n
  by_cases hn0 : n = 0
  · subst hn0; simp [ZeroAtInftyContinuousMap.single_eq_same, one_def]
  · by_cases hnm1 : n = -1
    · subst hnm1
      rw [szNagyDilationOfPair_apply_neg_one, ZeroAtInftyContinuousMap.singleCLM_apply,
        ZeroAtInftyContinuousMap.single_eq_same,
        ZeroAtInftyContinuousMap.single_eq_of_ne (by decide),
        ZeroAtInftyContinuousMap.single_eq_of_ne (by decide), zero_apply, map_zero, sub_self]
    · have hp0 : n + 1 ≠ 0 := by omega
      rw [szNagyDilationOfPair_apply_of_ne _ _ _ _ _ hn0 hnm1,
        ZeroAtInftyContinuousMap.singleCLM_apply,
        ZeroAtInftyContinuousMap.single_eq_of_ne hp0,
        ZeroAtInftyContinuousMap.single_eq_of_ne hn0]

private lemma one_add_padic_sq_ne_zero : (1 : ℚ_[p]) + (p : ℚ_[p]) ^ 2 ≠ 0 := by
  have hnat : (1 + p ^ 2 : ℕ) ≠ 0 := by positivity
  exact_mod_cast hnat

private lemma padic_pythagorean_ne_zero :
    (2 * (p : ℚ_[p])) / (1 + (p : ℚ_[p]) ^ 2) ≠ 0 := by
  refine div_ne_zero ?_ one_add_padic_sq_ne_zero
  have hp : (2 * p : ℕ) ≠ 0 := mul_ne_zero two_ne_zero (Fact.out : p.Prime).ne_zero
  exact_mod_cast hp

private lemma padic_pythagorean_sq_add_sq :
    ((1 - (p : ℚ_[p]) ^ 2) / (1 + (p : ℚ_[p]) ^ 2)) ^ 2 +
      ((2 * (p : ℚ_[p])) / (1 + (p : ℚ_[p]) ^ 2)) ^ 2 = 1 := by
  have hd : (1 : ℚ_[p]) + (p : ℚ_[p]) ^ 2 ≠ 0 := one_add_padic_sq_ne_zero (p := p)
  field_simp [hd]; ring

private lemma isPadicAdjointPair_prodMap_diag (c d : ℚ_[p]) :
    IsPadicAdjointPair
      (ContinuousLinearMap.prodMap (c • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))
        (d • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])))
      (ContinuousLinearMap.prodMap (c • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))
        (d • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))) := by
  rw [isPadicAdjointPair_iff]; intro u v
  simp only [padicInner_prod_apply, padicInner_self_apply, coe_prodMap',
    Prod.map_fst, Prod.map_snd, smul_apply, one_def, id_apply, smul_eq_mul]
  ring

/-- On `ℚ_[p] × ℚ_[p]`, the diagonal operator `prodMap 1 (a • 1)` with Pythagorean entry
`a = (1 - p^2) / (1 + p^2)` is a p-adic magic contraction (with defect operator `prodMap 0 (b • 1)`,
`b = 2p / (1 + p^2)`). -/
theorem isMagicContraction_prodMap_padic :
    let a : ℚ_[p] := (1 - (p : ℚ_[p]) ^ 2) / (1 + (p : ℚ_[p]) ^ 2)
    IsMagicContraction
      (ContinuousLinearMap.prodMap (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])
        (a • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))) := by
  intro a
  let b : ℚ_[p] := (2 * (p : ℚ_[p])) / (1 + (p : ℚ_[p]) ^ 2)
  let T := ContinuousLinearMap.prodMap (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])
    (a • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))
  let M := ContinuousLinearMap.prodMap (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])
    (b • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))
  have hT : IsPadicAdjointPair T T := by
    simpa only [T, one_smul] using isPadicAdjointPair_prodMap_diag (p := p) 1 a
  have hM : IsPadicAdjointPair M M := by
    simpa only [M, zero_smul] using isPadicAdjointPair_prodMap_diag (p := p) 0 b
  have hsq : M ^ 2 = 1 - T * T := by
    have hab : a ^ 2 + b ^ 2 = 1 := padic_pythagorean_sq_add_sq (p := p)
    apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩; ext
    · simp [M, T, sq, one_def]
    · simp only [M, T, sq, mul_apply_eq_comp, sub_apply, one_def, id_apply, coe_prodMap',
        Prod.map_snd, Prod.snd_sub, smul_apply, smul_eq_mul]
      linear_combination u₂ * hab
  have hcomm : T * M = M * T := by
    apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩; ext
    · simp [M, T, one_def]
    · simp only [M, T, mul_apply_eq_comp, coe_prodMap', Prod.map_snd, smul_apply, one_def,
        id_apply, smul_eq_mul]
      ring
  exact isMagicContraction_iff.mpr ⟨M, M, IsMagicDefectPair.of_isPadicAdjointPair hT
    (isPadicSelfAdjoint_iff.mpr hM) (isPadicSelfAdjoint_iff.mpr hM) hsq hsq hcomm⟩

/-- The magic contraction `prodMap 1 (a • 1)` on `ℚ_[p] × ℚ_[p]` (with
`a = (1 - p^2) / (1 + p^2)`) is nonzero and not p-adic unitary. -/
theorem not_isPadicUnitary_prodMap_padic :
    let a : ℚ_[p] := (1 - (p : ℚ_[p]) ^ 2) / (1 + (p : ℚ_[p]) ^ 2)
    let T := ContinuousLinearMap.prodMap (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])
      (a • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))
    T ≠ 0 ∧ ¬ IsPadicUnitary T := by
  intro a T
  refine ⟨fun h0 ↦ ?_, fun hU ↦ ?_⟩
  · have h1 := congr(($(DFunLike.congr_fun h0 ((1 : ℚ_[p]), (0 : ℚ_[p])))).1)
    simp [T, one_def] at h1
  · have hT : IsPadicAdjointPair T T := by
      simpa only [T, one_smul] using isPadicAdjointPair_prodMap_diag (p := p) 1 a
    have hadj : hU.isPadicAdjointable.adjoint = T := hT.adjoint_eq hU.isPadicAdjointable
    have hmul := hU.mul_adjoint
    rw [hadj] at hmul
    have h2 := congr(($(DFunLike.congr_fun hmul ((0 : ℚ_[p]), (1 : ℚ_[p])))).2)
    simp only [T, mul_apply_eq_comp, one_def, id_apply, coe_prodMap', Prod.map_snd, smul_apply,
      smul_eq_mul, mul_one] at h2
    have ha2 : a ^ 2 = 1 := by simpa only [sq] using h2
    have hab : a ^ 2 + ((2 * (p : ℚ_[p])) / (1 + (p : ℚ_[p]) ^ 2)) ^ 2 = 1 :=
      padic_pythagorean_sq_add_sq (p := p)
    have hb0 : ((2 * (p : ℚ_[p])) / (1 + (p : ℚ_[p]) ^ 2)) ^ 2 = 0 := by
      linear_combination hab - ha2
    exact padic_pythagorean_ne_zero (p := p) (eq_zero_of_pow_eq_zero hb0)

/-- Concrete non-vacuity witness on `ℚ_[p] × ℚ_[p]`: for the non-unitary, nonzero magic
contraction `T = prodMap 1 (a • 1)` (`a = (1 - p^2) / (1 + p^2)`), at the nonzero vector
`x = (1, 0)`, the `0`-indexed Cesàro averages of `hT.szNagyDilation` converge to
`singleCLM ℚ_[p] 0 x`. -/
theorem tendsto_cesaro_range_szNagyDilation_prodMap_padic
    (hT : IsMagicContraction
      (ContinuousLinearMap.prodMap (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])
        (((1 - (p : ℚ_[p]) ^ 2) / (1 + (p : ℚ_[p]) ^ 2)) •
          (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))) := isMagicContraction_prodMap_padic) :
    let x : ℚ_[p] × ℚ_[p] := (1, 0)
    x ≠ 0 ∧
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℚ_[p])⁻¹) • ∑ n ∈ Finset.range (N + 1),
        (hT.szNagyDilation ^ n) (ZeroAtInftyContinuousMap.singleCLM ℚ_[p] (0 : ℤ) x))
        atTop (nhds (ZeroAtInftyContinuousMap.singleCLM ℚ_[p] (0 : ℤ) x)) := by
  intro x
  let a : ℚ_[p] := (1 - (p : ℚ_[p]) ^ 2) / (1 + (p : ℚ_[p]) ^ 2)
  let b : ℚ_[p] := (2 * (p : ℚ_[p])) / (1 + (p : ℚ_[p]) ^ 2)
  let T := ContinuousLinearMap.prodMap (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])
    (a • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))
  let e₂ : ℚ_[p] × ℚ_[p] := (0, 1)
  refine ⟨by simp [x], ?_⟩
  have hTsa : IsPadicAdjointPair T T := by
    simpa only [T, one_smul] using isPadicAdjointPair_prodMap_diag (p := p) 1 a
  have hadj : hT.adjoint = T := hT.isPadicAdjointPair.unique hTsa
  have hDsa := isPadicAdjointPair_iff.mp (isPadicSelfAdjoint_iff.mp hT.defect_selfAdjoint)
  have hDssa := isPadicAdjointPair_iff.mp (isPadicSelfAdjoint_iff.mp hT.defectStar_selfAdjoint)
  have hTx : T x = x := by ext <;> simp [T, x, one_def]
  have hTe₂ : T e₂ = a • e₂ := by ext <;> simp [T, e₂, one_def]
  let u₂ : ℚ_[p] := (hT.defect x).2
  let w₂ : ℚ_[p] := (hT.defectStar x).2
  have hw₂ : w₂ = a * u₂ := by
    have h1 := congr(($(DFunLike.congr_fun hT.mul_defect x)).2)
    change ((T * hT.defect) x).2 = ((hT.defectStar * T) x).2 at h1
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hTx] at h1
    simpa only [T, coe_prodMap', Prod.map_snd, smul_apply, one_def, id_apply, smul_eq_mul, u₂, w₂]
      using h1.symm
  have hu₂_eq : u₂ = a * w₂ := by
    have hDe₂ : (hT.defect e₂).1 = u₂ := by
      simpa [padicInner_prod_apply, padicInner_self_apply, x, e₂, u₂] using hDsa e₂ x
    have hDse₂ : (hT.defectStar e₂).1 = w₂ := by
      simpa [padicInner_prod_apply, padicInner_self_apply, x, e₂, w₂] using hDssa e₂ x
    have h2 := congr(($(DFunLike.congr_fun hT.mul_defect e₂)).1)
    change ((T * hT.defect) e₂).1 = ((hT.defectStar * T) e₂).1 at h2
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hTe₂, map_smul, Prod.smul_fst] at h2
    simpa only [T, coe_prodMap', Prod.map_fst, one_def, id_apply, smul_eq_mul, hDe₂, hDse₂]
      using h2
  have hu₂0 : u₂ = 0 := by
    have hab : a ^ 2 + b ^ 2 = 1 := padic_pythagorean_sq_add_sq (p := p)
    have hb2u : b ^ 2 * u₂ = 0 := by linear_combination u₂ * hab + hu₂_eq + a * hw₂
    exact (mul_eq_zero.mp hb2u).resolve_left (pow_ne_zero 2 (padic_pythagorean_ne_zero (p := p)))
  have hDx_eq : hT.defect x = (hT.defect x).1 • x := by
    ext
    · simp [x]
    · simpa [x] using hu₂0
  have hDx0 : hT.defect x = 0 := by
    have hsq := congr(($(DFunLike.congr_fun hT.defect_sq x)).1)
    rw [hadj] at hsq
    change ((hT.defect ^ 2) x).1 = ((1 - T * T) x).1 at hsq
    rw [sq, mul_apply_eq_comp, sub_apply, one_def (M₁ := ℚ_[p] × ℚ_[p]), id_apply,
      mul_apply_eq_comp, hTx, hTx, sub_self, Prod.fst_zero, hDx_eq, map_smul, Prod.smul_fst,
      smul_eq_mul] at hsq
    rw [hDx_eq, mul_self_eq_zero.mp hsq, zero_smul]
  refine tendsto_cesaro_range_of_fixed ?_
  apply DFunLike.ext; intro n
  rw [hT.szNagyDilation_def]
  by_cases hn0 : n = 0
  · subst hn0
    rw [szNagyDilationOfPair_apply_zero, ZeroAtInftyContinuousMap.singleCLM_apply,
      ZeroAtInftyContinuousMap.single_eq_same,
      ZeroAtInftyContinuousMap.single_eq_of_ne (by decide), map_zero, add_zero, hTx]
  · by_cases hnm1 : n = -1
    · subst hnm1
      rw [szNagyDilationOfPair_apply_neg_one, ZeroAtInftyContinuousMap.singleCLM_apply,
        ZeroAtInftyContinuousMap.single_eq_same,
        ZeroAtInftyContinuousMap.single_eq_of_ne (by decide),
        ZeroAtInftyContinuousMap.single_eq_of_ne (by decide), hDx0, map_zero, sub_self]
    · have hp0 : n + 1 ≠ 0 := by omega
      rw [szNagyDilationOfPair_apply_of_ne _ _ _ _ _ hn0 hnm1,
        ZeroAtInftyContinuousMap.singleCLM_apply,
        ZeroAtInftyContinuousMap.single_eq_of_ne hp0,
        ZeroAtInftyContinuousMap.single_eq_of_ne hn0]

/-- End-to-end `0`-indexed Cesàro convergence on `ℚ_[p] × ℚ_[p]` deduced via
`IsMagicContraction.tendsto_cesaro_range_of_szNagyDilation` for the non-unitary magic contraction
`T = prodMap 1 (a • 1)` at `x = (1, 0)`. -/
theorem tendsto_cesaro_range_prodMap_padic :
    let a : ℚ_[p] := (1 - (p : ℚ_[p]) ^ 2) / (1 + (p : ℚ_[p]) ^ 2)
    let T := ContinuousLinearMap.prodMap (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])
      (a • (1 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]))
    let x : ℚ_[p] × ℚ_[p] := (1, 0)
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℚ_[p])⁻¹) • ∑ n ∈ Finset.range (N + 1), (T ^ n) x)
      atTop (nhds x) := by
  intro a T x
  have hLim := (tendsto_cesaro_range_szNagyDilation_prodMap_padic (p := p)).2
  simpa only [ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.singleCLM_apply,
    ZeroAtInftyContinuousMap.single_eq_same] using
    isMagicContraction_prodMap_padic.tendsto_cesaro_range_of_szNagyDilation hLim

end PadicErgodicWitness

end Papers.arxiv_2209_12012
