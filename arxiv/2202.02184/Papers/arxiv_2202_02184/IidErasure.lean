module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2202_02184.BlockErasure
public import Papers.arxiv_2202_02184.SingleLetterErasure
import CslibFrontier.Foundations.Combinatorics.BinomialTail

/-!
# Triple-tradeoff capacity region for the i.i.d. erasure channel (Theorem 6)

This module proves **Theorem 6** (`thm:iid-erasure`, `main.tex:641-732`) for the i.i.d. quantum
erasure channel `𝓔_{q, δ}^{⊗ n}` across the full parameter range `0 ≤ δ ≤ 1` (`1 ≤ q`):

1. Hoeffding lower-tail concentration `η ≤ exp (-n (δ - λ)²)` and construction of the truncated
   degraded erasure channel `𝓔_{q, δ}^{(n)} = 𝓓' ∘ 𝓔_{q, ⌊λ n⌋, n}` with
   `½ ‖𝓔_{q, δ}^{(n)} - 𝓔_{q, δ}^{⊗ n}‖_◇ ≤ η`.
2. Exact finite-`n` additivity `𝓡^{(1)}(𝓔_{q, δ}^{⊗ n}) = n • erasureParamRegion q δ`,
   regularization `𝓡(𝓔_{q, δ}) = erasureParamRegion q δ`, and the asymptotic operational converse
   for sequences of EACQ codes over `𝓔_{q, δ}^{⊗ n}`.

## Main definitions

* `erasureTailProb`: lower binomial tail probability `∑_{v < w} C(n, v) δ^v (1 - δ)^{n - v}`.
* `regularizedErasureRateRegion`: regularized rate region
  `𝓡(𝓔_{q, δ}) = closure (⋃_{n ≥ 1} n⁻¹ • 𝓡^{(1)}(𝓔_{q, δ}^{⊗ n}))` (`main.tex:666`).

## Main results

* `erasureTailProb_le_exp`: Hoeffding lower-tail bound `η ≤ exp (-n (δ - λ)²)`.
* `exists_truncErasureChannel`: degraded truncation `𝓔_{q, δ}^{(n)} = 𝓓' ∘ 𝓔_{q, ⌊λ n⌋, n}`
  within diamond distance `≤ η` of `𝓔_{q, δ}^{⊗ n}`.
* `oneShotRateRegion_iidErasure_eq`: exact finite-`n` additivity
  `𝓡^{(1)}(𝓔_{q, δ}^{⊗ n}) = n • erasureParamRegion q δ`.
* `thm_iid_erasure`: **Theorem 6** (`thm:iid-erasure`),
  `regularizedErasureRateRegion q δ hδ0 hδ1 = erasureParamRegion q δ`.
* `thm_iid_erasure_operational`: asymptotic operational converse for EACQ code sequences over
  `𝓔_{q, δ}^{⊗ n}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix Filter Topology
open scoped ComplexOrder Kronecker MatrixOrder Pointwise

/-! ### Part 3: Hoeffding lower-tail concentration and degraded channel truncation -/

section HoeffdingTruncation

/-- Lower binomial tail probability `η = ∑_{v=0}^{w-1} C(n, v) δ^v (1 - δ)^{n - v}`
(`main.tex:716`). -/
def erasureTailProb (n : ℕ) (δ : ℝ) (w : ℕ) : ℝ :=
  ∑ v ∈ Finset.range w, (Nat.choose n v : ℝ) * δ ^ v * (1 - δ) ^ (n - v)

theorem erasureTailProb_nonneg (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (w : ℕ) :
    0 ≤ erasureTailProb n δ w :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ0 _))
      (pow_nonneg (sub_nonneg.mpr hδ1) _)

/-- **Hoeffding lower-tail bound** (`main.tex:714-716`): for `1 ≤ n`, `0 ≤ λ < δ ≤ 1`, and
`w = ⌊λ n⌋`, `η = erasureTailProb n δ w ≤ exp (-n (δ - λ)²)`. -/
theorem erasureTailProb_le_exp {n : ℕ} (hn : 1 ≤ n) {δ lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < δ) (hδ1 : δ ≤ 1) :
    erasureTailProb n δ (Nat.floor (lam * n)) ≤ Real.exp (-(n : ℝ) * (δ - lam) ^ 2) := by
  have hδ0 : 0 ≤ δ := hlam0.trans hlam.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w := Nat.floor (lam * n)
  have hw_le_real : (w : ℝ) ≤ lam * n := Nat.floor_le (mul_nonneg hlam0 hn_pos.le)
  have hw_le_n : w ≤ n := by
    have : (w : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hsub : Finset.range w ⊆
      (Finset.range (n + 1)).filter (fun k : ℕ => (n : ℝ) * (δ - lam) ≤ (n : ℝ) * δ - k) := by
    intro v hv
    rw [Finset.mem_range] at hv
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hvR : (v : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hv.le
    linarith
  have h1 : erasureTailProb n δ w ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (n : ℝ) * (δ - lam) ≤ (n : ℝ) * δ - k),
        (Nat.choose n k : ℝ) * δ ^ k * (1 - δ) ^ (n - k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ0 _))
        (pow_nonneg (sub_nonneg.mpr hδ1) _)
  have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n hδ0 hδ1
    (t := (n : ℝ) * (δ - lam)) (mul_nonneg hn_pos.le (sub_nonneg.mpr hlam.le))
  have hexp_le : Real.exp (-2 * ((n : ℝ) * (δ - lam)) ^ 2 / n) ≤
      Real.exp (-(n : ℝ) * (δ - lam) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hsimp : -2 * ((n : ℝ) * (δ - lam)) ^ 2 / n = -2 * (n : ℝ) * (δ - lam) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [hsimp]
    nlinarith [sq_nonneg (δ - lam)]
  exact (h1.trans hhoeff).trans hexp_le

private theorem traceNorm_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  rw [hA.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
  have htr := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (hA.eigenvalues_nonneg i)]
  simp

/-- **Truncated degraded erasure channel** (`main.tex:718-725`): for `1 ≤ n`, `0 ≤ λ < δ ≤ 1`,
and `w = ⌊λ n⌋`, there exists a CPTP post-processing map `𝓓'` such that
`𝓔_{q, δ}^{(n)} := 𝓓' ∘ 𝓔_{q, w, n}` satisfies
`traceDistance ((id_κ ⊗ 𝓔_{q, δ}^{(n)}) ρ) ((id_κ ⊗ 𝓔_{q, δ}^{⊗ n}) ρ) ≤ η`
for every finite ancilla `κ` and density matrix `ρ`, and hence
`½ ‖𝓔_{q, δ}^{(n)} - 𝓔_{q, δ}^{⊗ n}‖_◇ ≤ η`. -/
theorem exists_truncErasureChannel (q : ℕ) {n : ℕ} (hn : 1 ≤ n) {δ lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < δ) (hδ1 : δ ≤ 1) :
    let w := Nat.floor (lam * n)
    have hδ0 : 0 ≤ δ := hlam0.trans hlam.le
    have hw : w ≤ n := by
      have : (w : ℝ) ≤ lam * n := Nat.floor_le (mul_nonneg hlam0 (Nat.cast_nonneg n))
      have : (w : ℝ) < (n : ℝ) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        nlinarith
      exact_mod_cast this.le
    ∃ D' : QuantumChannel (Fin n → Option (Fin q)) (Fin n → Option (Fin q)),
      let Etrunc := D'.comp (blockErasureChannel q w n hw)
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (ρ : Matrix (κ × (Fin n → Fin q)) (κ × (Fin n → Fin q)) ℂ),
        IsDensityMatrix ρ →
        traceDistance (Etrunc.tensorIdLeft κ ρ)
          ((iidErasureChannel q n δ hδ0 hδ1).tensorIdLeft κ ρ) ≤ erasureTailProb n δ w) ∧
      (1 / 2 : ℝ) *
        QuantumChannel.diamondNorm
          (Etrunc.toLinearMap - (iidErasureChannel q n δ hδ0 hδ1).toLinearMap) ≤
        erasureTailProb n δ w := by
  intro w hδ0 hw
  set η := erasureTailProb n δ w
  have hη0 : 0 ≤ η := erasureTailProb_nonneg n hδ0 hδ1 w
  have hη_lt_one : η < 1 := by
    have hexp := erasureTailProb_le_exp hn hlam0 hlam hδ1
    have hneg : -(n : ℝ) * (δ - lam) ^ 2 < 0 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq : 0 < (δ - lam) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlam)
      nlinarith
    exact hexp.trans_lt (Real.exp_lt_one_iff.mpr hneg)
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt_one
  let pbin : Fin (n + 1) → ℝ := fun v =>
    (Nat.choose n v.1 : ℝ) * δ ^ v.1 * (1 - δ) ^ (n - v.1)
  have hpbin0 (v : Fin (n + 1)) : 0 ≤ pbin v :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ0 _))
      (pow_nonneg (sub_nonneg.mpr hδ1) _)
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun v => w ≤ v.1
  have hsum_all : ∑ v : Fin (n + 1), pbin v = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose n k : ℝ) * δ ^ k * (1 - δ) ^ (n - k))]
    exact Cslib.sum_choose_mul_pow_eq_one n δ
  have hsum_compl : ∑ v ∈ Sᶜ, pbin v = η := by
    have hfilt : Sᶜ = Finset.univ.filter (fun v : Fin (n + 1) => v.1 < w) := by
      ext v; simp [S]
    rw [hfilt]
    dsimp only [η]
    rw [erasureTailProb]
    refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_filter] at hv; exact Finset.mem_range.mpr hv.2
    · intro v₁ _ v₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp [hk]
    · intro _ _; rfl
  have hsum_S : ∑ v ∈ S, pbin v = 1 - η := by
    have hadd := Finset.sum_add_sum_compl S pbin
    rw [hsum_all, hsum_compl] at hadd
    linarith
  let Dv : Fin (n + 1) → QuantumChannel (Fin n → Option (Fin q)) (Fin n → Option (Fin q)) :=
    fun v => if hv : w ≤ v.1 then
      (exists_degrading_blockErasure q w v.1 n hv (Nat.lt_succ_iff.mp v.2)).choose
    else QuantumChannel.id _
  have hDv_comp (v : Fin (n + 1)) (hv : w ≤ v.1) :
      (Dv v).comp (blockErasureChannel q w n hw) =
        blockErasureChannel q v.1 n (Nat.lt_succ_iff.mp v.2) := by
    simp only [Dv, hv, ↓reduceDIte]
    exact (exists_degrading_blockErasure q w v.1 n hv (Nat.lt_succ_iff.mp v.2)).choose_spec
  let D' : QuantumChannel (Fin n → Option (Fin q)) (Fin n → Option (Fin q)) :=
    QuantumChannel.mix S (fun v => pbin v / (1 - η))
      (fun v _ => div_nonneg (hpbin0 v) h1η_pos.le)
      (by rw [← Finset.sum_div, hsum_S, div_self h1η_pos.ne']) Dv
  let Etrunc := D'.comp (blockErasureChannel q w n hw)
  have hEtrunc_apply (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
      Etrunc A = (1 - η)⁻¹ • ∑ v ∈ S, pbin v •
        blockErasureChannel q v.1 n (Nat.lt_succ_iff.mp v.2) A := by
    rw [show Etrunc A = (D'.comp (blockErasureChannel q w n hw)) A from rfl,
      QuantumChannel.comp_apply, QuantumChannel.mix_apply, Finset.smul_sum]
    refine sum_congr rfl fun v hv => ?_
    have hv' : w ≤ v.1 := (Finset.mem_filter.mp hv).2
    have hcomp := congrArg (fun N : QuantumChannel _ _ => N A) (hDv_comp v hv')
    rw [QuantumChannel.comp_apply] at hcomp
    rw [hcomp, smul_smul, div_eq_inv_mul]
  have htd : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
      (ρ : Matrix (κ × (Fin n → Fin q)) (κ × (Fin n → Fin q)) ℂ),
      IsDensityMatrix ρ →
      traceDistance (Etrunc.tensorIdLeft κ ρ)
        ((iidErasureChannel q n δ hδ0 hδ1).tensorIdLeft κ ρ) ≤ η := by
    intro κ _ _ ρ hρ
    let σ_ge := Etrunc.tensorIdLeft κ ρ
    let σ_lt := ∑ v ∈ Sᶜ,
      pbin v • (blockErasureChannel q v.1 n (Nat.lt_succ_iff.mp v.2)).tensorIdLeft κ ρ
    have hσ_ge_dens : IsDensityMatrix σ_ge := (Etrunc.tensorIdLeft κ).apply_isDensityMatrix hρ
    have hσ_lt_psd : σ_lt.PosSemidef := posSemidef_sum _ fun v _ =>
      (((blockErasureChannel q v.1 n _).tensorIdLeft κ).apply_isDensityMatrix hρ).posSemidef.smul
        (hpbin0 v)
    have hσ_lt_tr : σ_lt.trace = (η : ℂ) := by
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_smul,
        (((blockErasureChannel q _ n _).tensorIdLeft κ).apply_isDensityMatrix hρ).trace_eq_one,
        Complex.real_smul, mul_one, ← Complex.ofReal_sum, hsum_compl]
    have hiid_split : (iidErasureChannel q n δ hδ0 hδ1).tensorIdLeft κ ρ =
        (1 - η) • σ_ge + σ_lt := by
      ext ⟨k₁, y₁⟩ ⟨k₂, y₂⟩
      rw [QuantumChannel.tensorIdLeft_apply, iidErasureChannel_eq_sum_blockErasure,
        ← Finset.sum_add_sum_compl S, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply]
      congr 1
      · rw [show σ_ge = Etrunc.tensorIdLeft κ ρ from rfl, QuantumChannel.tensorIdLeft_apply,
          hEtrunc_apply, Matrix.smul_apply, smul_smul, mul_inv_cancel₀ h1η_pos.ne', one_smul]
      · simp [σ_lt, pbin, Matrix.sum_apply, Matrix.smul_apply, QuantumChannel.tensorIdLeft_apply]
    have hdiff : σ_ge - (iidErasureChannel q n δ hδ0 hδ1).tensorIdLeft κ ρ =
        (η : ℂ) • σ_ge + (-1 : ℂ) • σ_lt := by
      rw [hiid_split]
      ext p₁ p₂
      simp [Complex.real_smul]
      ring
    rw [traceDistance, hdiff]
    have htri := Matrix.traceNorm_add_le ((η : ℂ) • σ_ge) ((-1 : ℂ) • σ_lt)
    rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg hη0, norm_neg, norm_one, one_mul,
      traceNorm_posSemidef hσ_ge_dens.posSemidef, hσ_ge_dens.trace_eq_one, Complex.one_re,
      mul_one, traceNorm_posSemidef hσ_lt_psd, hσ_lt_tr, Complex.ofReal_re] at htri
    linarith
  refine ⟨D', htd, ?_⟩
  exact QuantumChannel.half_diamondNorm_sub_le_of_mix hη0
    fun κ _ _ ρ hρ => htd κ ρ hρ

end HoeffdingTruncation

/-! ### Part 4: Exact finite-`n` additivity, Theorem 6, and operational converse -/

section IidErasureCapacity

/-- Continuity perturbation of the three converse quantities under channel replacement `N₁ → N₂`
with trace distance `≤ η` on the cq output `σ`, with zero dependence on the classical alphabet
size `|U|`. -/
private theorem cq_info_continuity_le {ιA ιB U : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype U] [DecidableEq U]
    {N₁ N₂ : QuantumChannel ιA ιB}
    {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {φ : U → EuclideanSpace ℂ (ιA × ιA)} (hφ : ∀ u, ‖φ u‖ = 1)
    {η : ℝ} (hη1 : η ≤ 1)
    (htd : traceDistance (cqChannelOutput N₁ p φ) (cqChannelOutput N₂ p φ) ≤ η) :
    let σ₁ := cqChannelOutput N₁ p φ
    let σ₂ := cqChannelOutput N₂ p φ
    mutualInfo σ₁ - mutualInfo σ₂ ≤
        3 * η * Real.logb 2 (Fintype.card ιB) + binaryEntropy η + afwFunc η ∧
      cqCoherentInfo σ₁ - cqCoherentInfo σ₂ ≤
        2 * η * Real.logb 2 (Fintype.card ιA) + afwFunc η ∧
      (mutualInfo (cqMarginalUB σ₁) + cqCoherentInfo σ₁) -
          (mutualInfo (cqMarginalUB σ₂) + cqCoherentInfo σ₂) ≤
        3 * η * Real.logb 2 (Fintype.card ιB) + 2 * η * Real.logb 2 (Fintype.card ιA) +
          binaryEntropy η + 2 * afwFunc η := by
  intro σ₁ σ₂
  have hσ₁ : IsDensityMatrix σ₁ := isDensityMatrix_cqChannelOutput N₁ hp0 hp1 hφ
  have hσ₂ : IsDensityMatrix σ₂ := isDensityMatrix_cqChannelOutput N₂ hp0 hp1 hφ
  have htd_B : traceDistance (Cslib.Quantum.partialTraceLeft σ₁)
      (Cslib.Quantum.partialTraceLeft σ₂) ≤ η :=
    (traceDistance_partialTraceLeft_le σ₁ σ₂).trans htd
  have hfan_B : |Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ₁) -
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ₂)| ≤
      η * Real.logb 2 (Fintype.card ιB) + binaryEntropy η :=
    lemma_fannes hσ₁.partialTraceLeft hσ₂.partialTraceLeft htd_B hη1
  -- Swap `B` to the left register of `σ` for AFW on `S(B | U A)`.
  let eComm := Equiv.prodComm (U × ιA) ιB
  have htd_comm : traceDistance (Matrix.reindex eComm eComm σ₁)
      (Matrix.reindex eComm eComm σ₂) ≤ η := by
    let V : Matrix (ιB × (U × ιA)) ((U × ιA) × ιB) ℂ :=
      Matrix.of fun b a => if eComm.symm b = a then 1 else 0
    have hV : Vᴴ * V = 1 := by
      ext a₁ a₂
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (eComm a₁)]
      · by_cases h : a₁ = a₂
        · subst h; simp [V, conjTranspose_apply]
        · simp [V, conjTranspose_apply, h]
      · intro b _ hb
        have hne : eComm.symm b ≠ a₁ := fun h => hb (by rw [← h, eComm.apply_symm_apply])
        simp [V, conjTranspose_apply, hne]
      · simp
    have hre (A : Matrix ((U × ιA) × ιB) ((U × ιA) × ιB) ℂ) :
        Matrix.reindex eComm eComm A = V * A * Vᴴ := by
      ext b₁ b₂
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Finset.sum_eq_single (eComm.symm b₂)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (eComm.symm b₁)]
        · simp [V, conjTranspose_apply]
        · intro a _ ha; simp [V, Ne.symm ha]
        · simp
      · intro a _ ha; simp [V, conjTranspose_apply, Ne.symm ha]
      · simp
    rw [hre σ₁, hre σ₂]
    have hK : ∑ _ : Unit, Vᴴ * V = 1 := by simpa using hV
    have htr := traceDistance_kraus_le (Finset.univ : Finset Unit) (fun _ => V) hK σ₁ σ₂
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at htr
    exact htr.trans htd
  have hafw_B_UA := lemma_alicki_fannes (isDensityMatrix_reindex eComm hσ₁)
    (isDensityMatrix_reindex eComm hσ₂) htd_comm
  have hmi_eq (σ : Matrix ((U × ιA) × ιB) ((U × ιA) × ιB) ℂ) (hσ : IsDensityMatrix σ) :
      mutualInfo σ = Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ) -
        condEntropy (Matrix.reindex eComm eComm σ) := by
    have hL : Cslib.Quantum.partialTraceLeft (Matrix.reindex eComm eComm σ) =
        Cslib.Quantum.partialTraceRight σ := by
      ext p₁ p₂; simp [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
        eComm]
    rw [mutualInfo_eq, condEntropy_eq_sub,
      vonNeumannEntropy_reindex eComm hσ.posSemidef.isHermitian,
      hL]
    ring
  -- Coherent information continuity on `A × (B × U)`.
  let eCoh : ((U × ιA) × ιB) ≃ (ιA × (ιB × U)) :=
    { toFun := fun ⟨⟨u, a⟩, b⟩ => ⟨a, ⟨b, u⟩⟩
      invFun := fun ⟨a, ⟨b, u⟩⟩ => ⟨⟨u, a⟩, b⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have htd_coh : traceDistance (Matrix.reindex eCoh eCoh σ₁)
      (Matrix.reindex eCoh eCoh σ₂) ≤ η := by
    let V : Matrix (ιA × (ιB × U)) ((U × ιA) × ιB) ℂ :=
      Matrix.of fun b a => if eCoh.symm b = a then 1 else 0
    have hV : Vᴴ * V = 1 := by
      ext a₁ a₂
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (eCoh a₁)]
      · by_cases h : a₁ = a₂
        · subst h; simp [V, conjTranspose_apply]
        · simp [V, conjTranspose_apply, h]
      · intro b _ hb
        have hne : eCoh.symm b ≠ a₁ := fun h => hb (by rw [← h, eCoh.apply_symm_apply])
        simp [V, conjTranspose_apply, hne]
      · simp
    have hre (A : Matrix ((U × ιA) × ιB) ((U × ιA) × ιB) ℂ) :
        Matrix.reindex eCoh eCoh A = V * A * Vᴴ := by
      ext b₁ b₂
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Finset.sum_eq_single (eCoh.symm b₂)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (eCoh.symm b₁)]
        · simp [V, conjTranspose_apply]
        · intro a _ ha; simp [V, Ne.symm ha]
        · simp
      · intro a _ ha; simp [V, conjTranspose_apply, Ne.symm ha]
      · simp
    rw [hre σ₁, hre σ₂]
    have hK : ∑ _ : Unit, Vᴴ * V = 1 := by simpa using hV
    have htr := traceDistance_kraus_le (Finset.univ : Finset Unit) (fun _ => V) hK σ₁ σ₂
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at htr
    exact htr.trans htd
  have hafw_coh := lemma_alicki_fannes (isDensityMatrix_reindex eCoh hσ₁)
    (isDensityMatrix_reindex eCoh hσ₂) htd_coh
  have hcoh_match (σ : Matrix ((U × ιA) × ιB) ((U × ιA) × ιB) ℂ) (hσ : IsDensityMatrix σ) :
      cqCoherentInfo σ = -condEntropy (Matrix.reindex eCoh eCoh σ) := by
    have hL : Matrix.reindex (Equiv.prodComm ιB U) (Equiv.prodComm ιB U)
        (Cslib.Quantum.partialTraceLeft (Matrix.reindex eCoh eCoh σ)) = cqMarginalUB σ := by
      ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
      simp [cqMarginalUB_apply, Cslib.Quantum.partialTraceLeft_apply, eCoh]
    rw [cqCoherentInfo_eq_sub hσ, condEntropy_eq_sub,
      vonNeumannEntropy_reindex eCoh hσ.posSemidef.isHermitian, ← hL,
      vonNeumannEntropy_reindex (Equiv.prodComm ιB U)
        (isDensityMatrix_reindex eCoh hσ).partialTraceLeft.posSemidef.isHermitian]
    ring
  -- Swap `B` to the left register of `cqMarginalUB σ` for AFW on `S(B | U)`.
  let eUB : ((U × ιA) × ιB) ≃ ((ιB × U) × ιA) :=
    { toFun := fun ⟨⟨u, a⟩, b⟩ => ⟨⟨b, u⟩, a⟩
      invFun := fun ⟨⟨b, u⟩, a⟩ => ⟨⟨u, a⟩, b⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have htd_BU : traceDistance
      (Cslib.Quantum.partialTraceRight (Matrix.reindex eUB eUB σ₁))
      (Cslib.Quantum.partialTraceRight (Matrix.reindex eUB eUB σ₂)) ≤ η := by
    let V : Matrix ((ιB × U) × ιA) ((U × ιA) × ιB) ℂ :=
      Matrix.of fun b a => if eUB.symm b = a then 1 else 0
    have hV : Vᴴ * V = 1 := by
      ext a₁ a₂
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (eUB a₁)]
      · by_cases h : a₁ = a₂
        · subst h; simp [V, conjTranspose_apply]
        · simp [V, conjTranspose_apply, h]
      · intro b _ hb
        have hne : eUB.symm b ≠ a₁ := fun h => hb (by rw [← h, eUB.apply_symm_apply])
        simp [V, conjTranspose_apply, hne]
      · simp
    have hre (A : Matrix ((U × ιA) × ιB) ((U × ιA) × ιB) ℂ) :
        Matrix.reindex eUB eUB A = V * A * Vᴴ := by
      ext b₁ b₂
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Finset.sum_eq_single (eUB.symm b₂)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (eUB.symm b₁)]
        · simp [V, conjTranspose_apply]
        · intro a _ ha; simp [V, Ne.symm ha]
        · simp
      · intro a _ ha; simp [V, conjTranspose_apply, Ne.symm ha]
      · simp
    have h1 := traceDistance_partialTraceRight_le (Matrix.reindex eUB eUB σ₁)
      (Matrix.reindex eUB eUB σ₂)
    have h2 : traceDistance (Matrix.reindex eUB eUB σ₁) (Matrix.reindex eUB eUB σ₂) ≤ η := by
      rw [hre σ₁, hre σ₂]
      have hK : ∑ _ : Unit, Vᴴ * V = 1 := by simpa using hV
      have htr := traceDistance_kraus_le (Finset.univ : Finset Unit) (fun _ => V) hK σ₁ σ₂
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at htr
      exact htr.trans htd
    exact h1.trans h2
  have hafw_B_U := lemma_alicki_fannes
    (isDensityMatrix_reindex eUB hσ₁).partialTraceRight
    (isDensityMatrix_reindex eUB hσ₂).partialTraceRight htd_BU
  have hmi_UB (σ : Matrix ((U × ιA) × ιB) ((U × ιA) × ιB) ℂ) (hσ : IsDensityMatrix σ) :
      mutualInfo (cqMarginalUB σ) =
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ) -
          condEntropy (Cslib.Quantum.partialTraceRight (Matrix.reindex eUB eUB σ)) := by
    have hEq : Matrix.reindex (Equiv.prodComm ιB U) (Equiv.prodComm ιB U)
        (Cslib.Quantum.partialTraceRight (Matrix.reindex eUB eUB σ)) = cqMarginalUB σ := by
      ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
      simp [cqMarginalUB_apply, Cslib.Quantum.partialTraceRight_apply, eUB]
    have hL : Cslib.Quantum.partialTraceLeft
        (Cslib.Quantum.partialTraceRight (Matrix.reindex eUB eUB σ)) =
        Cslib.Quantum.partialTraceRight (cqMarginalUB σ) := by
      ext u₁ u₂
      simp [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
        cqMarginalUB_apply, eUB]
    rw [mutualInfo_eq, partialTraceLeft_cqMarginalUB, condEntropy_eq_sub, hL, ← hEq,
      vonNeumannEntropy_reindex (Equiv.prodComm ιB U)
        (isDensityMatrix_reindex eUB hσ).partialTraceRight.posSemidef.isHermitian]
    ring
  rw [abs_le] at hfan_B hafw_B_UA hafw_coh hafw_B_U
  refine ⟨?_, ?_, ?_⟩
  · rw [hmi_eq σ₁ hσ₁, hmi_eq σ₂ hσ₂]; linarith
  · rw [hcoh_match σ₁ hσ₁, hcoh_match σ₂ hσ₂]; linarith
  · rw [hmi_UB σ₁ hσ₁, hmi_UB σ₂ hσ₂, hcoh_match σ₁ hσ₁, hcoh_match σ₂ hσ₂]; linarith

private theorem cqCoherentInfo_eq_coherentInfo_reindex {U ιA ιX : Type*}
    [Fintype U] [DecidableEq U] [Fintype ιA] [DecidableEq ιA] [Fintype ιX] [DecidableEq ιX]
    (σ : Matrix ((U × ιA) × ιX) ((U × ιA) × ιX) ℂ) (hσ : IsDensityMatrix σ) :
    let eX : ((U × ιA) × ιX) ≃ (ιA × (U × ιX)) :=
      { toFun := fun ⟨⟨u, a⟩, x⟩ => ⟨a, ⟨u, x⟩⟩
        invFun := fun ⟨a, ⟨u, x⟩⟩ => ⟨⟨u, a⟩, x⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    cqCoherentInfo σ = coherentInfo (Matrix.reindex eX eX σ) := by
  intro eX
  have hL : Cslib.Quantum.partialTraceLeft (Matrix.reindex eX eX σ) = cqMarginalUB σ := by
    ext ⟨u₁, x₁⟩ ⟨u₂, x₂⟩
    simp [Cslib.Quantum.partialTraceLeft_apply, cqMarginalUB_apply, eX]
  rw [cqCoherentInfo_eq_sub hσ, coherentInfo_eq_sub, hL,
    vonNeumannEntropy_reindex eX hσ.posSemidef.isHermitian]

/-- **Data processing of the three converse quantities** under channel post-processing `D ∘ N`. -/
private theorem cq_info_comp_le {ιA ιB ιC U : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιC] [DecidableEq ιC] [Fintype U] [DecidableEq U]
    (D : QuantumChannel ιB ιC) (N : QuantumChannel ιA ιB)
    {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {φ : U → EuclideanSpace ℂ (ιA × ιA)} (hφ : ∀ u, ‖φ u‖ = 1) :
    let σDN := cqChannelOutput (D.comp N) p φ
    let σN := cqChannelOutput N p φ
    mutualInfo σDN ≤ mutualInfo σN ∧
      cqCoherentInfo σDN ≤ cqCoherentInfo σN ∧
      mutualInfo (cqMarginalUB σDN) ≤ mutualInfo (cqMarginalUB σN) := by
  intro σDN σN
  have hσN : IsDensityMatrix σN := isDensityMatrix_cqChannelOutput N hp0 hp1 hφ
  have h1 : σDN = D.tensorIdLeft (U × ιA) σN := by
    ext ⟨⟨u₁, a₁⟩, c₁⟩ ⟨⟨u₂, a₂⟩, c₂⟩
    change cqChannelOutput (D.comp N) p φ ((u₁, a₁), c₁) ((u₂, a₂), c₂) = _
    rw [cqChannelOutput_apply, QuantumChannel.tensorIdLeft_apply]
    have hblk : matrixBlock σN (u₁, a₁) (u₂, a₂) =
        if u₁ = u₂ then (p u₁ : ℂ) •
          N (matrixBlock (pureState (φ u₁)) a₁ a₂) else 0 := by
      ext b₁ b₂
      rw [matrixBlock_apply, show σN = cqChannelOutput N p φ from rfl, cqChannelOutput_apply]
      by_cases hu : u₁ = u₂
      · subst hu; simp [QuantumChannel.tensorIdLeft_apply]
      · simp [hu]
    rw [QuantumChannel.tensorIdLeft_apply, hblk]
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [ite_true]
      rw [show (D.comp N).toLinearMap (matrixBlock (pureState (φ u₁)) a₁ a₂) =
          D.toLinearMap (N.toLinearMap (matrixBlock (pureState (φ u₁)) a₁ a₂)) from
          QuantumChannel.comp_apply D N _,
        map_smul, Matrix.smul_apply, smul_eq_mul]
    · simp only [hu, ite_false]
      rw [map_zero]; rfl
  have h2 : cqMarginalUB σDN = D.tensorIdLeft U (cqMarginalUB σN) := by
    ext ⟨u₁, c₁⟩ ⟨u₂, c₂⟩
    change cqMarginalUB (cqChannelOutput (D.comp N) p φ) (u₁, c₁) (u₂, c₂) = _
    rw [cqMarginalUB_cqChannelOutput, blockDiagState_apply, QuantumChannel.tensorIdLeft_apply]
    have hblk : matrixBlock (cqMarginalUB σN) u₁ u₂ =
        if u₁ = u₂ then (p u₁ : ℂ) •
          N (Cslib.Quantum.partialTraceLeft (pureState (φ u₁))) else 0 := by
      ext b₁ b₂
      rw [matrixBlock_apply, show σN = cqChannelOutput N p φ from rfl,
        cqMarginalUB_cqChannelOutput, blockDiagState_apply]
      by_cases hu : u₁ = u₂ <;> simp [hu]
    rw [hblk]
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [ite_true]
      rw [show (D.comp N).toLinearMap (Cslib.Quantum.partialTraceLeft (pureState (φ u₁))) =
          D.toLinearMap (N.toLinearMap (Cslib.Quantum.partialTraceLeft (pureState (φ u₁)))) from
          QuantumChannel.comp_apply D N _,
        map_smul, Matrix.smul_apply, smul_eq_mul]
    · simp only [hu, ite_false]
      rw [map_zero]; rfl
  -- For coherent information, push `D` on `B` inside `A × (U × B)`.
  have hσDN : IsDensityMatrix σDN := isDensityMatrix_cqChannelOutput (D.comp N) hp0 hp1 hφ
  have hcoh_le : cqCoherentInfo σDN ≤ cqCoherentInfo σN := by
    rw [cqCoherentInfo_eq_coherentInfo_reindex σDN hσDN,
      cqCoherentInfo_eq_coherentInfo_reindex σN hσN]
    let eNB : ((U × ιA) × ιB) ≃ (ιA × (U × ιB)) :=
      { toFun := fun ⟨⟨u, a⟩, b⟩ => ⟨a, ⟨u, b⟩⟩
        invFun := fun ⟨a, ⟨u, b⟩⟩ => ⟨⟨u, a⟩, b⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    let eNC : ((U × ιA) × ιC) ≃ (ιA × (U × ιC)) :=
      { toFun := fun ⟨⟨u, a⟩, c⟩ => ⟨a, ⟨u, c⟩⟩
        invFun := fun ⟨a, ⟨u, c⟩⟩ => ⟨⟨u, a⟩, c⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have hD_coh : Matrix.reindex eNC eNC σDN =
        (D.tensorIdLeft U).tensorIdLeft ιA (Matrix.reindex eNB eNB σN) := by
      ext ⟨a₁, ⟨u₁, c₁⟩⟩ ⟨a₂, ⟨u₂, c₂⟩⟩
      rw [QuantumChannel.tensorIdLeft_apply, QuantumChannel.tensorIdLeft_apply]
      have hblk : matrixBlock (matrixBlock (Matrix.reindex eNB eNB σN) a₁ a₂) u₁ u₂ =
          matrixBlock σN (u₁, a₁) (u₂, a₂) := by
        ext b₁ b₂; simp [matrixBlock_apply, eNB]
      rw [hblk, h1, Matrix.reindex_apply, Matrix.submatrix_apply,
        QuantumChannel.tensorIdLeft_apply]
      rfl
    change coherentInfo (Matrix.reindex eNC eNC σDN) ≤ coherentInfo (Matrix.reindex eNB eNB σN)
    rw [hD_coh]
    exact QuantumChannel.coherentInfo_dataProcessing (D.tensorIdLeft U)
      (isDensityMatrix_reindex eNB hσN)
  have hUB_dens : IsDensityMatrix (cqMarginalUB σN) := by
    rw [show σN = cqChannelOutput N p φ from rfl, cqMarginalUB_cqChannelOutput]
    exact isDensityMatrix_blockDiagState hp0 hp1 fun u =>
      N.apply_isDensityMatrix (isDensityMatrix_pureState (hφ u)).partialTraceLeft
  refine ⟨?_, hcoh_le, ?_⟩
  · rw [h1]; exact QuantumChannel.mutualInfo_dataProcessing D hσN
  · rw [h2]; exact QuantumChannel.mutualInfo_dataProcessing D hUB_dens

/-- **Subadditivity / converse inclusion for `iidErasureChannel`** (`main.tex:699-731`):
`𝓡^{(1)}(𝓔_{q, δ}^{⊗ n}) ⊆ n • erasureParamRegion q δ` for all `1 ≤ q`, `1 ≤ n`, `0 ≤ δ ≤ 1`. -/
theorem oneShotRateRegion_iidErasure_subset {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    oneShotRateRegion (iidErasureChannel q n δ hδ0 hδ1) ⊆
      (n : ℝ) • erasureParamRegion q δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rintro ⟨C, Q, E⟩ hmem
  -- Show `(C / n, Q / n, E / n) ∈ erasureParamRegion q δ`, then multiply by `n`.
  suffices hscaled : (C / (n : ℝ), Q / (n : ℝ), E / (n : ℝ)) ∈ erasureParamRegion q δ by
    refine ⟨(C / (n : ℝ), Q / (n : ℝ), E / (n : ℝ)), hscaled, ?_⟩
    ext <;> simp [mul_div_cancel₀ _ hn_pos.ne']
  -- Subcase `δ = 0`: `iidErasureChannel q n 0 = blockErasureChannel q 0 n`.
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · have hblk0 : iidErasureChannel q n 0 le_rfl hδ1 =
        blockErasureChannel q 0 n (Nat.zero_le n) := by
      apply QuantumChannel.ext
      apply LinearMap.ext
      intro ρ
      change iidErasureChannel q n 0 le_rfl hδ1 ρ = blockErasureChannel q 0 n (Nat.zero_le n) ρ
      rw [iidErasureChannel_eq_sum_blockErasure, Fin.sum_univ_succ]
      have htail : ∑ i : Fin n,
          (((Nat.choose n i.succ.1 : ℝ) * (0 : ℝ) ^ i.succ.1 * (1 - 0) ^ (n - i.succ.1)) •
            blockErasureChannel q i.succ.1 n (Nat.lt_succ_iff.mp i.succ.2) ρ) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [zero_pow (Nat.succ_ne_zero i.1)]
      rw [htail, add_zero]
      simp
    rw [hblk0] at hmem
    obtain ⟨t, ht0, htL, h1, h2, h3⟩ :=
      oneShotRateRegion_blockErasure_subset q 0 n hq (Nat.zero_le n) hmem
    refine ⟨t, ht0, htL, ?_, ?_, ?_⟩
    · simp only [Nat.sub_zero, sub_zero, one_mul] at h1 ⊢
      have := div_le_div_of_nonneg_right h1 hn_pos.le
      have hL : (C + 2 * Q) / (n : ℝ) = C / n + 2 * (Q / n) := by ring
      have hR : (n : ℝ) * (Real.logb 2 q + t) / (n : ℝ) = Real.logb 2 q + t :=
        mul_div_cancel_left₀ _ hn_pos.ne'
      linarith
    · simp only [CharP.cast_eq_zero, mul_zero, sub_zero, one_mul] at h2 ⊢
      have := div_le_div_of_nonneg_right h2 hn_pos.le
      have hL : (Q - E) / (n : ℝ) = Q / n - E / n := by ring
      have hR : (n : ℝ) * t / (n : ℝ) = t := mul_div_cancel_left₀ _ hn_pos.ne'
      linarith
    · simp only [Nat.sub_zero, CharP.cast_eq_zero, zero_mul, sub_zero, one_mul] at h3 ⊢
      have := div_le_div_of_nonneg_right h3 hn_pos.le
      have hL : (C + Q - E) / (n : ℝ) = C / n + Q / n - E / n := by ring
      have hR : (n : ℝ) * Real.logb 2 q / (n : ℝ) = Real.logb 2 q :=
        mul_div_cancel_left₀ _ hn_pos.ne'
      linarith
  -- Subcase `0 < δ ≤ 1`: show `(C/n, Q/n, E/n) ∈ erasureParamRegion q lam` for all `0 ≤ lam < δ`.
  have hlog0 : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  have hfor_lam (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < δ) :
      (C / (n : ℝ), Q / (n : ℝ), E / (n : ℝ)) ∈ erasureParamRegion q lam := by
    obtain ⟨k, p, φ, hp0, hp1, hφ, hC1, hC2, hC3⟩ := hmem
    -- For each `m : ℕ`, work at block length `N m = (m + 1) * n`.
    have hstep (m : ℕ) :
        ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) (Real.logb 2 q) ∧
          let N := (m + 1) * n
          let w := Nat.floor (lam * N)
          let η := erasureTailProb N δ w
          let err := 5 * η * Real.logb 2 (q + 1) +
            (binaryEntropy η + 2 * afwFunc η) / (N : ℝ)
          C / (n : ℝ) + 2 * (Q / (n : ℝ)) ≤
              (1 - (w : ℝ) / N) * (Real.logb 2 q + t) + err ∧
            Q / (n : ℝ) - E / (n : ℝ) ≤ (1 - 2 * ((w : ℝ) / N)) * t + err ∧
            C / (n : ℝ) + Q / (n : ℝ) - E / (n : ℝ) ≤
              (1 - (w : ℝ) / N) * Real.logb 2 q - ((w : ℝ) / N) * t + err := by
      let N := (m + 1) * n
      have hN_ge1 : 1 ≤ N := Nat.mul_pos (Nat.succ_pos m) hn
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
      let w := Nat.floor (lam * N)
      have hw : w ≤ N := by
        have h1 : (w : ℝ) ≤ lam * N := Nat.floor_le (mul_nonneg hlam0 hN_pos.le)
        have h2 : (w : ℝ) < (N : ℝ) := by nlinarith
        exact_mod_cast h2.le
      obtain ⟨k', p', φ', hp'0, hp'1, hφ', hmi_m, hcoh_m, hub_m⟩ :=
        cqChannelOutput_iid_tensorPower q n (m + 1) δ hδ0 hδ1 hp0 hp1 hφ
      obtain ⟨D', htd_D, _⟩ := exists_truncErasureChannel q hN_ge1 hlam0 hlam hδ1
      let Etrunc := D'.comp (blockErasureChannel q w N hw)
      let σ_iid := cqChannelOutput (iidErasureChannel q N δ hδ0 hδ1) p' φ'
      let σ_tr := cqChannelOutput Etrunc p' φ'
      let σ_blk := cqChannelOutput (blockErasureChannel q w N hw) p' φ'
      -- Bound `traceDistance σ_iid σ_tr ≤ η` via `cqInput`.
      let cqIn : Matrix ((Fin k' × (Fin N → Fin q)) × (Fin N → Fin q))
          ((Fin k' × (Fin N → Fin q)) × (Fin N → Fin q)) ℂ :=
        Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
          (blockDiagState p' fun u => pureState (φ' u))
      have hcqIn : IsDensityMatrix cqIn :=
        isDensityMatrix_reindex _ (isDensityMatrix_blockDiagState hp'0 hp'1
          fun u => isDensityMatrix_pureState (hφ' u))
      have hcq_eq (Ch : QuantumChannel (Fin N → Fin q) (Fin N → Option (Fin q))) :
          cqChannelOutput Ch p' φ' = Ch.tensorIdLeft (Fin k' × (Fin N → Fin q)) cqIn := by
        ext ⟨⟨u₁, a₁⟩, b₁⟩ ⟨⟨u₂, a₂⟩, b₂⟩
        rw [cqChannelOutput_apply, QuantumChannel.tensorIdLeft_apply]
        have hblk : matrixBlock cqIn (u₁, a₁) (u₂, a₂) =
            if u₁ = u₂ then (p' u₁ : ℂ) • matrixBlock (pureState (φ' u₁)) a₁ a₂ else 0 := by
          ext x₁ x₂
          simp only [matrixBlock_apply, cqIn, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.prodAssoc_apply, blockDiagState_apply]
          by_cases hu : u₁ = u₂ <;> simp [hu]
        rw [QuantumChannel.tensorIdLeft_apply, hblk]
        by_cases hu : u₁ = u₂
        · subst hu
          simp only [ite_true]
          rw [map_smul, Matrix.smul_apply, smul_eq_mul]
        · simp only [hu, ite_false]
          rw [map_zero]; rfl
      have htd_cq : traceDistance σ_iid σ_tr ≤ erasureTailProb N δ w := by
        rw [traceDistance_comm, show σ_tr = cqChannelOutput Etrunc p' φ' from rfl,
          show σ_iid = cqChannelOutput (iidErasureChannel q N δ hδ0 hδ1) p' φ' from rfl,
          hcq_eq Etrunc, hcq_eq (iidErasureChannel q N δ hδ0 hδ1)]
        exact htd_D (Fin k' × (Fin N → Fin q)) cqIn hcqIn
      have hη0 : 0 ≤ erasureTailProb N δ w := erasureTailProb_nonneg N hδ0 hδ1 w
      have hη1 : erasureTailProb N δ w ≤ 1 := by
        have hexp := erasureTailProb_le_exp hN_ge1 hlam0 hlam hδ1
        exact hexp.trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (δ - lam)]))
      obtain ⟨hcont1, hcont2, hcont3⟩ := cq_info_continuity_le hp'0 hp'1 hφ' hη1 htd_cq
      obtain ⟨hdpi1, hdpi2, hdpi3⟩ :=
        cq_info_comp_le D' (blockErasureChannel q w N hw) hp'0 hp'1 hφ'
      obtain ⟨t, ht0, htL, hblk1, hblk2, hblk3⟩ :=
        blockErasure_info_bound q w N hq hw hp'0 hp'1 hφ'
      have hcardA : Real.logb 2 (Fintype.card (Fin N → Fin q)) = (N : ℝ) * Real.logb 2 q := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
      have hcardB : Real.logb 2 (Fintype.card (Fin N → Option (Fin q))) =
          (N : ℝ) * Real.logb 2 (q + 1) := by
        rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
          Nat.cast_pow, Real.logb_pow, Nat.cast_add, Nat.cast_one]
      have hlog_le : Real.logb 2 q ≤ Real.logb 2 (q + 1) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hq) (by linarith)
      have hbin0 : 0 ≤ binaryEntropy (erasureTailProb N δ w) := binaryEntropy_nonneg hη0 hη1
      have hafw0 : 0 ≤ afwFunc (erasureTailProb N δ w) := afwFunc_nonneg hη0
      have hlogq1_0 : 0 ≤ Real.logb 2 (q + 1) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ q + 1))
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hN_eq : (N : ℝ) = ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by simp [N]
      have hcast_Nw : ((N - w : ℕ) : ℝ) = (N : ℝ) - (w : ℝ) := Nat.cast_sub hw
      -- Combine scaling by `m + 1`, continuity, DPI, and block-erasure bound, then divide by `N`.
      have h2q_le : 2 * erasureTailProb N δ w * ((N : ℝ) * Real.logb 2 q) ≤
          2 * erasureTailProb N δ w * ((N : ℝ) * Real.logb 2 (q + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hN_pos.le)
          (mul_nonneg (by norm_num) hη0)
      have hηN_0 : 0 ≤ erasureTailProb N δ w * (N : ℝ) * Real.logb 2 (q + 1) := by positivity
      have htot1 : ((m + 1 : ℕ) : ℝ) * (C + 2 * Q) ≤
          ((N : ℝ) - w) * (Real.logb 2 q + t) +
            (5 * erasureTailProb N δ w * (N : ℝ) * Real.logb 2 (q + 1) +
              binaryEntropy (erasureTailProb N δ w) + 2 * afwFunc (erasureTailProb N δ w)) := by
        have hmC : ((m + 1 : ℕ) : ℝ) * (C + 2 * Q) ≤ mutualInfo σ_iid := by
          rw [hmi_m]; exact mul_le_mul_of_nonneg_left hC1 hm1_pos.le
        rw [hcardB] at hcont1
        rw [hcast_Nw] at hblk1
        linarith
      have htot2 : ((m + 1 : ℕ) : ℝ) * (Q - E) ≤
          ((N : ℝ) - 2 * w) * t +
            (5 * erasureTailProb N δ w * (N : ℝ) * Real.logb 2 (q + 1) +
              binaryEntropy (erasureTailProb N δ w) + 2 * afwFunc (erasureTailProb N δ w)) := by
        have hmQ : ((m + 1 : ℕ) : ℝ) * (Q - E) ≤ cqCoherentInfo σ_iid := by
          rw [hcoh_m]; exact mul_le_mul_of_nonneg_left hC2 hm1_pos.le
        rw [hcardA] at hcont2
        linarith
      have htot3 : ((m + 1 : ℕ) : ℝ) * (C + Q - E) ≤
          ((N : ℝ) - w) * Real.logb 2 q - (w : ℝ) * t +
            (5 * erasureTailProb N δ w * (N : ℝ) * Real.logb 2 (q + 1) +
              binaryEntropy (erasureTailProb N δ w) + 2 * afwFunc (erasureTailProb N δ w)) := by
        have hmS : ((m + 1 : ℕ) : ℝ) * (C + Q - E) ≤
            mutualInfo (cqMarginalUB σ_iid) + cqCoherentInfo σ_iid := by
          rw [hub_m, hcoh_m, ← mul_add]; exact mul_le_mul_of_nonneg_left hC3 hm1_pos.le
        rw [hcardA, hcardB] at hcont3
        rw [hcast_Nw] at hblk3
        linarith
      refine ⟨t, ⟨ht0, htL⟩, ?_, ?_, ?_⟩
      · have hdiv := div_le_div_of_nonneg_right htot1 hN_pos.le
        have hL : ((m + 1 : ℕ) : ℝ) * (C + 2 * Q) / (N : ℝ) = C / n + 2 * (Q / n) := by
          rw [hN_eq]; field_simp [hm1_pos.ne', hn_pos.ne']
        have hR : (((N : ℝ) - w) * (Real.logb 2 q + t) +
            (5 * erasureTailProb N δ w * (N : ℝ) * Real.logb 2 (q + 1) +
              binaryEntropy (erasureTailProb N δ w) + 2 * afwFunc (erasureTailProb N δ w))) /
              (N : ℝ) =
            (1 - (w : ℝ) / N) * (Real.logb 2 q + t) +
              (5 * erasureTailProb N δ w * Real.logb 2 (q + 1) +
                (binaryEntropy (erasureTailProb N δ w) +
                  2 * afwFunc (erasureTailProb N δ w)) / (N : ℝ)) := by
          field_simp [hN_pos.ne']; ring
        linarith
      · have hdiv := div_le_div_of_nonneg_right htot2 hN_pos.le
        have hL : ((m + 1 : ℕ) : ℝ) * (Q - E) / (N : ℝ) = Q / n - E / n := by
          rw [hN_eq]; field_simp [hm1_pos.ne', hn_pos.ne']
        have hR : (((N : ℝ) - 2 * w) * t +
            (5 * erasureTailProb N δ w * (N : ℝ) * Real.logb 2 (q + 1) +
              binaryEntropy (erasureTailProb N δ w) + 2 * afwFunc (erasureTailProb N δ w))) /
              (N : ℝ) =
            (1 - 2 * ((w : ℝ) / N)) * t +
              (5 * erasureTailProb N δ w * Real.logb 2 (q + 1) +
                (binaryEntropy (erasureTailProb N δ w) +
                  2 * afwFunc (erasureTailProb N δ w)) / (N : ℝ)) := by
          field_simp [hN_pos.ne']; ring
        linarith
      · have hdiv := div_le_div_of_nonneg_right htot3 hN_pos.le
        have hL : ((m + 1 : ℕ) : ℝ) * (C + Q - E) / (N : ℝ) = C / n + Q / n - E / n := by
          rw [hN_eq]; field_simp [hm1_pos.ne', hn_pos.ne']
        have hR : (((N : ℝ) - w) * Real.logb 2 q - (w : ℝ) * t +
            (5 * erasureTailProb N δ w * (N : ℝ) * Real.logb 2 (q + 1) +
              binaryEntropy (erasureTailProb N δ w) + 2 * afwFunc (erasureTailProb N δ w))) /
              (N : ℝ) =
            (1 - (w : ℝ) / N) * Real.logb 2 q - ((w : ℝ) / N) * t +
              (5 * erasureTailProb N δ w * Real.logb 2 (q + 1) +
                (binaryEntropy (erasureTailProb N δ w) +
                  2 * afwFunc (erasureTailProb N δ w)) / (N : ℝ)) := by
          field_simp [hN_pos.ne']; ring
        linarith
    choose tSeq htMem hB1 hB2 hB3 using hstep
    -- Pass to a convergent subsequence of `tSeq` in the compact interval `[0, log₂ q]`.
    obtain ⟨t, htIcc, φSub, hφMono, hφLim⟩ := isCompact_Icc.tendsto_subseq htMem
    let Nseq (m : ℕ) : ℕ := (m + 1) * n
    let wseq (m : ℕ) : ℕ := Nat.floor (lam * Nseq m)
    let ηseq (m : ℕ) : ℝ := erasureTailProb (Nseq m) δ (wseq m)
    have hN_atTop : Tendsto (fun m : ℕ => (Nseq m : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (n : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hn_pos
      simpa [Nseq, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h1
    have hinvN_lim : Tendsto (fun m : ℕ => ((Nseq m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hN_atTop
    have hw_lim : Tendsto (fun m : ℕ => (wseq m : ℝ) / (Nseq m : ℝ)) atTop (𝓝 lam) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hinvN_lim) tendsto_const_nhds ?_ ?_
      · intro m
        have hN_pos : (0 : ℝ) < Nseq m := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos m) hn)
        have hlt : lam * Nseq m - 1 < (wseq m : ℝ) := Nat.sub_one_lt_floor _
        have hdiv := div_le_div_of_nonneg_right hlt.le hN_pos.le
        have : (lam * (Nseq m : ℝ) - 1) / (Nseq m : ℝ) = lam - ((Nseq m : ℝ))⁻¹ := by
          field_simp [hN_pos.ne']
        linarith
      · intro m
        have hN_pos : (0 : ℝ) < Nseq m := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos m) hn)
        have hle : (wseq m : ℝ) ≤ lam * Nseq m :=
          Nat.floor_le (mul_nonneg hlam0 hN_pos.le)
        exact (div_le_iff₀ hN_pos).mpr hle
    have hη_lim : Tendsto ηseq atTop (𝓝 0) := by
      have hexp_lim : Tendsto (fun m : ℕ => Real.exp (-(Nseq m : ℝ) * (δ - lam) ^ 2))
          atTop (𝓝 0) := by
        have hc : 0 < (δ - lam) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlam)
        have hneg : Tendsto (fun m : ℕ => -((Nseq m : ℝ) * (δ - lam) ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hN_atTop.atTop_mul_const hc)
        exact (Real.tendsto_exp_atBot.comp hneg).congr fun m => by simp [neg_mul]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim ?_ ?_
      · intro m; exact erasureTailProb_nonneg (Nseq m) hδ0 hδ1 (wseq m)
      · intro m
        exact erasureTailProb_le_exp (Nat.mul_pos (Nat.succ_pos m) hn) hlam0 hlam hδ1
    have herr_lim : Tendsto (fun m : ℕ =>
        5 * ηseq m * Real.logb 2 (q + 1) +
          (binaryEntropy (ηseq m) + 2 * afwFunc (ηseq m)) / (Nseq m : ℝ)) atTop (𝓝 0) := by
      have hterm1 : Tendsto (fun m : ℕ => 5 * ηseq m * Real.logb 2 (q + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hη_lim).mul tendsto_const_nhds
      have hbin_lim : Tendsto (fun m : ℕ => binaryEntropy (ηseq m)) atTop (𝓝 0) := by
        have hcomp := (continuous_binaryEntropy.tendsto 0).comp hη_lim
        rw [binaryEntropy_zero] at hcomp
        exact hcomp
      have hafw_lim : Tendsto (fun m : ℕ => afwFunc (ηseq m)) atTop (𝓝 0) := by
        have h0 : ContinuousWithinAt afwFunc (Set.Ici 0) 0 :=
          continuousOn_afwFunc 0 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
        have hmem_Ici : ∀ m, ηseq m ∈ Set.Ici (0 : ℝ) := fun m =>
          erasureTailProb_nonneg (Nseq m) hδ0 hδ1 (wseq m)
        have hcomp := h0.tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_lim
            (Eventually.of_forall hmem_Ici))
        rw [afwFunc_zero] at hcomp
        exact hcomp
      have hterm2 : Tendsto (fun m : ℕ =>
          (binaryEntropy (ηseq m) + 2 * afwFunc (ηseq m)) * ((Nseq m : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (hbin_lim.add (tendsto_const_nhds.mul hafw_lim)).mul hinvN_lim
      simpa [div_eq_mul_inv] using hterm1.add hterm2
    have hw_sub := hw_lim.comp hφMono.tendsto_atTop
    have herr_sub := herr_lim.comp hφMono.tendsto_atTop
    refine ⟨t, htIcc.1, htIcc.2, ?_, ?_, ?_⟩
    · have hlim : Tendsto (fun j =>
          (1 - (wseq (φSub j) : ℝ) / (Nseq (φSub j) : ℝ)) * (Real.logb 2 q + tSeq (φSub j)) +
            (5 * ηseq (φSub j) * Real.logb 2 (q + 1) +
              (binaryEntropy (ηseq (φSub j)) + 2 * afwFunc (ηseq (φSub j))) /
                (Nseq (φSub j) : ℝ)))
          atTop (𝓝 ((1 - lam) * (Real.logb 2 q + t))) := by
        simpa using ((tendsto_const_nhds.sub hw_sub).mul (tendsto_const_nhds.add hφLim)).add
          herr_sub
      exact ge_of_tendsto hlim (Eventually.of_forall fun j => hB1 (φSub j))
    · have hlim : Tendsto (fun j =>
          (1 - 2 * ((wseq (φSub j) : ℝ) / (Nseq (φSub j) : ℝ))) * tSeq (φSub j) +
            (5 * ηseq (φSub j) * Real.logb 2 (q + 1) +
              (binaryEntropy (ηseq (φSub j)) + 2 * afwFunc (ηseq (φSub j))) /
                (Nseq (φSub j) : ℝ)))
          atTop (𝓝 ((1 - 2 * lam) * t)) := by
        simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hw_sub)).mul hφLim).add
          herr_sub
      exact ge_of_tendsto hlim (Eventually.of_forall fun j => hB2 (φSub j))
    · have hlim : Tendsto (fun j =>
          (1 - (wseq (φSub j) : ℝ) / (Nseq (φSub j) : ℝ)) * Real.logb 2 q -
            ((wseq (φSub j) : ℝ) / (Nseq (φSub j) : ℝ)) * tSeq (φSub j) +
            (5 * ηseq (φSub j) * Real.logb 2 (q + 1) +
              (binaryEntropy (ηseq (φSub j)) + 2 * afwFunc (ηseq (φSub j))) /
                (Nseq (φSub j) : ℝ)))
          atTop (𝓝 ((1 - lam) * Real.logb 2 q - lam * t)) := by
        simpa using (((tendsto_const_nhds.sub hw_sub).mul tendsto_const_nhds).sub
          (hw_sub.mul hφLim)).add herr_sub
      exact ge_of_tendsto hlim (Eventually.of_forall fun j => hB3 (φSub j))
  -- Take `lam_k = δ * (1 - 1 / (k + 2)) ↑ δ` and pass to a convergent subsequence of `t_k`.
  let lamSeq (k : ℕ) : ℝ := δ * (1 - ((k : ℝ) + 2)⁻¹)
  have hlam_props (k : ℕ) : 0 ≤ lamSeq k ∧ lamSeq k < δ := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by linarith)]; linarith
    refine ⟨mul_nonneg hδ_pos.le (sub_nonneg.mpr hinv_le), ?_⟩
    nlinarith
  have hex_t (k : ℕ) : ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) (Real.logb 2 q) ∧
      C / (n : ℝ) + 2 * (Q / (n : ℝ)) ≤ (1 - lamSeq k) * (Real.logb 2 q + t) ∧
      Q / (n : ℝ) - E / (n : ℝ) ≤ (1 - 2 * lamSeq k) * t ∧
      C / (n : ℝ) + Q / (n : ℝ) - E / (n : ℝ) ≤
        (1 - lamSeq k) * Real.logb 2 q - lamSeq k * t := by
    obtain ⟨t, ht0, htL, h1, h2, h3⟩ := hfor_lam (lamSeq k) (hlam_props k).1 (hlam_props k).2
    exact ⟨t, ⟨ht0, htL⟩, h1, h2, h3⟩
  choose tSeq htMem hL1 hL2 hL3 using hex_t
  obtain ⟨t, htIcc, φSub, hφMono, hφLim⟩ := isCompact_Icc.tendsto_subseq htMem
  have hlam_lim : Tendsto lamSeq atTop (𝓝 δ) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [lamSeq] using
      (tendsto_const_nhds (x := δ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hlam_sub := hlam_lim.comp hφMono.tendsto_atTop
  refine ⟨t, htIcc.1, htIcc.2, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun j => (1 - lamSeq (φSub j)) * (Real.logb 2 q + tSeq (φSub j)))
        atTop (𝓝 ((1 - δ) * (Real.logb 2 q + t))) :=
      (tendsto_const_nhds.sub hlam_sub).mul (tendsto_const_nhds.add hφLim)
    exact ge_of_tendsto hlim (Eventually.of_forall fun j => hL1 (φSub j))
  · have hlim : Tendsto (fun j => (1 - 2 * lamSeq (φSub j)) * tSeq (φSub j))
        atTop (𝓝 ((1 - 2 * δ) * t)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hlam_sub)).mul hφLim
    exact ge_of_tendsto hlim (Eventually.of_forall fun j => hL2 (φSub j))
  · have hlim : Tendsto (fun j =>
        (1 - lamSeq (φSub j)) * Real.logb 2 q - lamSeq (φSub j) * tSeq (φSub j))
        atTop (𝓝 ((1 - δ) * Real.logb 2 q - δ * t)) :=
      ((tendsto_const_nhds.sub hlam_sub).mul tendsto_const_nhds).sub (hlam_sub.mul hφLim)
    exact ge_of_tendsto hlim (Eventually.of_forall fun j => hL3 (φSub j))

/-- **Exact finite-`n` additivity of the erasure channel one-shot rate region** (`main.tex:699`):
`𝓡^{(1)}(𝓔_{q, δ}^{⊗ n}) = n • erasureParamRegion q δ` for all `1 ≤ q`, `1 ≤ n`, `0 ≤ δ ≤ 1`. -/
theorem oneShotRateRegion_iidErasure_eq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    oneShotRateRegion (iidErasureChannel q n δ hδ0 hδ1) =
      (n : ℝ) • erasureParamRegion q δ :=
  Set.Subset.antisymm (oneShotRateRegion_iidErasure_subset hq hn hδ0 hδ1)
    (nsmul_erasureParamRegion_subset_oneShotRateRegion_iid hq n hδ0 hδ1)

/-- Regularized rate region `𝓡(𝓔_{q, δ}) := closure (⋃_{n ≥ 1} n⁻¹ • 𝓡^{(1)}(𝓔_{q, δ}^{⊗ n}))`
(`main.tex:666`). -/
@[expose] def regularizedErasureRateRegion (q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Set (ℝ × ℝ × ℝ) :=
  closure (⋃ (n : ℕ) (_ : 1 ≤ n),
    ((n : ℝ)⁻¹ : ℝ) • oneShotRateRegion (iidErasureChannel q n δ hδ0 hδ1))

/-- **Theorem 6** (`thm:iid-erasure`, `main.tex:641-732`):
**Capacity region for the i.i.d. erasure channel**.
For all `1 ≤ q` and `0 ≤ δ ≤ 1`, the regularized rate region `𝓡(𝓔_{q, δ})` equals the
single-letter region `erasureParamRegion q δ` (and equals `𝓡^{(1)}(𝓔_{q, δ})`). -/
theorem thm_iid_erasure {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    regularizedErasureRateRegion q δ hδ0 hδ1 = erasureParamRegion q δ := by
  have hunion : (⋃ (n : ℕ) (_ : 1 ≤ n),
      ((n : ℝ)⁻¹ : ℝ) • oneShotRateRegion (iidErasureChannel q n δ hδ0 hδ1)) =
      erasureParamRegion q δ := by
    ext r
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn, hr⟩
      rw [oneShotRateRegion_iidErasure_eq hq hn hδ0 hδ1, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul] at hr
      exact hr
    · intro hr
      refine ⟨1, le_rfl, ?_⟩
      rw [oneShotRateRegion_iidErasure_eq hq le_rfl hδ0 hδ1]
      simpa using hr
  rw [regularizedErasureRateRegion, hunion, (isClosed_erasureParamRegion hq hδ0 hδ1).closure_eq]

/-- Combined form of **Theorems 6 and 7** (`main.tex:740`): for `1 ≤ q` and `0 ≤ δ < 1`,
`𝓡(𝓔_{q, δ}) = erasureEliminatedRegion q δ`. -/
theorem thm_iid_erasure_eliminated_eq_regularized {q : ℕ} (hq : 1 ≤ q) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    regularizedErasureRateRegion q δ hδ0 hδ1.le = erasureEliminatedRegion q δ := by
  rw [thm_iid_erasure hq hδ0 hδ1.le, thm_iid_erasure_eliminated hq hδ0 hδ1]

/-- **Operational converse of Theorem 6** (`thm:iid-erasure`, `main.tex:641-653`):
for any sequence of EACQ codes `code n` over `𝓔_{q, δ}^{⊗ (n + 1)}` with errors `ε n → 0`
satisfying the asymptotic vanishing of the Theorem 5 Alicki–Fannes–Winter error per channel use
`ε n * (C₂ + Q₂ + log₂ |T_A'|) / (n + 1) → 0`, if the amortized rates per channel use converge to
`(C, Q, E)`, then `(C, Q, E) ∈ erasureParamRegion q δ`. -/
theorem thm_iid_erasure_operational {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {M X TA TB TA' TB' V W : ℕ → Type*}
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] [∀ n, Nonempty (M n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (TA n)] [∀ n, DecidableEq (TA n)] [∀ n, Nonempty (TA n)]
    [∀ n, Fintype (TB n)] [∀ n, DecidableEq (TB n)] [∀ n, Nonempty (TB n)]
    [∀ n, Fintype (TA' n)] [∀ n, DecidableEq (TA' n)] [∀ n, Nonempty (TA' n)]
    [∀ n, Fintype (TB' n)] [∀ n, DecidableEq (TB' n)] [∀ n, Nonempty (TB' n)]
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)] [∀ n, Nonempty (W n)]
    (code : ∀ n : ℕ, EACQCode (M := M n) (X := X n) (TA := TA n) (TB := TB n) (TA' := TA' n)
      (TB' := TB' n) (V := V n) (W := W n) (iidErasureChannel q (n + 1) δ hδ0 hδ1))
    {ε : ℕ → ℝ} (hε : ∀ n, (code n).HasError (ε n))
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hdim_lim : Tendsto (fun n : ℕ =>
      ε n * ((code n).C2 + (code n).Q2 + Real.logb 2 (Fintype.card (TA' n))) /
        ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0))
    {C Q E : ℝ}
    (hC_lim : Tendsto (fun n : ℕ => (code n).netC / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 C))
    (hQ_lim : Tendsto (fun n : ℕ => (code n).netQ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 Q))
    (hE_lim : Tendsto (fun n : ℕ => (code n).netE / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 E)) :
    (C, Q, E) ∈ erasureParamRegion q δ := by
  let Δ (n : ℕ) : ℝ :=
    2 * ε n * ((code n).C2 + (code n).Q2 + Real.logb 2 (Fintype.card (TA' n))) +
      2 * afwFunc (ε n)
  have hε0 (n : ℕ) : 0 ≤ ε n :=
    (traceDistance_nonneg (code n).GammaBar (code n).GammaBarIdeal).trans (hε n)
  have hmem_seq (n : ℕ) :
      (((code n).netC - Δ n) / ((n + 1 : ℕ) : ℝ),
        (code n).netQ / ((n + 1 : ℕ) : ℝ),
        ((code n).netE + Δ n) / ((n + 1 : ℕ) : ℝ)) ∈ erasureParamRegion q δ := by
    obtain ⟨k, p, φ, hp0, hp1, hφ, h1, h2, h3⟩ := thm_converse (code n) (hε n)
    have hC2_0 : 0 ≤ (code n).C2 :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := M n))
    have hTA'_0 : 0 ≤ Real.logb 2 (Fintype.card (TA' n)) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := TA' n))
    have hg0 : 0 ≤ afwFunc (ε n) := afwFunc_nonneg (hε0 n)
    have hΔ0 : 0 ≤ Δ n := by
      have hQ2_0 : 0 ≤ (code n).Q2 :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := X n))
      have := hε0 n
      dsimp only [Δ]; nlinarith
    have hshift : ((code n).netC - Δ n, (code n).netQ, (code n).netE + Δ n) ∈
        oneShotRateRegion (iidErasureChannel q (n + 1) δ hδ0 hδ1) := by
      refine ⟨k, p, φ, hp0, hp1, hφ, ?_, ?_, ?_⟩
      · have := hε0 n; dsimp only [Δ]; nlinarith
      · have := hε0 n; dsimp only [Δ]; nlinarith
      · dsimp only [Δ]; linarith
    rw [oneShotRateRegion_iidErasure_eq hq (Nat.succ_pos n) hδ0 hδ1] at hshift
    obtain ⟨⟨rC, rQ, rE⟩, hr, heq⟩ := hshift
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hreq : (rC, rQ, rE) = (((code n).netC - Δ n) / ((n + 1 : ℕ) : ℝ),
        (code n).netQ / ((n + 1 : ℕ) : ℝ),
        ((code n).netE + Δ n) / ((n + 1 : ℕ) : ℝ)) := by
      have h1' := congrArg Prod.fst heq
      have h2' := congrArg (fun p => p.2.1) heq
      have h3' := congrArg (fun p => p.2.2) heq
      simp only [Prod.smul_mk, smul_eq_mul] at h1' h2' h3'
      ext
      · exact (eq_div_iff hn_ne).mpr (by linarith)
      · exact (eq_div_iff hn_ne).mpr (by linarith)
      · exact (eq_div_iff hn_ne).mpr (by linarith)
    rwa [← hreq]
  have hΔ_lim : Tendsto (fun n : ℕ => Δ n / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        2 * (ε n * ((code n).C2 + (code n).Q2 + Real.logb 2 (Fintype.card (TA' n))) /
          ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hdim_lim
    have hafw_lim : Tendsto (fun n : ℕ => afwFunc (ε n)) atTop (𝓝 0) := by
      have h0 : ContinuousWithinAt afwFunc (Set.Ici 0) 0 :=
        continuousOn_afwFunc 0 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
      have hcomp := h0.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
          (Eventually.of_forall hε0))
      rw [afwFunc_zero] at hcomp
      exact hcomp
    have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (by
        simpa [Nat.cast_add, Nat.cast_one] using
          tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h2 : Tendsto (fun n : ℕ => 2 * afwFunc (ε n) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hafw_lim).mul hinv
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    refine hsum.congr fun n => ?_
    dsimp only [Δ]; ring
  have hpt_lim : Tendsto (fun n : ℕ =>
      (((code n).netC - Δ n) / ((n + 1 : ℕ) : ℝ),
        (code n).netQ / ((n + 1 : ℕ) : ℝ),
        ((code n).netE + Δ n) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (C, Q, E)) := by
    have hC' : Tendsto (fun n : ℕ => ((code n).netC - Δ n) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 C) := by
      simpa [sub_div] using hC_lim.sub hΔ_lim
    have hE' : Tendsto (fun n : ℕ => ((code n).netE + Δ n) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 E) := by
      simpa [add_div] using hE_lim.add hΔ_lim
    exact hC'.prodMk_nhds (hQ_lim.prodMk_nhds hE')
  exact (isClosed_erasureParamRegion hq hδ0 hδ1).mem_of_tendsto hpt_lim
    (Eventually.of_forall hmem_seq)

end IidErasureCapacity

end Papers.arxiv_2202_02184
