module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.NiceDecomp
public import Papers.arxiv_2202_10904.SubproblemI1
public import Papers.arxiv_2202_10904.SubproblemI2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End AFPTAS for Near Exact Bin Covering (`arXiv:2202.10904v1`, §1, §3.3, §4–5)

Combines the structural decomposition of Section 3 (`NiceDecomp`, `NiceCerts`) with the two
subproblem solvers (`SubproblemI1`, `SubproblemI2`) and the lossless unit-item and large-$\Delta$
reductions (`Defs`) to define the end-to-end scheme `afptas`, prove its $(1 + \eta)$ asymptotic
approximation guarantee (`afptas_main_theorem`), establish the polynomial iteration and LP/oracle
size bounds (`afptas_complexity_summary`), and verify a concrete non-vacuous witness
(`afptas_nonvacuous_witness`). All results are proved under standard Lean axioms.

## Main declarations

- `afptasStrict`, `afptasStrict_approx`: AFPTAS over guessing `(cert, β)` on strictly sub-unit
  instances (`s j < 1`) with `0 < Δ ≤ 1`.
- `liftStrictPartition`, `nebcReward_liftStrictPartition_ge`: explicit lifting of sub-unit
  partitions by packing unit-size items into singleton bins.
- `afptas`, `afptas_approx`, `afptas_main_theorem`: full AFPTAS for arbitrary `0 < Δ` and valid
  item sizes `s j ∈ (0, 1]`, achieving `nebcOpt Δ s ≤ (1 + η) * nebcReward Δ s (afptas ...) + C`
  with constant `C` independent of `n` and `s`.
- `afptas_complexity_summary`, `afptas_nonvacuous_witness`: summary of polynomial enumeration, LP
  dimension, and separation oracle bounds, plus a concrete non-vacuous execution witness.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 1 (asymptotic approximation ratio and AFPTAS definition, lines 102–108), Section 3.3
  (certificate guessing and subproblem recombination, lines 200–220), Section 4.2 (Lemma 6),
  and Section 5.2–5.3 (Lemma 11 and separation oracle).
-/

public section

namespace Papers.arxiv_2202_10904

section SubproblemOptBounds

theorem four_div_invDeltaNat_le {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1) :
    4 / (invDeltaNat Δ : ℝ) ≤ Δ := by
  have h4 : afptasDelta Δ ≤ Δ / 4 := afptasDelta_le_div_four hΔpos hΔle
  rw [afptasDelta_def] at h4
  have heq : 4 / (invDeltaNat Δ : ℝ) = 4 * (1 / (invDeltaNat Δ : ℝ)) := by ring
  linarith

private theorem opt1_approx {invEps n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (he : 12 ≤ invEps) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec (invDeltaNat Δ)) (hcert : IsValidCert Δ (1 / (invEps : ℝ)) s cert) :
    (1 - 1 / (invEps : ℝ)) * (opt1 Δ (invDeltaNat Δ) s cert : ℝ) -
        ((invEps ^ 2 * invDeltaNat Δ ^ 4 : ℕ) : ℝ) ≤
      (nebcRewardOnU1 Δ s (solveSubproblemI1 invEps hΔpos hΔle hs cert) : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos (opt1 Δ (invDeltaNat Δ) s cert) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero, zero_sub]
    have hnn : (0 : ℝ) ≤ (nebcRewardOnU1 Δ s (solveSubproblemI1 invEps hΔpos hΔle hs cert) : ℝ) :=
      Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ ((invEps ^ 2 * invDeltaNat Δ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · let F₁ := @Finset.filter (Finpartition (subproblemI1Set (invDeltaNat Δ) s cert))
      (HasCertHalfI1 Δ (invDeltaNat Δ) s cert) (Classical.decPred _) Finset.univ
    have hne : F₁.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hsup : opt1 Δ (invDeltaNat Δ) s cert = 0 := by
        rw [opt1_def]
        change F₁.sup (rewardI1 Δ (invDeltaNat Δ) s) = 0
        rw [hmt, Finset.sup_empty, Nat.bot_eq_zero]
      omega
    obtain ⟨P₁, hP1_mem, hP1_eq⟩ := Finset.exists_mem_eq_sup F₁ hne (rewardI1 Δ (invDeltaNat Δ) s)
    have hopt_eq : opt1 Δ (invDeltaNat Δ) s cert = rewardI1 Δ (invDeltaNat Δ) s P₁ := by
      rw [opt1_def]
      exact hP1_eq
    rw [hopt_eq]
    have hbound :=
      subproblemI1_approx hΔpos hΔle he hs cert hcert P₁ (Finset.mem_filter.mp hP1_mem).2
    push_cast at hbound ⊢
    exact hbound

private theorem exists_opt2_approx {invEps n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (he : 12 ≤ invEps) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec (invDeltaNat Δ)) (hcert : IsValidCert Δ (1 / (invEps : ℝ)) s cert) :
    ∃ β ≤ n,
      (1 - 3 * (1 / (invEps : ℝ))) * (1 - 1 / (invEps : ℝ)) *
          (opt2 (invDeltaNat Δ) s cert : ℝ) -
          ((invEps ^ 2 * invDeltaNat Δ ^ 4 : ℕ) : ℝ) - 3 ≤
        (nebcRewardOnU2 Δ s
          (solveSubproblemI2 invEps (invDeltaNat Δ) (four_le_invDeltaNat hΔpos hΔle)
            (four_div_invDeltaNat_le hΔpos hΔle) hs cert β) : ℝ) := by
  classical
  have hk4 := four_le_invDeltaNat hΔpos hΔle
  have hδΔ := four_div_invDeltaNat_le hΔpos hΔle
  rcases Nat.eq_zero_or_pos (opt2 (invDeltaNat Δ) s cert) with h0 | hpos
  · refine ⟨0, Nat.zero_le n, ?_⟩
    rw [h0, Nat.cast_zero, mul_zero, zero_sub]
    have hnn : (0 : ℝ) ≤ (nebcRewardOnU2 Δ s
        (solveSubproblemI2 invEps (invDeltaNat Δ) hk4 hδΔ hs cert 0) : ℝ) :=
      Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ ((invEps ^ 2 * invDeltaNat Δ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · let F₂ := @Finset.filter (Finpartition (subproblemI2Set (invDeltaNat Δ) s cert))
      (HasCertHalfI2 (invDeltaNat Δ) s cert) (Classical.decPred _) Finset.univ
    have hne : F₂.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hsup : opt2 (invDeltaNat Δ) s cert = 0 := by
        rw [opt2_def]
        change F₂.sup (rewardI2 (invDeltaNat Δ) s) = 0
        rw [hmt, Finset.sup_empty, Nat.bot_eq_zero]
      omega
    obtain ⟨P₂, hP2_mem, hP2_eq⟩ := Finset.exists_mem_eq_sup F₂ hne (rewardI2 (invDeltaNat Δ) s)
    have hopt_eq : opt2 (invDeltaNat Δ) s cert = rewardI2 (invDeltaNat Δ) s P₂ := by
      rw [opt2_def]
      exact hP2_eq
    have hcert2 : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset (invDeltaNat Δ) s ψ).card :=
      fun ψ ↦ Nat.le_trans (Nat.le_add_right _ _) (isValidCert_iff.mp hcert ψ).1
    obtain ⟨β, hβ_le, hbound⟩ := exists_subproblemI2_approx he hk4 hδΔ hs cert hcert2 P₂
      (Finset.mem_filter.mp hP2_mem).2
    refine ⟨β, hβ_le, ?_⟩
    rw [hopt_eq]
    exact hbound

end SubproblemOptBounds

section AFPTASSolver

/-- Candidate partition for `(cert, β)` on `0 < Δ ≤ 1`, combining `solveSubproblemI1` and
`solveSubproblemI2` via `combineI1I2Partitions` (or `⊥` if `cert` is invalid). -/
noncomputable def candidatePartitionStrict (invEps : ℕ) {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {n : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s)
    (p : CertificateVec (invDeltaNat Δ) × ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact if h : IsValidCert Δ (1 / (invEps : ℝ)) s p.1 then
    combineI1I2Partitions (invDeltaNat Δ) s p.1
      (fun ψ ↦ (isValidCert_iff.mp h ψ).1)
      (solveSubproblemI1 invEps hΔpos hΔle hs p.1)
      (solveSubproblemI2 invEps (invDeltaNat Δ) (four_le_invDeltaNat hΔpos hΔle)
        (four_div_invDeltaNat_le hΔpos hΔle) hs p.1 p.2)
  else ⊥

theorem candidatePartitionStrict_apply_valid (invEps : ℕ) {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {n : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec (invDeltaNat Δ)) (β : ℕ)
    (h : IsValidCert Δ (1 / (invEps : ℝ)) s cert) :
    candidatePartitionStrict invEps hΔpos hΔle hs (cert, β) =
      combineI1I2Partitions (invDeltaNat Δ) s cert
        (fun ψ ↦ (isValidCert_iff.mp h ψ).1)
        (solveSubproblemI1 invEps hΔpos hΔle hs cert)
        (solveSubproblemI2 invEps (invDeltaNat Δ) (four_le_invDeltaNat hΔpos hΔle)
          (four_div_invDeltaNat_le hΔpos hΔle) hs cert β) := by
  dsimp only [candidatePartitionStrict]
  split_ifs
  rfl

/-- AFPTAS algorithm on instances with `0 < Δ ≤ 1` (Section 3.3 + Sections 4–5): enumerates all
valid certificate vectors `cert ∈ validCertFinset` and guesses `β ∈ {0, ..., n}`, returning a
candidate partition maximizing `nebcReward Δ s`. -/
noncomputable def afptasStrict (invEps : ℕ) {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {n : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  let cands := validCertFinset Δ (1 / (invEps : ℝ)) s ×ˢ Finset.range (n + 1)
  exact if hne : cands.Nonempty then
    candidatePartitionStrict invEps hΔpos hΔle hs
      (Finset.exists_max_image cands
        (fun p ↦ nebcReward Δ s (candidatePartitionStrict invEps hΔpos hΔle hs p)) hne).choose
  else ⊥

theorem nebcReward_candidate_le_afptasStrict {invEps n : ℕ} (he : 1 ≤ invEps) {Δ : ℝ}
    (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec (invDeltaNat Δ)) (hcert : IsValidCert Δ (1 / (invEps : ℝ)) s cert)
    (β : ℕ) (hβ : β ≤ n) :
    nebcReward Δ s (candidatePartitionStrict invEps hΔpos hΔle hs (cert, β)) ≤
      nebcReward Δ s (afptasStrict invEps hΔpos hΔle hs) := by
  classical
  have hεpos : (0 : ℝ) < 1 / (invEps : ℝ) := by positivity
  have hεle : 1 / (invEps : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < invEps))]
    exact_mod_cast he
  have hδpos : 0 < afptasDelta Δ := afptasDelta_pos hΔpos hΔle
  have hδq : afptasDelta Δ ≤ 1 / 4 := afptasDelta_le_quarter hΔpos hΔle
  have hedpos : 0 < (1 / (invEps : ℝ)) * (afptasDelta Δ) ^ 3 := by positivity
  have hedlt : (1 / (invEps : ℝ)) * (afptasDelta Δ) ^ 3 < 1 := by
    have : (afptasDelta Δ) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδpos.le hδq 3
    nlinarith
  let cands := validCertFinset Δ (1 / (invEps : ℝ)) s ×ˢ Finset.range (n + 1)
  have hmem_cert : cert ∈ validCertFinset Δ (1 / (invEps : ℝ)) s := by
    rw [validCertFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun ψ ↦ ?_, hcert⟩
    obtain ⟨hsum, hv, hu⟩ := isValidCert_iff.mp hcert ψ
    have hcard : (hugeClassFinset (invDeltaNat Δ) s ψ).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (hugeClassFinset (invDeltaNat Δ) s ψ)
    rw [Finset.mem_product, mem_certGridCandidates_iff hedpos hedlt,
      mem_certGridCandidates_iff hedpos hedlt]
    exact ⟨⟨hv, by omega⟩, ⟨hu, by omega⟩⟩
  have hp_mem : (cert, β) ∈ cands :=
    Finset.mem_product.mpr ⟨hmem_cert, Finset.mem_range.mpr (Nat.lt_succ_of_le hβ)⟩
  have hne : cands.Nonempty := ⟨(cert, β), hp_mem⟩
  have hspec := (Finset.exists_max_image cands
    (fun p ↦ nebcReward Δ s (candidatePartitionStrict invEps hΔpos hΔle hs p)) hne).choose_spec
  dsimp only [afptasStrict]
  rw [dite_eq_left hne]
  exact hspec.2 (cert, β) hp_mem

/-- Quantitative performance guarantee of `afptasStrict` on `IsStrictUnitSizes s` and
`0 < Δ ≤ 1` when `12 ≤ invEps`. -/
theorem afptasStrict_approx {invEps n : ℕ} (he : 12 ≤ invEps) {Δ : ℝ} (hΔpos : 0 < Δ)
    (hΔle : Δ ≤ 1) {s : Fin n → ℝ} (hs : IsStrictUnitSizes s) :
    let ε : ℝ := 1 / (invEps : ℝ)
    let k : ℕ := invDeltaNat Δ
    (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) * (nebcOpt Δ s : ℝ) -
        (2 * (invEps : ℝ) ^ 2 * (k : ℝ) ^ 4 + 3) ≤
      (nebcReward Δ s (afptasStrict invEps hΔpos hΔle hs.isValidSizes) : ℝ) := by
  intro ε k
  have hεpos : 0 < ε := by dsimp only [ε]; positivity
  have hεle : ε ≤ 1 / 12 := by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he)
  obtain ⟨certOpt, Popt, hPopt_nice, _, hopt_ge, hobs1⟩ :=
    exists_optimal_nice_solution hΔpos hΔle hεpos hεle hs
  have hcert_valid : IsValidCert Δ ε s certOpt :=
    (isNiceSolution_iff.mp hPopt_nice).choose_spec.choose_spec.2.2.2.2.2.2.2.1
  have h1 := opt1_approx hΔpos hΔle he hs.isValidSizes certOpt hcert_valid
  obtain ⟨β, hβ_le, h2⟩ := exists_opt2_approx hΔpos hΔle he hs.isValidSizes certOpt hcert_valid
  have hcomb : nebcRewardOnU1 Δ s (solveSubproblemI1 invEps hΔpos hΔle hs.isValidSizes certOpt) +
      nebcRewardOnU2 Δ s
        (solveSubproblemI2 invEps k (four_le_invDeltaNat hΔpos hΔle)
          (four_div_invDeltaNat_le hΔpos hΔle) hs.isValidSizes certOpt β) ≤
      nebcReward Δ s (afptasStrict invEps hΔpos hΔle hs.isValidSizes) := by
    refine (nebcRewardOnU_combineI1I2Partitions_ge k certOpt
      (fun ψ ↦ (isValidCert_iff.mp hcert_valid ψ).1) _ _).trans ?_
    rw [← candidatePartitionStrict_apply_valid invEps hΔpos hΔle hs.isValidSizes certOpt β
      hcert_valid]
    exact nebcReward_candidate_le_afptasStrict (by omega) hΔpos hΔle hs.isValidSizes certOpt
      hcert_valid β hβ_le
  have hcomb_r : (nebcRewardOnU1 Δ s (solveSubproblemI1 invEps hΔpos hΔle hs.isValidSizes certOpt) :
      ℝ) + (nebcRewardOnU2 Δ s (solveSubproblemI2 invEps k (four_le_invDeltaNat hΔpos hΔle)
        (four_div_invDeltaNat_le hΔpos hΔle) hs.isValidSizes certOpt β) : ℝ) ≤
      (nebcReward Δ s (afptasStrict invEps hΔpos hΔle hs.isValidSizes) : ℝ) := by
    exact_mod_cast hcomb
  have hcoef1 : 0 ≤ 1 - 3 * ε := by linarith
  have hcoef1_le : 1 - 3 * ε ≤ 1 := by linarith
  have hcoef2 : 0 ≤ 1 - ε := by linarith
  have hprod12 : 0 ≤ (1 - 3 * ε) * (1 - ε) := mul_nonneg hcoef1 hcoef2
  have hopt1_shrink : (1 - 3 * ε) * (1 - ε) * (opt1 Δ k s certOpt : ℝ) ≤
      (1 - ε) * (opt1 Δ k s certOpt : ℝ) := by
    have h1' : (1 - 3 * ε) * (1 - ε) ≤ 1 - ε := by nlinarith
    exact mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg _)
  have hmul_opt : (1 - 3 * ε) * (1 - ε) * ((1 - 2 * ε) * (nebcOpt Δ s : ℝ)) ≤
      (1 - 3 * ε) * (1 - ε) * ((opt1 Δ k s certOpt : ℝ) + (opt2 k s certOpt : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hprod12
    have hobs1_r : (nebcReward Δ s Popt : ℝ) =
        (opt1 Δ k s certOpt : ℝ) + (opt2 k s certOpt : ℝ) := by exact_mod_cast hobs1
    linarith
  have hcast1 : ((invEps ^ 2 * invDeltaNat Δ ^ 4 : ℕ) : ℝ) = (invEps : ℝ) ^ 2 * (k : ℝ) ^ 4 := by
    push_cast; rfl
  rw [hcast1] at h1 h2
  dsimp only [ε, k] at hopt1_shrink hmul_opt h1 h2 ⊢
  linarith

/-- Lift a partition `Q` of the strictly sub-unit item indices (`m = (strictSizeSubset s).card`)
to a partition of `Finset.univ : Finset (Fin n)` by packing every `s j = 1` item in a singleton
bin `{j}`. -/
noncomputable def liftStrictPartition {n m : ℕ} {s : Fin n → ℝ}
    (e : Fin m ≃ {j : Fin n // j ∈ strictSizeSubset s})
    (Q : Finpartition (Finset.univ : Finset (Fin m))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  partitionOfColoring fun j : Fin n ↦
    if hj : j ∈ strictSizeSubset s then Sum.inl (Q.part (e.symm ⟨j, hj⟩)) else Sum.inr j

/-- Lifting a sub-unit partition adds `(unitSizeSubset s).card` exact unit singleton bins. -/
theorem nebcReward_liftStrictPartition_ge {n m : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ)
    {s : Fin n → ℝ} (_hs : IsValidSizes s)
    (e : Fin m ≃ {j : Fin n // j ∈ strictSizeSubset s})
    (Q : Finpartition (Finset.univ : Finset (Fin m))) :
    (unitSizeSubset s).card + nebcReward Δ (fun i ↦ s (e i).1) Q ≤
      nebcReward Δ s (liftStrictPartition e Q) := by
  classical
  let P := liftStrictPartition e Q
  rw [nebcReward_def, nebcReward_def, partitionReward_def, partitionReward_def]
  let liftEmb : Fin m ↪ Fin n := ⟨fun i ↦ (e i).1, fun i₁ i₂ h ↦ e.injective (Subtype.ext h)⟩
  let liftBin : Finset (Fin m) → Finset (Fin n) := fun B ↦ B.map liftEmb
  let goodQ := Q.parts.filter (IsNearExactBin Δ (fun i ↦ s (e i).1))
  let unitPart : Fin n → Finset (Fin n) := fun j ↦ {j}
  have hdisj : Disjoint (goodQ.image liftBin) ((unitSizeSubset s).image unitPart) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨B₀, _, rfl⟩
    rcases h2 with ⟨j, hj, heq'⟩
    have hj_mem : j ∈ liftBin B₀ := heq'.symm ▸ Finset.mem_singleton_self j
    rw [Finset.mem_map] at hj_mem
    rcases hj_mem with ⟨i, _, hi⟩
    have hjs : (e i).1 ∈ strictSizeSubset s := (e i).2
    have hieq : (e i).1 = j := hi
    rw [hieq, mem_strictSizeSubset_iff] at hjs
    rw [mem_unitSizeSubset_iff] at hj
    linarith
  have hsub_P : goodQ.image liftBin ∪ (unitSizeSubset s).image unitPart ⊆
      P.parts.filter (IsNearExactBin Δ s) := by
    intro B hB
    rw [Finset.mem_union] at hB
    rw [Finset.mem_filter]
    rcases hB with hB | hB
    · rw [Finset.mem_image] at hB
      rcases hB with ⟨B₀, hB0, rfl⟩
      rw [Finset.mem_filter] at hB0
      have hne : (liftBin B₀).Nonempty := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Q.ne_bot hB0.1)
        exact ⟨(e i).1, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
      have hmemP : liftBin B₀ ∈ P.parts := by
        dsimp only [P, liftStrictPartition]
        rw [mem_parts_partitionOfColoring_iff]
        refine ⟨hne, Sum.inl B₀, fun j ↦ ?_⟩
        have hlift : ∀ i, liftEmb i = (e i).1 := fun _ ↦ rfl
        simp only [liftBin, Finset.mem_map]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [hlift, dite_eq_left (e i).2]
          simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
          rw [Q.part_eq_of_mem hB0.1 hi]
        · intro hj
          by_cases hjs : j ∈ strictSizeSubset s
          · rw [dite_eq_left hjs] at hj
            refine ⟨e.symm ⟨j, hjs⟩, ?_, ?_⟩
            · rw [← Sum.inl.inj hj]
              exact Q.mem_part (Finset.mem_univ _)
            · rw [hlift]; simp
          · rw [dite_eq_right hjs] at hj; cases hj
      have hsum : binSize s (liftBin B₀) = binSize (fun i ↦ s (e i).1) B₀ := by
        have hlift : ∀ i, liftEmb i = (e i).1 := fun _ ↦ rfl
        simp [binSize_def, liftBin, hlift]
      exact ⟨hmemP, isNearExactBin_iff.mpr (by rw [hsum]; exact isNearExactBin_iff.mp hB0.2)⟩
    · rw [Finset.mem_image] at hB
      rcases hB with ⟨j, hj, rfl⟩
      have hjs : j ∉ strictSizeSubset s := by
        rw [mem_unitSizeSubset_iff] at hj
        rw [mem_strictSizeSubset_iff, not_lt]
        exact le_of_eq hj.symm
      have hmemP : unitPart j ∈ P.parts := by
        dsimp only [P, liftStrictPartition]
        rw [mem_parts_partitionOfColoring_iff]
        refine ⟨⟨j, Finset.mem_singleton_self j⟩, Sum.inr j, fun k ↦ ?_⟩
        simp only [unitPart, Finset.mem_singleton]
        constructor
        · rintro rfl; rw [dite_eq_right hjs]
        · intro hk
          by_cases hks : k ∈ strictSizeSubset s
          · rw [dite_eq_left hks] at hk; cases hk
          · rw [dite_eq_right hks] at hk; exact Sum.inr.inj hk
      have hsj : s j = 1 := mem_unitSizeSubset_iff.mp hj
      refine ⟨hmemP, ?_⟩
      rw [isNearExactBin_iff, binSize_singleton, hsj]
      exact ⟨le_rfl, by linarith⟩
  have hcard_union : (goodQ.image liftBin ∪ (unitSizeSubset s).image unitPart).card ≤
      (@Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s) (Classical.decPred _) P.parts).card :=
    by
    have hfilt : @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s)
        (Classical.decPred _) P.parts = P.parts.filter (IsNearExactBin Δ s) := by ext; simp
    rw [hfilt]
    exact Finset.card_le_card hsub_P
  rw [Finset.card_union_of_disjoint hdisj] at hcard_union
  have h1 : (goodQ.image liftBin).card = goodQ.card := by
    refine Finset.card_image_of_injective goodQ fun B₁ B₂ h ↦ ?_
    ext i
    have hlift : ∀ x, liftEmb x = (e x).1 := fun _ ↦ rfl
    have hi_iff : ∀ B : Finset (Fin m), (e i).1 ∈ liftBin B ↔ i ∈ B := fun B ↦ by
      simp only [liftBin, Finset.mem_map, hlift]
      exact ⟨fun ⟨x, hx, hx'⟩ ↦ (e.injective (Subtype.ext hx')) ▸ hx, fun hi ↦ ⟨i, hi, rfl⟩⟩
    have heq_mem := congrArg (fun S : Finset (Fin n) ↦ (e i).1 ∈ S) h
    exact (hi_iff B₁).symm.trans ((eq_iff_iff.mp heq_mem).trans (hi_iff B₂))
  have h2 : ((unitSizeSubset s).image unitPart).card = (unitSizeSubset s).card :=
    Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by
      have := congrArg (fun S : Finset (Fin n) ↦ j₁ ∈ S) h
      simpa [unitPart] using this
  rw [h1, h2] at hcard_union
  dsimp only [P] at hcard_union
  have hfiltQ : @Finset.filter (Finset (Fin m)) (IsNearExactBin Δ (fun i ↦ s (e i).1))
      (Classical.decPred _) Q.parts = goodQ := by ext; simp [goodQ]
  rw [hfiltQ]
  omega

/-- Full AFPTAS for Near Exact Bin Covering (`0 < Δ`, `s j ∈ (0, 1]`): reduces `Δ' = min Δ 1` and
removes unit-size items (`s j = 1`, packed as singletons) before running `afptasStrict`. -/
noncomputable def afptas (invEps : ℕ) {Δ : ℝ} (hΔpos : 0 < Δ) {n : ℕ}
    {s : Fin n → ℝ} (hs : IsValidSizes s) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  let Δ' : ℝ := min Δ 1
  have hΔ'pos : 0 < Δ' := lt_min hΔpos zero_lt_one
  have hΔ'le : Δ' ≤ 1 := min_le_right Δ 1
  let e : Fin (strictSizeSubset s).card ≃ {j : Fin n // j ∈ strictSizeSubset s} :=
    (strictSizeSubset s).equivFin.symm
  let sStrict : Fin (strictSizeSubset s).card → ℝ := fun i ↦ s (e i).1
  have hsStrict : IsValidSizes sStrict :=
    isValidSizes_iff.mpr fun i ↦ isValidSizes_iff.mp hs (e i).1
  exact liftStrictPartition e (afptasStrict invEps hΔ'pos hΔ'le hsStrict)

theorem afptas_approx {invEps n : ℕ} (he : 12 ≤ invEps) {Δ : ℝ} (hΔpos : 0 < Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) :
    let ε : ℝ := 1 / (invEps : ℝ)
    let Δ' : ℝ := min Δ 1
    let k : ℕ := invDeltaNat Δ'
    (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) * (nebcOpt Δ s : ℝ) -
        (2 * (invEps : ℝ) ^ 2 * (k : ℝ) ^ 4 + 3) ≤
      (nebcReward Δ s (afptas invEps hΔpos hs) : ℝ) := by
  classical
  intro ε Δ' k
  have hΔ'pos : 0 < Δ' := lt_min hΔpos zero_lt_one
  have hΔ'le : Δ' ≤ 1 := min_le_right Δ 1
  let e : Fin (strictSizeSubset s).card ≃ {j : Fin n // j ∈ strictSizeSubset s} :=
    (strictSizeSubset s).equivFin.symm
  let sStrict : Fin (strictSizeSubset s).card → ℝ := fun i ↦ s (e i).1
  have hsStrict : IsStrictUnitSizes sStrict :=
    isStrictUnitSizes_iff.mpr fun i ↦
      ⟨(isValidSizes_iff.mp hs (e i).1).1, (mem_strictSizeSubset_iff (s := s)).mp (e i).2⟩
  have hεpos : 0 < ε := by dsimp only [ε]; positivity
  have hεle : ε ≤ 1 / 12 := by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he)
  have hstrict_bound := afptasStrict_approx he hΔ'pos hΔ'le hsStrict
  have hrew_lift := nebcReward_liftStrictPartition_ge hΔ'pos hs e
    (afptasStrict invEps hΔ'pos hΔ'le hsStrict.isValidSizes)
  have hrew_mono : nebcReward Δ' s (afptas invEps hΔpos hs) ≤
      nebcReward Δ s (afptas invEps hΔpos hs) := by
    rw [nebcReward_def, nebcReward_def]
    refine partitionReward_mono _ fun B _ hB ↦ ?_
    rw [isNearExactBin_iff] at hB ⊢
    exact ⟨hB.1, by linarith [hB.2, min_le_left Δ 1]⟩
  have hrew_ge : ((unitSizeSubset s).card : ℝ) +
      (nebcReward Δ' sStrict (afptasStrict invEps hΔ'pos hΔ'le hsStrict.isValidSizes) : ℝ) ≤
      (nebcReward Δ s (afptas invEps hΔpos hs) : ℝ) := by
    have hrew_eq : afptas invEps hΔpos hs =
        liftStrictPartition e (afptasStrict invEps hΔ'pos hΔ'le hsStrict.isValidSizes) := rfl
    rw [hrew_eq] at hrew_mono
    exact_mod_cast hrew_lift.trans hrew_mono
  have hopt_red : nebcOpt Δ s = (unitSizeSubset s).card + nebcOpt Δ' sStrict := by
    obtain ⟨e', he'⟩ := nebcOpt_eq_unitCard_add_strictOpt hΔ'pos hs
    have hopt_Δ' : nebcOpt Δ s = nebcOpt Δ' s := by
      rcases le_or_gt Δ 1 with hle1 | hgt1
      · simp [Δ', min_eq_left hle1]
      · simp only [Δ', min_eq_right hgt1.le]
        exact nebcOpt_eq_nebcOpt_one_of_one_le hgt1.le hs
    have hstrict_eq : nebcOpt Δ' (fun i ↦ s (e' i).1) = nebcOpt Δ' sStrict := by
      let iso : Fin (strictSizeSubset s).card ≃ Fin (strictSizeSubset s).card :=
        e'.trans e.symm
      have hs_eq : ∀ i, s (e' i).1 = sStrict (iso i) := fun i ↦
        congrArg (fun x : {j : Fin n // j ∈ strictSizeSubset s} ↦ s x.1)
          (e.apply_symm_apply (e' i)).symm
      have hcard_map : ∀ {a b : ℕ} (f : Fin a ≃ Fin b) (sa : Fin a → ℝ) (sb : Fin b → ℝ),
          (∀ i, sa i = sb (f i)) → nebcOpt Δ' sa ≤ nebcOpt Δ' sb := fun f sa sb hfs ↦ by
        rw [nebcOpt_def]
        refine Finset.sup_le fun Q _ ↦ ?_
        let Q' : Finpartition (Finset.univ : Finset (Fin _)) :=
          partitionOfColoring fun j ↦ Q.part (f.symm j)
        refine le_trans ?_ (nebcReward_le_nebcOpt Δ' sb Q')
        rw [nebcReward_def, nebcReward_def, partitionReward_def, partitionReward_def]
        let mapBin : Finset (Fin _) → Finset (Fin _) := fun B ↦ B.map f.toEmbedding
        refine Finset.card_le_card_of_injOn mapBin (fun B hB ↦ ?_) (fun B₁ _ B₂ _ h ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hB ⊢
          have hne : (mapBin B).Nonempty := by
            obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Q.ne_bot hB.1)
            exact ⟨f i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
          have hmemQ' : mapBin B ∈ Q'.parts := by
            dsimp only [Q']
            rw [mem_parts_partitionOfColoring_iff]
            refine ⟨hne, B, fun j ↦ ?_⟩
            simp only [mapBin, Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨i, hi, rfl⟩
              simp [Q.part_eq_of_mem hB.1 hi]
            · intro hj
              exact ⟨f.symm j, hj ▸ Q.mem_part (Finset.mem_univ _), by simp⟩
          have hsz : binSize sb (mapBin B) = binSize sa B := by
            simp only [binSize_def, mapBin, Finset.sum_map, Equiv.coe_toEmbedding]
            exact Finset.sum_congr rfl fun i _ ↦ (hfs i).symm
          exact ⟨hmemQ', by rw [isNearExactBin_iff, hsz]; exact isNearExactBin_iff.mp hB.2⟩
        · ext i
          have hi_iff : ∀ B : Finset (Fin _), f i ∈ mapBin B ↔ i ∈ B := fun B ↦ by
            simp only [mapBin, Finset.mem_map, Equiv.coe_toEmbedding]
            exact ⟨fun ⟨x, hx, hx'⟩ ↦ f.injective hx' ▸ hx, fun hi ↦ ⟨i, hi, rfl⟩⟩
          have heq_mem := congrArg (fun S : Finset (Fin _) ↦ f i ∈ S) h
          exact (hi_iff B₁).symm.trans ((eq_iff_iff.mp heq_mem).trans (hi_iff B₂))
      refine le_antisymm ?_ ?_
      · exact hcard_map iso _ sStrict hs_eq
      · exact hcard_map iso.symm sStrict _ fun i ↦ by
          have h := hs_eq (iso.symm i)
          rw [iso.apply_symm_apply] at h
          exact h.symm
    rw [hopt_Δ', he', hstrict_eq]
  have hopt_r : (nebcOpt Δ s : ℝ) = ((unitSizeSubset s).card : ℝ) + (nebcOpt Δ' sStrict : ℝ) := by
    exact_mod_cast hopt_red
  have hprod_le : (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) ≤ 1 := by
    have h1 : 0 ≤ 1 - 3 * ε := by linarith
    have h2 : 0 ≤ 1 - ε := by linarith
    have h3 : 0 ≤ 1 - 2 * ε := by linarith
    have h1' : 1 - 3 * ε ≤ 1 := by linarith
    have h2' : 1 - ε ≤ 1 := by linarith
    have h3' : 1 - 2 * ε ≤ 1 := by linarith
    have h12 : (1 - 3 * ε) * (1 - ε) ≤ 1 := by nlinarith
    nlinarith
  have hprod_nn : 0 ≤ (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) := by
    have h1 : 0 ≤ 1 - 3 * ε := by linarith
    have h2 : 0 ≤ 1 - ε := by linarith
    have h3 : 0 ≤ 1 - 2 * ε := by linarith
    positivity
  have hunit_shrink : (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) * ((unitSizeSubset s).card : ℝ) ≤
      ((unitSizeSubset s).card : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ ((unitSizeSubset s).card : ℝ) from Nat.cast_nonneg _]
  rw [hopt_r]
  have hmul : (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) *
        (((unitSizeSubset s).card : ℝ) + (nebcOpt Δ' sStrict : ℝ)) =
      (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) * ((unitSizeSubset s).card : ℝ) +
      (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) * (nebcOpt Δ' sStrict : ℝ) := by ring
  rw [hmul]
  dsimp only [ε, Δ', k] at hunit_shrink hstrict_bound hrew_ge ⊢
  linarith

/-- **Main AFPTAS Theorem (`GRBC_arxiv.tex` §1, §3.3, §4–5)**: for any fixed `Δ > 0` and any
desired approximation accuracy `η > 0`, there exist `invEps ≥ 12` (with `invEps = O(1/η)`) and
an additive constant `C ≥ 0` depending only on `Δ` and `η` such that on every valid instance
`s : Fin n → ℝ`, `nebcOpt Δ s ≤ (1 + η) * nebcReward Δ s (afptas invEps hΔpos hs) + C`. -/
theorem afptas_main_theorem {Δ : ℝ} (hΔpos : 0 < Δ) {η : ℝ} (hηpos : 0 < η) :
    ∃ (invEps : ℕ) (C : ℝ),
      12 ≤ invEps ∧
      (invEps : ℝ) ≤ max 12 (6 * (1 + η) / η + 1) ∧
      0 ≤ C ∧
      ∀ {n : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s),
        (nebcOpt Δ s : ℝ) ≤
          (1 + η) * (nebcReward Δ s (afptas invEps hΔpos hs) : ℝ) + C := by
  let t : ℝ := 6 * (1 + η) / η
  let invEps : ℕ := max 12 (Nat.ceil t)
  let k : ℕ := invDeltaNat (min Δ 1)
  let C : ℝ := (1 + η) * (2 * (invEps : ℝ) ^ 2 * (k : ℝ) ^ 4 + 3)
  refine ⟨invEps, C, le_max_left 12 (Nat.ceil t), ?_, by positivity, fun {n} {s} hs ↦ ?_⟩
  · have hceil : (Nat.ceil t : ℝ) < t + 1 := Nat.ceil_lt_add_one (by positivity)
    rcases le_total 12 (Nat.ceil t) with h12 | h12
    · rw [show invEps = Nat.ceil t from max_eq_right h12]
      exact le_trans hceil.le (le_max_right _ _)
    · rw [show invEps = 12 from max_eq_left h12]
      exact_mod_cast le_max_left (12 : ℝ) (t + 1)
  · have h12 : 12 ≤ invEps := le_max_left 12 (Nat.ceil t)
    let ε : ℝ := 1 / (invEps : ℝ)
    have hεpos : 0 < ε := by dsimp only [ε]; positivity
    have hεle : ε ≤ 1 / 12 := by
      dsimp only [ε]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h12)
    have happrox := afptas_approx h12 hΔpos hs
    have ht_le : t ≤ (invEps : ℝ) :=
      le_trans (Nat.le_ceil t) (by exact_mod_cast le_max_right 12 (Nat.ceil t))
    have h6eps : 6 * ε ≤ η / (1 + η) := by
      dsimp only [ε, t] at ht_le ⊢
      have hpos_eps : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast (by omega : 0 < invEps)
      have h1η : (0 : ℝ) < 1 + η := by linarith
      rw [mul_one_div, div_le_div_iff₀ hpos_eps h1η]
      have hη_mul : 6 * (1 + η) ≤ (invEps : ℝ) * η := (div_le_iff₀ hηpos).mp ht_le
      linarith
    have h1_6_ge : 1 / (1 + η) ≤ 1 - 6 * ε := by
      have h1η : (0 : ℝ) < 1 + η := by linarith
      have hid : 1 - η / (1 + η) = 1 / (1 + η) := by field_simp; ring
      linarith
    have hpoly : 1 - 6 * ε ≤ (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) := by
      have hdiff : (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) - (1 - 6 * ε) = ε ^ 2 * (11 - 6 * ε) := by
        ring
      have hnn : 0 ≤ ε ^ 2 * (11 - 6 * ε) := mul_nonneg (sq_nonneg ε) (by linarith)
      linarith
    have hcoef_ge : 1 / (1 + η) ≤ (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) := h1_6_ge.trans hpoly
    have hopt_nn : (0 : ℝ) ≤ (nebcOpt Δ s : ℝ) := Nat.cast_nonneg _
    have hstep1 : (1 / (1 + η)) * (nebcOpt Δ s : ℝ) ≤
        (1 - 3 * ε) * (1 - ε) * (1 - 2 * ε) * (nebcOpt Δ s : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef_ge hopt_nn
    have hstep2 : (1 / (1 + η)) * (nebcOpt Δ s : ℝ) ≤
        (nebcReward Δ s (afptas invEps hΔpos hs) : ℝ) +
          (2 * (invEps : ℝ) ^ 2 * (k : ℝ) ^ 4 + 3) := by
      dsimp only [ε, k] at hstep1 happrox ⊢
      linarith
    have h1η : (0 : ℝ) < 1 + η := by linarith
    calc (nebcOpt Δ s : ℝ)
        = (1 + η) * ((1 / (1 + η)) * (nebcOpt Δ s : ℝ)) := by field_simp
      _ ≤ (1 + η) * ((nebcReward Δ s (afptas invEps hΔpos hs) : ℝ) +
            (2 * (invEps : ℝ) ^ 2 * (k : ℝ) ^ 4 + 3)) :=
          mul_le_mul_of_nonneg_left hstep2 h1η.le
      _ = (1 + η) * (nebcReward Δ s (afptas invEps hΔpos hs) : ℝ) + C := by
          dsimp only [C]; ring

end AFPTASSolver

section ComplexityAndNonVacuity

/-- **AFPTAS Complexity Summary (`GRBC_arxiv.tex` Lemmas 2, 4, 9 and §5.3)**:
collects the polynomial iteration bound on `(validCertFinset ×ˢ range (n + 1))`, the logarithmic
grid bound, the $I_1$ LP dimension bounds, the $I_2$ LP row bound, and the polynomial step bound
for `approxSepOracle` on any strict sub-unit instance `s` and `Δ' = min Δ 1`. -/
theorem afptas_complexity_summary {invEps n : ℕ} (he : 12 ≤ invEps) {Δ : ℝ} (hΔpos : 0 < Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec (invDeltaNat (min Δ 1)))
    (β : ℕ) :
    let Δ' := min Δ 1
    let k := invDeltaNat Δ'
    let δ := afptasDelta Δ'
    let ε : ℝ := 1 / (invEps : ℝ)
    (validCertFinset Δ' ε s ×ˢ Finset.range (n + 1)).card ≤
      (n + 1) * (2 + Nat.floor (Real.logb (1 + ε * δ ^ 3) ((max n 1 : ℕ) : ℝ))) ^
        (2 * hugeClassCount k) ∧
    (1 ≤ n → 2 + Real.logb (1 + ε * δ ^ 3) n ≤ 2 + 2 / (ε * δ ^ 3) * Real.log n) ∧
    (distinctSizesI1 invEps k s cert).card ≤ invEps ^ 2 * k ^ 4 ∧
    (distinctSizesI2 invEps k s (fun ψ ↦ (cert ψ).2) β).card ≤ invEps ^ 2 * k ^ 4 ∧
    ((∀ eσ : Fin (distinctSizesI1 invEps k s cert).card ≃ distinctSizesI1 invEps k s cert,
        let _ : Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ') := fintypeBinConfigI1
          (Nat.le_trans (by omega : 1 ≤ 4)
            (four_le_invDeltaNat (lt_min hΔpos zero_lt_one) (min_le_right Δ 1)))
          (min_le_right Δ 1) (fun i ↦ (sizeTypeI1_bounds hs eσ i).1)
        Fintype.card (BinConfigI1 (sizeTypeI1 eσ) Δ') ≤ (invEps ^ 2 * k ^ 4 + 1) ^ (2 * k)) ∧
      approxSepOracleSteps n invEps k
        (sTypeI2 invEps k s (fun ψ ↦ (cert ψ).2) β)
        (nuI2 invEps k s (fun ψ ↦ (cert ψ).2) β) (fun _ ↦ 0) ≤
        12 * ((distinctSizesI2 invEps k s (fun ψ ↦ (cert ψ).2) β).card + n + 1) *
          (gridDenomI2 invEps k n + 1) ^ 2) := by
  intro Δ' k δ ε
  have hΔ'pos : 0 < Δ' := lt_min hΔpos zero_lt_one
  have hΔ'le : Δ' ≤ 1 := min_le_right Δ 1
  have hk4 : 4 ≤ k := four_le_invDeltaNat hΔ'pos hΔ'le
  have hδpos : 0 < δ := afptasDelta_pos hΔ'pos hΔ'le
  have hδq : δ ≤ 1 / 4 := afptasDelta_le_quarter hΔ'pos hΔ'le
  have hεpos : 0 < ε := by dsimp only [ε]; positivity
  have hedpos : 0 < ε * δ ^ 3 := by positivity
  have hedle : ε * δ ^ 3 ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / 12 := by
      dsimp only [ε]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he)
    have h2 : δ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδpos.le hδq 3
    nlinarith
  refine ⟨?_, fun hn ↦ two_add_logb_le hedpos hedle hn, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_range, mul_comm]
    exact Nat.mul_le_mul_left (n + 1) (card_validCertFinset_le Δ' ε s)
  · exact lpRowsI1_le_poly (by omega) (Nat.le_trans (by omega) hk4) s cert
  · exact card_distinctSizesI2_le (by omega) (Nat.le_trans (by omega) hk4) s _ β
  · intro eσ
    let _ : Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ') := fintypeBinConfigI1
      (Nat.le_trans (by omega : 1 ≤ 4)
        (four_le_invDeltaNat (lt_min hΔpos zero_lt_one) (min_le_right Δ 1)))
      (min_le_right Δ 1) (fun i ↦ (sizeTypeI1_bounds hs eσ i).1)
    exact lpColsI1_le_poly (by omega) (Nat.le_trans (by omega) hk4) hΔ'le hs cert eσ
  · exact approxSepOracleSteps_le _ _ (sum_nuI2_le invEps k s _ β) _

/-- Concrete non-vacuous execution witness for `afptas` and `afptas_main_theorem`. -/
theorem afptas_nonvacuous_witness :
    let Δ : ℝ := 1 / 2
    let hΔpos : 0 < Δ := by norm_num
    let s : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hs : IsValidSizes s := (isValidSizes_iff (s := s)).mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
    IsValidSizes s ∧ nebcOpt Δ s = 1 ∧
      ∃ invEps C : ℕ, 12 ≤ invEps ∧
        (nebcOpt Δ s : ℝ) ≤
          (1 + (1 / 2 : ℝ)) * (nebcReward Δ s (afptas invEps hΔpos hs) : ℝ) + C := by
  classical
  intro Δ hΔpos s hs
  have hopt_le : nebcOpt Δ s ≤ 1 := by
    rw [nebcOpt_def]
    refine Finset.sup_le fun P _ ↦ ?_
    rw [nebcReward_def, partitionReward_def]
    by_cases hmt : (P.parts.filter (IsNearExactBin Δ s)).Nonempty
    · obtain ⟨B, hB⟩ := hmt
      have hB' := Finset.mem_filter.mp hB
      have hB1 : 1 ≤ binSize s B := (isNearExactBin_iff.mp hB'.2).1
      have hBsz : binSize s B = (B.card : ℝ) * (1 / 2 : ℝ) := by
        simp [binSize_def, s]
      have hcard2 : 2 ≤ B.card := by
        have h : (2 : ℝ) ≤ (B.card : ℝ) := by linarith
        exact_mod_cast h
      have hsub : B ⊆ Finset.univ := Finset.subset_univ B
      have hcard_univ : (Finset.univ : Finset (Fin 2)).card ≤ B.card := by
        simpa [Finset.card_univ, Fintype.card_fin] using hcard2
      have hBuniv : B = Finset.univ := Finset.eq_of_subset_of_card_le hsub hcard_univ
      have hcard1 : P.parts.card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨B, Finset.eq_singleton_iff_unique_mem.mpr ⟨hB'.1, fun B' hB'mem ↦ ?_⟩⟩
        by_contra hne
        have hdj := P.disjoint hB'.1 hB'mem (Ne.symm hne)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB'mem)
        exact Finset.disjoint_right.mp hdj hx (hBuniv ▸ Finset.mem_univ x)
      have hfilt : @Finset.filter (Finset (Fin 2)) (IsNearExactBin Δ s) (Classical.decPred _)
          P.parts = P.parts.filter (IsNearExactBin Δ s) := by ext; simp
      rw [hfilt]
      exact (Finset.card_filter_le P.parts (IsNearExactBin Δ s)).trans hcard1.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hfilt : @Finset.filter (Finset (Fin 2)) (IsNearExactBin Δ s) (Classical.decPred _)
          P.parts = P.parts.filter (IsNearExactBin Δ s) := by ext; simp
      rw [hfilt, hmt, Finset.card_empty]
      exact Nat.zero_le 1
  have hopt_ge : 1 ≤ nebcOpt Δ s := by
    let P₁ : Finpartition (Finset.univ : Finset (Fin 2)) := Finpartition.indiscrete (by decide)
    have hP1 : P₁.parts = {Finset.univ} := rfl
    have hrew : nebcReward Δ s P₁ = 1 := by
      rw [nebcReward_def, partitionReward_def]
      have hfilt : @Finset.filter (Finset (Fin 2)) (IsNearExactBin Δ s) (Classical.decPred _)
          P₁.parts = {Finset.univ} := by
        ext B
        simp only [Finset.mem_filter, hP1, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl
          refine ⟨rfl, isNearExactBin_iff.mpr ?_⟩
          have : binSize s Finset.univ = 1 := by simp [binSize_def, s]
          rw [this]; exact ⟨le_rfl, by norm_num⟩
      rw [hfilt, Finset.card_singleton]
    exact hrew ▸ nebcReward_le_nebcOpt Δ s P₁
  have hopt_eq : nebcOpt Δ s = 1 := le_antisymm hopt_le hopt_ge
  obtain ⟨invEps, C, h12, _, _, hbound⟩ := afptas_main_theorem hΔpos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨hs, hopt_eq, invEps, Nat.ceil C, h12, ?_⟩
  have hb := hbound hs
  exact hb.trans (add_le_add_right (Nat.le_ceil C) _)

end ComplexityAndNonVacuity

end Papers.arxiv_2202_10904
