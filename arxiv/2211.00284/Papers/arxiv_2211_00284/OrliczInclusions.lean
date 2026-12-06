module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Saubhagyalaxmi Singh, "New Generalized Geometric Difference Sequence Spaces",
   arXiv:2211.00284 (v1), https://arxiv.org/abs/2211.00284. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2211_00284.OrliczSpaces
public import Papers.arxiv_2211_00284.StatisticalConvergence
public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Delta2

/-!
# Inclusions, Solidity, and Statistical Convergence for Geometric Orlicz Difference Spaces

This module formalizes the second half of Section 4 of Saubhagyalaxmi Singh, *"New Generalized
Geometric Difference Sequence Spaces"* (`arXiv:2211.00284v1`, lines 523–614):

* Unit-exponent specializations `[V, λ, M]^G(Δ_G^m)`, `[V, λ, M]_0^G(Δ_G^m)`, and
  `[V, λ, M]_\infty^G(Δ_G^m)` (`MemGeomVpOrliczOne`, `MemGeomVpOrliczOneZero`,
  `MemGeomVpOrliczOneBounded`), their inclusion `[V, λ, M]^G ⊆ [V, λ, M]_\infty^G`, and the
  equivalence `[V, λ, id]^G(Δ_G^m) ↔ [V, λ]_G(Δ_G^m)`.
* Order inclusions across $\Delta_G^i \to \Delta_G^m$ (`i ≤ m`) and explicit `Set.ssubset` strict
  inclusions (`i < m` / `m - 1 < m`) for $[V, \lambda, M]_0^G$, $[V, \lambda, M]^G$, and
  $[V, \lambda, M]_\infty^G$.
* Solidity of $[V, \lambda, M, p]_0^G$ and $[V, \lambda, M, p]_\infty^G$ at order `m = 0` under
  geometric unit-ball scalar multipliers `|α_k|^G ≤ 1_G`.
* Refutation of $[V, \lambda](\Delta_G^m) \subset [V, \lambda, M](\Delta_G^m)$ under global
  $\Delta_2$ alone via $M(t) = t^2$ (`OrliczFun.power 2`, `OrliczFun.globalDelta2_power`) and
  repaired inclusion under `HasLinearGrowth M` (lines 585–601).
* Inclusion $[V, \lambda, M]^G(\Delta_G^m) \subseteq S_\lambda(\Delta_G^m)$ into geometric
  $\lambda$-statistical convergence (lines 602–614).

## Main declarations

* `HasLinearGrowth`, `hasLinearGrowth_power_one`: linear upper growth condition `M t ≤ C * t`.
* `MemGeomVpOrliczOne`, `MemGeomVpOrliczOneZero`, `MemGeomVpOrliczOneBounded`,
  `MemGeomVpOrliczOne.memGeomVpOrliczOneBounded`,
  `memGeomVpOrliczOne_power_one_iff_memGeomStrongVp`.
* `memGeomVpOrliczOneZero_of_le`, `memGeomVpOrliczOne_of_le`,
  `memGeomVpOrliczOneBounded_of_le`: monotone difference-order inclusions.
* `geomVpOrliczOneZero_ssubset_of_lt`, `geomVpOrliczOne_ssubset_of_lt`,
  `geomVpOrliczOneBounded_ssubset_of_lt`: explicit strict inclusions.
* `memGeomVpOrliczZero_mul_of_gnorm_le_one`,
  `memGeomVpOrliczBounded_mul_of_gnorm_le_one`: solidity.
* `exists_memGeomStrongCesaro_not_memGeomVpOrliczOne_sq`,
  `memGeomVpOrliczOne_of_memGeomStrongVp_of_linearGrowth`: $\Delta_2$ counterexample and repair.
* `geomVpStatTendsto_of_memGeomVpOrliczOne`, `memGeomVpStat_of_memGeomVpOrliczOne`,
  `memGeomVpOrliczOne_subset_memGeomVpStat`: statistical convergence inclusion.

## Source correspondence

* Section 4, Theorem (`\label{thm2.4.3}`, lines 523–547): `memGeomVpOrliczOneZero_of_le`,
  `memGeomVpOrliczOne_of_le`, `memGeomVpOrliczOneBounded_of_le`,
  `geomVpOrliczOneZero_ssubset_of_lt`, `geomVpOrliczOne_ssubset_of_lt`,
  `geomVpOrliczOneBounded_ssubset_of_lt`.
* Section 4, Theorem (`\label{ch2th2.4.4}`, lines 558–568):
  `memGeomVpOrliczZero_mul_of_gnorm_le_one`, `memGeomVpOrliczBounded_mul_of_gnorm_le_one`.
* Section 4, $\Delta_2$ theorem (lines 585–601):
  `exists_memGeomStrongCesaro_not_memGeomVpOrliczOne_sq`,
  `memGeomVpOrliczOne_of_memGeomStrongVp_of_linearGrowth`.
* Section 4, statistical inclusion (lines 602–614): `geomVpStatTendsto_of_memGeomVpOrliczOne`,
  `memGeomVpStat_of_memGeomVpOrliczOne`, `memGeomVpOrliczOne_subset_memGeomVpStat`.

## Formalization Notes

* Line 585 claims $[V, \lambda](\Delta_G^m) \subset [V, \lambda, M](\Delta_G^m)$ for every
  Orlicz function satisfying the $\Delta_2$-condition; `OrliczFun.power 2` satisfies
  `OrliczFun.GlobalDelta2` yet fails this inclusion
  (`exists_memGeomStrongCesaro_not_memGeomVpOrliczOne_sq`), whereas `HasLinearGrowth M` repairs it
  (`memGeomVpOrliczOne_of_memGeomStrongVp_of_linearGrowth`).
-/

@[expose] public section

noncomputable section

open Filter Finset GeometricCalculus GeometricComplex PaperLib.MusielakOrliczSeq
open scoped Topology

namespace Papers.arxiv_2211_00284

/-! ### Unit-Exponent Spaces and Linear Growth Helper -/

/-- Linear growth condition `∃ C > 0, ∀ t ≥ 0, M t ≤ C * t` on an Orlicz function `M`. -/
def HasLinearGrowth (M : OrliczFun) : Prop :=
  ∃ C > 0, ∀ t ≥ 0, M t ≤ C * t

/-- The identity Orlicz function `OrliczFun.power 1 le_rfl` (`t ↦ t`) has linear growth. -/
theorem hasLinearGrowth_power_one : HasLinearGrowth (OrliczFun.power 1 le_rfl) :=
  ⟨1, zero_lt_one, fun t _ ↦ by simp [OrliczFun.power_apply, Real.rpow_one]⟩

/-- Unit-exponent space $[V, \lambda, M]^G(\Delta_G^m)$ ($p_k = 1$). -/
def MemGeomVpOrliczOne (lam : ℕ → ℝ) (M : OrliczFun) (m : ℕ)
    (x : ℕ → GeometricComplex) : Prop :=
  MemGeomVpOrlicz lam M (fun _ ↦ 1) m x

/-- Unit-exponent null space $[V, \lambda, M]_0^G(\Delta_G^m)$ ($p_k = 1$). -/
def MemGeomVpOrliczOneZero (lam : ℕ → ℝ) (M : OrliczFun) (m : ℕ)
    (x : ℕ → GeometricComplex) : Prop :=
  MemGeomVpOrliczZero lam M (fun _ ↦ 1) m x

/-- Unit-exponent bounded space $[V, \lambda, M]_\infty^G(\Delta_G^m)$ ($p_k = 1$). -/
def MemGeomVpOrliczOneBounded (lam : ℕ → ℝ) (M : OrliczFun) (m : ℕ)
    (x : ℕ → GeometricComplex) : Prop :=
  MemGeomVpOrliczBounded lam M (fun _ ↦ 1) m x

theorem memGeomVpOrliczOne_def (lam : ℕ → ℝ) (M : OrliczFun) (m : ℕ)
    (x : ℕ → GeometricComplex) :
    MemGeomVpOrliczOne lam M m x ↔ MemGeomVpOrlicz lam M (fun _ ↦ 1) m x := Iff.rfl

theorem memGeomVpOrliczOneZero_def (lam : ℕ → ℝ) (M : OrliczFun) (m : ℕ)
    (x : ℕ → GeometricComplex) :
    MemGeomVpOrliczOneZero lam M m x ↔ MemGeomVpOrliczZero lam M (fun _ ↦ 1) m x := Iff.rfl

theorem memGeomVpOrliczOneBounded_def (lam : ℕ → ℝ) (M : OrliczFun) (m : ℕ)
    (x : ℕ → GeometricComplex) :
    MemGeomVpOrliczOneBounded lam M m x ↔ MemGeomVpOrliczBounded lam M (fun _ ↦ 1) m x := Iff.rfl

theorem MemGeomVpOrliczOneZero.memGeomVpOrliczOne {lam : ℕ → ℝ} {M : OrliczFun} {m : ℕ}
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczOneZero lam M m x) :
    MemGeomVpOrliczOne lam M m x := hx.memGeomVpOrlicz

theorem MemGeomVpOrliczOneZero.memGeomVpOrliczOneBounded {lam : ℕ → ℝ} {M : OrliczFun}
    {m : ℕ} {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczOneZero lam M m x) :
    MemGeomVpOrliczOneBounded lam M m x := hx.memGeomVpOrliczBounded

/-- Inclusion `[V, λ, M]^G(Δ_G^m) ⊆ [V, λ, M]_∞^G(Δ_G^m)` for generalized de la Vallée-Poussin
weights `lam`. -/
theorem MemGeomVpOrliczOne.memGeomVpOrliczOneBounded {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {M : OrliczFun} {m : ℕ} {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOne lam M m x) : MemGeomVpOrliczOneBounded lam M m x := by
  rcases hx with ⟨L, r, hr, hlim⟩
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  have hr2 : 0 < 2 * r := by positivity
  refine ⟨2 * r, hr2, (1 / 2) * B + (1 / 2) * M (‖L.toComplex‖ / r), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hpoint : ∀ k,
      M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - (0 : GeometricComplex).toComplex‖ /
        (2 * r)) ≤ (1 / 2) * M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
          (1 / 2) * M (‖L.toComplex‖ / r) := by
    intro k; rw [toComplex_zero, sub_zero]
    have htri : ‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ / (2 * r) ≤
        (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
          (1 / 2) * (‖L.toComplex‖ / r) := by
      have hnt := div_le_div_of_nonneg_right
        (norm_add_le (seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex) L.toComplex)
        hr2.le
      simp only [sub_add_cancel] at hnt
      linarith [show (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ + ‖L.toComplex‖) /
        (2 * r) = (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
        (1 / 2) * (‖L.toComplex‖ / r) by ring]
    have hcomb_nn : 0 ≤ (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
        (1 / 2) * (‖L.toComplex‖ / r) := by positivity
    exact (M.monotoneOn (div_nonneg (norm_nonneg _) hr2.le) hcomb_nn htri).trans
      (M.convex_comb_le (by norm_num) (by norm_num) (by norm_num)
        (div_nonneg (norm_nonneg _) hr.le) (div_nonneg (norm_nonneg _) hr.le))
  have hcard : (lam n)⁻¹ * ((vpBlock lam n).card : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ (hlam.pos n), mul_one]; exact hlam.card_vpBlock_le n
  have hsum : orliczVpMean lam M (fun _ ↦ 1) m x 0 (2 * r) n ≤
      (1 / 2) * orliczVpMean lam M (fun _ ↦ 1) m x L r n +
        (1 / 2) * M (‖L.toComplex‖ / r) := by
    simp only [orliczVpMean_def, Real.rpow_one]
    calc (lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
            M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - (0 : GeometricComplex).toComplex‖ /
              (2 * r))
        ≤ (lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
            ((1 / 2) * M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
              (1 / 2) * M (‖L.toComplex‖ / r)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpoint k)
            (inv_nonneg.2 (hlam.nonneg n))
      _ = (1 / 2) * ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
            M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r)) +
          (1 / 2) * M (‖L.toComplex‖ / r) * ((lam n)⁻¹ * ((vpBlock lam n).card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (1 / 2) * ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
            M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r)) +
          (1 / 2) * M (‖L.toComplex‖ / r) * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard
            (mul_nonneg (by norm_num) (M.nonneg (div_nonneg (norm_nonneg _) hr.le))))
      _ = _ := by ring
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) (by norm_num)) le_rfl)

/-- Equivalence `[V, λ, id]^G(Δ_G^m) ↔ [V, λ]_G(Δ_G^m)` for `M = OrliczFun.power 1 le_rfl`. -/
theorem memGeomVpOrliczOne_power_one_iff_memGeomStrongVp {lam : ℕ → ℝ} (m : ℕ)
    (x : ℕ → GeometricComplex) :
    MemGeomVpOrliczOne lam (OrliczFun.power 1 le_rfl) m x ↔ MemGeomStrongVp lam m x := by
  rw [memGeomVpOrliczOne_def, memGeomVpOrlicz_def, memGeomStrongVp_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨L, r, hr, hlim⟩
    refine ⟨L, geomStrongVpTendsto_iff.2 ((memVpZero_iff _ _).2 ?_)⟩
    have hmul := hlim.const_mul r; rw [mul_zero] at hmul
    convert hmul using 1; ext n
    simp only [orliczVpMean_def, OrliczFun.power_apply, Real.rpow_one, vpAbsMean_def]
    rw [← mul_assoc, mul_comm r, mul_assoc]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_div_cancel₀ _ hr.ne').symm
  · rintro ⟨L, hL⟩
    refine ⟨L, 1, zero_lt_one, ?_⟩
    rw [geomStrongVpTendsto_iff, memVpZero_iff] at hL
    convert hL using 1; ext n
    simp [orliczVpMean_def, OrliczFun.power_apply, Real.rpow_one, vpAbsMean_def]

/-! ### Order Inclusions Across Difference Orders (Theorem 4.3 / `\label{thm2.4.3}`) -/

private theorem orliczVpMean_one_succ_le {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) (m : ℕ) (x : ℕ → GeometricComplex) (L : GeometricComplex)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    orliczVpMean lam M (fun _ ↦ 1) (m + 1) x 0 (2 * r) n ≤
      (1 / 2) * orliczVpMean lam M (fun _ ↦ 1) m x L r n +
        orliczVpMean lam M (fun _ ↦ 1) m x L r (n + 1) := by
  have hr2 : 0 < 2 * r := by positivity
  simp only [orliczVpMean_def, Real.rpow_one, toComplex_zero, sub_zero]
  have hpoint : ∀ k : ℕ,
      M (‖seqDiffIter (m + 1) (fun j ↦ (x j).toComplex) k‖ / (2 * r)) ≤
        (1 / 2) * M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
          (1 / 2) * M (‖seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex‖ / r) := by
    intro k; rw [seqDiffIter_succ_apply]
    have hdiff : seqDiffIter m (fun j ↦ (x j).toComplex) k -
        seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) =
        (seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex) -
          (seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex) := by ring
    have hnorm : ‖seqDiffIter m (fun j ↦ (x j).toComplex) k -
        seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1)‖ / (2 * r) ≤
        (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
          (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex‖ / r) := by
      rw [hdiff]
      have htri := div_le_div_of_nonneg_right (norm_sub_le
        (seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex)
        (seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex)) hr2.le
      linarith [show (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ +
        ‖seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex‖) / (2 * r) =
        (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
        (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex‖ / r) by ring]
    have hconv := M.convex_comb_le (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
      (div_nonneg (norm_nonneg (seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex)) hr.le)
      (div_nonneg (norm_nonneg
        (seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex)) hr.le)
    have hcomb_nn : 0 ≤ (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
        (1 / 2) * (‖seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex‖ / r) := by
      positivity
    exact (M.monotoneOn (div_nonneg (norm_nonneg _) hr2.le) hcomb_nn hnorm).trans hconv
  have hsub_block : (vpBlock lam n).image (fun k ↦ k + 1) ⊆ vpBlock lam (n + 1) := by
    intro j hj; rcases Finset.mem_image.1 hj with ⟨k, hk, rfl⟩
    rw [mem_vpBlock_iff] at hk ⊢; refine ⟨Nat.succ_le_succ hk.1, ?_⟩
    have hmono := hlam.monotone (Nat.le_succ n); have hk2 := hk.2
    push_cast; linarith
  have hshift : ∑ k ∈ vpBlock lam n,
      M (‖seqDiffIter m (fun j ↦ (x j).toComplex) (k + 1) - L.toComplex‖ / r) ≤
      ∑ j ∈ vpBlock lam (n + 1),
        M (‖seqDiffIter m (fun j ↦ (x j).toComplex) j - L.toComplex‖ / r) := by
    rw [← Finset.sum_image
      (f := fun j ↦ M (‖seqDiffIter m (fun i ↦ (x i).toComplex) j - L.toComplex‖ / r))
      (g := fun k ↦ k + 1) (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_block
      fun _ _ _ ↦ M.nonneg (div_nonneg (norm_nonneg _) hr.le)
  have hsum : ∑ k ∈ vpBlock lam n,
      M (‖seqDiffIter (m + 1) (fun j ↦ (x j).toComplex) k‖ / (2 * r)) ≤
      (1 / 2) * ∑ k ∈ vpBlock lam n,
        M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) +
      (1 / 2) * ∑ j ∈ vpBlock lam (n + 1),
        M (‖seqDiffIter m (fun j ↦ (x j).toComplex) j - L.toComplex‖ / r) := by
    refine (Finset.sum_le_sum fun k _ ↦ hpoint k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; gcongr
  have hinv_le : (lam n)⁻¹ ≤ 2 * (lam (n + 1))⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (hlam.pos n) (hlam.pos (n + 1))]
    linarith [hlam.one_le n, hlam.succ_le n]
  have hS2_nn : 0 ≤ ∑ j ∈ vpBlock lam (n + 1),
      M (‖seqDiffIter m (fun j ↦ (x j).toComplex) j - L.toComplex‖ / r) :=
    Finset.sum_nonneg fun j _ ↦ M.nonneg (div_nonneg (norm_nonneg _) hr.le)
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (hlam.nonneg n))).trans ?_
  rw [mul_add]; refine add_le_add (mul_left_comm _ _ _).le ?_
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hS2_nn

theorem memGeomVpOrliczOneZero_succ {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) (m : ℕ) {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOneZero lam M m x) : MemGeomVpOrliczOneZero lam M (m + 1) x := by
  rcases hx with ⟨r, hr, hlim⟩
  refine ⟨2 * r, by positivity, squeeze_zero
    (fun n ↦ orliczVpMean_nonneg (hlam.nonneg n) M (fun _ ↦ 1) (m + 1) x 0 (by positivity))
    (fun n ↦ orliczVpMean_one_succ_le hlam M m x 0 hr n) ?_⟩
  simpa using (hlim.const_mul (2⁻¹ : ℝ)).add (hlim.comp (tendsto_add_atTop_nat 1))

theorem memGeomVpOrliczOne_succ {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) (m : ℕ) {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOne lam M m x) : MemGeomVpOrliczOne lam M (m + 1) x := by
  rcases hx with ⟨L, r, hr, hlim⟩
  refine ⟨0, 2 * r, by positivity, squeeze_zero
    (fun n ↦ orliczVpMean_nonneg (hlam.nonneg n) M (fun _ ↦ 1) (m + 1) x 0 (by positivity))
    (fun n ↦ orliczVpMean_one_succ_le hlam M m x L hr n) ?_⟩
  simpa using (hlim.const_mul (2⁻¹ : ℝ)).add (hlim.comp (tendsto_add_atTop_nat 1))

theorem memGeomVpOrliczOneBounded_succ {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) (m : ℕ) {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOneBounded lam M m x) : MemGeomVpOrliczOneBounded lam M (m + 1) x := by
  rcases hx with ⟨r, hr, B, hB⟩
  refine ⟨2 * r, by positivity, (1 / 2) * B + B, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (orliczVpMean_one_succ_le hlam M m x 0 hr n).trans
    (by linarith [hB ⟨n, rfl⟩, hB ⟨n + 1, rfl⟩])

theorem memGeomVpOrliczOneZero_of_le {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {i m : ℕ} (him : i ≤ m) {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOneZero lam M i x) : MemGeomVpOrliczOneZero lam M m x := by
  induction him with | refl => exact hx | step _ ih => exact memGeomVpOrliczOneZero_succ hlam M _ ih

theorem memGeomVpOrliczOne_of_le {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {i m : ℕ} (him : i ≤ m) {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOne lam M i x) : MemGeomVpOrliczOne lam M m x := by
  induction him with | refl => exact hx | step _ ih => exact memGeomVpOrliczOne_succ hlam M _ ih

theorem memGeomVpOrliczOneBounded_of_le {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {i m : ℕ} (him : i ≤ m) {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOneBounded lam M i x) : MemGeomVpOrliczOneBounded lam M m x := by
  induction him with
  | refl => exact hx
  | step _ ih => exact memGeomVpOrliczOneBounded_succ hlam M _ ih

/-- Strictness witness for `[V, λ, M]_0^G(Δ_G^m)`: `k ↦ e_G(k^(m-1))` belongs to
`[V, λ, M]_0^G(Δ_G^m)` for `1 ≤ m`, every `lam`, and every `M : OrliczFun`. -/
theorem memGeomVpOrliczOneZero_pow_pred (lam : ℕ → ℝ) (M : OrliczFun) {m : ℕ} (hm : 1 ≤ m) :
    MemGeomVpOrliczOneZero lam M m (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ (m - 1))) := by
  refine ⟨1, zero_lt_one, ?_⟩
  convert (tendsto_const_nhds (x := (0 : ℝ))) using 1
  ext n; simp [orliczVpMean_def, seqDiffIter_pow_eq_zero_of_lt (by omega : m - 1 < m), M.map_zero]

/-- Strictness witness for `[V, λ, M]_0^G(Δ_G^m)`: `k ↦ e_G(k^(m-1))` does not belong to
`[V, λ, M]_0^G(Δ_G^(m-1))` for every `IsValleePoussinWeight lam`, `M : OrliczFun`, and
`m : ℕ`. -/
theorem not_memGeomVpOrliczOneZero_pow_pred {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) (m : ℕ) :
    ¬ MemGeomVpOrliczOneZero lam M (m - 1) (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ (m - 1))) := by
  rintro ⟨r, hr, hlim⟩
  have hpos : 0 < (((m - 1).factorial : ℝ) / r) :=
    div_pos (Nat.cast_pos.2 (Nat.factorial_pos (m - 1))) hr
  have hMpos : 0 < M (((m - 1).factorial : ℝ) / r) := M.pos_of_pos hpos
  have hcard : Tendsto (fun n ↦ (lam n)⁻¹ * ((vpBlock lam n).card : ℝ)) atTop (𝓝 1) := by
    have h1 := tendsto_vpAbsMean_const hlam (1 : ℝ)
    have hfun : (vpAbsMean lam fun _ : ℕ ↦ (1 : ℝ)) =
        fun n ↦ (lam n)⁻¹ * ((vpBlock lam n).card : ℝ) := by
      ext n; simp [vpAbsMean_def]
    rwa [hfun, norm_one] at h1
  have heq : orliczVpMean lam M (fun _ ↦ 1) (m - 1)
      (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ (m - 1))) 0 r =
      fun n ↦ ((lam n)⁻¹ * ((vpBlock lam n).card : ℝ)) * M (((m - 1).factorial : ℝ) / r) := by
    ext n
    simp only [orliczVpMean_def, Real.rpow_one, toComplex_ofComplex, toComplex_zero, sub_zero,
      seqDiffIter_pow_self, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [heq] at hlim
  have hlimM := hcard.mul_const (M (((m - 1).factorial : ℝ) / r))
  rw [one_mul] at hlimM
  exact hMpos.ne' (tendsto_nhds_unique hlimM hlim)

/-- Strictness witness for `[V, λ, M]^G(Δ_G^m)`: `k ↦ e_G(k^m)` belongs to
`[V, λ, M]^G(Δ_G^m)` for every `lam` and `M : OrliczFun`. -/
theorem memGeomVpOrliczOne_pow (lam : ℕ → ℝ) (M : OrliczFun) (m : ℕ) :
    MemGeomVpOrliczOne lam M m (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ m)) := by
  refine ⟨ofComplex ((-1 : ℂ) ^ m * (m.factorial : ℂ)), 1, zero_lt_one, ?_⟩
  convert (tendsto_const_nhds (x := (0 : ℝ))) using 1
  ext n; simp [orliczVpMean_def, seqDiffIter_pow_self, M.map_zero]

/-- Strictness witness for `[V, λ, M]_\infty^G(Δ_G^m)`: `k ↦ e_G(k^m)` belongs to
`[V, λ, M]_\infty^G(Δ_G^m)` for every `IsValleePoussinWeight lam` and `M : OrliczFun`. -/
theorem memGeomVpOrliczOneBounded_pow {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) (m : ℕ) :
    MemGeomVpOrliczOneBounded lam M m (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ m)) :=
  (memGeomVpOrliczOne_pow lam M m).memGeomVpOrliczOneBounded hlam

/-- Strictness witness for `[V, λ, M]_\infty^G(Δ_G^m)`: `k ↦ e_G(k^m)` does not belong to
`[V, λ, M]_\infty^G(Δ_G^(m-1))` for `1 ≤ m`, every `IsValleePoussinWeight lam`, and every
`M : OrliczFun`. -/
theorem not_memGeomVpOrliczOneBounded_pow {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {m : ℕ} (hm : 1 ≤ m) :
    ¬ MemGeomVpOrliczOneBounded lam M (m - 1) (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ m)) := by
  rintro ⟨r, hr, B, hB⟩
  have hnorm_ge : ∀ k : ℕ, (k : ℝ) ≤ ‖seqDiffIter (m - 1) (fun j : ℕ ↦ (j : ℂ) ^ m) k‖ := by
    intro k
    have h2 := congrArg norm (two_mul_seqDiffIter_pow_pred (R := ℂ) (m - 1) k)
    rw [Nat.sub_add_cancel hm] at h2
    simp only [norm_mul, Complex.norm_two, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast] at h2
    have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have harg : 2 * (k : ℝ) ≤ ‖(2 : ℂ) * (k : ℂ) + ((m - 1 : ℕ) : ℂ)‖ :=
      (show 2 * (k : ℝ) ≤ ((2 : ℂ) * (k : ℂ) + ((m - 1 : ℕ) : ℂ)).re by simp).trans
        (Complex.re_le_norm _)
    nlinarith [norm_nonneg ((2 : ℂ) * (k : ℂ) + ((m - 1 : ℕ) : ℂ))]
  have hlow : ∀ᶠ n : ℕ in atTop,
      (1 / 4 : ℝ) * M (((Nat.floor (lam n) / 2 : ℕ) : ℝ) / r) ≤
        orliczVpMean lam M (fun _ ↦ 1) (m - 1)
          (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ m)) 0 r n := by
    filter_upwards [hlam.tendsto_atTop.eventually_ge_atTop 4] with n hlam4
    set L := Nat.floor (lam n)
    have hL4 : 4 ≤ L := (Nat.le_floor_iff (hlam.nonneg n)).2 (by norm_num; linarith)
    have hL_le : L ≤ n + 1 := Nat.floor_le_of_le (by exact_mod_cast hlam.le_add_one n)
    set a := n + 1 - L
    set b := n + 1 - L / 2
    have hblock : vpBlock lam n = Finset.Ico a (n + 1) := by
      ext i
      rw [mem_vpBlock_iff, Finset.mem_Ico, Nat.lt_succ_iff, and_comm (b := i ≤ n)]
      refine and_congr_right fun hin ↦ ?_
      have hsub : a ≤ i ↔ n + 1 - i ≤ L := by omega
      rw [hsub, Nat.le_floor_iff (hlam.nonneg n), Nat.cast_sub (Nat.le_succ_of_le hin),
        Nat.cast_succ]
      constructor <;> intro h <;> linarith
    have hsub_ico : Finset.Ico b (n + 1) ⊆ vpBlock lam n := by
      rw [hblock]; exact Finset.Ico_subset_Ico_left (by omega)
    have harg_le : ∀ k ∈ Finset.Ico b (n + 1),
        (((L / 2 : ℕ) : ℝ) / r) ≤ ‖seqDiffIter (m - 1) (fun j : ℕ ↦ (j : ℂ) ^ m) k‖ / r := by
      intro k hk
      have hk_ge : L / 2 ≤ k := by have hk1 := (Finset.mem_Ico.1 hk).1; omega
      exact div_le_div_of_nonneg_right ((Nat.cast_le.2 hk_ge).trans (hnorm_ge k)) hr.le
    have hsum_ge : ((L / 2 : ℕ) : ℝ) * M (((L / 2 : ℕ) : ℝ) / r) ≤
        ∑ k ∈ vpBlock lam n,
          M (‖seqDiffIter (m - 1) (fun j : ℕ ↦ (j : ℂ) ^ m) k‖ / r) := by
      have hcard : (Finset.Ico b (n + 1)).card = L / 2 := by rw [Nat.card_Ico]; omega
      calc ((L / 2 : ℕ) : ℝ) * M (((L / 2 : ℕ) : ℝ) / r)
          = ∑ _k ∈ Finset.Ico b (n + 1), M (((L / 2 : ℕ) : ℝ) / r) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ k ∈ Finset.Ico b (n + 1),
              M (‖seqDiffIter (m - 1) (fun j : ℕ ↦ (j : ℂ) ^ m) k‖ / r) :=
            Finset.sum_le_sum fun k hk ↦
              M.monotoneOn (div_nonneg (Nat.cast_nonneg _) hr.le)
                (div_nonneg (norm_nonneg _) hr.le) (harg_le k hk)
        _ ≤ ∑ k ∈ vpBlock lam n,
              M (‖seqDiffIter (m - 1) (fun j : ℕ ↦ (j : ℂ) ^ m) k‖ / r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦
              M.nonneg (div_nonneg (norm_nonneg _) hr.le)
    have hfrac : (1 / 4 : ℝ) ≤ (lam n)⁻¹ * ((L / 2 : ℕ) : ℝ) := by
      have hL_lt : lam n < (L : ℝ) + 1 := Nat.lt_floor_add_one (lam n)
      have hL_mul : (L : ℝ) + 1 ≤ 4 * ((L / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L + 1 ≤ 4 * (L / 2))
      rw [← div_eq_inv_mul, le_div_iff₀ (hlam.pos n)]
      linarith
    simp only [orliczVpMean_def, Real.rpow_one, toComplex_ofComplex, toComplex_zero, sub_zero]
    calc (1 / 4 : ℝ) * M (((L / 2 : ℕ) : ℝ) / r)
        ≤ ((lam n)⁻¹ * ((L / 2 : ℕ) : ℝ)) * M (((L / 2 : ℕ) : ℝ) / r) :=
          mul_le_mul_of_nonneg_right hfrac (M.nonneg (by positivity))
      _ = (lam n)⁻¹ * (((L / 2 : ℕ) : ℝ) * M (((L / 2 : ℕ) : ℝ) / r)) := by ring
      _ ≤ (lam n)⁻¹ * ∑ k ∈ vpBlock lam n,
            M (‖seqDiffIter (m - 1) (fun j : ℕ ↦ (j : ℂ) ^ m) k‖ / r) :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 (hlam.nonneg n))
  have hdiv_top : Tendsto (fun n : ℕ ↦ ((Nat.floor (lam n) / 2 : ℕ) : ℝ) / r) atTop atTop := by
    rw [tendsto_atTop]
    intro C
    filter_upwards [hlam.tendsto_atTop.eventually_ge_atTop (2 * max C 0 * r + 4)] with n hn
    set L := Nat.floor (lam n)
    have hL_lt : lam n < (L : ℝ) + 1 := Nat.lt_floor_add_one (lam n)
    have hL_ge : 2 * max C 0 * r + 3 < (L : ℝ) := by linarith
    have hL2_nat : L ≤ 2 * (L / 2) + 1 := by omega
    have hL2_real : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hL2_nat
    have hCr : C * r ≤ ((L / 2 : ℕ) : ℝ) := by
      have hC_le : C * r ≤ max C 0 * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
      linarith
    exact (le_div_iff₀ hr).2 hCr
  have hM_top : Tendsto (fun n : ℕ ↦
      (1 / 4 : ℝ) * M (((Nat.floor (lam n) / 2 : ℕ) : ℝ) / r)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) (M.tendsto_atTop.comp hdiv_top)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hlow
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hM_top.eventually_ge_atTop (B + 1))
  set N := max N₁ N₂
  linarith [hN₁ N (le_max_left _ _), hN₂ N (le_max_right _ _), hB ⟨N, rfl⟩]

/-- Strictness witness for `[V, λ, M]^G(Δ_G^m)`: `k ↦ e_G(k^m)` does not belong to
`[V, λ, M]^G(Δ_G^(m-1))` for `1 ≤ m`, every `IsValleePoussinWeight lam`, and `M : OrliczFun`. -/
theorem not_memGeomVpOrliczOne_pow {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {m : ℕ} (hm : 1 ≤ m) :
    ¬ MemGeomVpOrliczOne lam M (m - 1) (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ m)) :=
  fun h ↦ not_memGeomVpOrliczOneBounded_pow hlam M hm (h.memGeomVpOrliczOneBounded hlam)

/-- Strict inclusion `[V, λ, M]_0^G(Δ_G^i) ⊂neq [V, λ, M]_0^G(Δ_G^m)` for `i < m`, every
`IsValleePoussinWeight lam`, and every `M : OrliczFun`. -/
theorem geomVpOrliczOneZero_ssubset_of_lt {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {i m : ℕ} (him : i < m) :
    {x | MemGeomVpOrliczOneZero lam M i x} ⊂ {x | MemGeomVpOrliczOneZero lam M m x} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun _ hx ↦ memGeomVpOrliczOneZero_of_le hlam M him.le hx, ?_⟩
  intro heq
  have hmem : (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ (m - 1))) ∈
      {x | MemGeomVpOrliczOneZero lam M m x} :=
    memGeomVpOrliczOneZero_pow_pred lam M (by omega)
  rw [← heq] at hmem
  exact not_memGeomVpOrliczOneZero_pow_pred hlam M m
    (memGeomVpOrliczOneZero_of_le hlam M (by omega : i ≤ m - 1) hmem)

/-- Strict inclusion `[V, λ, M]^G(Δ_G^i) ⊂neq [V, λ, M]^G(Δ_G^m)` for `i < m`, every
`IsValleePoussinWeight lam`, and every `M : OrliczFun`. -/
theorem geomVpOrliczOne_ssubset_of_lt {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {i m : ℕ} (him : i < m) :
    {x | MemGeomVpOrliczOne lam M i x} ⊂ {x | MemGeomVpOrliczOne lam M m x} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun _ hx ↦ memGeomVpOrliczOne_of_le hlam M him.le hx, ?_⟩
  intro heq
  have hmem : (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ m)) ∈ {x | MemGeomVpOrliczOne lam M m x} :=
    memGeomVpOrliczOne_pow lam M m
  rw [← heq] at hmem
  exact not_memGeomVpOrliczOne_pow hlam M (by omega)
    (memGeomVpOrliczOne_of_le hlam M (by omega : i ≤ m - 1) hmem)

/-- Strict inclusion `[V, λ, M]_\infty^G(Δ_G^i) ⊂neq [V, λ, M]_\infty^G(Δ_G^m)` for `i < m`,
every `IsValleePoussinWeight lam`, and every `M : OrliczFun`. -/
theorem geomVpOrliczOneBounded_ssubset_of_lt {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (M : OrliczFun) {i m : ℕ} (him : i < m) :
    {x | MemGeomVpOrliczOneBounded lam M i x} ⊂ {x | MemGeomVpOrliczOneBounded lam M m x} := by
  refine Set.ssubset_iff_subset_ne.2
    ⟨fun _ hx ↦ memGeomVpOrliczOneBounded_of_le hlam M him.le hx, ?_⟩
  intro heq
  have hmem : (fun k : ℕ ↦ ofComplex ((k : ℂ) ^ m)) ∈
      {x | MemGeomVpOrliczOneBounded lam M m x} :=
    memGeomVpOrliczOneBounded_pow hlam M m
  rw [← heq] at hmem
  exact not_memGeomVpOrliczOneBounded_pow hlam M (by omega)
    (memGeomVpOrliczOneBounded_of_le hlam M (by omega : i ≤ m - 1) hmem)

/-! ### Solidity at Order `m = 0` (Theorem 4.4 / `\label{ch2th2.4.4}`) -/

private theorem orliczVpMean_zero_order_mul_le {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    {α : ℕ → GeometricComplex} (hα : ∀ k, gnorm (α k) ≤ 1)
    (x : ℕ → GeometricComplex) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    orliczVpMean lam M p 0 (fun k ↦ α k * x k) 0 r n ≤ orliczVpMean lam M p 0 x 0 r n := by
  simp only [orliczVpMean_def, seqDiffIter_zero, toComplex_zero, sub_zero]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.2 (hlam n))
  have hα1 : ‖(α k).toComplex‖ ≤ 1 := gnorm_le_one_iff.1 (hα k)
  have hnorm : ‖(α k * x k).toComplex‖ / r ≤ ‖(x k).toComplex‖ / r := by
    rw [toComplex_mul, norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hα1) hr.le
  exact Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg _) hr.le))
    (M.monotoneOn (div_nonneg (norm_nonneg _) hr.le) (div_nonneg (norm_nonneg _) hr.le) hnorm)
    (hp0 k).le

/-- Solidity of `[V, λ, M, p]_0^G` under geometric unit-ball multipliers `|α_k|^G ≤ 1_G`. -/
theorem memGeomVpOrliczZero_mul_of_gnorm_le_one {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    {α : ℕ → GeometricComplex} (hα : ∀ k, gnorm (α k) ≤ 1)
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p 0 x) :
    MemGeomVpOrliczZero lam M p 0 (fun k ↦ α k * x k) := by
  rcases hx with ⟨r, hr, hlim⟩
  exact ⟨r, hr, squeeze_zero
    (fun n ↦ orliczVpMean_nonneg (hlam n) M p 0 (fun k ↦ α k * x k) 0 hr)
    (fun n ↦ orliczVpMean_zero_order_mul_le hlam M hp0 hα x hr n) hlim⟩

/-- Solidity of `[V, λ, M, p]_\infty^G` under geometric unit-ball multipliers `|α_k|^G ≤ 1_G`. -/
theorem memGeomVpOrliczBounded_mul_of_gnorm_le_one {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    {α : ℕ → GeometricComplex} (hα : ∀ k, gnorm (α k) ≤ 1)
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczBounded lam M p 0 x) :
    MemGeomVpOrliczBounded lam M p 0 (fun k ↦ α k * x k) := by
  rcases hx with ⟨r, hr, B, hB⟩
  refine ⟨r, hr, B, ?_⟩; rintro _ ⟨n, rfl⟩
  exact (orliczVpMean_zero_order_mul_le hlam M hp0 hα x hr n).trans (hB ⟨n, rfl⟩)

/-- Solidity of `[V, λ, M, p]_0^G` expressed via the real-value bound `(gnorm (α k)).val ≤ e`. -/
theorem memGeomVpOrliczZero_mul_of_val_gnorm_le_exp_one {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    {α : ℕ → GeometricComplex} (hα : ∀ k, (gnorm (α k)).val ≤ Real.exp 1)
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczZero lam M p 0 x) :
    MemGeomVpOrliczZero lam M p 0 (fun k ↦ α k * x k) :=
  memGeomVpOrliczZero_mul_of_gnorm_le_one hlam M hp0
    (fun k ↦ gnorm_le_one_iff.2 (val_gnorm_le_exp_one_iff.1 (hα k))) hx

/-- Solidity of `[V, λ, M, p]_\infty^G` expressed via `(gnorm (α k)).val ≤ e`. -/
theorem memGeomVpOrliczBounded_mul_of_val_gnorm_le_exp_one {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    (M : OrliczFun) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    {α : ℕ → GeometricComplex} (hα : ∀ k, (gnorm (α k)).val ≤ Real.exp 1)
    {x : ℕ → GeometricComplex} (hx : MemGeomVpOrliczBounded lam M p 0 x) :
    MemGeomVpOrliczBounded lam M p 0 (fun k ↦ α k * x k) :=
  memGeomVpOrliczBounded_mul_of_gnorm_le_one hlam M hp0
    (fun k ↦ gnorm_le_one_iff.2 (val_gnorm_le_exp_one_iff.1 (hα k))) hx

/-! ### $\Delta_2$ Counterexample and Linear-Growth Repair (Theorem at lines 585–601) -/

private theorem tendsto_rpow_atTop_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t ^ c) atTop atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [eventually_ge_atTop (max 1 (max 0 B ^ c⁻¹))] with t ht
  have hB0 : 0 ≤ max 0 B := le_max_left _ _
  exact (le_max_right 0 B).trans ((Real.rpow_inv_rpow hB0 hc.ne').symm.trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg hB0 _) ((le_max_right _ _).trans ht) hc.le))

private theorem geom_series_mul_sub_one (q : ℝ) (k : ℕ) :
    (q - 1) * ∑ j ∈ Finset.range k, q ^ j = q ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

/-- Counterexample refuting `[V, λ](Δ_G^m) ⊂ [V, λ, M](Δ_G^m)` under global $\Delta_2$ alone:
`OrliczFun.power 2` satisfies `OrliczFun.GlobalDelta2`, yet for every order `m : ℕ` there exists
`x ∈ [C, 1]^G(Δ_G^m)` with `x ∉ [C, 1, power 2]^G(Δ_G^m)`. -/
theorem exists_memGeomStrongCesaro_not_memGeomVpOrliczOne_sq (m : ℕ) :
    (OrliczFun.power 2 (by norm_num)).GlobalDelta2 ∧
      ∃ x : ℕ → GeometricComplex,
        MemGeomStrongCesaro m x ∧
          ¬ MemGeomVpOrliczOne cesaroWeight (OrliczFun.power 2 (by norm_num)) m x := by
  refine ⟨OrliczFun.globalDelta2_power (by norm_num : (1 : ℝ) ≤ 2), ?_⟩
  classical
  let y : ℕ → ℝ := fun n ↦
    if h : ∃ j : ℕ, n = 2 ^ j then ((2 : ℝ) ^ h.choose) ^ ((2 : ℝ) / 3) else 0
  let x : ℕ → GeometricComplex := fun k ↦ ofComplex (antiDiff m (fun n ↦ (y n : ℂ)) k)
  have hy_pow2 : ∀ j : ℕ, y (2 ^ j) = ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) := by
    intro j; dsimp only [y]; split_ifs with h
    · rw [Nat.pow_right_injective (by decide : 1 < 2) h.choose_spec.symm]
    · exact False.elim (h ⟨j, rfl⟩)
  have hy_nn : ∀ n, 0 ≤ y n := fun n ↦ by dsimp only [y]; split_ifs <;> positivity
  have hdiff : seqDiffIter m (fun k ↦ (x k).toComplex) = fun n ↦ (y n : ℂ) := by simp [x]
  refine ⟨x, ?_, ?_⟩
  · rw [memGeomStrongCesaro_def, memGeomStrongVp_def]
    refine ⟨0, geomStrongVpTendsto_iff.2 ((memVpZero_iff _ _).2 ?_)⟩
    set q : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3)
    have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (by norm_num)
    have hq_pow : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) = q ^ j := fun j ↦ by
      simp only [q, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_two : (0 : ℝ) ≤ 2), mul_comm]
    have hbound : ∀ N : ℕ,
        vpAbsMean cesaroWeight (fun j ↦ seqDiffIter m (fun i ↦ (x i).toComplex) j - 0) N ≤
          (q / (q - 1)) * (((N : ℝ) + 1) ^ (-(1 : ℝ) / 3)) := by
      intro N
      simp only [vpAbsMean_def, vpBlock_cesaroWeight, cesaroWeight_apply, sub_zero, hdiff,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy_nn _)]
      set S : Finset ℕ := (Finset.range (N + 1)).filter (fun j ↦ 2 ^ j ≤ N)
      have hsum_le_S : ∑ n ∈ Finset.range (N + 1), y n ≤ ∑ j ∈ S, q ^ j := by
        have h1 : ∑ n ∈ Finset.range (N + 1), y n =
            ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ∃ j : ℕ, n = 2 ^ j), y n := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [y]; split_ifs <;> rfl
        have hfilt_eq : (Finset.range (N + 1)).filter (fun n ↦ ∃ j : ℕ, n = 2 ^ j) =
            S.image (fun j ↦ 2 ^ j) := by
          ext n; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          exact ⟨fun ⟨hn, j, hj⟩ ↦ ⟨j, ⟨by have := Nat.lt_two_pow_self (n := j); omega,
            Nat.lt_succ_iff.1 (hj ▸ hn)⟩, hj.symm⟩,
            fun ⟨j, ⟨_, h2j⟩, hj⟩ ↦ ⟨hj ▸ Nat.lt_succ_of_le h2j, j, hj.symm⟩⟩
        rw [h1, hfilt_eq,
          Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_right_injective (by decide : 1 < 2) h)]
        exact Finset.sum_le_sum fun j _ ↦ by rw [hy_pow2, hq_pow]
      have hS_bound : ∑ j ∈ S, q ^ j ≤ (q / (q - 1)) * (((N : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
        rcases S.eq_empty_or_nonempty with hSempty | hSne
        · rw [hSempty, Finset.sum_empty]; positivity
        · set j₀ := S.max' hSne
          have hj₀_le : 2 ^ j₀ ≤ N := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
          have hgeom : ∑ j ∈ S, q ^ j ≤ ∑ j ∈ Finset.range (j₀ + 1), q ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' S j hj)))
              fun _ _ _ ↦ pow_nonneg (by positivity) _
          have h2j₀_real : ((2 : ℝ) ^ j₀) ≤ (N : ℝ) + 1 := by
            have : (2 ^ j₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj₀_le
            linarith
          have hqj₀ : q ^ j₀ ≤ ((N : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
            rw [← hq_pow]; exact Real.rpow_le_rpow (by positivity) h2j₀_real (by norm_num)
          have hsum_range : ∑ j ∈ Finset.range (j₀ + 1), q ^ j ≤
              (q / (q - 1)) * (((N : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
            rw [← mul_le_mul_iff_of_pos_left (sub_pos.2 hq1), geom_series_mul_sub_one]
            have hq_step : q ^ (j₀ + 1) - 1 ≤ q * (((N : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
              rw [pow_succ']; nlinarith [show 0 < q by positivity]
            have hq_rhs : (q - 1) * ((q / (q - 1)) * (((N : ℝ) + 1) ^ ((2 : ℝ) / 3))) =
                q * (((N : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by field_simp [(sub_pos.2 hq1).ne']
            linarith
          exact hgeom.trans hsum_range
      refine (mul_le_mul_of_nonneg_left (hsum_le_S.trans hS_bound) (by positivity)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity : (0 : ℝ) < N + 1)]
      norm_num
    refine squeeze_zero
      (fun N ↦ vpAbsMean_nonneg (isValleePoussinWeight_cesaroWeight.nonneg N) _) hbound ?_
    have htend : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      convert tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)) using 1
      ext N; simp only [Function.comp_apply, neg_div]; exact Real.rpow_neg (by positivity) _
    simpa using htend.const_mul (q / (q - 1))
  · rintro ⟨L, r, hr, hlim⟩
    have hpow2 : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have h_even : Tendsto (fun j : ℕ ↦
        orliczVpMean cesaroWeight (OrliczFun.power 2 (by norm_num)) (fun _ ↦ 1) m x L r (2 ^ j))
        atTop (𝓝 0) :=
      hlim.comp (tendsto_atTop_mono (fun j ↦ Nat.lt_two_pow_self.le) tendsto_id)
    have h_blow : Tendsto (fun j : ℕ ↦
        (1 / (8 * r ^ 2)) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 3)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_rpow_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).comp hpow2)
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (((tendsto_rpow_atTop_of_pos
      (by norm_num : (0 : ℝ) < 2 / 3)).comp hpow2).eventually_ge_atTop (2 * ‖L.toComplex‖))
    have hlow_ev : ∀ᶠ j : ℕ in atTop,
        (1 / (8 * r ^ 2)) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 3) ≤
          orliczVpMean cesaroWeight (OrliczFun.power 2 (by norm_num)) (fun _ ↦ 1) m x L r
            (2 ^ j) := by
      filter_upwards [eventually_ge_atTop J] with j hj
      have hL_le : 2 * ‖L.toComplex‖ ≤ y (2 ^ j) := by rw [hy_pow2]; exact hJ j hj
      have hnorm_ge : y (2 ^ j) / 2 ≤ ‖(y (2 ^ j) : ℂ) - L.toComplex‖ := by
        have htri := norm_sub_norm_le (y (2 ^ j) : ℂ) L.toComplex
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy_nn _)] at htri; linarith
      simp only [orliczVpMean_def, OrliczFun.power_apply, Real.rpow_one, Real.rpow_two,
        vpBlock_cesaroWeight, cesaroWeight_apply, hdiff]
      have hterm_ge : (y (2 ^ j) / (2 * r)) ^ 2 ≤
          ∑ n ∈ Finset.range (2 ^ j + 1), (‖(y n : ℂ) - L.toComplex‖ / r) ^ 2 := by
        have hdiv : y (2 ^ j) / (2 * r) ≤ ‖(y (2 ^ j) : ℂ) - L.toComplex‖ / r := by
          rw [div_mul_eq_div_div]; exact div_le_div_of_nonneg_right hnorm_ge hr.le
        exact (pow_le_pow_left₀ (div_nonneg (hy_nn _) (by positivity)) hdiv 2).trans
          (Finset.single_le_sum (f := fun n ↦ (‖(y n : ℂ) - L.toComplex‖ / r) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self _)))
      have hden_le : (((2 ^ j : ℕ) : ℝ) + 1) ≤ 2 * ((2 : ℝ) ^ j) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
        push_cast; linarith
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hsq_val : ((y (2 ^ j) / (2 * r)) ^ 2) =
          (((2 : ℝ) ^ j) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 3)) / (4 * r ^ 2) := by
        rw [hy_pow2, div_pow, ← Real.rpow_natCast (((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3)) 2,
          ← Real.rpow_mul h2j_pos.le,
          show ((2 : ℝ) / 3) * (2 : ℕ) = 1 + (1 : ℝ) / 3 by norm_num,
          Real.rpow_add h2j_pos, Real.rpow_one]; ring
      rw [show (1 / (8 * r ^ 2)) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 3) =
          (2 * ((2 : ℝ) ^ j))⁻¹ * ((y (2 ^ j) / (2 * r)) ^ 2) by
        rw [hsq_val]; field_simp [h2j_pos.ne', hr.ne']; ring]
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden_le) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hterm_ge (by positivity))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h_even.eventually_le_const zero_lt_one)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (h_blow.eventually_ge_atTop 2)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hlow_ev
    set j := max N₁ (max N₂ N₃)
    linarith [hN₁ j (le_max_left _ _), hN₂ j ((le_max_left _ _).trans (le_max_right _ _)),
      hN₃ j ((le_max_right _ _).trans (le_max_right _ _))]

/-- Repaired inclusion `[V, λ]_G(Δ_G^m) ⊆ [V, λ, M]^G(Δ_G^m)` under linear growth of `M`. -/
theorem memGeomVpOrliczOne_of_memGeomStrongVp_of_linearGrowth {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {M : OrliczFun} (hM : HasLinearGrowth M)
    (m : ℕ) {x : ℕ → GeometricComplex} (hx : MemGeomStrongVp lam m x) :
    MemGeomVpOrliczOne lam M m x := by
  rcases hM with ⟨C, hC, hMC⟩; rcases hx with ⟨L, hL⟩
  rw [geomStrongVpTendsto_iff, memVpZero_iff] at hL
  refine ⟨L, 1, zero_lt_one, squeeze_zero
    (fun n ↦ orliczVpMean_nonneg (hlam.nonneg n) M (fun _ ↦ 1) m x L zero_lt_one)
    (fun n ↦ ?_) (by simpa using hL.const_mul C)⟩
  simp only [orliczVpMean_def, Real.rpow_one, div_one, vpAbsMean_def]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hlam.nonneg n))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    hMC _ (norm_nonneg (seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex))

/-! ### Inclusion into Geometric $\lambda$-Statistical Convergence (Theorem at lines 602–614) -/

/-- Limit-level statistical inclusion: `orliczVpMean lam M (fun _ ↦ 1) m x L r → 0` implies
`GeomVpStatTendsto lam m x L`. -/
theorem geomVpStatTendsto_of_orliczVpMean_tendsto {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (M : OrliczFun) {m : ℕ} {x : ℕ → GeometricComplex} {L : GeometricComplex} {r : ℝ}
    (hr : 0 < r) (hlim : Tendsto (orliczVpMean lam M (fun _ ↦ 1) m x L r) atTop (𝓝 0)) :
    GeomVpStatTendsto lam m x L := by
  classical
  rw [geomVpStatTendsto_iff]
  intro δ hδ
  have hδr : 0 < δ / r := div_pos hδ hr
  have hMδ : 0 < M (δ / r) := M.pos_of_pos hδr
  refine squeeze_zero (fun n ↦ mul_nonneg (inv_nonneg.2 (hlam n).le) (Nat.cast_nonneg _))
    (fun n ↦ ?_) (by simpa using hlim.const_mul (M (δ / r))⁻¹)
  set S := (vpBlock lam n).filter
    fun k ↦ δ ≤ ‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖
  have hcard_le : M (δ / r) * (S.card : ℝ) ≤ ∑ k ∈ vpBlock lam n,
      M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) := by
    have hS_le : ∑ _k ∈ S, M (δ / r) ≤ ∑ k ∈ S,
        M (‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ / r) :=
      Finset.sum_le_sum fun k hk ↦ M.monotoneOn hδr.le (div_nonneg (norm_nonneg _) hr.le)
        (div_le_div_of_nonneg_right (Finset.mem_filter.1 hk).2 hr.le)
    simpa [mul_comm] using hS_le.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ M.nonneg (div_nonneg (norm_nonneg _) hr.le))
  refine (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hMδ).2 hcard_le)
    (inv_nonneg.2 (hlam n).le)).trans_eq ?_
  simp only [orliczVpMean_def, Real.rpow_one]; ring

/-- Every sequence in `[V, λ, M]^G(Δ_G^m)` is `S_λ(Δ_G^m)`-convergent to some `L ∈ ℂ(G)`. -/
theorem geomVpStatTendsto_of_memGeomVpOrliczOne {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (M : OrliczFun) (m : ℕ) {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOne lam M m x) : ∃ L : GeometricComplex, GeomVpStatTendsto lam m x L :=
  let ⟨L, _, hr, hlim⟩ := hx
  ⟨L, geomVpStatTendsto_of_orliczVpMean_tendsto hlam M hr hlim⟩

/-- Membership form: `[V, λ, M]^G(Δ_G^m)` implies `MemGeomVpStat lam m x`. -/
theorem memGeomVpStat_of_memGeomVpOrliczOne {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (M : OrliczFun) {m : ℕ} {x : ℕ → GeometricComplex}
    (hx : MemGeomVpOrliczOne lam M m x) : MemGeomVpStat lam m x :=
  (memGeomVpStat_def lam m x).2 (geomVpStatTendsto_of_memGeomVpOrliczOne hlam M m hx)

/-- Set-inclusion form of Section 4 (lines 602–614):
`[V, λ, M]^G(Δ_G^m) ⊆ S_λ(Δ_G^m)`. -/
theorem memGeomVpOrliczOne_subset_memGeomVpStat {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (M : OrliczFun) (m : ℕ) :
    {x | MemGeomVpOrliczOne lam M m x} ⊆ {x | MemGeomVpStat lam m x} :=
  fun _ hx ↦ memGeomVpStat_of_memGeomVpOrliczOne hlam M hx

end Papers.arxiv_2211_00284
