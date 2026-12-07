module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Saubhagyalaxmi Singh, "New Generalized Geometric Difference Sequence Spaces",
   arXiv:2211.00284 (v1), https://arxiv.org/abs/2211.00284. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2211_00284.Topological
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Geometric Statistical Convergence

This module formalizes Section 3 of Saubhagyalaxmi Singh, *"New Generalized Geometric Difference
Sequence Spaces"* (`arXiv:2211.00284v1`):

* $\Delta_G^m$-geometric statistical convergence $S(\Delta_G^m)$ (`GeomStatTendsto`, `MemGeomStat`)
  and $\lambda$-geometric statistical convergence $S_\lambda(\Delta_G^m)$ (`GeomVpStatTendsto`,
  `MemGeomVpStat`), together with logarithmic characterizations (`geomStatTendsto_iff`,
  `geomVpStatTendsto_iff`).
* Equivalence between `[V, λ]_G(Δ_G^m)` and `S_λ(Δ_G^m)` on bounded geometric difference
  sequences (`geomVpStatTendsto_of_geomStrongVpTendsto`,
  `geomStrongVpTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto`,
  `geomStrongCesaroTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto`, and
  `memGeomVpStat_inter_memGeomBoundedDiff_eq`).
* Inclusion $S(\Delta_G^m) \subseteq S_\lambda(\Delta_G^m)$ under a positive lower density ratio
  (`geomVpStatTendsto_of_geomStatTendsto`, `memGeomStat_subset_memGeomVpStat`), along with a
  counterexample to the misprinted hypothesis $\liminf_n (e^{\lambda_n} \ominus e^{n+1}) > 1$ in
  the source (`val_ofReal_sub_le_one_of_isValleePoussinWeight`).

## Main declarations

* `GeomStatTendsto`, `MemGeomStat`: geometric statistical convergence of `m`-th forward
  differences.
* `GeomVpStatTendsto`, `MemGeomVpStat`: generalized de la Vallée-Poussin geometric statistical
  convergence of `m`-th forward differences.
* `geomVpStatTendsto_of_geomStrongVpTendsto`: `[V, λ]_G(Δ_G^m)`-convergence implies
  `S_λ(Δ_G^m)`-convergence.
* `geomStrongVpTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto`,
  `geomStrongCesaroTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto`: bounded `S_λ(Δ_G^m)`-limits
  are `[V, λ]_G(Δ_G^m)`- and `[C, 1]_G(Δ_G^m)`-convergent.
* `memGeomVpStat_inter_memGeomBoundedDiff_eq`:
  `S_λ(Δ_G^m) ∩ ℓ_∞^G(Δ_G^m) = [V, λ]_G(Δ_G^m) ∩ ℓ_∞^G(Δ_G^m)`.
* `val_ofReal_sub_le_one_of_isValleePoussinWeight`, `geomVpStatTendsto_of_geomStatTendsto`,
  `memGeomStat_subset_memGeomVpStat`: erratum verification and repaired inclusion
  `S(Δ_G^m) ⊆ S_λ(Δ_G^m)`.

## Source correspondence

* Section 3, Definitions (lines 330–344): `GeomStatTendsto`, `MemGeomStat`, `GeomVpStatTendsto`,
  `MemGeomVpStat`.
* Section 3, first theorem (lines 345–357): `geomVpStatTendsto_of_geomStrongVpTendsto`,
  `geomStrongVpTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto`,
  `geomStrongCesaroTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto`,
  `memGeomVpStat_inter_memGeomBoundedDiff_eq`.
* Section 3, second theorem (lines 395–410): `val_ofReal_sub_le_one_of_isValleePoussinWeight`,
  `geomVpStatTendsto_of_geomStatTendsto`, `memGeomStat_subset_memGeomVpStat`.

## Formalization Notes

* In the second theorem of Section 3 (line 396), the hypothesis is printed as
  `liminf (e^{λ_n} ⊖ e^n) > 1` (in 1-based indexing, corresponding to
  `liminf (e^{λ_n} ⊖ e^{n+1}) > 1` in 0-based indexing). For every de la Vallée-Poussin weight
  `λ_n ≤ n + 1`, we have `(e^{λ_n} ⊖ e^{n+1}).val = exp(λ_n - (n + 1)) ≤ 1` for all `n`
  (`val_ofReal_sub_le_one_of_isValleePoussinWeight`), so the `liminf > 1` condition is vacuous. The
  proof in lines 407–409 uses the geometric quotient `(e^{λ_n} ⊘ e^{n+1}).val = exp(λ_n / (n + 1))`
  (equivalently `liminf_n λ_n / (n + 1) > 0`), under which `S(Δ_G^m) ⊆ S_λ(Δ_G^m)` holds
  (`geomVpStatTendsto_of_geomStatTendsto`).
-/

public section

noncomputable section

open Filter Finset GeometricCalculus GeometricComplex
open scoped Topology

namespace Papers.arxiv_2211_00284

/-! ### Geometric Statistical Convergence Definitions -/

/-- Geometric `Δ_G^m`-statistical convergence `x_k →^G L (S(Δ_G^m))`: for every `ε > 1`,
`(e ⊘ e^{n+1}) ⊙ |{k ≤ n : |Δ_G^m x_k ⊖ L|^G ≥ ε}|^G → 1` in `ℝ`. -/
@[expose] def GeomStatTendsto (m : ℕ) (x : ℕ → GeometricComplex) (L : GeometricComplex) : Prop :=
  by classical exact (∀ ε : ℝ, 1 < ε →
    Tendsto (fun n : ℕ ↦
      (GeometricReal.ofReal ((n : ℝ) + 1)⁻¹ *
        GeometricReal.ofReal
          (((Finset.range (n + 1)).filter fun k ↦
            ε ≤ (gnorm (seqDiffIter m x k - L)).val).card : ℝ)).val)
      atTop (𝓝 1))

/-- The space `S(Δ_G^m)` of `Δ_G^m`-geometric statistically convergent sequences. -/
@[expose] def MemGeomStat (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  ∃ L : GeometricComplex, GeomStatTendsto m x L

/-- Definitional characterization of `MemGeomStat`. -/
theorem memGeomStat_def (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomStat m x ↔ ∃ L, GeomStatTendsto m x L := Iff.rfl

/-- Geometric `(V, λ)`-statistical convergence `x_k →^G L (S_λ(Δ_G^m))`: for every `ε > 1`,
`(e ⊘ e^{λ_n}) ⊙ |{k ∈ I_n : |Δ_G^m x_k ⊖ L|^G ≥ ε}|^G → 1` in `ℝ`. -/
@[expose] def GeomVpStatTendsto (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex)
    (L : GeometricComplex) : Prop :=
  by classical exact (∀ ε : ℝ, 1 < ε →
    Tendsto (fun n : ℕ ↦
      (GeometricReal.ofReal (lam n)⁻¹ *
        GeometricReal.ofReal
          (((vpBlock lam n).filter fun k ↦
            ε ≤ (gnorm (seqDiffIter m x k - L)).val).card : ℝ)).val)
      atTop (𝓝 1))

/-- The space `S_λ(Δ_G^m)` of `λ`-geometric statistically convergent sequences. -/
@[expose] def MemGeomVpStat (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  ∃ L : GeometricComplex, GeomVpStatTendsto lam m x L

/-- Definitional characterization of `MemGeomVpStat`. -/
theorem memGeomVpStat_def (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomVpStat lam m x ↔ ∃ L, GeomVpStatTendsto lam m x L := Iff.rfl

private theorem tendsto_exp_iff_tendsto_zero {f : ℕ → ℝ} :
    Tendsto (fun n ↦ Real.exp (f n)) atTop (𝓝 1) ↔ Tendsto f atTop (𝓝 0) := by
  constructor
  · intro h
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h
    simpa [Function.comp_def, Real.log_exp, Real.log_one] using hlog
  · intro h
    have hexp := (Real.continuous_exp.tendsto 0).comp h
    simpa [Function.comp_def, Real.exp_zero] using hexp

private theorem exp_le_val_gnorm_sub_iff {m : ℕ} {x : ℕ → GeometricComplex}
    {L : GeometricComplex} {δ : ℝ} {k : ℕ} :
    Real.exp δ ≤ (gnorm (seqDiffIter m x k - L)).val ↔
      δ ≤ ‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ := by
  rw [val_gnorm, toComplex_sub, toComplex_seqDiffIter, Real.exp_le_exp]

/-- Logarithmic characterization of `GeomStatTendsto`: `x_k →^G L (S(Δ_G^m))` iff for every
`δ > 0`, the natural density of `{k ≤ n : ‖Δ^m (log_G x)_k - log_G L‖ ≥ δ}` tends to `0`. -/
@[simp, grind =]
theorem geomStatTendsto_iff {m : ℕ} {x : ℕ → GeometricComplex} {L : GeometricComplex} :
    GeomStatTendsto m x L ↔
      by classical exact (∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦
          ((n : ℝ) + 1)⁻¹ *
            (((Finset.range (n + 1)).filter fun k ↦
              δ ≤ ‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖).card : ℝ))
          atTop (𝓝 0)) := by
  classical
  constructor
  · intro h δ hδ
    have hε : 1 < Real.exp δ := Real.one_lt_exp_iff.2 hδ
    have ht := h (Real.exp δ) hε
    simp only [← GeometricReal.ofReal_mul, GeometricReal.val_ofReal] at ht
    rw [tendsto_exp_iff_tendsto_zero] at ht
    refine ht.congr fun n ↦ ?_
    congr 3
    refine Finset.filter_congr fun k _ ↦ ?_
    exact exp_le_val_gnorm_sub_iff
  · intro h ε hε
    have hδ : 0 < Real.log ε := Real.log_pos hε
    have ht := h (Real.log ε) hδ
    rw [← tendsto_exp_iff_tendsto_zero] at ht
    simp only [← GeometricReal.ofReal_mul, GeometricReal.val_ofReal]
    refine ht.congr fun n ↦ ?_
    congr 4
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [← exp_le_val_gnorm_sub_iff, Real.exp_log (zero_lt_one.trans hε)]

/-- Logarithmic characterization of `GeomVpStatTendsto`: `x_k →^G L (S_λ(Δ_G^m))` iff for every
`δ > 0`, `λ_n⁻¹ |{k ∈ I_n : ‖Δ^m (log_G x)_k - log_G L‖ ≥ δ}|` tends to `0`. -/
@[simp, grind =]
theorem geomVpStatTendsto_iff {lam : ℕ → ℝ} {m : ℕ} {x : ℕ → GeometricComplex}
    {L : GeometricComplex} :
    GeomVpStatTendsto lam m x L ↔
      by classical exact (∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦
          (lam n)⁻¹ *
            (((vpBlock lam n).filter fun k ↦
              δ ≤ ‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖).card : ℝ))
          atTop (𝓝 0)) := by
  classical
  constructor
  · intro h δ hδ
    have hε : 1 < Real.exp δ := Real.one_lt_exp_iff.2 hδ
    have ht := h (Real.exp δ) hε
    simp only [← GeometricReal.ofReal_mul, GeometricReal.val_ofReal] at ht
    rw [tendsto_exp_iff_tendsto_zero] at ht
    refine ht.congr fun n ↦ ?_
    congr 3
    refine Finset.filter_congr fun k _ ↦ ?_
    exact exp_le_val_gnorm_sub_iff
  · intro h ε hε
    have hδ : 0 < Real.log ε := Real.log_pos hε
    have ht := h (Real.log ε) hδ
    rw [← tendsto_exp_iff_tendsto_zero] at ht
    simp only [← GeometricReal.ofReal_mul, GeometricReal.val_ofReal]
    refine ht.congr fun n ↦ ?_
    congr 4
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [← exp_le_val_gnorm_sub_iff, Real.exp_log (zero_lt_one.trans hε)]

/-- For the Cesàro weight `λ_n = n + 1`, `S_λ(Δ_G^m)`-convergence coincides with
`S(Δ_G^m)`-convergence. -/
theorem geomVpStatTendsto_cesaroWeight_iff {m : ℕ} {x : ℕ → GeometricComplex}
    {L : GeometricComplex} :
    GeomVpStatTendsto cesaroWeight m x L ↔ GeomStatTendsto m x L := by
  simp only [geomVpStatTendsto_iff, geomStatTendsto_iff, cesaroWeight_apply, vpBlock_cesaroWeight]

/-- For the Cesàro weight `λ_n = n + 1`, `S_λ(Δ_G^m) = S(Δ_G^m)`. -/
theorem memGeomVpStat_cesaroWeight_iff {m : ℕ} {x : ℕ → GeometricComplex} :
    MemGeomVpStat cesaroWeight m x ↔ MemGeomStat m x := by
  simp only [MemGeomVpStat, MemGeomStat, geomVpStatTendsto_cesaroWeight_iff]

/-! ### Relationship Between `[V, λ]_G(Δ_G^m)`, `[C, 1]_G(Δ_G^m)`, and `S_λ(Δ_G^m)` -/

/-- Part (i) of the first theorem of Section 3: strong `[V, λ]_G(Δ_G^m)`-convergence implies
`S_λ(Δ_G^m)`-statistical convergence. -/
theorem geomVpStatTendsto_of_geomStrongVpTendsto {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    {m : ℕ} {x : ℕ → GeometricComplex} {L : GeometricComplex}
    (h : GeomStrongVpTendsto lam m x L) :
    GeomVpStatTendsto lam m x L := by
  classical
  rw [geomStrongVpTendsto_iff, memVpZero_iff] at h
  rw [geomVpStatTendsto_iff]
  intro δ hδ
  set z : ℕ → ℂ := fun k ↦ seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex
  have hlim : Tendsto (fun n ↦ δ⁻¹ * vpAbsMean lam z n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := δ⁻¹)).mul h
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hlim
  · have hlam0 := hlam.nonneg n
    positivity
  · set S : Finset ℕ := (vpBlock lam n).filter fun k ↦ δ ≤ ‖z k‖
    have hcard : δ * (S.card : ℝ) ≤ ∑ k ∈ vpBlock lam n, ‖z k‖ := by
      calc
        δ * (S.card : ℝ) = ∑ _k ∈ S, δ := by simp [mul_comm]
        _ ≤ ∑ k ∈ S, ‖z k‖ := Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.1 hk).2
        _ ≤ ∑ k ∈ vpBlock lam n, ‖z k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
    have hdiv : (S.card : ℝ) ≤ δ⁻¹ * ∑ k ∈ vpBlock lam n, ‖z k‖ := by
      calc
        (S.card : ℝ) = δ⁻¹ * (δ * (S.card : ℝ)) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * ∑ k ∈ vpBlock lam n, ‖z k‖ :=
          mul_le_mul_of_nonneg_left hcard (inv_nonneg.2 hδ.le)
    rw [vpAbsMean_def]
    calc
      (lam n)⁻¹ * (S.card : ℝ) ≤ (lam n)⁻¹ * (δ⁻¹ * ∑ k ∈ vpBlock lam n, ‖z k‖) :=
        mul_le_mul_of_nonneg_left hdiv (inv_nonneg.2 (hlam.nonneg n))
      _ = δ⁻¹ * ((lam n)⁻¹ * ∑ k ∈ vpBlock lam n, ‖z k‖) := by ring

private lemma exists_nonneg_norm_sub_le_of_memGeomBoundedDiff {m : ℕ} {x : ℕ → GeometricComplex}
    (hbd : MemGeomBoundedDiff m x) (L : GeometricComplex) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : ℕ, ‖seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex‖ ≤ M := by
  rw [memGeomBoundedDiff_iff_bddAbove_norm] at hbd
  rcases hbd with ⟨B, hB⟩
  refine ⟨max B 0 + ‖L.toComplex‖, by positivity, fun k ↦ ?_⟩
  have hk : ‖seqDiffIter m (fun j ↦ (x j).toComplex) k‖ ≤ B := hB ⟨k, rfl⟩
  linarith [norm_sub_le (seqDiffIter m (fun j ↦ (x j).toComplex) k) L.toComplex, le_max_left B 0]

/-- First part of (ii) in the first theorem of Section 3: a bounded `Δ_G^m`-difference sequence
converging `S_λ(Δ_G^m)`-statistically to `L` converges strongly `[V, λ]_G(Δ_G^m)` to `L`. -/
theorem geomStrongVpTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {m : ℕ} {x : ℕ → GeometricComplex} {L : GeometricComplex}
    (hbd : MemGeomBoundedDiff m x) (hstat : GeomVpStatTendsto lam m x L) :
    GeomStrongVpTendsto lam m x L := by
  classical
  rw [geomStrongVpTendsto_iff, memVpZero_iff, Metric.tendsto_atTop]
  intro η hη
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_sub_le_of_memGeomBoundedDiff hbd L
  set z : ℕ → ℂ := fun k ↦ seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex
  have hδ : 0 < η / 2 := half_pos hη
  have hstat' := (geomVpStatTendsto_iff.1 hstat) (η / 2) hδ
  have hMstat : Tendsto (fun n ↦ M * ((lam n)⁻¹ *
      (((vpBlock lam n).filter fun k ↦ η / 2 ≤ ‖z k‖).card : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul hstat'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hMstat (η / 2) hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vpAbsMean_nonneg (hlam.nonneg n) z)]
  set A : Finset ℕ := (vpBlock lam n).filter fun k ↦ η / 2 ≤ ‖z k‖
  set B : Finset ℕ := (vpBlock lam n).filter fun k ↦ ¬ (η / 2 ≤ ‖z k‖)
  have hpart : ∑ k ∈ vpBlock lam n, ‖z k‖ = (∑ k ∈ A, ‖z k‖) + (∑ k ∈ B, ‖z k‖) :=
    (Finset.sum_filter_add_sum_filter_not (vpBlock lam n) (fun k ↦ η / 2 ≤ ‖z k‖) _).symm
  have hsumA : ∑ k ∈ A, ‖z k‖ ≤ (A.card : ℝ) * M := by
    calc
      ∑ k ∈ A, ‖z k‖ ≤ ∑ _k ∈ A, M := Finset.sum_le_sum fun k _ ↦ hM k
      _ = (A.card : ℝ) * M := by simp
  have hsumB : ∑ k ∈ B, ‖z k‖ ≤ lam n * (η / 2) := by
    calc
      ∑ k ∈ B, ‖z k‖ ≤ ∑ _k ∈ B, (η / 2) :=
        Finset.sum_le_sum fun k hk ↦ le_of_not_ge (Finset.mem_filter.1 hk).2
      _ = (B.card : ℝ) * (η / 2) := by simp
      _ ≤ ((vpBlock lam n).card : ℝ) * (η / 2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _)) hδ.le
      _ ≤ lam n * (η / 2) :=
        mul_le_mul_of_nonneg_right (hlam.card_vpBlock_le n) hδ.le
  have hmean : vpAbsMean lam z n ≤ M * ((lam n)⁻¹ * (A.card : ℝ)) + η / 2 := by
    rw [vpAbsMean_def, hpart, mul_add]
    have h1 : (lam n)⁻¹ * ∑ k ∈ A, ‖z k‖ ≤ M * ((lam n)⁻¹ * (A.card : ℝ)) := by
      calc
        (lam n)⁻¹ * ∑ k ∈ A, ‖z k‖ ≤ (lam n)⁻¹ * ((A.card : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsumA (inv_nonneg.2 (hlam.nonneg n))
        _ = M * ((lam n)⁻¹ * (A.card : ℝ)) := by ring
    have h2 : (lam n)⁻¹ * ∑ k ∈ B, ‖z k‖ ≤ η / 2 := by
      calc
        (lam n)⁻¹ * ∑ k ∈ B, ‖z k‖ ≤ (lam n)⁻¹ * (lam n * (η / 2)) :=
          mul_le_mul_of_nonneg_left hsumB (inv_nonneg.2 (hlam.nonneg n))
        _ = η / 2 := by field_simp [hlam.ne_zero n]
    linarith
  have hlam0 := hlam.nonneg n
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
  linarith

private lemma vpBlock_eq_Ico_floor {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) (r : ℕ) :
    vpBlock lam r = Finset.Ico (r + 1 - Nat.floor (lam r)) (r + 1) := by
  ext i
  rw [mem_vpBlock_iff, Finset.mem_Ico, Nat.lt_succ_iff, and_comm (b := i ≤ r)]
  refine and_congr_right fun hir ↦ ?_
  have hfl : Nat.floor (lam r) ≤ r + 1 :=
    Nat.floor_le_of_le (by exact_mod_cast hlam.le_add_one r)
  have hsub : r + 1 - Nat.floor (lam r) ≤ i ↔ r + 1 - i ≤ Nat.floor (lam r) := by omega
  rw [hsub, Nat.le_floor_iff (hlam.nonneg r), Nat.cast_sub (Nat.le_succ_of_le hir), Nat.cast_succ]
  constructor <;> intro h <;> linarith

private lemma sum_range_norm_le_of_vpAbsMean_le {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    {z : ℕ → ℂ} {M η : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k, ‖z k‖ ≤ M) (hη : 0 ≤ η)
    (N : ℕ) (hN : ∀ r ≥ N, vpAbsMean lam z r ≤ η / 4) :
    ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), ‖z j‖ ≤ (N : ℝ) * M + (η / 2) * ((r : ℝ) + 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hrN : r < N
    · have hrN' : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hrN
      calc
        ∑ j ∈ Finset.range (r + 1), ‖z j‖ ≤ ∑ _j ∈ Finset.range (r + 1), M :=
          Finset.sum_le_sum fun j _ ↦ hM j
        _ = ((r : ℝ) + 1) * M := by simp [Nat.cast_add]
        _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right hrN' hM0
        _ ≤ (N : ℝ) * M + (η / 2) * ((r : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
    · push Not at hrN
      set c := Nat.floor (lam r)
      have hc1 : 1 ≤ c := Nat.floor_pos.2 (hlam.one_le r)
      have hcr : c ≤ r + 1 := Nat.floor_le_of_le (by exact_mod_cast hlam.le_add_one r)
      have hlam_le_2c : lam r ≤ 2 * (c : ℝ) := by
        have hlt : lam r < (c : ℝ) + 1 := Nat.lt_floor_add_one (lam r)
        have hc1R : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
        linarith
      have hblock_sum : ∑ j ∈ vpBlock lam r, ‖z j‖ ≤ (η / 2) * (c : ℝ) := by
        have hmean_eq : ∑ j ∈ vpBlock lam r, ‖z j‖ = lam r * vpAbsMean lam z r := by
          rw [vpAbsMean_def]
          field_simp [hlam.ne_zero r]
        rw [hmean_eq]
        calc
          lam r * vpAbsMean lam z r ≤ (2 * (c : ℝ)) * (η / 4) :=
            mul_le_mul hlam_le_2c (hN r hrN) (vpAbsMean_nonneg (hlam.nonneg r) z) (by positivity)
          _ = (η / 2) * (c : ℝ) := by ring
      have hsplit : ∑ j ∈ Finset.range (r + 1), ‖z j‖ =
          (∑ j ∈ Finset.range (r + 1 - c), ‖z j‖) + (∑ j ∈ vpBlock lam r, ‖z j‖) := by
        rw [vpBlock_eq_Ico_floor hlam r, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact (Finset.sum_Ico_consecutive (fun j ↦ ‖z j‖)
          (Nat.zero_le _) (Nat.sub_le (r + 1) c)).symm
      rw [hsplit]
      by_cases hzero : r + 1 - c = 0
      · have hcr_eq : (c : ℝ) = (r : ℝ) + 1 := by
          have : c = r + 1 := by omega
          exact_mod_cast this
        rw [hzero, Finset.range_zero, Finset.sum_empty, zero_add]
        calc
          ∑ j ∈ vpBlock lam r, ‖z j‖ ≤ (η / 2) * (c : ℝ) := hblock_sum
          _ = (η / 2) * ((r : ℝ) + 1) := by rw [hcr_eq]
          _ ≤ (N : ℝ) * M + (η / 2) * ((r : ℝ) + 1) := le_add_of_nonneg_left (by positivity)
      · set r' := r - c
        have hr'_lt : r' < r := by omega
        have hr'_succ : r + 1 - c = r' + 1 := by omega
        have hcast : ((r' : ℝ) + 1) + (c : ℝ) = (r : ℝ) + 1 := by
          have : (r' + 1) + c = r + 1 := by omega
          exact_mod_cast this
        rw [hr'_succ]
        have hih := ih r' hr'_lt
        calc
          (∑ j ∈ Finset.range (r' + 1), ‖z j‖) + (∑ j ∈ vpBlock lam r, ‖z j‖) ≤
              ((N : ℝ) * M + (η / 2) * ((r' : ℝ) + 1)) + (η / 2) * (c : ℝ) :=
            add_le_add hih hblock_sum
          _ = (N : ℝ) * M + (η / 2) * (((r' : ℝ) + 1) + (c : ℝ)) := by ring
          _ = (N : ℝ) * M + (η / 2) * ((r : ℝ) + 1) := by rw [hcast]

/-- Second part of (ii) in the first theorem of Section 3: a bounded `Δ_G^m`-difference sequence
converging `S_λ(Δ_G^m)`-statistically to `L` is also strongly Cesàro `[C, 1]_G(Δ_G^m)`-convergent
to `L`. -/
theorem geomStrongCesaroTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {m : ℕ} {x : ℕ → GeometricComplex} {L : GeometricComplex}
    (hbd : MemGeomBoundedDiff m x) (hstat : GeomVpStatTendsto lam m x L) :
    GeomStrongVpTendsto cesaroWeight m x L := by
  have hVp := geomStrongVpTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto hlam hbd hstat
  rw [geomStrongVpTendsto_iff, memVpZero_iff] at hVp ⊢
  rw [Metric.tendsto_atTop] at hVp ⊢
  intro η hη
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_sub_le_of_memGeomBoundedDiff hbd L
  set z : ℕ → ℂ := fun k ↦ seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex
  obtain ⟨N, hN⟩ := hVp (η / 4) (by linarith)
  have hN' : ∀ r ≥ N, vpAbsMean lam z r ≤ η / 4 := by
    intro r hr
    have h := hN r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (vpAbsMean_nonneg (hlam.nonneg r) z)] at h
    exact h.le
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htail : Tendsto (fun n : ℕ ↦ ((N : ℝ) * M) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (N : ℝ) * M)).mul hinv_tendsto
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 htail (η / 2) (half_pos hη)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (vpAbsMean_nonneg (isValleePoussinWeight_cesaroWeight.nonneg n) z)]
  have hsum := sum_range_norm_le_of_vpAbsMean_le hlam hM0 hM hη.le N hN' n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmean : vpAbsMean cesaroWeight z n ≤ ((N : ℝ) * M) * ((n : ℝ) + 1)⁻¹ + η / 2 := by
    rw [vpAbsMean_def, cesaroWeight_apply, vpBlock_cesaroWeight]
    calc
      ((n : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), ‖z j‖ ≤
          ((n : ℝ) + 1)⁻¹ * ((N : ℝ) * M + (η / 2) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn1.le)
      _ = ((N : ℝ) * M) * ((n : ℝ) + 1)⁻¹ + η / 2 := by field_simp [hn1.ne']
  have hN₁n := hN₁ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₁n
  linarith

/-- Part (iii) of the first theorem of Section 3:
`S_λ(Δ_G^m) ∩ ℓ_∞^G(Δ_G^m) = [V, λ]_G(Δ_G^m) ∩ ℓ_∞^G(Δ_G^m)`. -/
theorem memGeomVpStat_inter_memGeomBoundedDiff_eq {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (m : ℕ) :
    {x | MemGeomVpStat lam m x} ∩ {x | MemGeomBoundedDiff m x} =
      {x | MemGeomStrongVp lam m x} ∩ {x | MemGeomBoundedDiff m x} := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨L, hL⟩, hbd⟩
    exact ⟨⟨L, geomStrongVpTendsto_of_memGeomBoundedDiff_of_geomVpStatTendsto hlam hbd hL⟩, hbd⟩
  · rintro ⟨⟨L, hL⟩, hbd⟩
    exact ⟨⟨L, geomVpStatTendsto_of_geomStrongVpTendsto hlam hL⟩, hbd⟩

/-! ### Inclusion `S(Δ_G^m) ⊆ S_λ(Δ_G^m)` and Erratum Verification -/

/-- Erratum verification for the second theorem of Section 3: for every de la Vallée-Poussin
weight `λ` (`λ_n ≤ n + 1`), the geometric difference `e^{λ_n} ⊖ e^{n+1}` has real value
`exp(λ_n - (n + 1)) ≤ 1` for every `n`. -/
theorem val_ofReal_sub_le_one_of_isValleePoussinWeight {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) (n : ℕ) :
    (GeometricReal.ofReal (lam n) - GeometricReal.ofReal ((n : ℝ) + 1)).val ≤ 1 := by
  rw [← GeometricReal.ofReal_sub]
  change Real.exp (lam n - ((n : ℝ) + 1)) ≤ 1
  exact Real.exp_le_one_iff.2 (sub_nonpos.2 (hlam.le_add_one n))

/-- Consequently, `1 < liminf_n (e^{λ_n} ⊖ e^{n+1}).val` never holds for any de la
Vallée-Poussin weight `λ`. -/
theorem not_one_lt_liminf_ofReal_sub_of_isValleePoussinWeight {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) :
    ¬ (1 < Filter.liminf (fun n : ℕ ↦
      (GeometricReal.ofReal (lam n) - GeometricReal.ofReal ((n : ℝ) + 1)).val) atTop) := by
  intro hlt
  have hbdd : IsBoundedUnder (fun x y : ℝ ↦ x ≥ y) atTop (fun n : ℕ ↦
      (GeometricReal.ofReal (lam n) - GeometricReal.ofReal ((n : ℝ) + 1)).val) :=
    ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun n : ℕ ↦
      (GeometricReal.ofReal (lam n) - GeometricReal.ofReal ((n : ℝ) + 1)).pos.le)⟩
  have hev := Filter.eventually_lt_of_lt_liminf hlt hbdd
  obtain ⟨n, hn⟩ := hev.exists
  linarith [val_ofReal_sub_le_one_of_isValleePoussinWeight hlam n]

/-- Repaired second theorem of Section 3: if
`liminf_n (e^{λ_n} ⊘ e^{n+1}).val > 1` (equivalently `liminf_n λ_n / (n + 1) > 0`), then
`S(Δ_G^m)`-convergence implies `S_λ(Δ_G^m)`-convergence. -/
theorem geomVpStatTendsto_of_geomStatTendsto {lam : ℕ → ℝ}
    (hliminf : 1 < Filter.liminf (fun n : ℕ ↦
      (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val) atTop)
    {m : ℕ} {x : ℕ → GeometricComplex} {L : GeometricComplex}
    (h : GeomStatTendsto m x L) :
    GeomVpStatTendsto lam m x L := by
  classical
  have hbdd : IsBoundedUnder (fun x y : ℝ ↦ x ≥ y) atTop (fun n : ℕ ↦
      (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val) :=
    ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun n : ℕ ↦
      (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).pos.le)⟩
  have hev : ∀ᶠ n in atTop,
      1 < (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val :=
    Filter.eventually_lt_of_lt_liminf hliminf hbdd
  have hex_c : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ lam n / ((n : ℝ) + 1) := by
    have hbdd_ne : {a : ℝ | ∀ᶠ n in atTop, a ≤
        (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val}.Nonempty :=
      ⟨1, hev.mono fun _ hn ↦ hn.le⟩
    have hlim_pos : Filter.liminf (fun n : ℕ ↦
        (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val) atTop ≠ 0 := by
      linarith
    have hbdd_above : BddAbove {a : ℝ | ∀ᶠ n in atTop, a ≤
        (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val} := by
      by_contra hnb
      exact hlim_pos (Real.sSup_of_not_bddAbove hnb)
    obtain ⟨b, hb_ev, hb1⟩ := exists_lt_of_lt_csSup hbdd_ne hliminf
    refine ⟨Real.log b, Real.log_pos hb1, hb_ev.mono fun n hn ↦ ?_⟩
    rw [← GeometricReal.ofReal_div] at hn
    change b ≤ Real.exp (lam n / ((n : ℝ) + 1)) at hn
    exact (Real.log_le_iff_le_exp (zero_lt_one.trans hb1)).2 hn
  rcases hex_c with ⟨c, hc0, hc_ev⟩
  rw [geomStatTendsto_iff] at h
  rw [geomVpStatTendsto_iff]
  intro δ hδ
  set z : ℕ → ℂ := fun k ↦ seqDiffIter m (fun j ↦ (x j).toComplex) k - L.toComplex
  have hlim : Tendsto (fun n : ℕ ↦ c⁻¹ * (((n : ℝ) + 1)⁻¹ *
      (((Finset.range (n + 1)).filter fun k ↦ δ ≤ ‖z k‖).card : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c⁻¹)).mul (h δ hδ)
  refine squeeze_zero' (hc_ev.mono fun n hcn ↦ ?_) (hc_ev.mono fun n hcn ↦ ?_) hlim
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlam_pos : 0 < lam n := (div_pos_iff_of_pos_right hn1).1 (hc0.trans_le hcn)
    positivity
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlam_pos : 0 < lam n := (div_pos_iff_of_pos_right hn1).1 (hc0.trans_le hcn)
    have hmul : c * ((n : ℝ) + 1) ≤ lam n := (le_div_iff₀ hn1).1 hcn
    have hinv : (lam n)⁻¹ ≤ c⁻¹ * ((n : ℝ) + 1)⁻¹ := by
      calc
        (lam n)⁻¹ ≤ (c * ((n : ℝ) + 1))⁻¹ := inv_anti₀ (mul_pos hc0 hn1) hmul
        _ = c⁻¹ * ((n : ℝ) + 1)⁻¹ := by rw [mul_inv_rev, mul_comm]
    have hsub : (vpBlock lam n).filter (fun k ↦ δ ≤ ‖z k‖) ⊆
        (Finset.range (n + 1)).filter (fun k ↦ δ ≤ ‖z k‖) :=
      Finset.filter_subset_filter _ fun k hk ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (le_of_mem_vpBlock hk))
    have hcard : (((vpBlock lam n).filter fun k ↦ δ ≤ ‖z k‖).card : ℝ) ≤
        (((Finset.range (n + 1)).filter fun k ↦ δ ≤ ‖z k‖).card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card hsub)
    calc
      (lam n)⁻¹ * (((vpBlock lam n).filter fun k ↦ δ ≤ ‖z k‖).card : ℝ) ≤
          (c⁻¹ * ((n : ℝ) + 1)⁻¹) *
            (((Finset.range (n + 1)).filter fun k ↦ δ ≤ ‖z k‖).card : ℝ) :=
        mul_le_mul hinv hcard (Nat.cast_nonneg _) (by positivity)
      _ = c⁻¹ * (((n : ℝ) + 1)⁻¹ *
            (((Finset.range (n + 1)).filter fun k ↦ δ ≤ ‖z k‖).card : ℝ)) := by ring

/-- Equivalence between the geometric quotient condition `1 < liminf_n (e^{λ_n} ⊘ e^{n+1}).val`
and the positive lower density ratio condition `0 < liminf_n λ_n / (n + 1)`. -/
theorem one_lt_liminf_val_ofReal_div_iff {lam : ℕ → ℝ} :
    1 < Filter.liminf (fun n : ℕ ↦
      (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val) atTop ↔
    0 < Filter.liminf (fun n : ℕ ↦ lam n / ((n : ℝ) + 1)) atTop := by
  let u : ℕ → ℝ := fun n ↦ lam n / ((n : ℝ) + 1)
  let v : ℕ → ℝ := fun n ↦
    (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val
  have hv_eq : ∀ n, v n = Real.exp (u n) := fun n ↦ by
    simp only [v, u, ← GeometricReal.ofReal_div, GeometricReal.val_ofReal]
  change 1 < Filter.liminf v atTop ↔ 0 < Filter.liminf u atTop
  constructor
  · intro h1
    have hbdd_v : IsBoundedUnder (fun x y : ℝ ↦ x ≥ y) atTop v :=
      ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun n : ℕ ↦
        (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).pos.le)⟩
    have hev : ∀ᶠ n in atTop, 1 < v n := Filter.eventually_lt_of_lt_liminf h1 hbdd_v
    have hS_ne : {a : ℝ | ∀ᶠ n in atTop, a ≤ v n}.Nonempty :=
      ⟨1, hev.mono fun _ hn ↦ hn.le⟩
    have hlim_ne : Filter.liminf v atTop ≠ 0 := by linarith
    have hS_bdd : BddAbove {a : ℝ | ∀ᶠ n in atTop, a ≤ v n} := by
      by_contra hnb
      exact hlim_ne (Real.sSup_of_not_bddAbove hnb)
    obtain ⟨b, hb_ev, hb1⟩ := exists_lt_of_lt_csSup hS_ne h1
    set c := Real.log b
    have hc0 : 0 < c := Real.log_pos hb1
    have hc_mem : c ∈ {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} := by
      refine hb_ev.mono fun n hn ↦ ?_
      rw [hv_eq n] at hn
      exact (Real.log_le_iff_le_exp (zero_lt_one.trans hb1)).2 hn
    have hU_bdd : BddAbove {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} := by
      rcases hS_bdd with ⟨M, hM⟩
      refine ⟨max M 1, fun a ha ↦ ?_⟩
      have hexp_mem : Real.exp a ∈ {y : ℝ | ∀ᶠ n in atTop, y ≤ v n} :=
        ha.mono fun n hn ↦ by rw [hv_eq n]; exact Real.exp_le_exp.2 hn
      have hle : Real.exp a ≤ M := hM hexp_mem
      have ha_le : a ≤ Real.exp a := (Real.add_one_le_exp a).trans' (by linarith)
      exact ha_le.trans (hle.trans (le_max_left M 1))
    exact hc0.trans_le (le_csSup hU_bdd hc_mem)
  · intro h0
    have hU_ne : {a : ℝ | ∀ᶠ n in atTop, a ≤ u n}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hzero : Filter.liminf u atTop = 0 := by
        change sSup {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} = 0
        rw [hne, Real.sSup_empty]
      linarith
    have hlim_ne : Filter.liminf u atTop ≠ 0 := by linarith
    have hU_bdd : BddAbove {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} := by
      by_contra hnb
      exact hlim_ne (Real.sSup_of_not_bddAbove hnb)
    obtain ⟨c, hc_ev, hc0⟩ := exists_lt_of_lt_csSup hU_ne h0
    have hexp_mem : Real.exp c ∈ {y : ℝ | ∀ᶠ n in atTop, y ≤ v n} :=
      hc_ev.mono fun n hn ↦ by rw [hv_eq n]; exact Real.exp_le_exp.2 hn
    have hS_bdd : BddAbove {y : ℝ | ∀ᶠ n in atTop, y ≤ v n} := by
      rcases hU_bdd with ⟨M, hM⟩
      refine ⟨max (Real.exp M) 1, fun y hy ↦ ?_⟩
      rcases le_or_gt y 1 with hy1 | hy1
      · exact hy1.trans (le_max_right _ _)
      · have hlog_mem : Real.log y ∈ {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} := by
          refine hy.mono fun n hn ↦ ?_
          rw [hv_eq n] at hn
          exact (Real.log_le_iff_le_exp (zero_lt_one.trans hy1)).2 hn
        have hlog_le : Real.log y ≤ M := hM hlog_mem
        have hy_le : y ≤ Real.exp M :=
          (Real.exp_log (zero_lt_one.trans hy1)).symm.trans_le (Real.exp_le_exp.2 hlog_le)
        exact hy_le.trans (le_max_left _ _)
    exact (Real.one_lt_exp_iff.2 hc0).trans_le (le_csSup hS_bdd hexp_mem)

/-- Set-inclusion form of the repaired second theorem of Section 3:
`S(Δ_G^m) ⊆ S_λ(Δ_G^m)`. -/
theorem memGeomStat_subset_memGeomVpStat {lam : ℕ → ℝ}
    (hliminf : 1 < Filter.liminf (fun n : ℕ ↦
      (GeometricReal.ofReal (lam n) / GeometricReal.ofReal ((n : ℝ) + 1)).val) atTop)
    (m : ℕ) :
    {x | MemGeomStat m x} ⊆ {x | MemGeomVpStat lam m x} := by
  rintro x ⟨L, hL⟩
  exact ⟨L, geomVpStatTendsto_of_geomStatTendsto hliminf hL⟩

end Papers.arxiv_2211_00284
