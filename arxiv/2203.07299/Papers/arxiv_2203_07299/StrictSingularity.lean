module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lang, Aleš Nekvinda, "Embedding between
   Lebesgue and weak Lebesgue sequence spaces is strictly singular", arXiv:2203.07299 (v1),
   https://arxiv.org/abs/2203.07299. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07299.BlockRearrangement
public import Papers.arxiv_2203_07299.GlidingHump
public import Papers.arxiv_2203_07299.Preliminaries
public import Papers.arxiv_2203_07299.WeakLpSpace

/-!
# Absolute Continuity of Norm, Non-Compactness, and Strict Singularity of `ℓ_p ↪ ℓ_{p,∞}`

This module completes the formalization of Jan Lang and Aleš Nekvinda, *Embedding between Lebesgue
and weak Lebesgue sequence spaces is strictly singular* (`arXiv:2203.07299v1`), in Lean with
standard axioms:

1. **Absolutely continuous norm on sequence Banach function spaces**: defines the bundled tail
   operator `seqTailBfs`, elementwise absolute continuity (`HasAbsContinuousElem`), the closed
   subspace `X_a` (`absContinuousSubspace`, `isClosed_absContinuousSubspace`), and space-level
   absolute continuity `X_a = X` (`HasAbsContinuousNorm`), proving that `ℓ_p` has absolutely
   continuous norm for `1 ≤ p < ∞` (`hasAbsContinuousNorm_lpSeqENorm`) whereas `ℓ_{p,∞}` does not
   for `1 < p < ∞` (`not_hasAbsContinuousNorm_weakLpSeqMaxENorm`).
2. **Non-compactness and strict singularity of `ℓ_p ↪ ℓ_{p,∞}`**: proves that for every
   `1 < p < ∞`, the canonical continuous linear embedding
   `lpToWeakLpCLM p hp : lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] WeakLpSeq p` is non-compact
   (`not_isCompactOperator_lpToWeakLpCLM`) and strictly singular
   (`isStrictlySingular_lpToWeakLpCLM`), with concrete `p = 2` witness
   `isStrictlySingular_and_not_compact_lpToWeakLpCLM_two`.
3. **Equivalent characterizations and endpoint check**: derives the topological-isomorphism
   (`not_exists_closed_linearEquiv_lpToWeakLp`) and unit-sphere infimum
   (`sInf_unit_weakLp_eq_zero_of_not_finite`, `sInf_unit_weakLpQuasiNorm_eq_zero_of_not_finite`)
   corollaries, and verifies the `p = ∞` endpoint equality `weakLpSeq_top_eq_lp_top`.

## Main declarations

* `Papers.arxiv_2203_07299.seqTailBfs`, `Papers.arxiv_2203_07299.HasAbsContinuousElem`,
  `Papers.arxiv_2203_07299.absContinuousSubspace`,
  `Papers.arxiv_2203_07299.isClosed_absContinuousSubspace`,
  `Papers.arxiv_2203_07299.HasAbsContinuousNorm`,
  `Papers.arxiv_2203_07299.hasAbsContinuousNorm_lpSeqENorm`,
  `Papers.arxiv_2203_07299.not_hasAbsContinuousNorm_weakLpSeqMaxENorm`
* `Papers.arxiv_2203_07299.not_isCompactOperator_lpToWeakLpCLM`,
  `Papers.arxiv_2203_07299.isStrictlySingular_lpToWeakLpCLM`,
  `Papers.arxiv_2203_07299.isStrictlySingular_and_not_compact_lpToWeakLpCLM_two`
* `Papers.arxiv_2203_07299.not_exists_closed_linearEquiv_lpToWeakLp`,
  `Papers.arxiv_2203_07299.sInf_unit_weakLp_eq_zero_of_not_finite`,
  `Papers.arxiv_2203_07299.sInf_unit_weakLpQuasiNorm_eq_zero_of_not_finite`,
  `Papers.arxiv_2203_07299.weakLpSeq_top_eq_lp_top`

## Source correspondence

Corresponds to `arXiv:2203.07299v1`:
* Section 1 (`\label{Lorentz Embd}`): `not_isCompactOperator_lpToWeakLpCLM`,
  `isStrictlySingular_and_not_compact_lpToWeakLpCLM_two`.
* Section 2, Definition 2.9 and Lemma 2.10: `seqTailBfs`, `HasAbsContinuousElem`,
  `absContinuousSubspace`, `HasAbsContinuousNorm`, `hasAbsContinuousNorm_lpSeqENorm`,
  `not_hasAbsContinuousNorm_weakLpSeqMaxENorm`.
* Section 3, Theorem 3.1: `isStrictlySingular_lpToWeakLpCLM`,
  `not_exists_closed_linearEquiv_lpToWeakLp`, `sInf_unit_weakLp_eq_zero_of_not_finite`,
  `sInf_unit_weakLpQuasiNorm_eq_zero_of_not_finite`, `weakLpSeq_top_eq_lp_top`.
-/

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal lp

namespace Papers.arxiv_2203_07299

@[expose] public section

/-! ### 1. Absolutely Continuous Norm on Sequence Banach Function Spaces -/

/-- Bundled continuous linear tail remainder operator `R_m` on `SeqBanachFunctionSpace N`. -/
noncomputable def seqTailBfs {N : (ℕ → ℝ) → ℝ≥0∞} [hN : Fact (IsSeqFunctionNorm N)] (m : ℕ) :
    SeqBanachFunctionSpace N →L[ℝ] SeqBanachFunctionSpace N :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨seqTail m u,
          (hN.out.mono_abs _ _ fun i ↦ abs_seqTail_apply_le m u i).trans_lt u.eNorm_lt_top⟩
       map_add' := fun u v ↦ DFunLike.coe_injective <| funext fun i ↦ by
         change seqTail m ((u : ℕ → ℝ) + v) i = seqTail m u i + seqTail m v i
         simp only [seqTail_apply, Pi.add_apply]
         split_ifs <;> ring
       map_smul' := fun c u ↦ DFunLike.coe_injective <| funext fun i ↦ by
         change seqTail m (c • (u : ℕ → ℝ)) i = c * seqTail m u i
         simp only [seqTail_apply, Pi.smul_apply, smul_eq_mul]
         split_ifs <;> ring } :
      SeqBanachFunctionSpace N →ₗ[ℝ] SeqBanachFunctionSpace N)
    1
    (fun u ↦ by
      rw [one_mul, SeqBanachFunctionSpace.norm_def, SeqBanachFunctionSpace.norm_def]
      exact ENNReal.toReal_mono u.eNorm_lt_top.ne
        (hN.out.mono_abs _ _ fun i ↦ abs_seqTail_apply_le m u i))

@[simp, grind =]
theorem seqTailBfs_apply_coe {N : (ℕ → ℝ) → ℝ≥0∞} [Fact (IsSeqFunctionNorm N)] (m : ℕ)
    (u : SeqBanachFunctionSpace N) :
    ((seqTailBfs m u : SeqBanachFunctionSpace N) : ℕ → ℝ) = seqTail m u :=
  rfl

@[simp, grind =]
theorem seqTailBfs_apply {N : (ℕ → ℝ) → ℝ≥0∞} [Fact (IsSeqFunctionNorm N)] (m : ℕ)
    (u : SeqBanachFunctionSpace N) (i : ℕ) :
    seqTailBfs m u i = if i < m then 0 else u i :=
  seqTail_apply m u i

/-- Contractivity `‖seqTailBfs m u‖ ≤ ‖u‖` of the tail operator on `SeqBanachFunctionSpace N`. -/
theorem norm_seqTailBfs_apply_le {N : (ℕ → ℝ) → ℝ≥0∞} [hN : Fact (IsSeqFunctionNorm N)]
    (m : ℕ) (u : SeqBanachFunctionSpace N) :
    ‖seqTailBfs m u‖ ≤ ‖u‖ := by
  rw [SeqBanachFunctionSpace.norm_def, SeqBanachFunctionSpace.norm_def]
  exact ENNReal.toReal_mono u.eNorm_lt_top.ne
    (hN.out.mono_abs _ _ fun i ↦ abs_seqTail_apply_le m u i)

/-- An element `u` of `SeqBanachFunctionSpace N` has absolutely continuous norm if
`‖seqTailBfs m u‖ → 0` as `m → ∞`. -/
def HasAbsContinuousElem {N : (ℕ → ℝ) → ℝ≥0∞} [Fact (IsSeqFunctionNorm N)]
    (u : SeqBanachFunctionSpace N) : Prop :=
  Tendsto (fun m ↦ ‖seqTailBfs m u‖) atTop (𝓝 0)

/-- Unfolding equivalence for `HasAbsContinuousElem`. -/
theorem hasAbsContinuousElem_iff {N : (ℕ → ℝ) → ℝ≥0∞} [Fact (IsSeqFunctionNorm N)]
    {u : SeqBanachFunctionSpace N} :
    HasAbsContinuousElem u ↔ Tendsto (fun m ↦ ‖seqTailBfs m u‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Subspace `X_a ≤ SeqBanachFunctionSpace N` of elements with absolutely continuous norm. -/
def absContinuousSubspace (N : (ℕ → ℝ) → ℝ≥0∞) [Fact (IsSeqFunctionNorm N)] :
    Submodule ℝ (SeqBanachFunctionSpace N) where
  carrier := {u | HasAbsContinuousElem u}
  zero_mem' := by
    change Tendsto (fun m ↦ ‖seqTailBfs m (0 : SeqBanachFunctionSpace N)‖) atTop (𝓝 0)
    simp only [map_zero, norm_zero]
    exact tendsto_const_nhds
  add_mem' {u v} hu hv := by
    change Tendsto (fun m ↦ ‖seqTailBfs m (u + v)‖) atTop (𝓝 0)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa using hu.add hv)
    rw [map_add]
    exact norm_add_le _ _
  smul_mem' c {u} hu := by
    change Tendsto (fun m ↦ ‖seqTailBfs m (c • u)‖) atTop (𝓝 0)
    simp_rw [map_smul, norm_smul, Real.norm_eq_abs]
    simpa using hu.const_mul |c|

@[simp, grind =]
theorem mem_absContinuousSubspace_iff {N : (ℕ → ℝ) → ℝ≥0∞} [Fact (IsSeqFunctionNorm N)]
    {u : SeqBanachFunctionSpace N} :
    u ∈ absContinuousSubspace N ↔ HasAbsContinuousElem u :=
  Iff.rfl

/-- The subspace `absContinuousSubspace N` is closed in `SeqBanachFunctionSpace N`. -/
theorem isClosed_absContinuousSubspace (N : (ℕ → ℝ) → ℝ≥0∞) [Fact (IsSeqFunctionNorm N)] :
    IsClosed (absContinuousSubspace N : Set (SeqBanachFunctionSpace N)) := by
  refine isClosed_of_closure_subset fun u hu ↦ ?_
  rw [SetLike.mem_coe, mem_absContinuousSubspace_iff, hasAbsContinuousElem_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv_mem, huv⟩ := Metric.mem_closure_iff.mp hu (ε / 2) (half_pos hε)
  have hv : Tendsto (fun m ↦ ‖seqTailBfs m v‖) atTop (𝓝 0) := hv_mem
  filter_upwards [Metric.tendsto_nhds.mp hv (ε / 2) (half_pos hε)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm ⊢
  rw [dist_eq_norm] at huv
  have hsplit : seqTailBfs m u = seqTailBfs m (u - v) + seqTailBfs m v := by
    rw [← map_add, sub_add_cancel]
  calc ‖seqTailBfs m u‖
      ≤ ‖seqTailBfs m (u - v)‖ + ‖seqTailBfs m v‖ := hsplit ▸ norm_add_le _ _
    _ ≤ ‖u - v‖ + ‖seqTailBfs m v‖ :=
        add_le_add (norm_seqTailBfs_apply_le m (u - v)) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add huv hm
    _ = ε := add_halves ε

/-- Predicate expressing that `SeqBanachFunctionSpace N` has absolutely continuous norm
(`X_a = X`). -/
def HasAbsContinuousNorm (N : (ℕ → ℝ) → ℝ≥0∞) [Fact (IsSeqFunctionNorm N)] : Prop :=
  absContinuousSubspace N = ⊤

/-- Characterization of `HasAbsContinuousNorm N` by tail vanishing for all elements. -/
theorem hasAbsContinuousNorm_iff {N : (ℕ → ℝ) → ℝ≥0∞} [Fact (IsSeqFunctionNorm N)] :
    HasAbsContinuousNorm N ↔
      ∀ u : SeqBanachFunctionSpace N, Tendsto (fun m ↦ ‖seqTailBfs m u‖) atTop (𝓝 0) := by
  rw [HasAbsContinuousNorm, Submodule.eq_top_iff']
  simp only [mem_absContinuousSubspace_iff, hasAbsContinuousElem_iff]

/-- For `1 ≤ p < ∞`, the sequence space `ℓ_p` (`SeqBanachFunctionSpace (lpSeqENorm p)`) has
absolutely continuous norm. -/
theorem hasAbsContinuousNorm_lpSeqENorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    HasAbsContinuousNorm (lpSeqENorm p) := by
  rw [hasAbsContinuousNorm_iff]
  intro u
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let x : lp (fun _ : ℕ ↦ ℝ) p :=
    ⟨(u : ℕ → ℝ), (lpSeqENorm_lt_top_iff_memℓp hp0 hp u).mp u.eNorm_lt_top⟩
  have hnorm : ∀ m : ℕ, ‖seqTailBfs m u‖ = ‖lpTailCLM p m x‖ := fun m ↦ by
    rw [SeqBanachFunctionSpace.norm_def, norm_lp_eq_lpSeqENorm_toReal hp (lpTailCLM p m x),
      coeFn_lpTailCLM, seqTailBfs_apply_coe]
  simp_rw [hnorm]
  exact tendsto_lpTailCLM_zero hp x

/-- For `1 < p < ∞`, the weak Lebesgue sequence space `ℓ_{p,∞}` fails to have absolutely
continuous norm. -/
theorem not_hasAbsContinuousNorm_weakLpSeqMaxENorm {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞) :
    ¬ HasAbsContinuousNorm (weakLpSeqMaxENorm p) := by
  rw [hasAbsContinuousNorm_iff]
  intro hall
  have hp0 : p ≠ 0 := (zero_lt_one.trans Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hneg : -1 / p.toReal ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_one hp_pos.le)
  let u : ℕ → ℝ := fun j ↦ (j + 1 : ℝ) ^ (-1 / p.toReal)
  obtain ⟨w, hw_coe, -, -⟩ := exists_mem_weakLpSeq_not_memℓp hp0 hp
  have hw_u : (w : ℕ → ℝ) = u := hw_coe
  have hu_max : weakLpSeqMaxENorm p u < ∞ := by
    rw [← hw_u]; exact WeakLpSeq.maxENorm_lt_top w
  let uBfs : SeqBanachFunctionSpace (weakLpSeqMaxENorm p) := ⟨u, hu_max⟩
  have hlow : ∀ m : ℕ, (2 : ℝ) ^ (-1 / p.toReal) ≤ ‖seqTailBfs m uBfs‖ := fun m ↦ by
    have hbdd : BddAbove (Set.range fun i ↦ |seqTail m u i|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨i, rfl⟩
      refine (abs_seqTail_apply_le m u i).trans ?_
      dsimp only [u]
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
        (by linarith [Nat.cast_nonneg (α := ℝ) i] : (1 : ℝ) ≤ (i : ℝ) + 1) hneg
    have hrearr :
        (2 : ℝ) ^ (-1 / p.toReal) * (m + 1 : ℝ) ^ (-1 / p.toReal) ≤
          seqRearrangement (seqTail m u) m := by
      rw [seqRearrangement_def, ← Real.mul_rpow two_pos.le (by positivity)]
      refine TauCeti.le_decreasingRearrangement hbdd (s := Finset.Ico m (2 * m + 1))
        (by rw [Nat.card_Ico]; omega) fun i hi ↦ ?_
      have hi' := Finset.mem_Ico.mp hi
      have hlt : ¬ i < m := not_lt.mpr hi'.1
      rw [seqTail_apply, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
      dsimp only [u]
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hneg
      have hi2 : (i : ℝ) ≤ 2 * m := by exact_mod_cast Nat.lt_succ_iff.mp hi'.2
      linarith
    have htail_enorm : weakLpSeqENorm p (seqTail m u) < ∞ :=
      (weakLpSeqENorm_le_weakLpSeqMaxENorm p _).trans_lt (seqTailBfs m uBfs).eNorm_lt_top
    have hq : (2 : ℝ) ^ (-1 / p.toReal) ≤ weakLpSeqQuasiNorm p (seqTail m u) := by
      calc (2 : ℝ) ^ (-1 / p.toReal)
          = (m + 1 : ℝ) ^ (1 / p.toReal) *
              ((2 : ℝ) ^ (-1 / p.toReal) * (m + 1 : ℝ) ^ (-1 / p.toReal)) := by
            rw [mul_left_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < (m : ℝ) + 1),
              show 1 / p.toReal + -1 / p.toReal = 0 by ring, Real.rpow_zero, mul_one]
        _ ≤ (m + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement (seqTail m u) m :=
            mul_le_mul_of_nonneg_left hrearr (by positivity)
        _ ≤ weakLpSeqQuasiNorm p (seqTail m u) :=
            mul_seqRearrangement_le_weakLpSeqQuasiNorm hp0 hp htail_enorm m
    have hq_le_norm : weakLpSeqQuasiNorm p (seqTail m u) ≤ ‖seqTailBfs m uBfs‖ := by
      rw [weakLpSeqQuasiNorm_def, SeqBanachFunctionSpace.norm_def, seqTailBfs_apply_coe]
      exact ENNReal.toReal_mono (seqTailBfs m uBfs).eNorm_lt_top.ne
        (weakLpSeqENorm_le_weakLpSeqMaxENorm p (seqTail m u))
    exact hq.trans hq_le_norm
  have hle0 : (2 : ℝ) ^ (-1 / p.toReal) ≤ 0 :=
    ge_of_tendsto' (hall uBfs) hlow
  linarith [Real.rpow_pos_of_pos two_pos (-1 / p.toReal)]

/-! ### 2. Non-Compactness and Strict Singularity of `ℓ_p ↪ ℓ_{p,∞}` -/

/-- For `1 < p < ∞`, the canonical embedding `lpToWeakLpCLM p hp : ℓ_p →L[ℝ] WeakLpSeq p` is not a
compact operator. -/
theorem not_isCompactOperator_lpToWeakLpCLM {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞) :
    ¬ IsCompactOperator (lpToWeakLpCLM p hp) := by
  intro hcomp
  have hp0 : 0 < p := zero_lt_one.trans Fact.out
  let T := lpToWeakLpCLM p hp
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun n ↦ lp.single p n (1 : ℝ)
  have he_ball : ∀ n : ℕ, T (e n) ∈ closure (T '' Metric.closedBall 0 1) := fun n ↦ by
    refine subset_closure ⟨e n, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      lp.norm_single (E := fun _ : ℕ ↦ ℝ) hp0 n (1 : ℝ), norm_one]
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    (hcomp : IsCompactOperator T.toLinearMap).isCompact_closure_image_closedBall 1
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq he_ball
  have hy0 : y = 0 := DFunLike.coe_injective <| funext fun i ↦ by
    rw [WeakLpSeq.coe_zero, Pi.zero_apply]
    have hcoord_lim : Tendsto (fun k ↦ T (e (φ k)) i) atTop (𝓝 (y i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hφ_lim ⊢
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hφ_lim
      rw [Real.norm_eq_abs, ← WeakLpSeq.sub_apply]
      exact abs_apply_le_norm_weakLpSeq (T (e (φ k)) - y) i
    have hcoord_zero : Tendsto (fun k ↦ T (e (φ k)) i) atTop (𝓝 0) := by
      refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun k hk ↦ ?_
      have hne : φ k ≠ i := ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self i)
        (hk.trans (hφ_mono.id_le k)))
      simp [T, e, Pi.single_eq_of_ne hne.symm]
    exact tendsto_nhds_unique hcoord_lim hcoord_zero
  rw [hy0] at hφ_lim
  have hnorm_lim : Tendsto (fun k ↦ ‖T (e (φ k))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero] using hφ_lim.norm
  have hnorm_ge : ∀ k : ℕ, 1 ≤ ‖T (e (φ k))‖ := fun k ↦ by
    have h1 : |(T (e (φ k))) (φ k)| ≤ ‖T (e (φ k))‖ :=
      abs_apply_le_norm_weakLpSeq (T (e (φ k))) (φ k)
    simpa [T, e] using h1
  linarith [ge_of_tendsto' hnorm_lim hnorm_ge]

/-- For `1 < p < ∞`, the canonical continuous linear embedding
`lpToWeakLpCLM p hp : lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] WeakLpSeq p` is strictly singular. -/
theorem isStrictlySingular_lpToWeakLpCLM {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞) :
    (lpToWeakLpCLM p hp).IsStrictlySingular := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hp_inv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
  rw [(lpToWeakLpCLM p hp).isStrictlySingular_iff]
  rintro X _hX_closed hX_inf ⟨c, hc_pos, hbd⟩
  let δ : ℝ := (1 : ℝ) / 2
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  let T := buildGlidingHumpTower hp X hX_inf hδ0 hδ1
  let C : ℝ := (p.toReal / (p.toReal - 1)) * ((2 : ℝ) ^ (1 + 1 / p.toReal) + δ)
  have hC_nn : 0 ≤ C := by
    have hp_gt : 1 < p.toReal :=
      ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr Fact.out
    have h1 : 0 ≤ p.toReal / (p.toReal - 1) := div_nonneg hp_pos.le (by linarith)
    have h2 : 0 ≤ (2 : ℝ) ^ (1 + 1 / p.toReal) + δ := by positivity
    exact mul_nonneg h1 h2
  let R : ℝ := (C / c + δ) / (1 - δ)
  obtain ⟨N', hN'⟩ := exists_nat_ge ((max 1 R + 1) ^ p.toReal)
  have hN'_le : max 1 R + 1 ≤ (N' : ℝ) ^ (1 / p.toReal) := by
    have hr := Real.rpow_le_rpow (by positivity) hN' (one_div_nonneg.mpr hp_pos.le)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
  let z : lp (fun _ : ℕ ↦ ℝ) p := ∑ k ∈ Finset.range N', T.u k
  have hz_mem : z ∈ X := Submodule.sum_mem X fun k _ ↦ (mem_tailSubspace_iff.mp (T.u_mem k)).1
  have hz_lower : (1 - δ) * (N' : ℝ) ^ (1 / p.toReal) - δ ≤ ‖z‖ :=
    norm_lp_sum_u_ge hp hδ0 hδ1 T N'
  have hz_upper : ‖lpToWeakLpCLM p hp z‖ ≤ C :=
    norm_weakLp_sum_u_le hp hδ0 T N'
  have hbd_z : c * ‖z‖ ≤ ‖lpToWeakLpCLM p hp z‖ := hbd ⟨z, hz_mem⟩
  have h1mδ : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ1
  have hstrict : C / c < (1 - δ) * (N' : ℝ) ^ (1 / p.toReal) - δ := by
    have hmul : C / c + δ < (1 - δ) * (N' : ℝ) ^ (1 / p.toReal) := by
      calc C / c + δ = (1 - δ) * R := by dsimp [R]; field_simp
        _ ≤ (1 - δ) * max 1 R := mul_le_mul_of_nonneg_left (le_max_right 1 R) h1mδ.le
        _ < (1 - δ) * (max 1 R + 1) := mul_lt_mul_of_pos_left (lt_add_one _) h1mδ
        _ ≤ (1 - δ) * (N' : ℝ) ^ (1 / p.toReal) :=
            mul_le_mul_of_nonneg_left hN'_le h1mδ.le
    linarith
  have h_gt : C < c * ‖z‖ := (div_lt_iff₀' hc_pos).mp (hstrict.trans_le hz_lower)
  linarith

/-- Concrete `p = 2` witness: the inclusion `ℓ_2 →L[ℝ] ℓ_{2,∞}` is strictly singular and
non-compact. -/
theorem isStrictlySingular_and_not_compact_lpToWeakLpCLM_two :
    (lpToWeakLpCLM 2 ENNReal.ofNat_ne_top).IsStrictlySingular ∧
      ¬ IsCompactOperator (lpToWeakLpCLM 2 ENNReal.ofNat_ne_top) :=
  ⟨isStrictlySingular_lpToWeakLpCLM ENNReal.ofNat_ne_top,
    not_isCompactOperator_lpToWeakLpCLM ENNReal.ofNat_ne_top⟩

/-! ### 3. Equivalent Characterizations and Endpoint Check -/

/-- Non-isomorphism formulation: for `1 < p < ∞`, no closed infinite-dimensional subspace
`Z ≤ ℓ_p` is continuous-linearly isomorphic via `lpToWeakLpCLM p hp` to its range in `ℓ_{p,∞}`. -/
theorem not_exists_closed_linearEquiv_lpToWeakLp {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞) :
    ¬ ∃ Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p), IsClosed (Z : Set (lp (fun _ : ℕ ↦ ℝ) p)) ∧
        ¬ Module.Finite ℝ Z ∧
        ∃ e : Z ≃L[ℝ] LinearMap.range
            ((lpToWeakLpCLM p hp).comp Z.subtypeL : Z →ₗ[ℝ] WeakLpSeq p),
          ∀ z : Z, (e z : WeakLpSeq p) = lpToWeakLpCLM p hp z :=
  (isStrictlySingular_iff_no_closed_linearEquiv (lpToWeakLpCLM p hp)).mp
    (isStrictlySingular_lpToWeakLpCLM hp)

/-- Unit-sphere infimum formulation: on every infinite-dimensional subspace `Z ≤ ℓ_p`
(`1 < p < ∞`), `sInf {‖lpToWeakLpCLM p hp x‖ | x ∈ Z, ‖x‖ = 1} = 0`. -/
theorem sInf_unit_weakLp_eq_zero_of_not_finite {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞)
    (Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (hZ : ¬ Module.Finite ℝ Z) :
    {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖lpToWeakLpCLM p hp x‖}.Nonempty ∧
      BddBelow {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖lpToWeakLpCLM p hp x‖} ∧
      sInf {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖lpToWeakLpCLM p hp x‖} = 0 :=
  (isStrictlySingular_iff_sInf_unit_eq_zero (lpToWeakLpCLM p hp)).mp
    (isStrictlySingular_lpToWeakLpCLM hp) Z hZ

/-- Quasi-norm unit-sphere infimum formulation: on every infinite-dimensional subspace `Z ≤ ℓ_p`
(`1 < p < ∞`), `sInf {weakLpSeqQuasiNorm p x | x ∈ Z, ‖x‖ = 1} = 0`. -/
theorem sInf_unit_weakLpQuasiNorm_eq_zero_of_not_finite {p : ℝ≥0∞} [Fact (1 < p)] (hp : p ≠ ∞)
    (Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) (hZ : ¬ Module.Finite ℝ Z) :
    {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = weakLpSeqQuasiNorm p x}.Nonempty ∧
      BddBelow {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = weakLpSeqQuasiNorm p x} ∧
      sInf {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = weakLpSeqQuasiNorm p x} = 0 := by
  obtain ⟨hne_n, _, hinf_n⟩ := sInf_unit_weakLp_eq_zero_of_not_finite hp Z hZ
  obtain ⟨r₀, x₀, hx₀Z, hx₀1, _⟩ := hne_n
  have hne_q : {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = weakLpSeqQuasiNorm p x}.Nonempty :=
    ⟨weakLpSeqQuasiNorm p x₀, x₀, hx₀Z, hx₀1, rfl⟩
  have hbdd_q : BddBelow {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = weakLpSeqQuasiNorm p x} :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; rw [weakLpSeqQuasiNorm_def]; exact ENNReal.toReal_nonneg⟩
  refine ⟨hne_q, hbdd_q, le_antisymm ?_ (le_csInf hne_q fun _ ⟨_, _, _, hr⟩ ↦ by
    rw [hr, weakLpSeqQuasiNorm_def]; exact ENNReal.toReal_nonneg)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hbdd_n : BddBelow {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖lpToWeakLpCLM p hp x‖} :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨_, ⟨x, hxZ, hx1, rfl⟩, hx_lt⟩ :=
    (csInf_lt_iff hbdd_n ⟨_, x₀, hx₀Z, hx₀1, rfl⟩).mp (hinf_n ▸ hε)
  have hle_n : weakLpSeqQuasiNorm p x ≤ ‖lpToWeakLpCLM p hp x‖ :=
    weakLpSeqQuasiNorm_le_norm (lpToWeakLpCLM p hp x)
  exact (csInf_le hbdd_q ⟨x, hxZ, hx1, rfl⟩).trans (hle_n.trans hx_lt.le)

/-- Endpoint check at `p = ∞`: `weakLpSeqENorm ∞ u = eLpNorm u ∞ Measure.count`, so
`ℓ_{∞,∞}` coincides with `ℓ_∞` rather than having a strictly singular inclusion. -/
theorem weakLpSeq_top_eq_lp_top (u : ℕ → ℝ) :
    weakLpSeqENorm ∞ u = MeasureTheory.eLpNorm u ∞ Measure.count := by
  rw [weakLpSeqENorm_eq_eLorentzNorm,
    MeasureTheory.eLorentzNorm_same_eq_eLpNorm Measurable.of_discrete.aestronglyMeasurable]

end
end Papers.arxiv_2203_07299
