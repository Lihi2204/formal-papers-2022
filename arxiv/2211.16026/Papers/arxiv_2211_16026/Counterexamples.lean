module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibel Ersan,
"A variation of continuity in $n$-normed spaces", arXiv:2211.16026 (v1),
https://arxiv.org/abs/2211.16026. Original paper copyright (c) 2022 Sibel Ersan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Normed.NNormedSpace.InnerProduct
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2211_16026.Defs
import PaperLib.Analysis.Normed.NNormedSpace.Topology
import Mathlib.Topology.UniformSpace.CompactConvergence
import Papers.arxiv_2211_16026.QuasiCauchy
import Papers.arxiv_2211_16026.WardContinuity

/-!
# Concrete Planar and Hilbert-Space Counterexamples, Sharpness, and Non-Vacuity

Concrete planar (`EuclideanSpace ℝ (Fin 2)`) and Hilbert-space (`lp (fun _ : ℕ ↦ ℝ) 2`)
strictness, `s = 0` sharpness, compact-open / pointwise non-closedness, Theorem 2.6 strictness,
`IsImageAuxSWardContinuousOn` counterexamples, and non-vacuity results for Section 2 of Sibel
Ersan, *A variation of continuity in $n$-normed spaces*, `arXiv:2211.16026v1`.
-/

public section

namespace Papers.arxiv_2211_16026

open scoped BigOperators Topology Uniformity UniformConvergence
open PaperLib
open NNorm NNormedSpace

/-! ### Planar helpers -/

private noncomputable def planarAxis (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
private lemma norm_planarAxis (t : ℝ) : ‖planarAxis t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, planarAxis, Real.sqrt_sq_eq_abs]
private lemma norm_toLp_two_le (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ ≤ |a| + |b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
private lemma tendsto_planarAxis_zero {u : ℕ → ℝ} (hu : Filter.Tendsto u Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ planarAxis (u k)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  exact fun ε hε ↦ (hu ε hε).imp fun N hN k hk ↦ by
    simpa [dist_zero_right, norm_planarAxis, Real.dist_0_eq_abs] using hN k hk
private lemma isImageAuxSWardContinuousOn_of_snd_eq_zero {s : ℕ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hg : ∀ y, g y 1 = 0) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsImageAuxSWardContinuousOn 2 s g A := by
  intro _; rw [isImageAuxSWardContinuousOn_def]; intro x _ _ μ
  rw [show (fun k ↦ nnorm (n := 2) (nnormCons (fwdDiff s (g ∘ x) k) (fun i ↦ g (μ i)))) =
      fun _ ↦ 0 from funext fun k ↦ by
    change InnerProductSpace.gramNNorm (le_refl 2) (EuclideanSpace ℝ (Fin 2))
      (nnormCons (fwdDiff s (g ∘ x) k) (fun i ↦ g (μ i))) = 0
    rw [InnerProductSpace.gramNNorm_nnormCons_euclidean_two]; simp [hg]]
  exact tendsto_const_nhds
private noncomputable def planarSqrtSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  planarAxis √(k : ℝ)

private lemma tendsto_sqrt_add_sub_sqrt (s : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ √((k + s : ℕ) : ℝ) - √(k : ℝ)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ((s : ℝ) / ε)
  have hNp : 0 < N := by
    by_contra! h0; have : (N : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) s) hε.le]
  refine ⟨N * N, fun k hk ↦ ?_⟩
  have hsp : 0 < √(k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le (Nat.mul_pos hNp hNp) hk)
  have hNs : (N : ℝ) ≤ √(k : ℝ) :=
    (Real.sqrt_sq (Nat.cast_nonneg N)).symm ▸ Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast hk)
  have hprod : (√((k + s : ℕ) : ℝ) - √(k : ℝ)) * (√((k + s : ℕ) : ℝ) + √(k : ℝ)) = (s : ℝ) := by
    have h1 := Real.mul_self_sqrt (Nat.cast_nonneg (k + s))
    have h2 := Real.mul_self_sqrt (Nat.cast_nonneg k); push_cast at h1 ⊢; nlinarith
  have hbd : √((k + s : ℕ) : ℝ) - √(k : ℝ) ≤ (s : ℝ) / √(k : ℝ) :=
    (le_div_iff₀ hsp).mpr (by nlinarith [Real.sqrt_nonneg ((k + s : ℕ) : ℝ)])
  have h1 : (s : ℝ) < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
  have hlt : (s : ℝ) / √(k : ℝ) < ε := (div_lt_iff₀ hsp).mpr (by nlinarith)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt
    (by exact_mod_cast Nat.le_add_right k s)))]; exact hbd.trans_lt hlt

private lemma isSQuasiCauchy_planarSqrtSeq (s : ℕ) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsSQuasiCauchy 2 s planarSqrtSeq := by
  intro _; rw [isSQuasiCauchy_iff_tendsto_fwdDiff, show fwdDiff s planarSqrtSeq =
      fun k ↦ planarAxis (√((k + s : ℕ) : ℝ) - √(k : ℝ)) by
    ext k i; fin_cases i <;> simp [planarSqrtSeq, planarAxis]]
  exact tendsto_planarAxis_zero (tendsto_sqrt_add_sub_sqrt s)

/-! ### Continuous non-ward-continuous planar square map and truncated approximants -/

/-- The continuous planar map `(x₀, x₁) ↦ (x₀², x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarSqMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 2, x 1]
/-- Definitional unfolding of `planarSqMap`. -/
theorem planarSqMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarSqMap x = WithLp.toLp 2 ![x 0 ^ 2, x 1] := by rfl
@[simp, grind =] theorem planarSqMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarSqMap x 0 = x 0 ^ 2 := by rfl
@[simp, grind =] theorem planarSqMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarSqMap x 1 = x 1 := by rfl

/-- Continuity of `planarSqMap` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_planarSqMap : Continuous planarSqMap := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [exact (PiLp.continuous_apply 2 _ 0).pow 2; exact PiLp.continuous_apply 2 _ 1]

private lemma fwdDiff_planarSqMap_comp_sqrtSeq (s k : ℕ) :
    fwdDiff s (planarSqMap ∘ planarSqrtSeq) k = planarAxis (s : ℝ) := by
  ext i; fin_cases i
  · change (√((k + s : ℕ) : ℝ)) ^ 2 - (√(k : ℝ)) ^ 2 = (s : ℝ)
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  · simp [planarSqrtSeq, planarAxis]

/-- Strictness of `IsSWardContinuousOn.continuousOn`: for every `0 < s`, `planarSqMap` is
continuous yet not `s`-ward continuous on `Set.univ`. -/
theorem not_isSWardContinuousOn_planarSqMap {s : ℕ} (hs : 0 < s) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    ¬ IsSWardContinuousOn 2 s planarSqMap Set.univ := by
  intro _ hf; rw [isSWardContinuousOn_def] at hf
  have hlim := (isSQuasiCauchy_def s _).mp
    (hf planarSqrtSeq (fun _ ↦ Set.mem_univ _) (isSQuasiCauchy_planarSqrtSeq s))
    (fun _ ↦ WithLp.toLp 2 ![0, 1])
  rw [show (fun k ↦ nnorm (n := 2) (nnormCons (fwdDiff s (planarSqMap ∘ planarSqrtSeq) k)
      (fun _ ↦ WithLp.toLp 2 ![0, 1]))) = fun _ ↦ (s : ℝ) from funext fun k ↦ by
    change InnerProductSpace.gramNNorm (le_refl 2) (EuclideanSpace ℝ (Fin 2))
      (nnormCons (fwdDiff s (planarSqMap ∘ planarSqrtSeq) k)
        (fun _ ↦ WithLp.toLp 2 ![0, 1])) = (s : ℝ)
    rw [fwdDiff_planarSqMap_comp_sqrtSeq, InnerProductSpace.gramNNorm_nnormCons_euclidean_two]
    simp [planarAxis, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)]] at hlim
  exact (Nat.cast_ne_zero.mpr hs.ne') (tendsto_nhds_unique (tendsto_const_nhds (x := (s : ℝ))) hlim)

/-- Truncated planar square map `(x₀, x₁) ↦ ((max (-m) (min m x₀))², x₁)`. -/
noncomputable def planarTruncSqMap (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(max (-(m : ℝ)) (min (m : ℝ) (x 0))) ^ 2, x 1]
/-- Definitional unfolding of `planarTruncSqMap`. -/
theorem planarTruncSqMap_def (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarTruncSqMap m x =
      WithLp.toLp 2 ![(max (-(m : ℝ)) (min (m : ℝ) (x 0))) ^ 2, x 1] := by rfl

/-- Each truncated map `planarTruncSqMap m` is globally uniformly continuous. -/
theorem uniformContinuous_planarTruncSqMap (m : ℕ) : UniformContinuous (planarTruncSqMap m) := by
  let cl : ℝ → ℝ := fun t ↦ max (-(m : ℝ)) (min (m : ℝ) t)
  have hcl_abs : ∀ t : ℝ, |cl t| ≤ (m : ℝ) := fun t ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      (min_le_left _ _)⟩
  have hcl_lip : LipschitzWith 1 cl := (LipschitzWith.id.const_min (m : ℝ)).const_max (-(m : ℝ))
  rw [Metric.uniformContinuous_iff]; intro ε hε
  let L : ℝ := 2 * (m : ℝ) + 2; have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun x y hxy ↦ ?_⟩; rw [dist_eq_norm] at hxy ⊢
  have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) 0
  have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) 1
  have hsq : |cl (x 0) ^ 2 - cl (y 0) ^ 2| ≤ 2 * (m : ℝ) * ‖x - y‖ := by
    rw [show cl (x 0) ^ 2 - cl (y 0) ^ 2 = (cl (x 0) + cl (y 0)) * (cl (x 0) - cl (y 0)) by ring,
      abs_mul]
    exact (mul_le_mul (by linarith [abs_add_le (cl (x 0)) (cl (y 0)), hcl_abs (x 0), hcl_abs (y 0)])
      (by simpa [Real.dist_eq] using hcl_lip.dist_le_mul (x 0) (y 0)) (abs_nonneg _)
      (by positivity)).trans (mul_le_mul_of_nonneg_left hc0 (by positivity))
  have hnorm_le : ‖planarTruncSqMap m x - planarTruncSqMap m y‖ ≤
      |cl (x 0) ^ 2 - cl (y 0) ^ 2| + |x 1 - y 1| :=
    (show planarTruncSqMap m x - planarTruncSqMap m y =
        WithLp.toLp 2 ![cl (x 0) ^ 2 - cl (y 0) ^ 2, x 1 - y 1] by ext i; fin_cases i <;> rfl) ▸
      norm_toLp_two_le _ _
  calc ‖planarTruncSqMap m x - planarTruncSqMap m y‖
    _ ≤ L * ‖x - y‖ := by dsimp [L]; nlinarith [norm_nonneg (x - y)]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hxy hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Every truncated map `planarTruncSqMap m` is `s`-ward continuous on `Set.univ`. -/
theorem isSWardContinuousOn_planarTruncSqMap (s m : ℕ) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsSWardContinuousOn 2 s (planarTruncSqMap m) Set.univ := by
  intro _; exact UniformContinuousOn.isSWardContinuousOn s
    (uniformContinuous_planarTruncSqMap m).uniformContinuousOn

/-- On every compact subset `K`, `planarTruncSqMap m` converges uniformly to `planarSqMap`. -/
theorem tendstoUniformlyOn_planarTruncSqMap_of_isCompact
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    TendstoUniformlyOn planarTruncSqMap planarSqMap Filter.atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le; obtain ⟨M, hM⟩ := exists_nat_ge R
  rw [Metric.tendstoUniformlyOn_iff]
  refine fun ε hε ↦ Filter.eventually_atTop.mpr ⟨M, fun m hm x hx ↦ ?_⟩
  have hx0 : |x 0| ≤ m := by
    have h1 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
    have h2 : (M : ℝ) ≤ m := by exact_mod_cast hm
    linarith [hR x hx]
  have hcl : max (-(m : ℝ)) (min (m : ℝ) (x 0)) = x 0 := by
    rw [abs_le] at hx0; rw [min_eq_right hx0.2, max_eq_right hx0.1]
  simpa [show planarTruncSqMap m x = planarSqMap x by
    ext i; fin_cases i <;> simp [planarTruncSqMap, planarSqMap, hcl]] using hε

/-- Pointwise convergence of `planarTruncSqMap m` to `planarSqMap` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_pointwise_planarTruncSqMap (x : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun m ↦ planarTruncSqMap m x) Filter.atTop (𝓝 (planarSqMap x)) :=
  (tendstoUniformlyOn_planarTruncSqMap_of_isCompact isCompact_singleton).tendsto_at
    (Set.mem_singleton x)

/-! ### Step `s = 0` sharpness and non-closedness in compact-open / pointwise topologies -/

/-- Rank-one discontinuous indicator map `(x₀, x₁) ↦ (if x₀ = 0 then 1 else 0, 0)`. -/
noncomputable def planarOriginSpike (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if x 0 = 0 then (1 : ℝ) else 0, 0]
private lemma not_continuousOn_planarOriginSpike : ¬ ContinuousOn planarOriginSpike Set.univ := by
  intro hcont; let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ planarAxis (1 / ((k : ℝ) + 1))
  have hfu : Filter.Tendsto (planarOriginSpike ∘ u) Filter.atTop (𝓝 (planarOriginSpike 0)) :=
    ((continuousOn_univ.mp hcont).continuousAt.tendsto).comp
      (tendsto_planarAxis_zero tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [show planarOriginSpike ∘ u = fun _ ↦ 0 from funext fun k ↦ by
    ext i; have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    fin_cases i <;> simp [planarOriginSpike, u, planarAxis, hne]] at hfu
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (tendsto_nhds_unique tendsto_const_nhds hfu)
  norm_num [planarOriginSpike] at hc
/-- Sharpness of `0 < s` in Theorem 2.3: `planarOriginSpike` is `0`-ward continuous on `Set.univ`
yet discontinuous on `Set.univ`. -/
theorem not_continuousOn_of_zero_step :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsSWardContinuousOn 2 0 planarOriginSpike Set.univ ∧
      ¬ ContinuousOn planarOriginSpike Set.univ := by
  intro _; exact ⟨isSWardContinuousOn_zero_step _ _, not_continuousOn_planarOriginSpike⟩
/-- Sharpness of `0 < s` in Theorem 2.4: `planarSqMap` is `0`-ward continuous on `Set.univ` yet
not ward (`1`-ward) continuous on `Set.univ`. -/
theorem not_isWardContinuousOn_of_zero_step :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsSWardContinuousOn 2 0 planarSqMap Set.univ ∧
      ¬ IsWardContinuousOn 2 planarSqMap Set.univ := by
  intro _; exact ⟨isSWardContinuousOn_zero_step _ _, not_isSWardContinuousOn_planarSqMap one_pos⟩
/-- For every `0 < s`, the set of `s`-ward continuous maps on `Set.univ` is not closed in
`C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2))` with the compact-open topology. -/
theorem not_isClosed_sWardContinuousOn_compactOpen {s : ℕ} (hs : 0 < s) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    ¬ IsClosed {f : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) |
      IsSWardContinuousOn 2 s f Set.univ} := by
  intro _ hclosed
  let F : ℕ → C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) :=
    fun m ↦ ⟨planarTruncSqMap m, (uniformContinuous_planarTruncSqMap m).continuous⟩
  have hF_lim : Filter.Tendsto F Filter.atTop (𝓝 ⟨planarSqMap, continuous_planarSqMap⟩) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ hK ↦
      tendstoUniformlyOn_planarTruncSqMap_of_isCompact hK
  exact not_isSWardContinuousOn_planarSqMap hs (hclosed.mem_of_tendsto hF_lim
    (Filter.Eventually.of_forall fun m ↦ isSWardContinuousOn_planarTruncSqMap s m))
/-- For every `0 < s`, the set of `s`-ward continuous maps on `Set.univ` is not closed in the
pointwise (`Pi.topologicalSpace`) topology. -/
theorem not_isClosed_sWardContinuousOn_pi {s : ℕ} (hs : 0 < s) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    ¬ IsClosed {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) |
      IsSWardContinuousOn 2 s f Set.univ} := by
  intro _ hclosed
  exact not_isSWardContinuousOn_planarSqMap hs (hclosed.mem_of_tendsto
    (tendsto_pi_nhds.mpr tendsto_pointwise_planarTruncSqMap)
    (Filter.Eventually.of_forall fun m ↦ isSWardContinuousOn_planarTruncSqMap s m))

/-! ### Strictness of Theorem 2.6: `s`-ward continuous on `A` yet not uniformly continuous -/

/-- Planar set of shrinking harmonic pairs `{ (k, 0), (k + (k + 2)⁻¹, 0) : k ∈ ℕ }`. -/
def planarHarmonicPairSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 = 0 ∧ ∃ k : ℕ, x 0 = (k : ℝ) ∨ x 0 = (k : ℝ) + ((k : ℝ) + 2)⁻¹}

/-- Indicator step map on `planarHarmonicPairSet` separating `k` from `k + (k + 2)⁻¹`. -/
noncomputable def planarPairStepMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical exact WithLp.toLp 2 ![if ∃ k : ℕ, x 0 = (k : ℝ) + ((k : ℝ) + 2)⁻¹ then 1 else 0, 0]

private lemma harmonicPair_bounds {t : ℝ} {k : ℕ}
    (hk : t = (k : ℝ) ∨ t = (k : ℝ) + ((k : ℝ) + 2)⁻¹) : (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 / 2 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hinv_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 :=
    (inv_eq_one_div ((k : ℝ) + 2)).symm ▸ one_div_le_one_div_of_le (by positivity) hk2
  rcases hk with h | h <;> constructor <;> linarith

private lemma harmonicPair_eq_of_lt_half {k j : ℕ} {t s : ℝ} (hdist : |s - t| < 1 / 2)
    (hk : t = (k : ℝ) ∨ t = (k : ℝ) + ((k : ℝ) + 2)⁻¹)
    (hj : s = (j : ℝ) ∨ s = (j : ℝ) + ((j : ℝ) + 2)⁻¹) : k = j := by
  have h1 := harmonicPair_bounds hk; have h2 := harmonicPair_bounds hj
  by_contra hne; rw [abs_lt] at hdist; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    linarith [h1.2, h2.1]
  · have hgt' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
    linarith [h1.1, h2.2]

/-- `planarPairStepMap` is `s`-ward continuous on `planarHarmonicPairSet` for every step `s`. -/
theorem isSWardContinuousOn_planarPairStepMap (s : ℕ) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsSWardContinuousOn 2 s planarPairStepMap planarHarmonicPairSet := by
  intro _; rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact isSWardContinuousOn_zero_step planarPairStepMap planarHarmonicPairSet
  rw [isSWardContinuousOn_iff_tendsto_fwdDiff]; intro x hx hqc; rw [Metric.tendsto_atTop] at hqc
  obtain ⟨N₀, hN₀⟩ := hqc (1 / 2) (by norm_num)
  have hres : ∀ r : Fin s, ∃ M : ℕ, ∀ q ≥ M,
      fwdDiff s (planarPairStepMap ∘ x) ((q + N₀) * s + r.val) = 0 := fun r ↦ by
    rcases hx (N₀ * s + r.val) with ⟨_, k, hk⟩
    have hpair : ∀ q : ℕ, x ((q + N₀) * s + r.val) 0 = (k : ℝ) ∨
        x ((q + N₀) * s + r.val) 0 = (k : ℝ) + ((k : ℝ) + 2)⁻¹ := fun q ↦ by
      induction q with
      | zero => simpa using hk
      | succ q ih =>
        have hc0 : |x ((q + N₀) * s + r.val + s) 0 - x ((q + N₀) * s + r.val) 0| < 1 / 2 :=
          lt_of_le_of_lt (by simpa using
            PiLp.norm_apply_le (x ((q + N₀) * s + r.val + s) - x ((q + N₀) * s + r.val)) 0)
            (by simpa [fwdDiff_apply, dist_zero_right] using
              hN₀ _ (by nlinarith [Nat.le_mul_of_pos_right N₀ hs]))
        rcases hx ((q + N₀) * s + r.val + s) with ⟨_, k', hk'⟩
        rw [show (q + 1 + N₀) * s + r.val = ((q + N₀) * s + r.val) + s by ring]
        exact (harmonicPair_eq_of_lt_half hc0 ih hk') ▸ hk'
    obtain ⟨M, hM⟩ := hqc (((k : ℝ) + 2)⁻¹) (by positivity); refine ⟨M, fun q hq ↦ ?_⟩
    have hc0 : |x ((q + N₀) * s + r.val + s) 0 - x ((q + N₀) * s + r.val) 0| < ((k : ℝ) + 2)⁻¹ :=
      lt_of_le_of_lt (by simpa using
        PiLp.norm_apply_le (x ((q + N₀) * s + r.val + s) - x ((q + N₀) * s + r.val)) 0)
        (by simpa [fwdDiff_apply, dist_zero_right] using hM _ (le_trans
          (le_trans hq (Nat.le_add_right q N₀)) (le_trans (Nat.le_mul_of_pos_right _ hs)
            (Nat.le_add_right _ _))))
    have h2 := hpair (q + 1)
    rw [show (q + 1 + N₀) * s + r.val = (q + N₀) * s + r.val + s by ring] at h2
    have heq0 : x ((q + N₀) * s + r.val + s) 0 = x ((q + N₀) * s + r.val) 0 := by
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      rcases hpair q with ha | ha <;> rcases h2 with hb | hb
      · rw [ha, hb]
      · exfalso; rw [ha, hb] at hc0; simp [abs_of_pos hk_pos] at hc0
      · exfalso; rw [ha, hb] at hc0; simp [abs_of_pos hk_pos] at hc0
      · rw [ha, hb]
    have hfeq : planarPairStepMap (x ((q + N₀) * s + r.val + s)) =
        planarPairStepMap (x ((q + N₀) * s + r.val)) := by
      classical rw [planarPairStepMap, planarPairStepMap, heq0]
    rw [fwdDiff_apply, Function.comp_apply, Function.comp_apply, hfeq, sub_self]
  choose M hM using hres; refine tendsto_nhds_of_eventually_eq
    (Filter.eventually_atTop.mpr ⟨(Finset.univ.sup M + N₀) * s, fun m hm ↦ ?_⟩)
  let r : Fin s := ⟨m % s, Nat.mod_lt m hs⟩
  have hdiv : Finset.univ.sup M + N₀ ≤ m / s := (Nat.le_div_iff_mul_le hs).mpr hm
  have hMr : M r ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ r)
  rw [← show (m / s - N₀ + N₀) * s + r.val = m by
    rw [Nat.sub_add_cancel (le_trans (Nat.le_add_left N₀ (Finset.univ.sup M)) hdiv)]
    simpa [r, Nat.mul_comm] using Nat.div_add_mod m s]
  exact hM r (m / s - N₀) (by omega)

/-- `planarPairStepMap` is not uniformly continuous on `planarHarmonicPairSet`. -/
theorem not_uniformContinuousOn_planarPairStepMap :
    ¬ UniformContinuousOn planarPairStepMap planarHarmonicPairSet := by
  classical rw [Metric.uniformContinuousOn_iff]; intro huc
  obtain ⟨δ, hδ, h⟩ := huc (1 / 2) (by norm_num); obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  let u := planarAxis (k : ℝ); let v := planarAxis ((k : ℝ) + ((k : ℝ) + 2)⁻¹)
  have hdist_uv : dist u v < δ := by
    rw [dist_eq_norm, show u - v = planarAxis (-((k : ℝ) + 2)⁻¹) by
      ext i; fin_cases i <;> simp [u, v, planarAxis],
      norm_planarAxis, abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_lt_of_inv_lt₀ hδ (by rw [← one_div]; linarith)
  have hfu : planarPairStepMap u = 0 := by
    have hne : ¬ ∃ j : ℕ, u 0 = (j : ℝ) + ((j : ℝ) + 2)⁻¹ := by
      rintro ⟨j, hj⟩
      have heq := harmonicPair_eq_of_lt_half (k := k) (j := j) (t := u 0) (s := u 0)
        (by norm_num) (Or.inl rfl) (Or.inr hj)
      subst heq; simp [u, planarAxis] at hj
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    ext i; fin_cases i <;> simp [planarPairStepMap, hne]
  have hfv : planarPairStepMap v = planarAxis 1 := by
    have hex : ∃ j : ℕ, v 0 = (j : ℝ) + ((j : ℝ) + 2)⁻¹ := ⟨k, rfl⟩
    ext i; fin_cases i <;> simp [planarPairStepMap, planarAxis, hex]
  have hdist_f : dist (planarPairStepMap u) (planarPairStepMap v) = 1 := by
    rw [hfu, hfv, dist_zero_left, norm_planarAxis, abs_one]
  linarith [h u ⟨rfl, k, Or.inl rfl⟩ v ⟨rfl, k, Or.inr rfl⟩ hdist_uv]

/-! ### Concrete planar counterexamples for `IsImageAuxSWardContinuousOn` -/

/-- `planarOriginSpike` satisfies `IsImageAuxSWardContinuousOn` on `Set.univ` for every step `s`,
yet is discontinuous on `Set.univ`. -/
theorem isImageAuxSWardContinuousOn_planarOriginSpike_not_continuousOn (s : ℕ) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsImageAuxSWardContinuousOn 2 s planarOriginSpike Set.univ ∧
      ¬ ContinuousOn planarOriginSpike Set.univ := by
  intro _; exact ⟨isImageAuxSWardContinuousOn_of_snd_eq_zero fun _ ↦ rfl,
    not_continuousOn_planarOriginSpike⟩
/-- Horizontal quadratic map `(x₀, x₁) ↦ (x₀², 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarSqHoriz (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 2, 0]
/-- Vertical linear projection `(x₀, x₁) ↦ (0, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarVertProj (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, x 1]
private lemma not_imageAux_planarSqMap_of_axis_subset
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : {x | x 1 = 0} ⊆ A) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    ¬ IsImageAuxSWardContinuousOn 2 1 planarSqMap A := by
  intro _ hmap; rw [isImageAuxSWardContinuousOn_def] at hmap
  have hlim := hmap planarSqrtSeq (fun k ↦ hA rfl) (isSQuasiCauchy_planarSqrtSeq 1)
    (fun _ ↦ WithLp.toLp 2 ![0, 1])
  rw [show (fun k ↦ nnorm (n := 2) (nnormCons (fwdDiff 1 (planarSqMap ∘ planarSqrtSeq) k)
      (fun _ ↦ planarSqMap (WithLp.toLp 2 ![0, 1])))) = fun _ ↦ (1 : ℝ) from funext fun k ↦ by
    have haux : planarSqMap (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i <;> simp [planarSqMap]
    change InnerProductSpace.gramNNorm (le_refl 2) (EuclideanSpace ℝ (Fin 2))
      (nnormCons (fwdDiff 1 (planarSqMap ∘ planarSqrtSeq) k)
        (fun _ ↦ planarSqMap (WithLp.toLp 2 ![0, 1]))) = 1
    rw [fwdDiff_planarSqMap_comp_sqrtSeq, haux, InnerProductSpace.gramNNorm_nnormCons_euclidean_two]
    norm_num [planarAxis]] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)
/-- Failure of additive closure for `IsImageAuxSWardContinuousOn` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_add_closed_isImageAuxSWardContinuousOn :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsImageAuxSWardContinuousOn 2 1 planarSqHoriz Set.univ ∧
      IsImageAuxSWardContinuousOn 2 1 planarVertProj Set.univ ∧
      ¬ IsImageAuxSWardContinuousOn 2 1 (planarSqHoriz + planarVertProj) Set.univ := by
  intro _
  have h2_uc : UniformContinuous planarVertProj := by
    rw [Metric.uniformContinuous_iff]; refine fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    rw [show ‖planarVertProj x - planarVertProj y‖ = |x 1 - y 1| by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, planarVertProj, Real.sqrt_sq_eq_abs]]
    exact (by simpa using PiLp.norm_apply_le (x - y) 1 : |x 1 - y 1| ≤ ‖x - y‖).trans_lt hxy
  refine ⟨isImageAuxSWardContinuousOn_of_snd_eq_zero fun _ ↦ rfl,
    (UniformContinuousOn.isSWardContinuousOn 1
      h2_uc.uniformContinuousOn).isImageAuxSWardContinuousOn, fun hsum ↦ ?_⟩
  rw [show planarSqHoriz + planarVertProj = planarSqMap by
    ext x i; fin_cases i <;> simp [planarSqHoriz, planarVertProj, planarSqMap]] at hsum
  exact not_imageAux_planarSqMap_of_axis_subset (Set.subset_univ _) hsum
/-- Compact horizontal unit segment `[0, 1] × {0}` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarUnitSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0}
/-- Compactness of `planarUnitSegment` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_planarUnitSegment : IsCompact planarUnitSegment := by
  rw [show planarUnitSegment = planarAxis '' Set.Icc 0 1 by
    ext x; refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨x 0, hx0, ?_⟩, fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨ht, rfl⟩⟩
    ext i; fin_cases i <;> simp [planarAxis, hx1]]
  exact isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_id; exact continuous_const]))
/-- `planarUnitSegment` is `s`-ward compact for every step `s : ℕ`. -/
theorem isSWardCompact_planarUnitSegment (s : ℕ) :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsSWardCompact 2 s planarUnitSegment := by
  intro _; rw [isSWardCompact_def]; intro x hx
  obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ := isCompact_planarUnitSegment.isSeqCompact hx
  exact ⟨φ, hφ_mono, tendsto_isSQuasiCauchy hφ_lim s⟩
/-- Unbounded horizontal spike `(x₀, x₁) ↦ (if 0 < x₀ then x₀⁻¹ else 0, 0)`. -/
noncomputable def planarInvSpike (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if 0 < x 0 then (x 0)⁻¹ else 0, 0]

/-- Failure of `s`-ward compactness and compactness preservation under
`IsImageAuxSWardContinuousOn` for `planarInvSpike` on `planarUnitSegment`. -/
theorem not_image_wardCompact_or_compact_planarInvSpike :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    IsCompact planarUnitSegment ∧ IsSWardCompact 2 1 planarUnitSegment ∧
      IsImageAuxSWardContinuousOn 2 1 planarInvSpike planarUnitSegment ∧
      ¬ IsSWardCompact 2 1 (planarInvSpike '' planarUnitSegment) ∧
      ¬ IsCompact (planarInvSpike '' planarUnitSegment) := by
  intro _; refine ⟨isCompact_planarUnitSegment, isSWardCompact_planarUnitSegment 1,
    isImageAuxSWardContinuousOn_of_snd_eq_zero fun _ ↦ rfl, fun hwc ↦ ?_, fun hcomp ↦ ?_⟩
  · rw [isSWardCompact_def] at hwc
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ planarAxis (((k : ℝ) + 1) ^ 2)
    obtain ⟨φ, hφ_mono, hφ_qc⟩ := hwc y fun k ↦ by
      let r : ℝ := (((k : ℝ) + 1) ^ 2)⁻¹
      have hr : 0 < r ∧ r ≤ 1 := ⟨inv_pos.mpr (by positivity),
        inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) k])⟩
      exact ⟨planarAxis r, ⟨⟨hr.1.le, hr.2⟩, rfl⟩,
        by ext i; fin_cases i <;> simp [planarInvSpike, y, planarAxis, hr.1, r]⟩
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp
      ((isSQuasiCauchy_iff_tendsto_fwdDiff (n := 2)).mp hφ_qc) 1 one_pos
    have hlt : ‖fwdDiff 1 (y ∘ φ) k₀‖ < 1 := by simpa [dist_zero_right] using hk₀ k₀ le_rfl
    have hc0 : |((φ (k₀ + 1) : ℝ) + 1) ^ 2 - ((φ k₀ : ℝ) + 1) ^ 2| ≤ ‖fwdDiff 1 (y ∘ φ) k₀‖ := by
      simpa [y, planarAxis] using PiLp.norm_apply_le (fwdDiff 1 (y ∘ φ) k₀) 0
    have hstep : (φ k₀ : ℝ) + 1 ≤ (φ (k₀ + 1) : ℝ) := by
      exact_mod_cast hφ_mono (Nat.lt_succ_self k₀)
    have hge3 : (3 : ℝ) ≤ ((φ (k₀ + 1) : ℝ) + 1) ^ 2 - ((φ k₀ : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (φ k₀)]
    linarith [hge3.trans (le_abs_self _)]
  · obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le; obtain ⟨k, hk⟩ := exists_nat_gt (max R 0)
    let r : ℝ := ((k : ℝ) + 1)⁻¹
    have hr : 0 < r ∧ r ≤ 1 := ⟨inv_pos.mpr (by positivity),
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    have hle := hR _ ⟨planarAxis r, ⟨⟨hr.1.le, hr.2⟩, rfl⟩, rfl⟩
    have hc0 : (k : ℝ) + 1 ≤ ‖planarInvSpike (planarAxis r)‖ := by
      simpa [planarInvSpike, planarAxis, hr.1, r, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
        using PiLp.norm_apply_le (planarInvSpike (planarAxis r)) 0
    linarith [(le_max_left R 0).trans_lt hk]

/-- Full-rank origin-shear map `(x₀, x₁) ↦ (if x₀ = 0 then 1 else 0, x₁)` agreeing with
`planarOriginSpike` on `planarUnitSegment`. -/
noncomputable def planarOriginShear (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if x 0 = 0 then (1 : ℝ) else 0, x 1]

/-- Failure of uniform-limit closure for `IsImageAuxSWardContinuousOn` on `planarUnitSegment`. -/
theorem not_uniformLimit_closed_isImageAuxSWardContinuousOn :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    (∀ t : ℕ, IsImageAuxSWardContinuousOn 2 1 ((fun _ : ℕ ↦ planarOriginSpike) t)
      planarUnitSegment) ∧
      TendstoUniformlyOn (fun _ : ℕ ↦ planarOriginSpike) planarOriginShear Filter.atTop
        planarUnitSegment ∧
      ¬ IsImageAuxSWardContinuousOn 2 1 planarOriginShear planarUnitSegment := by
  intro _; refine ⟨fun _ ↦ isImageAuxSWardContinuousOn_of_snd_eq_zero fun _ ↦ rfl,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Filter.Eventually.of_forall fun _ x hx ↦ ?_,
    fun hshear ↦ ?_⟩
  · simpa [show planarOriginSpike x = planarOriginShear x by
      ext i; fin_cases i <;> simp [planarOriginSpike, planarOriginShear, hx.2]] using hε
  · rw [isImageAuxSWardContinuousOn_def] at hshear
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k % 2 = 0 then 0 else planarAxis (1 / ((k : ℝ) + 1))
    have hx_mem : ∀ k, x k ∈ planarUnitSegment := fun k ↦ by
      dsimp only [x]; split_ifs
      · exact ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
      · exact ⟨⟨(one_div_pos.mpr (by positivity)).le,
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩, rfl⟩
    have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0) := by
      have hsub0 := tendsto_planarAxis_zero tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Metric.tendsto_atTop] at hsub0 ⊢; intro ε hε; obtain ⟨N, hN⟩ := hsub0 ε hε
      refine ⟨N, fun k hk ↦ ?_⟩; dsimp only [x]; split_ifs <;> [simpa using hε; exact hN k hk]
    let w11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hsub := (hshear x hx_mem (tendsto_isSQuasiCauchy hx_lim 1) (fun _ ↦ w11)).comp
      (StrictMono.tendsto_atTop (φ := fun m : ℕ ↦ 2 * m) fun _ _ hij ↦ by dsimp; omega)
    rw [show ((fun k ↦ nnorm (n := 2) (nnormCons (fwdDiff 1 (planarOriginShear ∘ x) k)
        (fun _ ↦ planarOriginShear w11))) ∘ fun m ↦ 2 * m) = fun _ ↦ (1 : ℝ) from
      funext fun m ↦ by
        have h2m : (2 * m) % 2 = 0 := by omega
        have hx0 : planarOriginShear (x (2 * m)) = planarAxis 1 := by
          ext i; fin_cases i <;> simp [x, h2m, planarOriginShear, planarAxis]
        have hxodd : x (2 * m + 1) = planarAxis (1 / (((2 * m + 1 : ℕ) : ℝ) + 1)) :=
          ite_eq_right (by omega : ¬ ((2 * m + 1) % 2 = 0))
        have hx1 : planarOriginShear (x (2 * m + 1)) = 0 := by
          have hc0 : planarAxis (1 / (((2 * m + 1 : ℕ) : ℝ) + 1)) 0 ≠ 0 :=
            (one_div_pos.mpr (by positivity)).ne'
          rw [hxodd]; ext i; fin_cases i <;> [exact ite_eq_right hc0; rfl]
        have haux : planarOriginShear w11 = WithLp.toLp 2 ![0, 1] := by
          ext i; fin_cases i <;> simp [planarOriginShear, w11]
        change InnerProductSpace.gramNNorm (le_refl 2) (EuclideanSpace ℝ (Fin 2))
          (nnormCons (fwdDiff 1 (planarOriginShear ∘ x) (2 * m))
            (fun _ ↦ planarOriginShear w11)) = 1
        rw [fwdDiff_def, Function.comp_apply, Function.comp_apply, hx1, hx0, haux,
          InnerProductSpace.gramNNorm_nnormCons_euclidean_two]; norm_num [planarAxis]] at hsub
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hsub)
/-- Continuous-on-`A` uniform-limit counterexample for literal Eq. (11): `planarSqHoriz` and
`planarSqMap` are globally continuous and agree on `{x | x 1 = 0}`, yet `planarSqHoriz` satisfies
`IsImageAuxSWardContinuousOn 2 1` on `{x | x 1 = 0}` while `planarSqMap` does not. -/
theorem not_continuous_uniformLimit_closed_isImageAuxSWardContinuousOn :
    let _ : NNormedSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.nnormedSpace (le_refl 2) (le_refl 2)
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    Continuous planarSqHoriz ∧ Continuous planarSqMap ∧
      (∀ t : ℕ, IsImageAuxSWardContinuousOn 2 1 ((fun _ : ℕ ↦ planarSqHoriz) t) A) ∧
      TendstoUniformlyOn (fun _ : ℕ ↦ planarSqHoriz) planarSqMap Filter.atTop A ∧
      ¬ IsImageAuxSWardContinuousOn 2 1 planarSqMap A := by
  intro _ A
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact (PiLp.continuous_apply 2 _ 0).pow 2; exact continuous_const]),
    continuous_planarSqMap, fun _ ↦ isImageAuxSWardContinuousOn_of_snd_eq_zero fun _ ↦ rfl,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Filter.Eventually.of_forall fun _ x hx ↦ ?_,
    not_imageAux_planarSqMap_of_axis_subset Set.Subset.rfl⟩
  have hx1 : x 1 = 0 := hx
  simpa [show planarSqHoriz x = planarSqMap x by
    ext i; fin_cases i <;> simp [planarSqHoriz, planarSqMap, hx1]] using hε
/-! ### Infinite-dimensional Hilbert benchmark on `ℓ²(ℕ, ℝ)` -/
/-- Joint intended-domain non-vacuity benchmark on the infinite-dimensional real Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2` equipped with its canonical Gram `3`-norm (`n = 3`) and step `s = 2`. -/
theorem lp_two_three_two_nonvacuity :
    let _ : NNormedSpace 3 (lp (fun _ : ℕ ↦ ℝ) 2) := lp.nnormedSpaceTwo (by omega)
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      FirstCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧ IsNBanachSpace 3 (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (A : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (f : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2),
        (∃ u ∈ A, ∃ v ∈ A, f u ≠ f v) ∧ UniformContinuousOn f A ∧
        IsSWardContinuousOn 3 2 f A ∧ IsSWardContinuousSub 3 2 (A.domRestrict f) ∧
        IsWardContinuousOn 3 f A ∧ ContinuousOn f A := by
  intro _
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let f : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun x ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • e0
  have hne : f 0 ≠ f e0 := fun h ↦ by
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h
    simp only [f, ← add_smul] at h0; norm_num [e0] at h0
  have huc : UniformContinuousOn f (Metric.closedBall 0 1) :=
    ((uniformContinuous_id.const_smul (1 / 2 : ℝ)).add uniformContinuous_const).uniformContinuousOn
  have hsw : IsSWardContinuousOn 3 2 f (Metric.closedBall 0 1) :=
    UniformContinuousOn.isSWardContinuousOn 2 huc
  refine ⟨fun _ ↦ ?_, inferInstance, inferInstance,
    (completeSpace_iff_isNBanachSpace (n := 3)).mp inferInstance, Metric.closedBall 0 1, f,
    ⟨0, Metric.mem_closedBall_self zero_le_one, e0, by simp [e0], hne⟩, huc, hsw,
    isSWardContinuousSub_restrict.mpr hsw, hsw.isWardContinuousOn (by omega),
    hsw.continuousOn (by omega)⟩
  obtain ⟨v, hv⟩ := InnerProductSpace.exists_linearIndependent_lp_two
    (Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1)
  simpa using hv.fintype_card_le_finrank

end Papers.arxiv_2211_16026
