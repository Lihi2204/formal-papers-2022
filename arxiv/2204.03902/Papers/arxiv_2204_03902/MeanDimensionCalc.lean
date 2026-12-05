module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjie Zhao, "Minimal subsystems of given
   mean dimension in Bernstein spaces", arXiv:2204.03902v1, https://arxiv.org/abs/2204.03902v1, DOI:
   https://doi.org/10.1007/s10884-022-10245-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03902.SkewShift
public import PaperLib.Dynamics.Amenable.GromovMeanDimension
import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# Exact Mean Dimension Calculation for the Toeplitz Skew-Shift

This module formalizes §3 Part 4 (`main.tex:781-874`) of Jianjie Zhao,
*Minimal subsystems of given mean dimension in Bernstein spaces* (`arXiv:2204.03902`), proving that
the Toeplitz skew-shift dynamical system $(Y \times \mathbb{Z}_p, S)$ has topological mean
dimension equal to $s = 2 q r / p$:

1. **Lower bound (`main.tex:785-823`)**: fixing a zero-phase point $z \in Y$, block insertion
   $F_k : B_k \to Y \times \mathbb{Z}_p$ is continuous and distance-increasing from
   $(B_k, \|\cdot\|_\infty)$ into $(Y \times \mathbb{Z}_p, \rho_{N_k p})$
   (`claim1_distance_increasing`), yielding
   $\mathrm{Widim}_\varepsilon(Y \times \mathbb{Z}_p, \rho_{N_k p}) > 2 q r N_k$ for
   $0 < \varepsilon \le 1$ and hence $\mathrm{mdim}(Y \times \mathbb{Z}_p, S) \ge 2 q r / p$.
2. **Upper bound (`main.tex:827-873`)**: for each $k \ge 1$, the window projection
   $H_{k, m} : Y_k \times \mathbb{Z}_p \to K^{\mathrm{Fin}(2 L + m + 2)} \times \mathbb{Z}_p$ is an
   $\varepsilon$-embedding with respect to $\rho_{m p}$ (`claim2_eps_embedding`), whose image is
   covered by $N_k p$ closed cubes of dimension at most
   $2 q (\lfloor (2 L + m + 2) / N_k \rfloor + 2) |x^{(k)}(N_k, \ast)|$. Passing to the limits
   $m \to \infty$, $\varepsilon \to 0^+$, and $k \to \infty$ gives
   $\mathrm{mdim}(Y \times \mathbb{Z}_p, S) \le 2 q r / p$.
3. **Exact value and conjugacy transfer**: $\mathrm{mdim}(Y \times \mathbb{Z}_p, S) = 2 q r / p$,
   together with metric-independence and topological-conjugacy transfer corollaries for
   `SignalParams`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology
open scoped ENNReal

private theorem isCompatibleMetric_skewShiftDist {q : ℕ} (W : Set (ℤ → CubeAlphabet q))
    (p : ℕ) :
    TopologicalSpace.IsCompatibleMetric (skewShiftDist (W := W) (p := p)) where
  nonneg := skewShiftDist_nonneg
  dist_self := skewShiftDist_self
  dist_comm := skewShiftDist_comm
  dist_triangle := skewShiftDist_triangle
  eq_of_dist_eq_zero {u v} h :=
    @eq_of_dist_eq_zero (W × ZMod p) (skewShiftMetricSpace W p) u v
      ((skewShiftMetricSpace_dist W p u v).trans h)
  isOpen_iff s := by
    have hopen : @IsOpen (W × ZMod p)
        (skewShiftMetricSpace W p).toUniformSpace.toTopologicalSpace s ↔ IsOpen s := by
      rw [skewShiftMetricSpace_toTopologicalSpace]
    rw [← hopen, @Metric.isOpen_iff (W × ZMod p) (skewShiftMetricSpace W p).toPseudoMetricSpace]
    refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
    · obtain ⟨r, hr, hsub⟩ := h u hu
      refine ⟨r, hr, fun v hv ↦ hsub ?_⟩
      rwa [@Metric.mem_ball _ (skewShiftMetricSpace W p).toPseudoMetricSpace,
        skewShiftMetricSpace_dist]
    · obtain ⟨r, hr, hsub⟩ := h u hu
      refine ⟨r, hr, fun v hv ↦ hsub v ?_⟩
      rwa [@Metric.mem_ball _ (skewShiftMetricSpace W p).toPseudoMetricSpace,
        skewShiftMetricSpace_dist] at hv

private abbrev stepSkewShift (q p : ℕ) [NeZero p] (r : ℝ) (k : ℕ) :
    stepSubshift q r k × ZMod p ≃ₜ stepSubshift q r k × ZMod p :=
  skewShiftHomeomorph p (stepSubshift q r k)
    (mapsTo_twoSidedShift_stepSubshift q r k).1
    (mapsTo_twoSidedShift_stepSubshift q r k).2

private abbrev toeplitzSkewShift (q p : ℕ) [NeZero p] (r : ℝ) :
    toeplitzSubshift q r × ZMod p ≃ₜ toeplitzSubshift q r × ZMod p :=
  skewShiftHomeomorph p (toeplitzSubshift q r)
    (mapsTo_twoSidedShift_toeplitzSubshift q r).1
    (mapsTo_twoSidedShift_toeplitzSubshift q r).2

/-! ### 1. Block Insertion and Lower Bound (`main.tex:785-823`) -/

/-- Replaces the coordinates $\{0, \dots, N_k - 1\}$ of $z \in K^{\mathbb{Z}}$ by a finite block
$a \in K^{N_k}$. -/
def blockInsert (q : ℕ) (r : ℝ) (z : ℤ → CubeAlphabet q) (k : ℕ)
    (a : Fin (stepLen q r k) → CubeAlphabet q) : ℤ → CubeAlphabet q :=
  fun n ↦ if hn : 0 ≤ n ∧ n < (stepLen q r k : ℤ) then a ⟨n.toNat, by omega⟩ else z n

/-- Definitional equation for `blockInsert`. -/
theorem blockInsert_def (q : ℕ) (r : ℝ) (z : ℤ → CubeAlphabet q) (k : ℕ)
    (a : Fin (stepLen q r k) → CubeAlphabet q) :
    blockInsert q r z k a =
      fun n ↦ if hn : 0 ≤ n ∧ n < (stepLen q r k : ℤ) then a ⟨n.toNat, by omega⟩ else z n := by
  rfl

/-- Evaluation of `blockInsert` inside the inserted window $\{0, \dots, N_k - 1\}$. -/
@[simp]
theorem blockInsert_apply_fin (q : ℕ) (r : ℝ) (z : ℤ → CubeAlphabet q) (k : ℕ)
    (a : Fin (stepLen q r k) → CubeAlphabet q) (i : Fin (stepLen q r k)) :
    blockInsert q r z k a (i.1 : ℤ) = a i := by
  rw [blockInsert_def]
  have hn : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (stepLen q r k : ℤ) := ⟨Nat.cast_nonneg i.1, by omega⟩
  simp [hn]

/-- Evaluation of `blockInsert` outside $\{0, \dots, N_k - 1\}$. -/
theorem blockInsert_apply_of_not_mem (q : ℕ) (r : ℝ) (z : ℤ → CubeAlphabet q) (k : ℕ)
    (a : Fin (stepLen q r k) → CubeAlphabet q) {n : ℤ}
    (hn : ¬ (0 ≤ n ∧ n < (stepLen q r k : ℤ))) :
    blockInsert q r z k a n = z n := by
  rw [blockInsert_def]
  simp [hn]

/-- Continuity of `blockInsert q r z k` in the finite block argument $a \in K^{N_k}$. -/
theorem continuous_blockInsert (q : ℕ) (r : ℝ) (z : ℤ → CubeAlphabet q) (k : ℕ) :
    Continuous (blockInsert q r z k) := by
  refine continuous_pi fun n ↦ ?_
  by_cases hn : 0 ≤ n ∧ n < (stepLen q r k : ℤ)
  · have hfun :
        (fun a : Fin (stepLen q r k) → CubeAlphabet q ↦ blockInsert q r z k a n) =
          fun a ↦ a ⟨n.toNat, by omega⟩ := by
      funext a
      rw [blockInsert_def]
      simp [hn]
    rw [hfun]
    exact continuous_apply (⟨n.toNat, by omega⟩ : Fin (stepLen q r k))
  · have hfun :
        (fun a : Fin (stepLen q r k) → CubeAlphabet q ↦ blockInsert q r z k a n) =
          fun _ ↦ z n := by
      funext a
      exact blockInsert_apply_of_not_mem q r z k a hn
    rw [hfun]
    exact continuous_const

private theorem stepSubshift_antitone_of_le (q : ℕ) (r : ℝ) {m k : ℕ} (hm : 1 ≤ m)
    (hmk : m ≤ k) :
    stepSubshift q r k ⊆ stepSubshift q r m := by
  induction k, hmk using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ l hml ih => exact (stepSubshift_antitone q r (hm.trans hml)).trans ih

private theorem stepLen_mono_of_le (q : ℕ) (r : ℝ) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    stepLen q r k ≤ stepLen q r m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    rw [stepLen_succ q r (hk.trans hkl)]
    have hmult : 1 ≤ stepMult q r (l + 1) :=
      le_trans (by omega : 1 ≤ 2) (stepMult_ge_two q r (by omega))
    exact ih.trans (Nat.le_mul_of_pos_left _ hmult)

private theorem stepTemplate_prefix_of_le (q : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (i : Fin (stepLen q r k)) :
    stepTemplate q r m ⟨i.1, lt_of_lt_of_le i.2 (stepLen_mono_of_le q r hk hkm)⟩ =
      stepTemplate q r k i := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    have hlen : stepLen q r k ≤ stepLen q r l := stepLen_mono_of_le q r hk hkl
    have hpref := stepTemplate_prefix q hr0 hr1 (hk.trans hkl) ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
    exact hpref.trans ih

private theorem not_mem_Ico_add_mul_of_ne_zero {N M : ℕ} (_hM : 0 < M) (hNM : N ≤ M)
    (i : Fin M) {j : ℤ} (hj : j ≠ 0) :
    ¬ (0 ≤ (i.1 : ℤ) + j * (M : ℤ) ∧ (i.1 : ℤ) + j * (M : ℤ) < (N : ℤ)) := by
  rcases lt_trichotomy j 0 with hneg | rfl | hpos
  · have hj_le : j ≤ -1 := by omega
    have hmul : j * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
    intro h
    omega
  · exact absurd rfl hj
  · have hj_ge : 1 ≤ j := by omega
    have hmul : (M : ℤ) ≤ j * (M : ℤ) := by nlinarith
    intro h
    omega

/-- If $z \in Y$ has aligned blocks in $B_m$ for all $m \ge 1$ and $a \in B_k$ ($k \ge 1$), then
`blockInsert q r z k a` belongs to the limit Toeplitz subshift $Y$. -/
theorem blockInsert_mem_toeplitzSubshift (q : ℕ) (r : ℝ) (z : ℤ → CubeAlphabet q)
    {hr0 : 0 < r} {hr1 : r < 1}
    (hz : ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ,
      (fun i : Fin (stepLen q r m) ↦ z ((i : ℤ) + j * (stepLen q r m : ℤ))) ∈ stepBlock q r m)
    {k : ℕ} (hk : 1 ≤ k) {a : Fin (stepLen q r k) → CubeAlphabet q}
    (ha : a ∈ stepBlock q r k) :
    blockInsert q r z k a ∈ toeplitzSubshift q r := by
  have hk_mem : blockInsert q r z k a ∈ stepSubshift q r k := by
    rw [stepSubshift_def, mem_periodicSubshift_iff]
    refine ⟨⟨0, stepLen_pos q r k⟩, fun j ↦ ?_⟩
    by_cases hj : j = 0
    · subst hj
      refine Set.mem_of_eq_of_mem ?_ ha
      funext i
      have hcoord : ((⟨0, stepLen_pos q r k⟩ : Fin (stepLen q r k)) : ℤ) + (i : ℤ) +
          (0 : ℤ) * (stepLen q r k : ℤ) = (i.1 : ℤ) := by simp
      dsimp only
      rw [hcoord, blockInsert_apply_fin]
    · refine Set.mem_of_eq_of_mem ?_ (hz k hk j)
      funext i
      have hcoord : ((⟨0, stepLen_pos q r k⟩ : Fin (stepLen q r k)) : ℤ) + (i : ℤ) +
          j * (stepLen q r k : ℤ) = (i.1 : ℤ) + j * (stepLen q r k : ℤ) := by simp
      dsimp only
      rw [hcoord]
      exact blockInsert_apply_of_not_mem q r z k a
        (not_mem_Ico_add_mul_of_ne_zero (stepLen_pos q r k) le_rfl i hj)
  rw [mem_toeplitzSubshift_iff]
  intro m hm
  rcases lt_trichotomy m k with hmk | rfl | hkm
  · exact stepSubshift_antitone_of_le q r hm hmk.le hk_mem
  · exact hk_mem
  · rw [stepSubshift_def, mem_periodicSubshift_iff]
    refine ⟨⟨0, stepLen_pos q r m⟩, fun j ↦ ?_⟩
    by_cases hj : j = 0
    · subst hj
      rw [stepBlock_def, mem_blockSet_iff]
      intro i v hv
      have hcoord : ((⟨0, stepLen_pos q r m⟩ : Fin (stepLen q r m)) : ℤ) + (i : ℤ) +
          (0 : ℤ) * (stepLen q r m : ℤ) = (i.1 : ℤ) := by simp
      dsimp only
      rw [hcoord]
      by_cases hi : i.1 < stepLen q r k
      · have hidx : (⟨i.1, lt_of_lt_of_le hi (stepLen_mono_of_le q r hk hkm.le)⟩ :
            Fin (stepLen q r m)) = i := Fin.ext rfl
        have hpref := stepTemplate_prefix_of_le q hr0 hr1 hk hkm.le ⟨i.1, hi⟩
        rw [hidx, hv] at hpref
        change blockInsert q r z k a ((⟨i.1, hi⟩ : Fin (stepLen q r k)).1 : ℤ) = v
        rw [blockInsert_apply_fin]
        rw [stepBlock_def, mem_blockSet_iff] at ha
        exact ha ⟨i.1, hi⟩ v hpref.symm
      · have hnot : ¬ (0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (stepLen q r k : ℤ)) := by omega
        rw [blockInsert_apply_of_not_mem q r z k a hnot]
        have hz0 := hz m hm 0
        rw [stepBlock_def, mem_blockSet_iff] at hz0
        simpa using hz0 i v hv
    · refine Set.mem_of_eq_of_mem ?_ (hz m hm j)
      funext i
      have hcoord : ((⟨0, stepLen_pos q r m⟩ : Fin (stepLen q r m)) : ℤ) + (i : ℤ) +
          j * (stepLen q r m : ℤ) = (i.1 : ℤ) + j * (stepLen q r m : ℤ) := by simp
      dsimp only
      rw [hcoord]
      exact blockInsert_apply_of_not_mem q r z k a
        (not_mem_Ico_add_mul_of_ne_zero (stepLen_pos q r m)
          (stepLen_mono_of_le q r hk hkm.le) i hj)

/-- Continuous block-insertion map $F_k : B_k \to Y \times \mathbb{Z}_p$ sending $a \in B_k$ to
$(c, 0)$, where $c|_{[0, N_k - 1]} = a$ and $c = z$ outside $[0, N_k - 1]$. -/
def lowerEmbedMap (q p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (z : ℤ → CubeAlphabet q)
    (hz : ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ,
      (fun i : Fin (stepLen q r m) ↦ z ((i : ℤ) + j * (stepLen q r m : ℤ))) ∈ stepBlock q r m)
    {k : ℕ} (hk : 1 ≤ k) :
    stepBlock q r k → (toeplitzSubshift q r × ZMod p) :=
  fun a ↦
    (⟨blockInsert q r z k a.1,
      blockInsert_mem_toeplitzSubshift q r z (hr0 := hr0) (hr1 := hr1) hz hk a.2⟩, 0)

/-- Definitional equation for `lowerEmbedMap`. -/
theorem lowerEmbedMap_def (q p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (z : ℤ → CubeAlphabet q)
    (hz : ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ,
      (fun i : Fin (stepLen q r m) ↦ z ((i : ℤ) + j * (stepLen q r m : ℤ))) ∈ stepBlock q r m)
    {k : ℕ} (hk : 1 ≤ k) :
    lowerEmbedMap q p hr0 hr1 z hz hk =
      fun a ↦
        (⟨blockInsert q r z k a.1,
          blockInsert_mem_toeplitzSubshift q r z (hr0 := hr0) (hr1 := hr1) hz hk a.2⟩, 0) := by
  rfl

/-- Pointwise evaluation of `lowerEmbedMap`. -/
@[simp]
theorem lowerEmbedMap_apply (q p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (z : ℤ → CubeAlphabet q)
    (hz : ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ,
      (fun i : Fin (stepLen q r m) ↦ z ((i : ℤ) + j * (stepLen q r m : ℤ))) ∈ stepBlock q r m)
    {k : ℕ} (hk : 1 ≤ k) (a : stepBlock q r k) :
    lowerEmbedMap q p hr0 hr1 z hz hk a =
      (⟨blockInsert q r z k a.1,
        blockInsert_mem_toeplitzSubshift q r z (hr0 := hr0) (hr1 := hr1) hz hk a.2⟩, 0) := by
  rfl

/-- Continuity of `lowerEmbedMap` into $Y \times \mathbb{Z}_p$. -/
theorem continuous_lowerEmbedMap (q p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (z : ℤ → CubeAlphabet q)
    (hz : ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ,
      (fun i : Fin (stepLen q r m) ↦ z ((i : ℤ) + j * (stepLen q r m : ℤ))) ∈ stepBlock q r m)
    {k : ℕ} (hk : 1 ≤ k) :
    Continuous (lowerEmbedMap q p hr0 hr1 z hz hk) := by
  rw [lowerEmbedMap_def]
  exact (((continuous_blockInsert q r z k).comp continuous_subtype_val).subtype_mk _).prodMk
    continuous_const

/-- **Claim 1 (`main.tex:796-816`)**: for every $k \ge 1$, the map
$F_k : (B_k, \|\cdot\|_\infty) \to (Y \times \mathbb{Z}_p, \rho_{N_k p})$ is distance-increasing:
$\|a - b\|_\infty \le \rho_{N_k p}(F_k(a), F_k(b))$ for all $a, b \in B_k$. -/
theorem claim1_distance_increasing (q p : ℕ) [NeZero p] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (z : ℤ → CubeAlphabet q)
    (hz : ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ,
      (fun i : Fin (stepLen q r m) ↦ z ((i : ℤ) + j * (stepLen q r m : ℤ))) ∈ stepBlock q r m)
    {k : ℕ} (hk : 1 ≤ k) (a b : stepBlock q r k) :
    dist a b ≤
      Dynamics.dynDist
        (skewShiftHomeomorph p (toeplitzSubshift q r)
          (mapsTo_twoSidedShift_toeplitzSubshift q r).1
          (mapsTo_twoSidedShift_toeplitzSubshift q r).2)
        skewShiftDist
        (stepLen q r k * p)
        (lowerEmbedMap q p hr0 hr1 z hz hk a)
        (lowerEmbedMap q p hr0 hr1 z hz hk b) := by
  let S := toeplitzSkewShift q p r
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hkp_pos : 0 < stepLen q r k * p := Nat.mul_pos (stepLen_pos q r k) hp_pos
  have hnonneg :
      0 ≤ Dynamics.dynDist S skewShiftDist (stepLen q r k * p)
        (lowerEmbedMap q p hr0 hr1 z hz hk a)
        (lowerEmbedMap q p hr0 hr1 z hz hk b) :=
    (skewShiftDist_nonneg _ _).trans (Dynamics.le_dynDist_of_lt S skewShiftDist hkp_pos _ _)
  rw [Subtype.dist_eq, dist_pi_le_iff hnonneg]
  intro n
  have hn_lt : n.1 * p < stepLen q r k * p := Nat.mul_lt_mul_of_pos_right n.2 hp_pos
  have hbow := Dynamics.le_dynDist_of_lt S skewShiftDist hn_lt
    (lowerEmbedMap q p hr0 hr1 z hz hk a) (lowerEmbedMap q p hr0 hr1 z hz hk b)
  rw [lowerEmbedMap_apply, lowerEmbedMap_apply,
    skewShiftHomeomorph_iterate_mul_p, skewShiftHomeomorph_iterate_mul_p,
    skewShiftDist_same, subshiftHomeomorph_iterate_coe, subshiftHomeomorph_iterate_coe] at hbow
  have hcoord : dist
      (((Dynamics.twoSidedShift (CubeAlphabet q))^[n.1] (blockInsert q r z k a.1)) 0)
      (((Dynamics.twoSidedShift (CubeAlphabet q))^[n.1] (blockInsert q r z k b.1)) 0) ≤
      Dynamics.shiftWeightedDist
        ((Dynamics.twoSidedShift (CubeAlphabet q))^[n.1] (blockInsert q r z k a.1))
        ((Dynamics.twoSidedShift (CubeAlphabet q))^[n.1] (blockInsert q r z k b.1)) := by
    simpa using Dynamics.div_two_pow_le_shiftWeightedDist
      ((Dynamics.twoSidedShift (CubeAlphabet q))^[n.1] (blockInsert q r z k a.1))
      ((Dynamics.twoSidedShift (CubeAlphabet q))^[n.1] (blockInsert q r z k b.1)) 0
  rw [Dynamics.twoSidedShift_iterate_apply, Dynamics.twoSidedShift_iterate_apply,
    zero_add, blockInsert_apply_fin, blockInsert_apply_fin] at hcoord
  exact hcoord.trans hbow

/-- Lower bound $\mathrm{mdim}(Y \times \mathbb{Z}_p, S) \ge 2 q r / p$ (`main.tex:785-823`). -/
theorem meanDim_toeplitzSkewShift_ge (q p : ℕ) [NeZero p] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (2 * (q : ℝ) * r / (p : ℝ)) ≤
      Dynamics.meanDim
        (skewShiftHomeomorph p (toeplitzSubshift q r)
          (mapsTo_twoSidedShift_toeplitzSubshift q r).1
          (mapsTo_twoSidedShift_toeplitzSubshift q r).2 :
            toeplitzSubshift q r × ZMod p → toeplitzSubshift q r × ZMod p) := by
  let S := toeplitzSkewShift q p r
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have _ : CompactSpace (toeplitzSubshift q r) :=
    isCompact_iff_compactSpace.mp (isCompact_toeplitzSubshift q r)
  obtain ⟨z, _, hz_blocks⟩ := exists_zeroPhase_toeplitzSubshift q r
  refine le_trans ?_
    (Dynamics.le_meanDim_of_isCompatibleMetric (isCompatibleMetric_skewShiftDist _ p) zero_lt_one)
  have hsubseq_tend : Tendsto (fun j : ℕ ↦ stepLen q r (j + 1) * p) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_right _ hp_pos)
      ((tendsto_stepLen_atTop q r).comp (tendsto_add_atTop_nat 1))
  refine Dynamics.le_meanWidimWith_of_subseq (isCompatibleMetric_skewShiftDist _ p)
    S.continuous zero_lt_one hsubseq_tend (Filter.Eventually.of_forall fun j ↦ ?_)
  let k := j + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 j
  have hkp_pos : 0 < stepLen q r k * p := Nat.mul_pos (stepLen_pos q r k) hp_pos
  have hwid_le :
      ((2 * q * (starFinset (stepTemplate q r k)).card : ℕ) : ℕ∞) ≤
        Dynamics.widimWith (Dynamics.dynDist S skewShiftDist (stepLen q r k * p)) 1 := by
    push_cast
    rw [← widim_blockSet (stepTemplate q r k) zero_lt_one le_rfl, ← stepBlock_def q r k,
      Metric.widim_def]
    exact Dynamics.widimWith_le_of_distanceIncreasing
      (continuous_lowerEmbedMap q p hr0 hr1 z hz_blocks hk)
      (claim1_distance_increasing q p hr0 hr1 z hz_blocks hk)
  have hwid_enn :
      ((2 * q * (starFinset (stepTemplate q r k)).card : ℕ) : ENNReal) ≤
        (Dynamics.widimWith (Dynamics.dynDist S skewShiftDist (stepLen q r k * p)) 1).toENNReal :=
    by simpa using ENat.toENNReal_mono hwid_le
  have hdiv_enn :
      ((2 * q * (starFinset (stepTemplate q r k)).card : ℕ) : ENNReal) /
          ((stepLen q r k * p : ℕ) : ENNReal) ≤
        (Dynamics.widimWith (Dynamics.dynDist S skewShiftDist (stepLen q r k * p)) 1).toENNReal /
          ((stepLen q r k * p : ℕ) : ENNReal) :=
    ENNReal.div_le_div_right hwid_enn _
  have hNk_pos : (0 : ℝ) < (stepLen q r k : ℝ) := Nat.cast_pos.mpr (stepLen_pos q r k)
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hstar_gt : r * (stepLen q r k : ℝ) < ((starFinset (stepTemplate q r k)).card : ℝ) :=
    (lt_div_iff₀ hNk_pos).mp (stepStar_ratio_gt q hr0 hr1 hk)
  have hq_nn : (0 : ℝ) ≤ 2 * (q : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < ((stepLen q r k * p : ℕ) : ℝ) := Nat.cast_pos.mpr hkp_pos
  have hreal_le :
      2 * (q : ℝ) * r / (p : ℝ) ≤
        ((2 * q * (starFinset (stepTemplate q r k)).card : ℕ) : ℝ) /
          ((stepLen q r k * p : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hp_real hden_pos]
    calc 2 * (q : ℝ) * r * ((stepLen q r k * p : ℕ) : ℝ)
        = 2 * (q : ℝ) * (r * (stepLen q r k : ℝ)) * (p : ℝ) := by push_cast; ring
      _ ≤ 2 * (q : ℝ) * ((starFinset (stepTemplate q r k)).card : ℝ) * (p : ℝ) := by gcongr
      _ = ((2 * q * (starFinset (stepTemplate q r k)).card : ℕ) : ℝ) * (p : ℝ) := by
          push_cast; ring
  have hofReal_eq :
      ENNReal.ofReal
          (((2 * q * (starFinset (stepTemplate q r k)).card : ℕ) : ℝ) /
            ((stepLen q r k * p : ℕ) : ℝ)) =
        ((2 * q * (starFinset (stepTemplate q r k)).card : ℕ) : ENNReal) /
          ((stepLen q r k * p : ℕ) : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_le_ofReal hreal_le).trans (hofReal_eq ▸ hdiv_enn)

/-! ### 2. Window Projection, Covering Dimension, and Upper Bound (`main.tex:827-873`) -/

/-- Window restriction map $H_{k, m} : Y_k \times \mathbb{Z}_p \to
K^{\mathrm{Fin}(2 L + m + 2)} \times \mathbb{Z}_p$ sending $(a, i)$ to
$(a|_{[-L, L + m + 1]}, i)$. -/
def upperWindowMap (q p : ℕ) (r : ℝ) (k L m : ℕ) :
    (stepSubshift q r k × ZMod p) → (Fin (2 * L + m + 2) → CubeAlphabet q) × ZMod p :=
  fun u ↦ (fun t : Fin (2 * L + m + 2) ↦ u.1.1 ((t.1 : ℤ) - (L : ℤ)), u.2)

/-- Definitional equation for `upperWindowMap`. -/
theorem upperWindowMap_def (q p : ℕ) (r : ℝ) (k L m : ℕ) :
    upperWindowMap q p r k L m =
      fun u ↦ (fun t : Fin (2 * L + m + 2) ↦ u.1.1 ((t.1 : ℤ) - (L : ℤ)), u.2) := by
  rfl

/-- Pointwise evaluation of `upperWindowMap`. -/
@[simp]
theorem upperWindowMap_apply (q p : ℕ) (r : ℝ) (k L m : ℕ)
    (a : stepSubshift q r k) (i : ZMod p) :
    upperWindowMap q p r k L m (a, i) =
      (fun t : Fin (2 * L + m + 2) ↦ a.1 ((t.1 : ℤ) - (L : ℤ)), i) := by
  rfl

/-- Continuity of `upperWindowMap`. -/
theorem continuous_upperWindowMap (q p : ℕ) (r : ℝ) (k L m : ℕ) :
    Continuous (upperWindowMap q p r k L m) := by
  rw [upperWindowMap_def]
  exact (continuous_pi fun t ↦
    (continuous_apply ((t.1 : ℤ) - (L : ℤ))).comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd

/-- **Claim 2 (`main.tex:838-853`)**: if coordinate agreement on $[-L, L]$ implies
$D_1(x, y) < \varepsilon$, then $H_{k, m}$ is an $\varepsilon$-embedding with respect to
the $(m p)$-step dynamical metric `Dynamics.dynDist` on $Y_k \times \mathbb{Z}_p$. -/
theorem claim2_eps_embedding (q p : ℕ) [NeZero p] (r : ℝ) (k : ℕ) {ε : ℝ}
    {L : ℕ} (hL : ∀ x y : ℤ → CubeAlphabet q,
      (∀ n : ℤ, n.natAbs ≤ L → x n = y n) → Dynamics.shiftWeightedDist x y < ε)
    {m : ℕ} (hm : 1 ≤ m) :
    Dynamics.IsEpsEmbeddingWith
      (Dynamics.dynDist
        (skewShiftHomeomorph p (stepSubshift q r k)
          (mapsTo_twoSidedShift_stepSubshift q r k).1
          (mapsTo_twoSidedShift_stepSubshift q r k).2)
        skewShiftDist (m * p))
      ε (upperWindowMap q p r k L m) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmp_pos : 0 < m * p := Nat.mul_pos hm hp_pos
  rw [Dynamics.isEpsEmbeddingWith_iff]
  refine ⟨continuous_upperWindowMap q p r k L m, ?_⟩
  rintro ⟨a, i⟩ ⟨b, j⟩ hEq
  rw [upperWindowMap_apply, upperWindowMap_apply, Prod.mk.injEq] at hEq
  rcases hEq with ⟨hwin, rfl⟩
  rw [Dynamics.dynDist_lt_iff hmp_pos]
  intro l hl
  rw [skewShiftHomeomorph_iterate_div_mod, skewShiftHomeomorph_iterate_div_mod,
    skewShiftDist_same, subshiftHomeomorph_iterate_coe, subshiftHomeomorph_iterate_coe]
  refine hL _ _ fun n hn ↦ ?_
  rw [Dynamics.twoSidedShift_iterate_apply, Dynamics.twoSidedShift_iterate_apply]
  have hdiv_le : (l + i.val) / p ≤ m := by
    have hi_lt : i.val < p := ZMod.val_lt i
    have hsum_lt : l + i.val < (m + 1) * p := by
      have : (m + 1) * p = m * p + p := by ring
      omega
    have hdiv_lt : (l + i.val) / p < m + 1 := (Nat.div_lt_iff_lt_mul hp_pos).mpr hsum_lt
    omega
  have hn_bounds : -(L : ℤ) ≤ n ∧ n ≤ (L : ℤ) := by omega
  let d : ℕ := (l + i.val) / p
  have hd : d ≤ m := hdiv_le
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
  have hnonneg : 0 ≤ n + (d : ℤ) + (L : ℤ) := by linarith [hn_bounds.1]
  let idx : ℕ := (n + (d : ℤ) + (L : ℤ)).toNat
  have hidx_coe : (idx : ℤ) = n + (d : ℤ) + (L : ℤ) := Int.toNat_of_nonneg hnonneg
  have hidx_lt : idx < 2 * L + m + 2 := by
    have hlt : (idx : ℤ) < ((2 * L + m + 2 : ℕ) : ℤ) := by
      push_cast; linarith [hn_bounds.2, Int.ofNat_le.mpr hd]
    exact Int.ofNat_lt.mp hlt
  have hcoord : (idx : ℤ) - (L : ℤ) = n + (d : ℤ) := by linarith
  have hwin_t := congr_fun hwin ⟨idx, hidx_lt⟩
  dsimp only at hwin_t
  rwa [hcoord] at hwin_t

private def winBaseBlock (q : ℕ) (r : ℝ) (k L : ℕ) (m₀ : Fin (stepLen q r k)) : ℤ :=
  (-(L : ℤ) - (m₀.1 : ℤ)) / (stepLen q r k : ℤ)

private def winShiftNat (q : ℕ) (r : ℝ) (k L : ℕ) (m₀ : Fin (stepLen q r k)) : ℕ :=
  ((-(L : ℤ) - (m₀.1 : ℤ)) % (stepLen q r k : ℤ)).toNat

private theorem winShiftNat_props (q : ℕ) (r : ℝ) (k L : ℕ) (m₀ : Fin (stepLen q r k)) :
    winShiftNat q r k L m₀ < stepLen q r k ∧
      -(L : ℤ) - ((m₀.1 : ℤ) + winBaseBlock q r k L m₀ * (stepLen q r k : ℤ)) =
        (winShiftNat q r k L m₀ : ℤ) := by
  have hN_pos : (0 : ℤ) < (stepLen q r k : ℤ) := Nat.cast_pos.mpr (stepLen_pos q r k)
  have hmod_nn : 0 ≤ (-(L : ℤ) - (m₀.1 : ℤ)) % (stepLen q r k : ℤ) :=
    Int.emod_nonneg _ hN_pos.ne'
  have hmod_lt : (-(L : ℤ) - (m₀.1 : ℤ)) % (stepLen q r k : ℤ) < (stepLen q r k : ℤ) :=
    Int.emod_lt_of_pos _ hN_pos
  have hcast : (winShiftNat q r k L m₀ : ℤ) = (-(L : ℤ) - (m₀.1 : ℤ)) % (stepLen q r k : ℤ) :=
    Int.toNat_of_nonneg hmod_nn
  refine ⟨by omega, ?_⟩
  have hdiv_mod := Int.mul_ediv_add_emod (-(L : ℤ) - (m₀.1 : ℤ)) (stepLen q r k : ℤ)
  dsimp [winBaseBlock]
  linarith

private theorem winOffset_lt (q : ℕ) (r : ℝ) (k L m : ℕ) (m₀ : Fin (stepLen q r k))
    (t : Fin (2 * L + m + 2)) :
    t.1 + winShiftNat q r k L m₀ < ((2 * L + m + 2) / stepLen q r k + 2) * stepLen q r k := by
  have hN_pos : 0 < stepLen q r k := stepLen_pos q r k
  have hshift : winShiftNat q r k L m₀ < stepLen q r k := (winShiftNat_props q r k L m₀).1
  have hdiv := Nat.div_add_mod (2 * L + m + 2) (stepLen q r k)
  have hmod : (2 * L + m + 2) % stepLen q r k < stepLen q r k := Nat.mod_lt _ hN_pos
  have hmul : ((2 * L + m + 2) / stepLen q r k + 2) * stepLen q r k =
      stepLen q r k * ((2 * L + m + 2) / stepLen q r k) + stepLen q r k + stepLen q r k := by
    ring
  omega

private def winBlkIdx (q : ℕ) (r : ℝ) (k L m : ℕ) (m₀ : Fin (stepLen q r k))
    (t : Fin (2 * L + m + 2)) : Fin ((2 * L + m + 2) / stepLen q r k + 2) :=
  ⟨(t.1 + winShiftNat q r k L m₀) / stepLen q r k,
    (Nat.div_lt_iff_lt_mul (stepLen_pos q r k)).mpr (winOffset_lt q r k L m m₀ t)⟩

private def winSubIdx (q : ℕ) (r : ℝ) (k L m : ℕ) (m₀ : Fin (stepLen q r k))
    (t : Fin (2 * L + m + 2)) : Fin (stepLen q r k) :=
  ⟨(t.1 + winShiftNat q r k L m₀) % stepLen q r k, Nat.mod_lt _ (stepLen_pos q r k)⟩

private theorem winIdx_injective (q : ℕ) (r : ℝ) (k L m : ℕ) (m₀ : Fin (stepLen q r k)) :
    Function.Injective fun t : Fin (2 * L + m + 2) ↦
      (winBlkIdx q r k L m m₀ t, winSubIdx q r k L m m₀ t) := by
  intro t₁ t₂ h
  have h1 : (winBlkIdx q r k L m m₀ t₁).1 = (winBlkIdx q r k L m m₀ t₂).1 :=
    congrArg (fun p ↦ p.1.1) h
  have h2 : (winSubIdx q r k L m m₀ t₁).1 = (winSubIdx q r k L m m₀ t₂).1 :=
    congrArg (fun p ↦ p.2.1) h
  have hd₁ := Nat.div_add_mod (t₁.1 + winShiftNat q r k L m₀) (stepLen q r k)
  have hd₂ := Nat.div_add_mod (t₂.1 + winShiftNat q r k L m₀) (stepLen q r k)
  dsimp [winBlkIdx, winSubIdx] at h1 h2
  rw [h1, h2] at hd₁
  exact Fin.ext (by omega)

private theorem winCoord_eq (q : ℕ) (r : ℝ) (k L m : ℕ) (m₀ : Fin (stepLen q r k))
    (t : Fin (2 * L + m + 2)) :
    (m₀.1 : ℤ) + ((winSubIdx q r k L m m₀ t).1 : ℤ) +
      (winBaseBlock q r k L m₀ + ((winBlkIdx q r k L m m₀ t).1 : ℤ)) *
        (stepLen q r k : ℤ) =
      (t.1 : ℤ) - (L : ℤ) := by
  have hshift := (winShiftNat_props q r k L m₀).2
  have hdm : stepLen q r k * (winBlkIdx q r k L m m₀ t).1 +
      (winSubIdx q r k L m m₀ t).1 = t.1 + winShiftNat q r k L m₀ :=
    Nat.div_add_mod (t.1 + winShiftNat q r k L m₀) (stepLen q r k)
  have hdm_int : (stepLen q r k : ℤ) * ((winBlkIdx q r k L m m₀ t).1 : ℤ) +
      ((winSubIdx q r k L m m₀ t).1 : ℤ) =
      (t.1 : ℤ) + (winShiftNat q r k L m₀ : ℤ) := by
    exact_mod_cast hdm
  linarith

private def extractWindow (q : ℕ) (r : ℝ) (k L m : ℕ) (m₀ : Fin (stepLen q r k))
    (w : Fin ((2 * L + m + 2) / stepLen q r k + 2) → stepBlock q r k) :
    Fin (2 * L + m + 2) → CubeAlphabet q :=
  fun t ↦ (w (winBlkIdx q r k L m m₀ t)).1 (winSubIdx q r k L m m₀ t)

private def windowPiece (q p : ℕ) (r : ℝ) (k L m : ℕ)
    (m₀ : Fin (stepLen q r k)) (i₀ : ZMod p) :
    Set ((Fin (2 * L + m + 2) → CubeAlphabet q) × ZMod p) :=
  Set.range fun w : Fin ((2 * L + m + 2) / stepLen q r k + 2) → stepBlock q r k ↦
    (extractWindow q r k L m m₀ w, i₀)

private theorem isCompact_windowPiece (q p : ℕ) (r : ℝ) (k L m : ℕ)
    (m₀ : Fin (stepLen q r k)) (i₀ : ZMod p) :
    IsCompact (windowPiece q p r k L m m₀ i₀) := by
  have _ : CompactSpace (stepBlock q r k) := by
    rw [stepBlock_def]
    exact isCompact_iff_compactSpace.mp (isCompact_blockSet (stepTemplate q r k))
  refine isCompact_range ?_
  exact ((continuous_pi fun t ↦
    (continuous_apply (winSubIdx q r k L m m₀ t)).comp
      (continuous_subtype_val.comp (continuous_apply (winBlkIdx q r k L m m₀ t)))).prodMk
    continuous_const)

private theorem isClosed_windowPiece (q p : ℕ) (r : ℝ) (k L m : ℕ)
    (m₀ : Fin (stepLen q r k)) (i₀ : ZMod p) :
    IsClosed (windowPiece q p r k L m m₀ i₀) :=
  (isCompact_windowPiece q p r k L m m₀ i₀).isClosed

private theorem range_upperWindowMap_subset_iUnion (q p : ℕ) (r : ℝ) (k L m : ℕ) :
    Set.range (upperWindowMap q p r k L m) ⊆
      ⋃ pair : Fin (stepLen q r k) × ZMod p, windowPiece q p r k L m pair.1 pair.2 := by
  rintro _ ⟨⟨a, i⟩, rfl⟩
  let x : ℤ → CubeAlphabet q := a.1
  have hx : x ∈ stepSubshift q r k := a.2
  rw [stepSubshift_def, mem_periodicSubshift_iff] at hx
  obtain ⟨m₀, hm₀⟩ := hx
  let w : Fin ((2 * L + m + 2) / stepLen q r k + 2) → stepBlock q r k := fun u ↦
    ⟨fun idx ↦ x ((m₀ : ℤ) + (idx : ℤ) +
        (winBaseBlock q r k L m₀ + (u.1 : ℤ)) * (stepLen q r k : ℤ)), hm₀ _⟩
  refine Set.mem_iUnion.mpr ⟨(m₀, i), ⟨w, Prod.ext (funext fun t ↦ ?_) rfl⟩⟩
  dsimp only [extractWindow, w, upperWindowMap]
  rw [winCoord_eq]

private def activeWindowCoords (q : ℕ) (r : ℝ) (k L m : ℕ) (m₀ : Fin (stepLen q r k)) :
    Finset (Fin (2 * L + m + 2)) :=
  Finset.univ.filter fun t ↦ stepTemplate q r k (winSubIdx q r k L m m₀ t) = none

private theorem card_activeWindowCoords_le (q : ℕ) (r : ℝ) (k L m : ℕ)
    (m₀ : Fin (stepLen q r k)) :
    (activeWindowCoords q r k L m m₀).card ≤
      ((2 * L + m + 2) / stepLen q r k + 2) * (starFinset (stepTemplate q r k)).card := by
  have hle :
      (activeWindowCoords q r k L m m₀).card ≤
        ((Finset.univ : Finset (Fin ((2 * L + m + 2) / stepLen q r k + 2))) ×ˢ
          starFinset (stepTemplate q r k)).card := by
    refine Finset.card_le_card_of_injOn
      (fun t ↦ (winBlkIdx q r k L m m₀ t, winSubIdx q r k L m m₀ t))
      (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ winIdx_injective q r k L m m₀ h)
    rw [Finset.mem_coe, activeWindowCoords, Finset.mem_filter] at ht
    rw [Finset.mem_coe, Finset.mem_product, mem_starFinset_iff]
    exact ⟨Finset.mem_univ _, ht.2⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private def windowPieceHomeomorph (q p : ℕ) (r : ℝ) (k L m : ℕ)
    (m₀ : Fin (stepLen q r k)) (i₀ : ZMod p) :
    windowPiece q p r k L m m₀ i₀ ≃ₜ (activeWindowCoords q r k L m m₀ → CubeAlphabet q) := by
  classical
  let K_blk := (2 * L + m + 2) / stepLen q r k + 2
  let Active := activeWindowCoords q r k L m m₀
  let toFun : windowPiece q p r k L m m₀ i₀ → (Active → CubeAlphabet q) :=
    fun y t ↦ y.1.1 t.1
  let fillFun : (g : Active → CubeAlphabet q) → Fin K_blk →
      starFinset (stepTemplate q r k) → CubeAlphabet q := fun g u s ↦
    if h : ∃ t : Fin (2 * L + m + 2),
        winBlkIdx q r k L m m₀ t = u ∧ winSubIdx q r k L m m₀ t = s.1 then
      g ⟨h.choose, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          (congrArg (stepTemplate q r k) h.choose_spec.2).trans (mem_starFinset_iff.mp s.2)⟩⟩
    else
      cubeZero q
  let mkWord : (Active → CubeAlphabet q) → Fin K_blk → stepBlock q r k := fun g u ↦
    ⟨fillTemplate (stepTemplate q r k) (fillFun g u),
      (stepBlock_def q r k).symm ▸ fillTemplate_mem_blockSet (stepTemplate q r k) (fillFun g u)⟩
  let invFun : (Active → CubeAlphabet q) → windowPiece q p r k L m m₀ i₀ := fun g ↦
    ⟨(extractWindow q r k L m m₀ (mkWord g), i₀), ⟨mkWord g, rfl⟩⟩
  have hmk_none : ∀ (g : Active → CubeAlphabet q) (t : Fin (2 * L + m + 2))
      (ht : stepTemplate q r k (winSubIdx q r k L m m₀ t) = none),
      extractWindow q r k L m m₀ (mkWord g) t =
        g ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩ := by
    intro g t ht
    let s : starFinset (stepTemplate q r k) :=
      ⟨winSubIdx q r k L m m₀ t, mem_starFinset_iff.mpr ht⟩
    change fillTemplate (stepTemplate q r k) (fillFun g (winBlkIdx q r k L m m₀ t)) s.1 = _
    have hnone_fill :
        fillTemplate (stepTemplate q r k) (fillFun g (winBlkIdx q r k L m m₀ t)) s.1 =
          fillFun g (winBlkIdx q r k L m m₀ t) s :=
      fillTemplate_of_none (stepTemplate q r k) (fillFun g (winBlkIdx q r k L m m₀ t)) s.2
    rw [hnone_fill]
    dsimp [fillFun]
    split_ifs with hex
    · have ht_eq : hex.choose = t :=
        winIdx_injective q r k L m m₀ (Prod.ext hex.choose_spec.1 hex.choose_spec.2)
      exact congrArg g (Subtype.ext ht_eq)
    · exact absurd ⟨t, rfl, rfl⟩ hex
  have hmk_some : ∀ (g : Active → CubeAlphabet q) (t : Fin (2 * L + m + 2))
      (v : CubeAlphabet q) (hv : stepTemplate q r k (winSubIdx q r k L m m₀ t) = some v),
      extractWindow q r k L m m₀ (mkWord g) t = v := by
    intro g t v hv
    change fillTemplate (stepTemplate q r k) (fillFun g (winBlkIdx q r k L m m₀ t))
      (winSubIdx q r k L m m₀ t) = v
    exact fillTemplate_of_some (stepTemplate q r k) (fillFun g (winBlkIdx q r k L m m₀ t)) hv
  let heq : windowPiece q p r k L m m₀ i₀ ≃ (Active → CubeAlphabet q) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun y ↦ by
        obtain ⟨w, hw⟩ := y.2
        apply Subtype.ext
        rw [← hw]
        refine Prod.ext (funext fun t ↦ ?_) rfl
        cases hv : stepTemplate q r k (winSubIdx q r k L m m₀ t) with
        | some v =>
          dsimp only [invFun]
          rw [hmk_some (toFun y) t v hv]
          have hw2 : (w (winBlkIdx q r k L m m₀ t)).1 ∈ blockSet (stepTemplate q r k) := by
            rw [← stepBlock_def q r k]
            exact (w (winBlkIdx q r k L m m₀ t)).2
          rw [mem_blockSet_iff] at hw2
          exact (hw2 (winSubIdx q r k L m m₀ t) v hv).symm
        | none =>
          dsimp only [invFun]
          rw [hmk_none (toFun y) t hv]
          dsimp [toFun]
          rw [← hw]
      right_inv := fun g ↦ funext fun ⟨t, ht⟩ ↦
        hmk_none g t (Finset.mem_filter.mp ht).2 }
  have _ : CompactSpace (windowPiece q p r k L m m₀ i₀) :=
    isCompact_iff_compactSpace.mp (isCompact_windowPiece q p r k L m m₀ i₀)
  have hcont : Continuous heq := by
    dsimp only [heq, toFun]
    exact continuous_pi fun t ↦
      (continuous_apply t.1).comp (continuous_fst.comp continuous_subtype_val)
  exact hcont.homeoOfEquivCompactToT2

private theorem hasCoveringDimLE_windowPiece (q p : ℕ) (r : ℝ) (k L m : ℕ)
    (m₀ : Fin (stepLen q r k)) (i₀ : ZMod p) :
    HasCoveringDimLE (windowPiece q p r k L m m₀ i₀)
      (2 * q * (((2 * L + m + 2) / stepLen q r k + 2) *
        (starFinset (stepTemplate q r k)).card)) := by
  let Active := activeWindowCoords q r k L m m₀
  let n := 2 * q * Active.card
  have hcard : Fintype.card (Active × Fin q × Fin 2) = n := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    dsimp [n]
    ring
  let e : (Active × Fin q × Fin 2) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let hcube : (Active → CubeAlphabet q) ≃ₜ Set.Icc (0 : Fin n → ℝ) 1 :=
    { toFun := fun g ↦ ⟨fun idx ↦
        let p := e.symm idx
        if p.2.2.1 = 0 then (g p.1 p.2.1).1.1 else (g p.1 p.2.1).2.1,
        fun idx ↦ by
          dsimp only; split_ifs
          · exact (g _ _).1.2.1
          · exact (g _ _).2.2.1,
        fun idx ↦ by
          dsimp only; split_ifs
          · exact (g _ _).1.2.2
          · exact (g _ _).2.2.2⟩
      invFun := fun y t j ↦
        (⟨y.1 (e (t, j, 0)), y.2.1 _, y.2.2 _⟩, ⟨y.1 (e (t, j, 1)), y.2.1 _, y.2.2 _⟩)
      left_inv := fun g ↦ funext fun t ↦ funext fun j ↦ by ext <;> simp [e]
      right_inv := fun y ↦ Subtype.ext <| funext fun idx ↦ by
        dsimp only
        rcases h : e.symm idx with ⟨t, j, c⟩
        have hidx : e (t, j, c) = idx := by rw [← h, e.apply_symm_apply]
        fin_cases c
        · have h0 : e (t, j, 0) = idx := hidx
          simp [h0]
        · have h1 : e (t, j, 1) = idx := hidx
          simp [h1]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun idx ↦ ?_) _
        dsimp only
        split_ifs
        · exact continuous_subtype_val.comp (continuous_fst.comp
            ((continuous_apply _).comp (continuous_apply _)))
        · exact continuous_subtype_val.comp (continuous_snd.comp
            ((continuous_apply _).comp (continuous_apply _)))
      continuous_invFun := by
        refine continuous_pi fun t ↦ continuous_pi fun j ↦ Continuous.prodMk ?_ ?_
        · exact ((continuous_apply (e (t, j, 0))).comp continuous_subtype_val).subtype_mk _
        · exact ((continuous_apply (e (t, j, 1))).comp continuous_subtype_val).subtype_mk _ }
  have hdim_n : HasCoveringDimLE (windowPiece q p r k L m m₀ i₀) n :=
    (((windowPieceHomeomorph q p r k L m m₀ i₀).trans hcube).hasCoveringDimLE n).mpr
      (hasCoveringDimLE_unitCube_pi n)
  exact hdim_n.mono (Nat.mul_le_mul_left (2 * q) (card_activeWindowCoords_le q r k L m m₀))

private theorem isCompatibleMetric_zmod (p : ℕ) :
    TopologicalSpace.IsCompatibleMetric (fun a b : ZMod p ↦ if a = b then (0 : ℝ) else 1) where
  nonneg _ _ := by split_ifs <;> norm_num
  dist_self _ := by simp
  dist_comm a b := by split_ifs with h1 h2 <;> simp_all [eq_comm]
  dist_triangle a b c := by split_ifs <;> simp_all
  eq_of_dist_eq_zero {a b} h := by by_contra hne; simp [hne] at h
  isOpen_iff s := by
    refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
    split_ifs at hy with hxy
    · rwa [hxy]
    · linarith

private theorem widimWith_dynDist_stepSubshift_le (q p : ℕ) [NeZero p] (r : ℝ) (k : ℕ) {ε : ℝ}
    {L : ℕ} (hL : ∀ x y : ℤ → CubeAlphabet q,
      (∀ n : ℤ, n.natAbs ≤ L → x n = y n) → Dynamics.shiftWeightedDist x y < ε)
    {m : ℕ} (hm : 1 ≤ m) :
    Dynamics.widimWith
      (Dynamics.dynDist
        (skewShiftHomeomorph p (stepSubshift q r k)
          (mapsTo_twoSidedShift_stepSubshift q r k).1
          (mapsTo_twoSidedShift_stepSubshift q r k).2)
        skewShiftDist (m * p)) ε ≤
      ((2 * q * (((2 * L + m + 2) / stepLen q r k + 2) *
        (starFinset (stepTemplate q r k)).card) : ℕ) : ℕ∞) := by
  let Sk := stepSkewShift q p r k
  rcases isEmpty_or_nonempty (stepSubshift q r k × ZMod p) with hempty | hne
  · simp
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hmp_pos : 0 < m * p := Nat.mul_pos hm hp_pos
    let Q := (Fin (2 * L + m + 2) → CubeAlphabet q) × ZMod p
    let R : Set Q := Set.range (upperWindowMap q p r k L m)
    let d := 2 * q * (((2 * L + m + 2) / stepLen q r k + 2) *
      (starFinset (stepTemplate q r k)).card)
    have hcomp_Yk : CompactSpace (stepSubshift q r k) :=
      isCompact_iff_compactSpace.mp (isClosed_stepSubshift q r k).isCompact
    have hR_closed : IsClosed R :=
      (isCompact_range (continuous_upperWindowMap q p r k L m)).isClosed
    have _ : CompactSpace R :=
      isCompact_iff_compactSpace.mp (isCompact_range (continuous_upperWindowMap q p r k L m))
    have hρQ : TopologicalSpace.IsCompatibleMetric
        (fun u v : Q ↦ max (dist u.1 v.1) (if u.2 = v.2 then (0 : ℝ) else 1)) :=
      TopologicalSpace.isCompatibleMetric_dist.prod (isCompatibleMetric_zmod p)
    have _ : TopologicalSpace.MetrizableSpace R :=
      (hρQ.comap Topology.IsEmbedding.subtypeVal).metrizableSpace
    let F : Fin (stepLen q r k) × ZMod p → Set R :=
      fun pair ↦ (Subtype.val : R → Q) ⁻¹' windowPiece q p r k L m pair.1 pair.2
    have hF_closed : ∀ pair, IsClosed (F pair) := fun pair ↦
      (isClosed_windowPiece q p r k L m pair.1 pair.2).preimage continuous_subtype_val
    have hF_cov : (⋃ pair : Fin (stepLen q r k) × ZMod p, F pair) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, Set.mem_preimage]
      obtain ⟨pair, hpair⟩ := Set.mem_iUnion.mp (range_upperWindowMap_subset_iUnion q p r k L m y.2)
      exact ⟨pair, hpair⟩
    have hF_dim : ∀ pair, HasCoveringDimLE (F pair) d := fun pair ↦ by
      have hsub_dim : HasCoveringDimLE (R ∩ windowPiece q p r k L m pair.1 pair.2 : Set Q) d :=
        let hcl := hR_closed.inter (isClosed_windowPiece q p r k L m pair.1 pair.2)
        hcl.hasCoveringDimLE_of_subset Set.inter_subset_right
          (hasCoveringDimLE_windowPiece q p r k L m pair.1 pair.2)
      exact ((Set.subtypeInterHomeomorph R (windowPiece q p r k L m pair.1 pair.2)).hasCoveringDimLE
        d).mpr hsub_dim
    have hR_dim : HasCoveringDimLE R d :=
      hasCoveringDimLE_of_finite_closed_cover hF_closed hF_cov hF_dim
    have hf : Dynamics.IsEpsEmbeddingWith (Dynamics.dynDist Sk skewShiftDist (m * p)) ε
        (Set.rangeFactorization (upperWindowMap q p r k L m)) := by
      refine Dynamics.isEpsEmbeddingWith_iff.mpr
        ⟨(continuous_upperWindowMap q p r k L m).subtype_mk _, fun x x' h ↦ ?_⟩
      exact (claim2_eps_embedding q p r k hL hm).lt_of_eq (congrArg Subtype.val h)
    have hρ_dyn : TopologicalSpace.IsCompatibleMetric (Dynamics.dynDist Sk skewShiftDist (m * p)) :=
      (isCompatibleMetric_skewShiftDist (stepSubshift q r k) p).dynDist Sk.continuous hmp_pos
    have hle := (Dynamics.widimWith_le_coveringDim_of_isEpsEmbeddingWith hρ_dyn hf).trans
      (coveringDim_le_iff.mpr hR_dim)
    exact WithBot.coe_le_coe.mp hle

private theorem meanDim_stepSubshift_le (q p : ℕ) [NeZero p] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    Dynamics.meanDim
      (skewShiftHomeomorph p (stepSubshift q r k)
        (mapsTo_twoSidedShift_stepSubshift q r k).1
        (mapsTo_twoSidedShift_stepSubshift q r k).2 :
          stepSubshift q r k × ZMod p → stepSubshift q r k × ZMod p) ≤
      ENNReal.ofReal ((2 * (q : ℝ) / (p : ℝ)) * (r + 1 / (stepLen q r k : ℝ))) := by
  let Sk := stepSkewShift q p r k
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hNk_pos : 0 < stepLen q r k := stepLen_pos q r k
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hNk_real : (0 : ℝ) < (stepLen q r k : ℝ) := Nat.cast_pos.mpr hNk_pos
  have _ : CompactSpace (stepSubshift q r k) :=
    isCompact_iff_compactSpace.mp (isClosed_stepSubshift q r k).isCompact
  rw [Dynamics.meanDim_eq_sSup_meanWidimWith _ (isCompatibleMetric_skewShiftDist _ p)]
  refine sSup_le ?_
  rintro _ ⟨ε, hε, rfl⟩
  obtain ⟨L, hL⟩ := exists_cutoff_shiftWeightedDist_lt_of_eq_on_Icc q hε
  let s_k : ℕ := (starFinset (stepTemplate q r k)).card
  let C : ℝ := 2 * (q : ℝ) * (s_k : ℝ) / (p : ℝ)
  let A : ℝ := (2 * (L : ℝ) + 2) / (stepLen q r k : ℝ) + 2
  let u : ℕ → ℝ := fun n ↦ C * (A / ((n + 1 : ℕ) : ℝ) + 1 / (stepLen q r k : ℝ))
  have hu_tend : Tendsto u atTop (𝓝 (C * (0 + 1 / (stepLen q r k : ℝ)))) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact ((tendsto_const_nhds.div_atTop hnat).add tendsto_const_nhds).const_mul C
  have hseq_tend : Tendsto (fun n : ℕ ↦ (n + 1) * p) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right _ hp_pos) (tendsto_add_atTop_nat 1)
  have htend_lhs :
      Tendsto (fun n : ℕ ↦
          (Dynamics.widimWith (Dynamics.dynDist Sk skewShiftDist ((n + 1) * p)) ε).toENNReal /
            (((n + 1) * p : ℕ) : ℝ≥0∞))
        atTop (𝓝 (Dynamics.meanWidimWith Sk skewShiftDist ε)) :=
    (Dynamics.tendsto_widimWith_dynDist_div_atTop
      (isCompatibleMetric_skewShiftDist _ p) Sk.continuous hε).comp hseq_tend
  have htend_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop
      (𝓝 (ENNReal.ofReal (C * (0 + 1 / (stepLen q r k : ℝ))))) :=
    ENNReal.tendsto_ofReal hu_tend
  have hpt : ∀ n : ℕ,
      (Dynamics.widimWith (Dynamics.dynDist Sk skewShiftDist ((n + 1) * p)) ε).toENNReal /
        (((n + 1) * p : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (u n) := fun n ↦ by
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hnp_pos : 0 < (n + 1) * p := Nat.mul_pos hn1 hp_pos
    have hwid := widimWith_dynDist_stepSubshift_le q p r k hL hn1
    have hle_enn :
        (Dynamics.widimWith (Dynamics.dynDist Sk skewShiftDist ((n + 1) * p)) ε).toENNReal ≤
          ((2 * q * (((2 * L + (n + 1) + 2) / stepLen q r k + 2) * s_k) : ℕ) : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono hwid
    have hdiv_enn :
        (Dynamics.widimWith (Dynamics.dynDist Sk skewShiftDist ((n + 1) * p)) ε).toENNReal /
            (((n + 1) * p : ℕ) : ℝ≥0∞) ≤
          ((2 * q * (((2 * L + (n + 1) + 2) / stepLen q r k + 2) * s_k) : ℕ) : ℝ≥0∞) /
            (((n + 1) * p : ℕ) : ℝ≥0∞) :=
      ENNReal.div_le_div_right hle_enn _
    have hden_pos : (0 : ℝ) < (((n + 1) * p : ℕ) : ℝ) := Nat.cast_pos.mpr hnp_pos
    have hofReal_eq :
        ((2 * q * (((2 * L + (n + 1) + 2) / stepLen q r k + 2) * s_k) : ℕ) : ℝ≥0∞) /
            (((n + 1) * p : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal
            (((2 * q * (((2 * L + (n + 1) + 2) / stepLen q r k + 2) * s_k) : ℕ) : ℝ) /
              (((n + 1) * p : ℕ) : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hdiv_le : (((2 * L + (n + 1) + 2) / stepLen q r k : ℕ) : ℝ) ≤
        ((2 * L + (n + 1) + 2 : ℕ) : ℝ) / (stepLen q r k : ℝ) := by
      rw [le_div_iff₀ hNk_real]
      exact_mod_cast Nat.div_mul_le_self (2 * L + (n + 1) + 2) (stepLen q r k)
    have hn_real : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
    have hC_nn : 0 ≤ C := by positivity
    have hreal_le :
        ((2 * q * (((2 * L + (n + 1) + 2) / stepLen q r k + 2) * s_k) : ℕ) : ℝ) /
            (((n + 1) * p : ℕ) : ℝ) ≤ u n := by
      calc ((2 * q * (((2 * L + (n + 1) + 2) / stepLen q r k + 2) * s_k) : ℕ) : ℝ) /
            (((n + 1) * p : ℕ) : ℝ)
          = C * (((((2 * L + (n + 1) + 2) / stepLen q r k : ℕ) : ℝ) + 2) /
              ((n + 1 : ℕ) : ℝ)) := by
            dsimp [C]
            push_cast
            field_simp [hp_real.ne', hn_real.ne']
        _ ≤ C * ((((2 * L + (n + 1) + 2 : ℕ) : ℝ) / (stepLen q r k : ℝ) + 2) /
              ((n + 1 : ℕ) : ℝ)) := by
            gcongr
        _ = u n := by
            dsimp [u, A]
            have hnum : ((2 * L + (n + 1) + 2 : ℕ) : ℝ) =
                (2 * (L : ℝ) + 2) + ((n + 1 : ℕ) : ℝ) := by
              push_cast
              ring
            rw [hnum]
            field_simp [hNk_real.ne', hn_real.ne']
            ring
    exact hdiv_enn.trans (hofReal_eq ▸ ENNReal.ofReal_le_ofReal hreal_le)
  have hlim_le :
      Dynamics.meanWidimWith Sk skewShiftDist ε ≤
        ENNReal.ofReal (C * (0 + 1 / (stepLen q r k : ℝ))) :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hpt)
  have hstar_le : (s_k : ℝ) / (stepLen q r k : ℝ) ≤ r + 1 / (stepLen q r k : ℝ) :=
    stepStar_ratio_le q hr0 hr1 hk
  have hC_eq : C * (0 + 1 / (stepLen q r k : ℝ)) =
      (2 * (q : ℝ) / (p : ℝ)) * ((s_k : ℝ) / (stepLen q r k : ℝ)) := by
    dsimp [C]
    ring
  have hqp_nn : 0 ≤ 2 * (q : ℝ) / (p : ℝ) := by positivity
  refine hlim_le.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hC_eq]
  exact mul_le_mul_of_nonneg_left hstar_le hqp_nn

/-- Upper bound $\mathrm{mdim}(Y \times \mathbb{Z}_p, S) \le 2 q r / p$ (`main.tex:827-873`). -/
theorem meanDim_toeplitzSkewShift_le (q p : ℕ) [NeZero p] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Dynamics.meanDim
      (skewShiftHomeomorph p (toeplitzSubshift q r)
        (mapsTo_twoSidedShift_toeplitzSubshift q r).1
        (mapsTo_twoSidedShift_toeplitzSubshift q r).2 :
          toeplitzSubshift q r × ZMod p → toeplitzSubshift q r × ZMod p) ≤
      ENNReal.ofReal (2 * (q : ℝ) * r / (p : ℝ)) := by
  let S := toeplitzSkewShift q p r
  have _ : CompactSpace (toeplitzSubshift q r) :=
    isCompact_iff_compactSpace.mp (isCompact_toeplitzSubshift q r)
  have hbound : ∀ n : ℕ,
      Dynamics.meanDim (S : toeplitzSubshift q r × ZMod p → _) ≤
        ENNReal.ofReal ((2 * (q : ℝ) / (p : ℝ)) * (r + 1 / (stepLen q r (n + 1) : ℝ))) := by
    intro n
    let k := n + 1
    have hk : 1 ≤ k := Nat.le_add_left 1 n
    let Sk := stepSkewShift q p r k
    have _ : CompactSpace (stepSubshift q r k) :=
      isCompact_iff_compactSpace.mp (isClosed_stepSubshift q r k).isCompact
    have _ : TopologicalSpace.MetrizableSpace (stepSubshift q r k × ZMod p) :=
      (isCompatibleMetric_skewShiftDist (stepSubshift q r k) p).metrizableSpace
    let incl : (toeplitzSubshift q r × ZMod p) → (stepSubshift q r k × ZMod p) :=
      fun u ↦ (⟨u.1.1, mem_toeplitzSubshift_iff.mp u.1.2 k hk⟩, u.2)
    have hincl_cont : Continuous incl :=
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
    have hincl_inj : Function.Injective incl := by
      rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩ h
      rw [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    have hincl_conj : Function.Semiconj incl S Sk := by
      rintro ⟨y, i⟩
      dsimp only [incl, S, Sk]
      rw [skewShiftHomeomorph_apply, skewShiftHomeomorph_apply]
      split_ifs
      · rfl
      · refine Prod.ext (Subtype.ext ?_) rfl
        dsimp only
        rw [subshiftHomeomorph_coe_apply, subshiftHomeomorph_coe_apply]
    exact (Dynamics.meanDim_le_of_semiconj_injective hincl_cont hincl_inj hincl_conj).trans
      (meanDim_stepSubshift_le q p hr0 hr1 hk)
  have hlen_real : Tendsto (fun n : ℕ ↦ (stepLen q r (n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_stepLen_atTop q r).comp (tendsto_add_atTop_nat 1))
  have htend_real :
      Tendsto (fun n : ℕ ↦ (2 * (q : ℝ) / (p : ℝ)) * (r + 1 / (stepLen q r (n + 1) : ℝ)))
        atTop (𝓝 ((2 * (q : ℝ) / (p : ℝ)) * (r + 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlen_real)).const_mul _
  have htend_enn :
      Tendsto
        (fun n : ℕ ↦
          ENNReal.ofReal ((2 * (q : ℝ) / (p : ℝ)) * (r + 1 / (stepLen q r (n + 1) : ℝ))))
        atTop (𝓝 (ENNReal.ofReal ((2 * (q : ℝ) / (p : ℝ)) * (r + 0)))) :=
    ENNReal.tendsto_ofReal htend_real
  have hlim_eq : (2 * (q : ℝ) / (p : ℝ)) * (r + 0) = 2 * (q : ℝ) * r / (p : ℝ) := by ring
  rw [hlim_eq] at htend_enn
  exact ge_of_tendsto htend_enn (Filter.Eventually.of_forall hbound)

/-! ### 3. Exact Mean Dimension and Conjugacy Corollaries -/

/-- Exact topological mean dimension of the Toeplitz skew-shift system
$(Y \times \mathbb{Z}_p, S)$: $\mathrm{mdim}(Y \times \mathbb{Z}_p, S) = 2 q r / p$. -/
theorem meanDim_toeplitzSkewShift (q p : ℕ) [NeZero p] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Dynamics.meanDim
      (skewShiftHomeomorph p (toeplitzSubshift q r)
        (mapsTo_twoSidedShift_toeplitzSubshift q r).1
        (mapsTo_twoSidedShift_toeplitzSubshift q r).2 :
          toeplitzSubshift q r × ZMod p → toeplitzSubshift q r × ZMod p) =
      ENNReal.ofReal (2 * (q : ℝ) * r / (p : ℝ)) :=
  le_antisymm
    (meanDim_toeplitzSkewShift_le q p hr0 hr1)
    (meanDim_toeplitzSkewShift_ge q p hr0 hr1)

/-- Metric independence of `meanDim_toeplitzSkewShift`: any compatible metric space structure on
$Y \times \mathbb{Z}_p$ inducing the product topology gives the same mean dimension $2 q r / p$. -/
theorem meanDim_toeplitzSkewShift_of_metricSpace (q p : ℕ) [NeZero p] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (m : MetricSpace (toeplitzSubshift q r × ZMod p))
    (hm : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd) :
    @Dynamics.meanDim (toeplitzSubshift q r × ZMod p) m.toUniformSpace.toTopologicalSpace
      (skewShiftHomeomorph p (toeplitzSubshift q r)
        (mapsTo_twoSidedShift_toeplitzSubshift q r).1
        (mapsTo_twoSidedShift_toeplitzSubshift q r).2) =
      ENNReal.ofReal (2 * (q : ℝ) * r / (p : ℝ)) := by
  have heq : @Dynamics.meanDim (toeplitzSubshift q r × ZMod p)
      m.toUniformSpace.toTopologicalSpace
      (skewShiftHomeomorph p (toeplitzSubshift q r)
        (mapsTo_twoSidedShift_toeplitzSubshift q r).1
        (mapsTo_twoSidedShift_toeplitzSubshift q r).2) =
      Dynamics.meanDim
        (skewShiftHomeomorph p (toeplitzSubshift q r)
          (mapsTo_twoSidedShift_toeplitzSubshift q r).1
          (mapsTo_twoSidedShift_toeplitzSubshift q r).2 :
            toeplitzSubshift q r × ZMod p → toeplitzSubshift q r × ZMod p) := by
    congr 1
  exact heq.trans (meanDim_toeplitzSkewShift q p hr0 hr1)

/-- Topological conjugacy transfer: any dynamical system $(Y', T')$ topologically conjugate to
$(Y \times \mathbb{Z}_p, S)$ has mean dimension $2 q r / p$. -/
theorem meanDim_toeplitzSkewShift_of_isTopologicalConjugacy (q p : ℕ) [NeZero p] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    {Y' : Type*} [TopologicalSpace Y'] {T' : Y' → Y'}
    (h : (toeplitzSubshift q r × ZMod p) ≃ₜ Y')
    (hh : h.IsTopologicalConjugacy
      (skewShiftHomeomorph p (toeplitzSubshift q r)
        (mapsTo_twoSidedShift_toeplitzSubshift q r).1
        (mapsTo_twoSidedShift_toeplitzSubshift q r).2) T') :
    Dynamics.meanDim T' = ENNReal.ofReal (2 * (q : ℝ) * r / (p : ℝ)) :=
  (Dynamics.isTopologicallyConjugate_iff.mpr ⟨h, hh⟩).meanDim_eq.symm.trans
    (meanDim_toeplitzSkewShift q p hr0 hr1)

/-- Exact mean dimension $\mathrm{mdim}(Y \times \mathbb{Z}_p, S) = s$ for parameters
$P : \mathrm{SignalParams}\,a\,b\,s$ with $0 < s$. -/
theorem SignalParams.meanDim_toeplitzSkewShift {a b s : ℝ} (P : SignalParams a b s)
    (hs0 : 0 < s) :
    Dynamics.meanDim
      (@skewShiftHomeomorph _ P.p P.neZero_p (toeplitzSubshift P.q P.ratio)
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2 :
          toeplitzSubshift P.q P.ratio × ZMod P.p → toeplitzSubshift P.q P.ratio × ZMod P.p) =
      ENNReal.ofReal s := by
  let _ : NeZero P.p := P.neZero_p
  rw [Papers.arxiv_2204_03902.meanDim_toeplitzSkewShift P.q P.p
    (P.ratio_pos hs0) P.ratio_lt_one, P.two_mul_q_mul_ratio_div_p]

end Papers.arxiv_2204_03902
