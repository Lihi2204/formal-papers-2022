module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.LocalMinPairing
public import Papers.arxiv_2205_14390.Defs
public import Papers.arxiv_2205_14390.NoiselessEstimation
public import Papers.arxiv_2205_14390.OdometryAndSampling

import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.CircleDiagram
import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.IntervalDiagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Odometric Step Estimator Bounds and Noiseless Odometry Sequences (`arXiv:2205.14390v1`)

This module formalizes the empirical step estimator bounds for
$\hat{\gamma}(t) = \sum_{n=1}^N \mathbf{1}_{t_n \le t}$ and the noiseless odometry sequence
construction for *Topological phase estimation method for reparameterized periodic functions* by
Thomas Bonis, Frédéric Chazal, Bertrand Michel, and Wojciech Reise (`arXiv:2205.14390v1`), proved
under standard Lean axioms:

- Perturbed step-estimator error bound $|\gamma(s) - \hat{\gamma}(s)| \le 1 + R$ against a true
  odometric sequence (`abs_sub_odometricStepEstimator_perturbed_le`), specializing at $R = 0$ to
  the exact odometric bound $|\gamma(s) - \hat{\gamma}(s)| \le 1$
  (`abs_sub_odometricStepEstimator_le_one`).
- Direct step-estimator bound $|\gamma(s) - \hat{\gamma}(s)| \le 1 + \eta$ for approximately
  odometric sequences satisfying $|\gamma(u_j) - \gamma(u_i) - (j - i)| \le \eta$
  (`abs_sub_odometricStepEstimator_of_approx_odometric`).
- Combination with Proposition 8 (`thm:odometry`, `odometry_cardinality_and_stability`) giving
  the noisy step-estimator guarantee
  $|\gamma(s) - \hat{\gamma}_k(s)| \le 1 + 2 R(\tau + 2\varepsilon)$
  (`noisy_odometricStepEstimator_bound`), together with an explicit oscillating-noise joint
  non-vacuity witness (`prop_odometry_nonvacuity`).
- Noiseless odometry sequence construction (`noiseless_odometry_sequence`, Remark 3) without
  requiring non-degeneracy of $f$, together with an explicit degenerate non-vacuity witness
  (`noiseless_odometry_degenerate_witness`).
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology

/-! ### Step-estimator index helpers and uniform approximation bounds -/

private lemma odometricStepEstimator_index_bounds {N : ℕ} (u : Fin N → ℝ) (s : ℝ) :
    ∃ k : ℕ, k ≤ N ∧ odometricStepEstimator u s = (k : ℝ) ∧
      (k = 0 ∨ ∃ iMax : Fin N, u iMax ≤ s ∧ k ≤ iMax.1 + 1) ∧
      (k = N ∨ ∃ iMin : Fin N, s < u iMin ∧ iMin.1 ≤ k) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ u i ≤ s
  let k : ℕ := S.card
  have hkN : k ≤ N := (Finset.card_le_univ S).trans_eq (Finset.card_fin N)
  have hest : odometricStepEstimator u s = (k : ℝ) := by
    rw [odometricStepEstimator_apply, Finset.sum_boole]
  refine ⟨k, hkN, hest, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exact Or.inl hk0
    · right
      have hSne : S.Nonempty := Finset.card_pos.mp hkpos
      let iMax : Fin N := S.max' hSne
      refine ⟨iMax, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
      dsimp [k]
      rw [← Finset.card_image_of_injective S Fin.val_injective, ← Finset.card_range (iMax.1 + 1)]
      refine Finset.card_le_card fun m hm ↦ ?_
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
  · rcases eq_or_lt_of_le hkN with hkN_eq | hkN_lt
    · exact Or.inl hkN_eq
    · right
      let T : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ s < u i
      have hTne : T.Nonempty := by
        by_contra hTe
        rw [Finset.not_nonempty_iff_eq_empty] at hTe
        have huniv : Finset.univ ⊆ S := fun i _ ↦ by
          by_contra hiS
          have hnot : ¬ u i ≤ s := fun hle ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
          exact Finset.notMem_empty i
            (hTe ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hnot⟩)
        have hN_le : N ≤ k := (Finset.card_fin N).symm.trans_le (Finset.card_le_card huniv)
        omega
      let iMin : Fin N := T.min' hTne
      refine ⟨iMin, (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2, ?_⟩
      dsimp [k]
      rw [← Finset.card_range iMin.1, ← Finset.card_image_of_injective S Fin.val_injective]
      refine Finset.card_le_card fun m hm ↦ ?_
      have hm_lt : m < iMin.1 := Finset.mem_range.mp hm
      let j : Fin N := ⟨m, hm_lt.trans iMin.2⟩
      refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
      by_contra hjS
      have hnot : ¬ u j ≤ s := fun hle ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
      exact not_le_of_gt hm_lt
        (Finset.min'_le T j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hnot⟩))

/-- **Perturbed step-estimator error bound**: if `t` is an odometric sequence for a
reparametrization $\gamma : [0, 1] \to [0, N]$ and `tHat` takes values in $[0, 1]$ with
$|\gamma(\hat{t}_i) - \gamma(t_i)| \le R$ for all $i \in \mathrm{Fin}\,N$, then for every
$s \in [0, 1]$, $|\gamma(s) - \hat{\gamma}(s)| \le 1 + R$ where
$\hat{\gamma} = \mathrm{odometricStepEstimator}\,\hat{t}$. -/
theorem abs_sub_odometricStepEstimator_perturbed_le {γ : ℝ → ℝ} {N : ℕ} {t tHat : Fin N → ℝ}
    {R : ℝ} (hγ : IsReparametrization γ N) (ht : IsOdometricSequence γ N t)
    (htHat_mem : ∀ i : Fin N, tHat i ∈ Set.Icc 0 1)
    (htHat_err : ∀ i : Fin N, |γ (tHat i) - γ (t i)| ≤ R) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    |γ s - odometricStepEstimator tHat s| ≤ 1 + R := by
  let i₀ : Fin N := ⟨0, hγ.pos⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hγ.pos Nat.one_pos⟩
  have hR : 0 ≤ R := (abs_nonneg _).trans (htHat_err i₀)
  have ht0_ge : 0 ≤ γ (t i₀) := (hγ.mem_Icc_of_mem_Icc (ht.mem_Icc i₀)).1
  have htLast_le : γ (t iLast) ≤ (N : ℝ) := (hγ.mem_Icc_of_mem_Icc (ht.mem_Icc iLast)).2
  have hdiff_last := ht.map_sub_map i₀ iLast
  have hiLast_cast : (iLast.1 : ℝ) = (N : ℝ) - 1 := by
    change ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1; rw [Nat.cast_sub hγ.pos, Nat.cast_one]
  have ht0_le : γ (t i₀) ≤ 1 := by
    rw [hiLast_cast, (by simp [i₀] : (i₀.1 : ℝ) = 0), sub_zero] at hdiff_last; linarith
  have hγs_Icc := hγ.mem_Icc_of_mem_Icc hs
  obtain ⟨k, _, hest, hmax, hmin⟩ := odometricStepEstimator_index_bounds tHat s
  rw [hest]; refine abs_le.mpr ⟨?_, ?_⟩
  · rcases hmax with rfl | ⟨iMax, hiMax_le, hk_le⟩
    · simp only [Nat.cast_zero]; linarith [hγs_Icc.1]
    · have hγ_le := hγ.strictMonoOn.monotoneOn (htHat_mem iMax) hs hiMax_le
      have herr := (abs_le.mp (htHat_err iMax)).1
      have htele := ht.map_sub_map i₀ iMax
      rw [(by simp [i₀] : (i₀.1 : ℝ) = 0), sub_zero] at htele
      have hk_real : (k : ℝ) ≤ (iMax.1 : ℝ) + 1 := by exact_mod_cast hk_le
      linarith
  · rcases hmin with rfl | ⟨iMin, hiMin_gt, hiMin_le⟩
    · linarith [hγs_Icc.2]
    · have hγ_le := hγ.strictMonoOn.monotoneOn hs (htHat_mem iMin) hiMin_gt.le
      have herr := (abs_le.mp (htHat_err iMin)).2
      have htele := ht.map_sub_map i₀ iMin
      rw [(by simp [i₀] : (i₀.1 : ℝ) = 0), sub_zero] at htele
      have hiMin_real : (iMin.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hiMin_le
      linarith

/-- **Exact step-estimator bound for an odometric sequence**: if `t` is an odometric sequence
for a reparametrization $\gamma : [0, 1] \to [0, N]$, then for every $s \in [0, 1]$,
$|\gamma(s) - \hat{\gamma}(s)| \le 1$. -/
theorem abs_sub_odometricStepEstimator_le_one {γ : ℝ → ℝ} {N : ℕ} {t : Fin N → ℝ}
    (hγ : IsReparametrization γ N) (ht : IsOdometricSequence γ N t) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) :
    |γ s - odometricStepEstimator t s| ≤ 1 := by
  simpa using
    abs_sub_odometricStepEstimator_perturbed_le (R := 0) hγ ht ht.mem_Icc (fun i ↦ by simp) hs

/-- **Direct step-estimator bound for an approximately odometric sequence**: if `u : Fin N → ℝ`
lies in $[0, 1]$ and satisfies $|\gamma(u_j) - \gamma(u_i) - (j - i)| \le \eta$ for all
$i, j \in \mathrm{Fin}\,N$, then $|\gamma(s) - \hat{\gamma}(s)| \le 1 + \eta$ for all
$s \in [0, 1]$. -/
theorem abs_sub_odometricStepEstimator_of_approx_odometric {γ : ℝ → ℝ} {N : ℕ} {u : Fin N → ℝ}
    {η : ℝ} (hγ : IsReparametrization γ N) (hu_mem : ∀ i : Fin N, u i ∈ Set.Icc 0 1)
    (hu_diff : ∀ i j : Fin N, |γ (u j) - γ (u i) - ((j.1 : ℝ) - (i.1 : ℝ))| ≤ η)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    |γ s - odometricStepEstimator u s| ≤ 1 + η := by
  let i₀ : Fin N := ⟨0, hγ.pos⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hγ.pos Nat.one_pos⟩
  have hη : 0 ≤ η := (abs_nonneg _).trans (hu_diff i₀ i₀)
  have hu0_ge : 0 ≤ γ (u i₀) := (hγ.mem_Icc_of_mem_Icc (hu_mem i₀)).1
  have huLast_le : γ (u iLast) ≤ (N : ℝ) := (hγ.mem_Icc_of_mem_Icc (hu_mem iLast)).2
  have hγs_Icc := hγ.mem_Icc_of_mem_Icc hs
  obtain ⟨k, _, hest, hmax, hmin⟩ := odometricStepEstimator_index_bounds u s
  rw [hest]; refine abs_le.mpr ⟨?_, ?_⟩
  · rcases hmax with rfl | ⟨iMax, hiMax_le, hk_le⟩
    · simp only [Nat.cast_zero]; linarith [hγs_Icc.1]
    · have hγ_le := hγ.strictMonoOn.monotoneOn (hu_mem iMax) hs hiMax_le
      have hlow := (abs_le.mp (hu_diff i₀ iMax)).1
      rw [(by simp [i₀] : (i₀.1 : ℝ) = 0), sub_zero] at hlow
      have hk_real : (k : ℝ) ≤ (iMax.1 : ℝ) + 1 := by exact_mod_cast hk_le
      linarith
  · rcases hmin with rfl | ⟨iMin, hiMin_gt, hiMin_le⟩
    · linarith [hγs_Icc.2]
    · have hγ_le := hγ.strictMonoOn.monotoneOn hs (hu_mem iMin) hiMin_gt.le
      have hlow := (abs_le.mp (hu_diff iMin iLast)).1
      have hiLast_cast : (iLast.1 : ℝ) = (N : ℝ) - 1 := by
        change ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1; rw [Nat.cast_sub hγ.pos, Nat.cast_one]
      rw [hiLast_cast] at hlow
      have hiMin_real : (iMin.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hiMin_le
      linarith

/-- **Noisy step-estimator bound**: for a continuous $1$-periodic function $f$ with finitely many
local extrema on $[0, 1]$ and $f(x) \le f(0)$ for all $x$, a reparametrization
$\gamma : [0, 1] \to [0, N]$, and continuous noise $W$ on $[0, 1]$ with $|W(t)| \le \varepsilon$
such that $S(t) = f(\gamma(t)) + W(t)$ has finitely many local extrema on $[0, 1]$, if
$\delta \le \delta(D(f \circ \gamma))$, $0 \le \varepsilon$, $2\varepsilon < \tau$, and
$\tau < \delta / 3$, then for any strictly increasing enumeration
$\hat{t} : \mathrm{Fin}(NK) \to \mathbb{R}$ of
$\hat{\mathcal{C}}_\tau = \mathrm{prominentLocalMinSet}\,S\,\tau$ and any $k \in \mathrm{Fin}\,K$,
the step estimator built from $(\hat{t}_{nK + k})_{n = 0}^{N - 1}$ approximates $\gamma$ uniformly
on $[0, 1]$ up to $1 + 2 R(\tau + 2\varepsilon)$. -/
theorem noisy_odometricStepEstimator_bound {f γ W : ℝ → ℝ} {N : ℕ} {δ ε τ : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hf_max : ∀ x, f x ≤ f 0)
    (hf_fin : HasFiniteLocalExtremaOn 0 1 f) (hγ : IsReparametrization γ N)
    (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hS_fin : HasFiniteLocalExtremaOn 0 1 (noisySignal f γ W))
    (hε_nonneg : 0 ≤ ε) (hW_bound : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hετ : 2 * ε < τ) (hτδ : τ < δ / 3) :
    let K := Nat.card (LocalMinSet 0 1 f)
    ∀ (tHat : Fin (N * K) → ℝ), StrictMono tHat →
      Set.range tHat = prominentLocalMinSet (noisySignal f γ W) τ →
      ∀ (k : Fin K) {s : ℝ}, s ∈ Set.Icc 0 1 →
        |γ s - odometricStepEstimator
          (fun n : Fin N ↦ tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) s| ≤
          1 + 2 * odometryEscapeBound f (τ + 2 * ε) := by
  intro K tHat htHat_mono htHat_range k s hs
  obtain ⟨_, _, hord⟩ := odometry_cardinality_and_stability hf_per hf_cont hf_max
    ((hasFiniteLocalExtremaOn_iff 0 1 f).mp hf_fin) hγ hW_cont
    ((hasFiniteLocalExtremaOn_iff 0 1 (noisySignal f γ W)).mp hS_fin)
    hε_nonneg hW_bound hδ_le hετ hτδ
  obtain ⟨hnoncum, _⟩ := hord tHat htHat_mono htHat_range
  let subseq : Fin N → ℝ := fun n ↦ tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩
  have hsub_mem : ∀ n : Fin N, subseq n ∈ Set.Icc 0 1 := fun n ↦ by
    have hmem_prom : subseq n ∈ prominentLocalMinSet (noisySignal f γ W) τ :=
      htHat_range ▸ ⟨⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩, rfl⟩
    exact (mem_localMinSet_iff.mp (prominentLocalMinSet_subset_localMinSet _ _ hmem_prom)).1
  exact abs_sub_odometricStepEstimator_of_approx_odometric hγ hsub_mem
    (fun i j ↦ hnoncum j i k) hs

/-! ### Private helpers for noiseless periodic local minima -/

private lemma strictMono_fin_unique {m : ℕ} {a b : Fin m → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) (hrange : Set.range a = Set.range b) : a = b := by
  have hmain : ∀ k : ℕ, ∀ hk : k < m, a ⟨k, hk⟩ = b ⟨k, hk⟩ := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin m := ⟨k, hk⟩
      have ⟨j, hj⟩ : a i ∈ Set.range b := hrange ▸ Set.mem_range_self i
      have ⟨i', hi'⟩ : b i ∈ Set.range a := hrange.symm ▸ Set.mem_range_self i
      have hle₁ : i.1 ≤ j.1 := by
        by_contra hlt; push Not at hlt
        have hjlt : j < i := Fin.mk_lt_mk.mpr hlt
        have h_eq : a j = b j := ih j.1 hlt j.2
        linarith [ha hjlt]
      have hle₂ : j.1 ≤ i.1 := by
        by_contra hlt; push Not at hlt
        have hilt : i < j := Fin.mk_lt_mk.mpr hlt
        have h_lt_b : b i < b j := hb hilt
        have hi'_lt : i' < i := ha.lt_iff_lt.mp (by linarith)
        have h_eq : a i' = b i' := ih i'.1 (show i'.1 < k from hi'_lt) i'.2
        linarith [hb hi'_lt]
      have hij : i = j := Fin.ext (le_antisymm hle₁ hle₂)
      rw [← hij] at hj
      exact hj.symm
  ext i; exact hmain i.1 i.2

private lemma not_const_Icc_of_periodic_finite_extrema {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_fin : HasFiniteLocalExtremaOn 0 1 f)
    {a b : ℝ} (hab : a < b) (hconst : ∀ x ∈ Set.Icc a b, f x = f a) : False := by
  let k : ℤ := ⌊a⌋
  let a' : ℝ := a - (k : ℝ)
  let b' : ℝ := min 1 (b - (k : ℝ))
  have ha'0 : 0 ≤ a' := sub_nonneg.mpr (Int.floor_le a)
  have ha'1 : a' < 1 := by dsimp [a']; linarith [Int.lt_floor_add_one a]
  have ha'b' : a' < b' := lt_min ha'1 (by dsimp [a']; linarith)
  have hshift : ∀ y : ℝ, f (y + (k : ℝ)) = f y := fun y ↦ by simpa using hf_per.int_mul k y
  refine not_const_Icc_of_finite_localExtrema ((hasFiniteLocalExtremaOn_iff 0 1 f).mp hf_fin)
    ha'0 ha'b' (min_le_left _ _) fun y hy ↦ ?_
  have hyb : y ≤ b - (k : ℝ) := hy.2.trans (min_le_right _ _)
  have hy_ab : y + (k : ℝ) ∈ Set.Icc a b :=
    ⟨by dsimp [a'] at hy; linarith [hy.1], by linarith⟩
  have ha_ab : a' + (k : ℝ) ∈ Set.Icc a b :=
    ⟨by dsimp [a']; linarith, by dsimp [a']; linarith⟩
  calc
    f y = f (y + (k : ℝ)) := (hshift y).symm
    _ = f a := hconst _ hy_ab
    _ = f (a' + (k : ℝ)) := (hconst _ ha_ab).symm
    _ = f a' := hshift a'

private lemma ne_map_zero_of_localMinSet_comp_reparam {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_max : ∀ x, f x ≤ f 0)
    (hf_fin : HasFiniteLocalExtremaOn 0 1 f) (hγ : IsReparametrization γ N)
    {t : ℝ} (ht : t ∈ LocalMinSet 0 1 (f ∘ γ)) : f (γ t) ≠ f 0 := by
  intro hft
  obtain ⟨htIcc, htmin⟩ := mem_localMinSet_iff.mp ht
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at htmin
  rcases htmin with ⟨r, hr_pos, hr_sub⟩
  let a₁ : ℝ := max 0 (t - r / 2)
  let b₁ : ℝ := min 1 (t + r / 2)
  have ha₁b₁ : a₁ < b₁ := by
    by_cases ht0 : t = 0
    · subst ht0
      rw [show a₁ = 0 from max_eq_left (by linarith)]
      exact lt_min zero_lt_one (by linarith)
    · exact (max_lt (lt_of_le_of_ne htIcc.1 (Ne.symm ht0)) (by linarith)).trans_le
        (le_min htIcc.2 (by linarith))
  have hsub_Icc : Set.Icc a₁ b₁ ⊆ Set.Icc 0 1 := fun s hs ↦
    ⟨(le_max_left 0 _).trans hs.1, hs.2.trans (min_le_left 1 _)⟩
  have hsub_ball : ∀ s ∈ Set.Icc a₁ b₁, s ∈ Metric.ball t r := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (t - r / 2)).trans hs.1],
      by linarith [hs.2.trans (min_le_right 1 (t + r / 2))]⟩
  have ha₁_Icc := hsub_Icc ⟨le_rfl, ha₁b₁.le⟩
  refine not_const_Icc_of_periodic_finite_extrema hf_per hf_fin
    (hγ.strictMonoOn ha₁_Icc (hsub_Icc ⟨ha₁b₁.le, le_rfl⟩) ha₁b₁) fun x hx ↦ ?_
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ha₁b₁.le (hγ.continuousOn.mono hsub_Icc) hx
  have hfs0 : f (γ s) = f 0 :=
    le_antisymm (hf_max (γ s)) (hft ▸ hr_sub ⟨hsub_ball s hs_mem, hsub_Icc hs_mem⟩)
  have hfa0 : f (γ a₁) = f 0 :=
    le_antisymm (hf_max (γ a₁)) (hft ▸ hr_sub ⟨hsub_ball a₁ ⟨le_rfl, ha₁b₁.le⟩, ha₁_Icc⟩)
  rw [← hs_eq, hfs0, hfa0]

private lemma localMinSet_subset_Ioo {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_max : ∀ x, f x ≤ f 0) (hf_fin : HasFiniteLocalExtremaOn 0 1 f)
    {u : ℝ} (hu : u ∈ LocalMinSet 0 1 f) : u ∈ Set.Ioo 0 1 := by
  have hγid : IsReparametrization id 1 :=
    (isReparametrization_iff id 1).mpr
      ⟨by norm_num, strictMono_id.strictMonoOn _, continuous_id.continuousOn, rfl, by norm_num⟩
  have hne : f u ≠ f 0 :=
    ne_map_zero_of_localMinSet_comp_reparam hf_per hf_max hf_fin hγid hu
  have huIcc := (mem_localMinSet_iff.mp hu).1
  have hf1 : f 1 = f 0 := by simpa using hf_per 0
  exact ⟨lt_of_le_of_ne huIcc.1 fun h0 ↦ hne (h0 ▸ rfl),
    lt_of_le_of_ne huIcc.2 fun h1 ↦ hne (by rw [h1, hf1])⟩

private lemma mem_localMinSet_comp_reparam_iff_exists {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_max : ∀ x, f x ≤ f 0)
    (hf_fin : HasFiniteLocalExtremaOn 0 1 f) (hγ : IsReparametrization γ N) {t : ℝ} :
    t ∈ LocalMinSet 0 1 (f ∘ γ) ↔
      ∃ (n : Fin N) (u : LocalMinSet 0 1 f), t = reparamInv γ N (u.1 + (n.1 : ℝ)) := by
  have hshift : ∀ (m : ℕ) (y : ℝ), f (y + (m : ℝ)) = f y := fun m y ↦ by
    simpa using hf_per.nat_mul m y
  constructor
  · intro ht
    have htIcc := (mem_localMinSet_iff.mp ht).1
    have hne := ne_map_zero_of_localMinSet_comp_reparam hf_per hf_max hf_fin hγ ht
    have ht_oo : t ∈ Set.Ioo 0 1 :=
      ⟨lt_of_le_of_ne htIcc.1 fun h0 ↦ hne (by rw [← h0, hγ.map_zero]),
       lt_of_le_of_ne htIcc.2 fun h1 ↦ hne (by rw [h1, hγ.map_one]; simpa using hshift N 0)⟩
    have hγt_oo : γ t ∈ Set.Ioo 0 (N : ℝ) :=
      ⟨hγ.map_zero ▸ hγ.strictMonoOn ⟨le_rfl, zero_le_one⟩ htIcc ht_oo.1,
       hγ.map_one ▸ hγ.strictMonoOn htIcc ⟨zero_le_one, le_rfl⟩ ht_oo.2⟩
    let n : Fin N := ⟨⌊γ t⌋₊, (Nat.floor_lt hγt_oo.1.le).mpr hγt_oo.2⟩
    let u : ℝ := γ t - (n.1 : ℝ)
    have hun : u + (n.1 : ℝ) = γ t := by dsimp [u]; ring
    have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le hγt_oo.1.le)
    have hu1 : u < 1 := by dsimp [u, n]; linarith [Nat.lt_floor_add_one (γ t)]
    have hu_ne0 : u ≠ 0 := fun hu_eq ↦ by
      have hγt_eq : γ t = 0 + (n.1 : ℝ) := by dsimp [u] at hu_eq; linarith
      exact hne (by rw [hγt_eq, hshift n.1 0])
    have hu_oo : u ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne hu0 hu_ne0.symm, hu1⟩
    have hmin_fg : IsLocalMin (f ∘ γ) t :=
      (mem_localMinSet_iff.mp ht).2.isLocalMin (Icc_mem_nhds ht_oo.1 ht_oo.2)
    have hcont_inv : ContinuousAt (reparamInv γ N) (u + (n.1 : ℝ)) := by
      rw [hun]; exact hγ.continuousOn_reparamInv.continuousAt (Icc_mem_nhds hγt_oo.1 hγt_oo.2)
    have hadd_cont : ContinuousAt (fun y : ℝ ↦ y + (n.1 : ℝ)) u := by fun_prop
    have hcont_g : ContinuousAt (fun y : ℝ ↦ reparamInv γ N (y + (n.1 : ℝ))) u :=
      ContinuousAt.comp (g := reparamInv γ N) (f := fun y : ℝ ↦ y + (n.1 : ℝ)) hcont_inv hadd_cont
    have hg_val : reparamInv γ N (u + (n.1 : ℝ)) = t := by
      rw [hun]; exact hγ.reparamInv_apply_self htIcc
    have htend : Filter.Tendsto (fun y : ℝ ↦ reparamInv γ N (y + (n.1 : ℝ))) (nhds u) (nhds t) :=
      hg_val ▸ hcont_g.tendsto
    have hev_Icc : ∀ᶠ y in nhds u, y + (n.1 : ℝ) ∈ Set.Icc 0 (N : ℝ) :=
      ((continuousAt_id.add continuousAt_const).tendsto)
        (Icc_mem_nhds (hun ▸ hγt_oo).1 (hun ▸ hγt_oo).2)
    have hmin_f : IsLocalMin f u := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [htend hmin_fg, hev_Icc] with y hy hyIcc
      have hval : f (γ t) ≤ f (γ (reparamInv γ N (y + (n.1 : ℝ)))) := hy
      rwa [hγ.apply_reparamInv hyIcc, hshift n.1 y, ← hun, hshift n.1 u] at hval
    exact ⟨n, ⟨u, mem_localMinSet_iff.mpr ⟨⟨hu_oo.1.le, hu_oo.2.le⟩, hmin_f.isLocalMinOn _⟩⟩,
      hg_val.symm⟩
  · rintro ⟨n, u, rfl⟩
    let s₀ : ℝ := reparamInv γ N (u.1 + (n.1 : ℝ))
    have hu_oo := localMinSet_subset_Ioo hf_per hf_max hf_fin u.2
    have hx_oo : u.1 + (n.1 : ℝ) ∈ Set.Ioo 0 (N : ℝ) :=
      ⟨by linarith [hu_oo.1, Nat.cast_nonneg (α := ℝ) n.1],
       by linarith [hu_oo.2, show (n.1 : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast n.2]⟩
    have hx_Icc : u.1 + (n.1 : ℝ) ∈ Set.Icc 0 (N : ℝ) := ⟨hx_oo.1.le, hx_oo.2.le⟩
    have hs₀_Icc : s₀ ∈ Set.Icc 0 1 := hγ.reparamInv_mem_Icc hx_Icc
    have hγs₀ : γ s₀ = u.1 + (n.1 : ℝ) := hγ.apply_reparamInv hx_Icc
    have hs₀_oo : s₀ ∈ Set.Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne hs₀_Icc.1 fun h0 ↦ ?_, lt_of_le_of_ne hs₀_Icc.2 fun h1 ↦ ?_⟩
      · have heq := congrArg γ h0; rw [hγ.map_zero, hγs₀] at heq; linarith [hx_oo.1]
      · have heq := congrArg γ h1; rw [hγs₀, hγ.map_one] at heq; linarith [hx_oo.2]
    have hmin_u := (mem_localMinSet_iff.mp u.2).2.isLocalMin (Icc_mem_nhds hu_oo.1 hu_oo.2)
    have hcont_sub : ContinuousAt (fun s : ℝ ↦ γ s - (n.1 : ℝ)) s₀ :=
      (hγ.continuousOn.continuousAt (Icc_mem_nhds hs₀_oo.1 hs₀_oo.2)).sub continuousAt_const
    have htend : Filter.Tendsto (fun s : ℝ ↦ γ s - (n.1 : ℝ)) (nhds s₀) (nhds u.1) := by
      have h := hcont_sub.tendsto
      rwa [show γ s₀ - (n.1 : ℝ) = u.1 by rw [hγs₀]; ring] at h
    have hmin_fg : IsLocalMin (f ∘ γ) s₀ := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [htend hmin_u] with s hs
      have h1 : f u.1 ≤ f (γ s - (n.1 : ℝ)) := hs
      have h2 : f (γ s - (n.1 : ℝ)) = f (γ s) := by
        simpa [sub_add_cancel] using (hshift n.1 (γ s - (n.1 : ℝ))).symm
      change f (γ s₀) ≤ f (γ s)
      rw [hγs₀, hshift n.1 u.1]
      exact h1.trans_eq h2
    exact mem_localMinSet_iff.mpr ⟨hs₀_Icc, hmin_fg.isLocalMinOn _⟩

/-! ### Noiseless odometry sequence construction (`Remark 3`) and non-vacuity witness -/

/-- **Noiseless odometry sequence construction**: for any continuous $1$-periodic function $f$
with finitely many local extrema on $[0, 1]$ and $f(x) \le f(0)$ for all $x$ (without assuming
non-degeneracy of $f$), and any reparametrization $\gamma : [0, 1] \to [0, N]$:

1. $K = |\mathrm{LocalMinSet}(0, 1, f)| > 0$;
2. $\mathrm{LocalMinSet}(0, 1, f \circ \gamma)$ is finite of cardinality $NK$;
3. For any strictly increasing enumeration `tOrd : Fin (N * K) → ℝ` of
   $\mathrm{LocalMinSet}(0, 1, f \circ \gamma)$ and every $k \in \mathrm{Fin}\,K$, the
   subsequence $n \mapsto \mathtt{tOrd}(n K + k)$ is an exact odometric sequence for $\gamma$
   and its step estimator satisfies $|\gamma(s) - \hat{\gamma}(s)| \le 1$ on $[0, 1]$. -/
theorem noiseless_odometry_sequence {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hf_max : ∀ x, f x ≤ f 0)
    (hf_fin : HasFiniteLocalExtremaOn 0 1 f) (hγ : IsReparametrization γ N) :
    let K := Nat.card (LocalMinSet 0 1 f)
    0 < K ∧ (LocalMinSet 0 1 (f ∘ γ)).Finite ∧
      Nat.card (LocalMinSet 0 1 (f ∘ γ)) = N * K ∧
      (∃ t : Fin (N * K) → ℝ, StrictMono t ∧ Set.range t = LocalMinSet 0 1 (f ∘ γ) ∧
        ∀ (tOrd : Fin (N * K) → ℝ), StrictMono tOrd →
          Set.range tOrd = LocalMinSet 0 1 (f ∘ γ) →
          ∀ k : Fin K,
            IsOdometricSequence γ N
              (fun n : Fin N ↦ tOrd ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) ∧
            ∀ s ∈ Set.Icc 0 1,
              |γ s - odometricStepEstimator
                (fun n : Fin N ↦ tOrd ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) s| ≤ 1) := by
  classical
  intro K
  have hmin_fin : (LocalMinSet 0 1 f).Finite :=
    ((hasFiniteLocalExtremaOn_iff 0 1 f).mp hf_fin).subset fun x hx ↦
      ⟨(mem_localMinSet_iff.mp hx).1, Or.inl (mem_localMinSet_iff.mp hx).2⟩
  obtain ⟨e_f, _⟩ := exists_bijection_localMin_slots_circleSublevelDiagram_zero_one
    hf_per hf_cont hf_fin fun x _ ↦ hf_max x
  have hK_pos : 0 < K := by
    obtain ⟨p₀, hp₀⟩ := nonempty_supp_circleSublevelDiagram hf_per hf_cont hf_fin
    have hfinSub : Finite (LocalMinSet 0 1 f) := hmin_fin.to_subtype
    have hfinSlot : Finite (circleSublevelDiagram f).Slot := Finite.of_equiv _ e_f
    simpa [K, ← Nat.card_congr e_f] using Nat.card_pos_iff.mpr ⟨⟨p₀, ⟨0, hp₀⟩⟩, hfinSlot⟩
  have hK_eq : hmin_fin.toFinset.card = K :=
    (Set.ncard_eq_toFinset_card (LocalMinSet 0 1 f) hmin_fin).symm.trans
      (Nat.card_coe_set_eq (LocalMinSet 0 1 f)).symm
  let xEmb : Fin K ↪o ℝ := hmin_fin.toFinset.orderEmbOfFin hK_eq
  have hx_mem : ∀ k : Fin K, xEmb k ∈ LocalMinSet 0 1 f := fun k ↦
    hmin_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hmin_fin.toFinset hK_eq k)
  have hx_oo : ∀ k : Fin K, xEmb k ∈ Set.Ioo 0 1 := fun k ↦
    localMinSet_subset_Ioo hf_per hf_max hf_fin (hx_mem k)
  let nOf : Fin (N * K) → Fin N := fun i ↦ ⟨i.1 / K, Nat.div_lt_of_lt_mul (mul_comm N K ▸ i.2)⟩
  let kOf : Fin (N * K) → Fin K := fun i ↦ ⟨i.1 % K, Nat.mod_lt i.1 hK_pos⟩
  have hidx_eq : ∀ (n : Fin N) (k : Fin K),
      nOf ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩ = n ∧
      kOf ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩ = k := fun n k ↦
    ⟨Fin.ext (by
        change (n.1 * K + k.1) / K = n.1
        rw [mul_comm n.1 K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt k.2, add_zero]),
     Fin.ext (by
        change (n.1 * K + k.1) % K = k.1
        rw [mul_comm n.1 K, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2])⟩
  let x₀ : Fin (N * K) → ℝ := fun i ↦ xEmb (kOf i) + ((nOf i).1 : ℝ)
  have hx₀_Icc : ∀ i : Fin (N * K), x₀ i ∈ Set.Icc 0 (N : ℝ) := fun i ↦
    ⟨by linarith [(hx_oo (kOf i)).1, Nat.cast_nonneg (α := ℝ) (nOf i).1],
     by linarith [(hx_oo (kOf i)).2,
       show ((nOf i).1 : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast (nOf i).2]⟩
  let t₀ : Fin (N * K) → ℝ := fun i ↦ reparamInv γ N (x₀ i)
  have ht₀_mono : StrictMono t₀ := fun i j hij ↦ by
    refine hγ.strictMonoOn_reparamInv (hx₀_Icc i) (hx₀_Icc j) ?_
    rcases eq_or_lt_of_le (Nat.div_le_div_right hij.le) with hdiv_eq | hdiv_lt
    · have hmod_lt : i.1 % K < j.1 % K := by
        have hi := Nat.div_add_mod i.1 K; have hj := Nat.div_add_mod j.1 K
        have hij_val : i.1 < j.1 := hij; rw [hdiv_eq] at hi; omega
      have hk_lt : kOf i < kOf j := Fin.mk_lt_mk.mpr hmod_lt
      have hx_lt := xEmb.strictMono hk_lt
      dsimp [x₀, nOf]; rw [hdiv_eq]; linarith
    · have hstep : ((nOf i).1 : ℝ) + 1 ≤ ((nOf j).1 : ℝ) := by
        change ((i.1 / K : ℕ) : ℝ) + 1 ≤ ((j.1 / K : ℕ) : ℝ)
        exact_mod_cast Nat.add_one_le_iff.mpr hdiv_lt
      dsimp [x₀]; linarith [(hx_oo (kOf i)).2, (hx_oo (kOf j)).1]
  have ht₀_range : Set.range t₀ = LocalMinSet 0 1 (f ∘ γ) := by
    ext t
    rw [mem_localMinSet_comp_reparam_iff_exists hf_per hf_max hf_fin hγ]
    refine ⟨by rintro ⟨i, rfl⟩; exact ⟨nOf i, ⟨xEmb (kOf i), hx_mem (kOf i)⟩, rfl⟩, ?_⟩
    rintro ⟨n, u, rfl⟩
    have hu_range : u.1 ∈ Set.range xEmb := by
      rw [Finset.range_orderEmbOfFin]; exact hmin_fin.mem_toFinset.mpr u.2
    rcases hu_range with ⟨k, hk⟩
    refine ⟨⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩, ?_⟩
    change reparamInv γ N (xEmb (kOf _) + ((nOf _).1 : ℝ)) = _
    rw [(hidx_eq n k).1, (hidx_eq n k).2, hk]
  have hfin_comp : (LocalMinSet 0 1 (f ∘ γ)).Finite := ht₀_range ▸ Set.finite_range t₀
  have hcard_comp : Nat.card (LocalMinSet 0 1 (f ∘ γ)) = N * K := by
    rw [← ht₀_range, Nat.card_congr (Equiv.ofInjective t₀ ht₀_mono.injective).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨hK_pos, hfin_comp, hcard_comp, t₀, ht₀_mono, ht₀_range,
    fun tOrd htOrd_mono htOrd_range k ↦ ?_⟩
  have htOrd_eq := strictMono_fin_unique htOrd_mono ht₀_mono (htOrd_range.trans ht₀_range.symm)
  let seq : Fin N → ℝ := fun n ↦ tOrd ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩
  have hseq_eq : ∀ n : Fin N, seq n = reparamInv γ N (xEmb k + (n.1 : ℝ)) := fun n ↦ by
    dsimp [seq]; rw [htOrd_eq]
    change reparamInv γ N (xEmb (kOf _) + ((nOf _).1 : ℝ)) = _
    rw [(hidx_eq n k).1, (hidx_eq n k).2]
  have hx_Icc : ∀ n : Fin N, xEmb k + (n.1 : ℝ) ∈ Set.Icc 0 (N : ℝ) := fun n ↦
    ⟨by linarith [(hx_oo k).1, Nat.cast_nonneg (α := ℝ) n.1],
     by linarith [(hx_oo k).2, show (n.1 : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast n.2]⟩
  have hodo : IsOdometricSequence γ N seq := by
    rw [isOdometricSequence_iff]
    refine ⟨fun n ↦ hseq_eq n ▸ hγ.reparamInv_mem_Icc (hx_Icc n), fun n hn ↦ ?_⟩
    rw [hseq_eq ⟨n.1 + 1, hn⟩, hseq_eq n,
      hγ.apply_reparamInv (hx_Icc ⟨n.1 + 1, hn⟩), hγ.apply_reparamInv (hx_Icc n)]
    push_cast; ring
  exact ⟨hodo, fun s hs ↦ abs_sub_odometricStepEstimator_le_one hγ hodo hs⟩

private lemma strictAntiOn_cos_two_pi :
    StrictAntiOn (fun x ↦ Real.cos (2 * Real.pi * x)) (Set.Icc 0 (1 / 2)) :=
  fun _ hx _ hy hxy ↦ by
  dsimp only
  exact Real.strictAntiOn_cos ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
    (mul_lt_mul_of_pos_left hxy (by positivity))

private lemma strictMonoOn_cos_two_pi :
    StrictMonoOn (fun x ↦ Real.cos (2 * Real.pi * x)) (Set.Icc (1 / 2) 1) :=
  fun x hx y hy hxy ↦ by
  dsimp only
  rw [← Real.cos_two_pi_sub (2 * Real.pi * x), ← Real.cos_two_pi_sub (2 * Real.pi * y)]
  exact Real.strictAntiOn_cos
    ⟨by nlinarith [hy.2, Real.pi_pos], by nlinarith [hy.1, Real.pi_pos]⟩
    ⟨by nlinarith [hx.2, Real.pi_pos], by nlinarith [hx.1, Real.pi_pos]⟩
    (by nlinarith [Real.pi_pos])

private lemma cos_two_pi_hasFiniteLocalExtremaOn :
    HasFiniteLocalExtremaOn 0 1 (fun x ↦ Real.cos (2 * Real.pi * x)) := by
  let z : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hz : StrictMono z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [z]; norm_num)
  rw [hasFiniteLocalExtremaOn_iff]
  refine finite_localExtrema_of_strictMono_partition (rfl : z 0 = 0) (rfl : z (Fin.last 2) = 1)
    hz fun j ↦ ?_
  fin_cases j <;> dsimp [z]
  · exact Or.inr strictAntiOn_cos_two_pi
  · exact Or.inl strictMonoOn_cos_two_pi

private lemma circleSublevelDiagram_cos_two_pi :
    circleSublevelDiagram (fun x ↦ Real.cos (2 * Real.pi * x)) =
      LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
  let g : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hg_per : Function.Periodic g 1 := fun x ↦ by
    dsimp [g]; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hg_cont : Continuous g := by fun_prop
  have hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ g 0 := fun x _ ↦ by
    dsimp [g]; rw [mul_zero, Real.cos_zero]; exact Real.cos_le_one _
  let z : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hz : StrictMono z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [z]; norm_num)
  rw [circleSublevelDiagram_eq_sublevelDiagram_zero_one hg_per hg_cont hg0,
    sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone zero_le_one hg_cont.continuousOn
      (rfl : z 0 = 0) (rfl : z (Fin.last 2) = 1) hz.monotone fun j ↦ by
        fin_cases j <;> dsimp [z]
        · exact Or.inr strictAntiOn_cos_two_pi.antitoneOn
        · exact Or.inl strictMonoOn_cos_two_pi.monotoneOn]
  have hv_eq : (fun i : Fin 3 ↦ g (z i)) = ![1, -1, 1] := by
    funext i; fin_cases i <;> dsimp [g, z]
    · simp
    · rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    · simp
  change gridDiagram (fun i : Fin 3 ↦ g (z i)) = _
  rw [hv_eq]
  classical
  refine eq_of_rectCount_eq fun r s hrs ↦ ?_
  rw [rectCount_gridDiagram_alternating (K := 0) (pts := fun _ ↦ (-1, 1))
    (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun k ↦ by fin_cases k; rfl) (fun k ↦ by fin_cases k; rfl) rfl hrs,
    LocallyFiniteDiagram.rectCount_single (by norm_num) hrs, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_one]

/-- **Degenerate noiseless odometry non-vacuity witness**: the degenerate $1$-periodic function
$f(x) = \cos(4\pi x)$ (`diagramGcd (circleSublevelDiagram f) = 2`) and the linear
reparametrization $\gamma(t) = 3 t$ ($N = 3$) satisfy all hypotheses of
`noiseless_odometry_sequence`, giving $K = 2$ and
$|\mathrm{LocalMinSet}(0, 1, f \circ \gamma)| = 6$. -/
theorem noiseless_odometry_degenerate_witness :
    let f : ℝ → ℝ := fun x ↦ Real.cos (4 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 3 * t
    Function.Periodic f 1 ∧ Continuous f ∧ (∀ x, f x ≤ f 0) ∧
      HasFiniteLocalExtremaOn 0 1 f ∧ IsReparametrization γ 3 ∧
      diagramGcd (circleSublevelDiagram f) = 2 ∧ ¬ IsNonDegeneratePeriodic f ∧
      Nat.card (LocalMinSet 0 1 f) = 2 ∧
      Nat.card (LocalMinSet 0 1 (f ∘ γ)) = 6 ∧
      (∃ t : Fin 6 → ℝ, StrictMono t ∧ Set.range t = LocalMinSet 0 1 (f ∘ γ) ∧
        ∀ (tOrd : Fin 6 → ℝ), StrictMono tOrd →
          Set.range tOrd = LocalMinSet 0 1 (f ∘ γ) →
          ∀ k : Fin 2,
            IsOdometricSequence γ 3
              (fun n : Fin 3 ↦ tOrd ⟨n.1 * 2 + k.1, by nlinarith [n.2, k.2]⟩) ∧
            ∀ s ∈ Set.Icc 0 1,
              |γ s - odometricStepEstimator
                (fun n : Fin 3 ↦ tOrd ⟨n.1 * 2 + k.1, by nlinarith [n.2, k.2]⟩) s| ≤ 1) := by
  intro f γ
  let g : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hg_per : Function.Periodic g 1 := fun x ↦ by
    dsimp [g]; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hg_cont : Continuous g := by fun_prop
  have hg_fin : HasFiniteLocalExtremaOn 0 1 g := cos_two_pi_hasFiniteLocalExtremaOn
  have hf_eq : f = fun t ↦ g ((2 : ℝ) * t) := by ext t; dsimp [f, g]; ring_nf
  have hf_per : Function.Periodic f 1 := fun x ↦ by
    dsimp [f]
    rw [show 4 * Real.pi * (x + 1) = 4 * Real.pi * x + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hf_cont : Continuous f := by fun_prop
  have hf_max : ∀ x, f x ≤ f 0 := fun x ↦ by
    dsimp [f]; rw [mul_zero, Real.cos_zero]; exact Real.cos_le_one _
  have hf_fin : HasFiniteLocalExtremaOn 0 1 f := hf_eq ▸ hg_fin.comp_mul_nat hg_per (by norm_num)
  have hγ : IsReparametrization γ 3 := by
    rw [isReparametrization_iff]
    exact ⟨by norm_num, fun _ _ _ _ hxy ↦ by dsimp [γ]; linarith, by fun_prop,
      by dsimp [γ]; ring, by dsimp [γ]; norm_num⟩
  have hf_circ :
      circleSublevelDiagram f = 2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    rw [hf_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      circleSublevelDiagram_mul_nat hg_per hg_cont 2, circleSublevelDiagram_cos_two_pi]
  have hgcd : diagramGcd (circleSublevelDiagram f) = 2 := by
    rw [hf_circ, diagramGcd_smul_nat (by norm_num) (by simp) (by simp), diagramGcd_def]; simp
  have hnd : ¬ IsNonDegeneratePeriodic f := by rw [isNonDegeneratePeriodic_iff, hgcd]; norm_num
  have hK : Nat.card (LocalMinSet 0 1 f) = 2 := by
    obtain ⟨e_f, _⟩ := exists_bijection_localMin_slots_circleSublevelDiagram_zero_one
      hf_per hf_cont hf_fin fun x _ ↦ hf_max x
    let D := 2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num)
    have hD_self : D.mult (-1, 1) = 2 := by simp [D]
    have hD_ne : ∀ p : ℝ × ℝ, p ≠ (-1, 1) → D.mult p = 0 := fun p hp ↦ by simp [D, hp]
    let eSlot : D.Slot ≃ Fin 2 :=
      { toFun := fun s ↦
          if h : s.1 = (-1, 1) then ⟨s.2.1, lt_of_lt_of_eq s.2.isLt (by rw [h, hD_self])⟩
          else False.elim (by have h0 := hD_ne s.1 h; have hlt := s.2.isLt; omega)
        invFun := fun k ↦ ⟨(-1, 1), ⟨k.1, lt_of_lt_of_eq k.isLt hD_self.symm⟩⟩
        left_inv := fun ⟨p, k⟩ ↦ by
          dsimp only; split_ifs with hp
          · subst hp; rfl
          · exfalso; have h0 := hD_ne p hp; have hlt := k.isLt; omega
        right_inv := fun k ↦ by simp }
    have hcard_D : Nat.card D.Slot = 2 := by
      rw [Nat.card_congr eSlot, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [Nat.card_congr e_f, show Nat.card (circleSublevelDiagram f).Slot = Nat.card D.Slot by
      rw [hf_circ], hcard_D]
  obtain ⟨_, _, hcard_fg, t₀, ht₀_mono, ht₀_range, hord⟩ :=
    noiseless_odometry_sequence hf_per hf_cont hf_max hf_fin hγ
  have hcard_fg' : Nat.card (LocalMinSet 0 1 (f ∘ γ)) = 6 := by rw [hcard_fg, hK]
  let castNK : Fin 6 → Fin (3 * Nat.card (LocalMinSet 0 1 f)) := fun i ↦
    ⟨i.1, lt_of_lt_of_eq i.isLt (by rw [hK])⟩
  let uncastNK : Fin (3 * Nat.card (LocalMinSet 0 1 f)) → Fin 6 := fun i ↦
    ⟨i.1, lt_of_lt_of_eq i.isLt (by rw [hK])⟩
  have hcast_surj : Function.Surjective castNK := fun j ↦ ⟨uncastNK j, Fin.ext rfl⟩
  have huncast_surj : Function.Surjective uncastNK := fun j ↦ ⟨castNK j, Fin.ext rfl⟩
  refine ⟨hf_per, hf_cont, hf_max, hf_fin, hγ, hgcd, hnd, hK, hcard_fg', t₀ ∘ castNK,
    fun i j hij ↦ ht₀_mono (Fin.mk_lt_mk.mpr hij), (hcast_surj.range_comp t₀).trans ht₀_range,
    fun tOrd htOrd_mono htOrd_range k ↦ ?_⟩
  let tOrd' : Fin (3 * Nat.card (LocalMinSet 0 1 f)) → ℝ := tOrd ∘ uncastNK
  let k' : Fin (Nat.card (LocalMinSet 0 1 f)) := ⟨k.1, lt_of_lt_of_eq k.isLt hK.symm⟩
  have hsub := hord tOrd' (fun i j hij ↦ htOrd_mono (Fin.mk_lt_mk.mpr hij))
    ((huncast_surj.range_comp tOrd).trans htOrd_range) k'
  have hseq_eq :
      (fun n : Fin 3 ↦ tOrd' ⟨n.1 * Nat.card (LocalMinSet 0 1 f) + k'.1,
        by nlinarith [n.2, k'.2]⟩) =
      (fun n : Fin 3 ↦ tOrd ⟨n.1 * 2 + k.1, by nlinarith [n.2, k.2]⟩) := by
    funext n; refine congrArg tOrd (Fin.ext ?_)
    change n.1 * Nat.card (LocalMinSet 0 1 f) + k.1 = n.1 * 2 + k.1; rw [hK]
  rwa [hseq_eq] at hsub

/-! ### Oscillating-noise joint non-vacuity witness for Proposition 8 (`thm:odometry`) -/

private lemma localMinSet_cos_two_pi :
    LocalMinSet 0 1 (fun x ↦ Real.cos (2 * Real.pi * x)) = {1 / 2} := by
  ext x; constructor
  · intro hx
    obtain ⟨hxIcc, hmin⟩ := mem_localMinSet_iff.mp hx
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hmin
    rcases hmin with ⟨r, hr, hball⟩
    rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
    · let y := min (1 / 2) (x + r / 2)
      have hxy : x < y := lt_min hlt (by linarith)
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hxIcc.1.trans hxy.le, (min_le_left _ _).trans (by norm_num)⟩
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
        linarith [min_le_right (1 / 2) (x + r / 2)]
      have hlt_f := strictAntiOn_cos_two_pi ⟨hxIcc.1, hlt.le⟩
        ⟨hxIcc.1.trans hxy.le, min_le_left _ _⟩ hxy
      exact absurd (hball ⟨hy_ball, hy_mem⟩) (not_le_of_gt hlt_f)
    · exact Set.mem_singleton (1 / 2)
    · let y := max (1 / 2) (x - r / 2)
      have hyx : y < x := max_lt hgt (by linarith)
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _), hyx.le.trans hxIcc.2⟩
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)]
        linarith [le_max_right (1 / 2) (x - r / 2)]
      have hlt_f := strictMonoOn_cos_two_pi
        ⟨le_max_left _ _, hyx.le.trans hxIcc.2⟩ ⟨hgt.le, hxIcc.2⟩ hyx
      exact absurd (hball ⟨hy_ball, hy_mem⟩) (not_le_of_gt hlt_f)
  · rintro rfl
    refine mem_localMinSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hmin : IsLocalMin (fun x ↦ Real.cos (2 * Real.pi * x)) (1 / 2) :=
      Filter.Eventually.of_forall fun y ↦ by
        dsimp only
        rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
        exact Real.neg_one_le_cos _
    exact hmin.isLocalMinOn _

private lemma odometryEscapeBound_cos_two_pi_bounds :
    0 < odometryEscapeBound (fun x ↦ Real.cos (2 * Real.pi * x)) (9 / 20) ∧
      odometryEscapeBound (fun x ↦ Real.cos (2 * Real.pi * x)) (9 / 20) ≤ 1 / 4 := by
  let f : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hesc_eq : odometryEscapeBound f (9 / 20) =
      max (leftEscRadius f (9 / 20) (1 / 2)) (rightEscRadius f (9 / 20) (1 / 2)) := by
    rw [odometryEscapeBound_def, localMinSet_cos_two_pi, Set.image_singleton, csSup_singleton]
  have hf_half : f (1 / 2) = -1 := by
    dsimp [f]; rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  have hf_left : f (1 / 2 - 1 / 4) = 0 := by
    dsimp [f]
    rw [show 2 * Real.pi * (1 / 2 - 1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hf_right : f (1 / 2 + 1 / 4) = 0 := by
    dsimp [f]
    rw [show 2 * Real.pi * (1 / 2 + 1 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hle : odometryEscapeBound f (9 / 20) ≤ 1 / 4 := by
    rw [hesc_eq]
    exact max_leftEscRadius_rightEscRadius_le (by norm_num) (by norm_num)
      (by linarith) (by linarith)
  have hbdd : BddAbove
      {r : ℝ | 0 ≤ r ∧ ∀ y ∈ Set.Icc (1 / 2) (1 / 2 + r), f y ≤ f (1 / 2) + 9 / 20} :=
    ⟨1 / 4, fun r hr ↦ by
      by_contra hgt; push Not at hgt
      have hbad := hr.2 (1 / 2 + 1 / 4) ⟨by norm_num, by linarith⟩
      linarith⟩
  have hf_eighth : f (1 / 2 + 1 / 8) ≤ f (1 / 2) + 9 / 20 := by
    have hval : f (1 / 2 + 1 / 8) = -(√2 / 2) := by
      dsimp [f]
      rw [show 2 * Real.pi * (1 / 2 + 1 / 8 : ℝ) = Real.pi / 4 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_four]
    have hsqrt2 : (11 / 10 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hmem : (1 / 8 : ℝ) ∈
      {r : ℝ | 0 ≤ r ∧ ∀ y ∈ Set.Icc (1 / 2) (1 / 2 + r), f y ≤ f (1 / 2) + 9 / 20} :=
    ⟨by norm_num, fun y hy ↦ by
      have hy_Icc : y ∈ Set.Icc (1 / 2) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
      exact (strictMonoOn_cos_two_pi.monotoneOn hy_Icc ⟨by norm_num, by norm_num⟩ hy.2).trans
        hf_eighth⟩
  have hpos_right : (1 / 8 : ℝ) ≤ rightEscRadius f (9 / 20) (1 / 2) := by
    rw [rightEscRadius_def]; exact le_csSup hbdd hmem
  have hpos : 0 < odometryEscapeBound f (9 / 20) := by
    rw [hesc_eq]
    exact (by norm_num : (0 : ℝ) < 1 / 8).trans_le (hpos_right.trans (le_max_right _ _))
  exact ⟨hpos, hle⟩

private lemma noisy_cos_two_pi_hasFiniteLocalExtremaOn :
    HasFiniteLocalExtremaOn 0 1
      (noisySignal (fun x ↦ Real.cos (2 * Real.pi * x)) (fun t ↦ 2 * t)
        (fun t ↦ (1 / 10) * Real.sin (4 * Real.pi * t))) := by
  let θ₀ : ℝ := Real.arctan (1 / 10)
  let A : ℝ := √(1 + (1 / 10 : ℝ) ^ 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by norm_num)
  have hθ₀_pos : 0 < θ₀ := Real.arctan_pos.mpr (by norm_num)
  have hθ₀_lt : θ₀ < Real.pi / 4 := by
    rw [show θ₀ = Real.arctan (1 / 10) from rfl, ← Real.arctan_one]
    exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hS_eq : ∀ t : ℝ,
      noisySignal (fun x ↦ Real.cos (2 * Real.pi * x)) (fun t ↦ 2 * t)
        (fun t ↦ (1 / 10) * Real.sin (4 * Real.pi * t)) t =
        A * Real.cos (4 * Real.pi * t - θ₀) := fun t ↦ by
    have harg : 2 * Real.pi * (2 * t) = 4 * Real.pi * t := by ring
    rw [noisySignal_apply, harg, Real.cos_sub]
    have hcos : Real.cos θ₀ = 1 / A := Real.cos_arctan (1 / 10)
    have hsin : Real.sin θ₀ = (1 / 10) / A := Real.sin_arctan (1 / 10)
    rw [hcos, hsin]
    have hA_ne : A ≠ 0 := hA_pos.ne'
    field_simp [hA_ne]
  have h4pi : 0 < 4 * Real.pi := by positivity
  let z : Fin 6 → ℝ :=
    ![0, θ₀ / (4 * Real.pi), (Real.pi + θ₀) / (4 * Real.pi),
      (2 * Real.pi + θ₀) / (4 * Real.pi), (3 * Real.pi + θ₀) / (4 * Real.pi), 1]
  have hz : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    fin_cases j <;> dsimp [z]
    · exact div_pos hθ₀_pos h4pi
    · exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) h4pi
    · exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) h4pi
    · exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) h4pi
    · exact (div_lt_one h4pi).mpr (by linarith [Real.pi_pos, hθ₀_lt])
  rw [hasFiniteLocalExtremaOn_iff]
  refine finite_localExtrema_of_strictMono_partition (rfl : z 0 = 0) (rfl : z (Fin.last 5) = 1)
    hz fun j ↦ ?_
  fin_cases j <;> dsimp [z]
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    rw [hS_eq x, hS_eq y]; refine mul_lt_mul_of_pos_left ?_ hA_pos
    rw [← Real.cos_neg (4 * Real.pi * x - θ₀), ← Real.cos_neg (4 * Real.pi * y - θ₀)]
    have hx2 : 4 * Real.pi * x ≤ θ₀ := by nlinarith [(le_div_iff₀ h4pi).mp hx.2]
    have hy2 : 4 * Real.pi * y ≤ θ₀ := by nlinarith [(le_div_iff₀ h4pi).mp hy.2]
    exact Real.strictAntiOn_cos
      ⟨by linarith, by nlinarith [hy.1, Real.pi_pos, hθ₀_lt]⟩
      ⟨by linarith, by nlinarith [hx.1, Real.pi_pos, hθ₀_lt]⟩
      (by nlinarith [Real.pi_pos])
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    rw [hS_eq x, hS_eq y]; refine mul_lt_mul_of_pos_left ?_ hA_pos
    have hx1 : θ₀ ≤ 4 * Real.pi * x := by nlinarith [(div_le_iff₀ h4pi).mp hx.1]
    have hy2 : 4 * Real.pi * y ≤ Real.pi + θ₀ := by nlinarith [(le_div_iff₀ h4pi).mp hy.2]
    exact Real.strictAntiOn_cos
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    rw [hS_eq x, hS_eq y]; refine mul_lt_mul_of_pos_left ?_ hA_pos
    rw [← Real.cos_two_pi_sub (4 * Real.pi * x - θ₀),
      ← Real.cos_two_pi_sub (4 * Real.pi * y - θ₀)]
    have hx1 : Real.pi + θ₀ ≤ 4 * Real.pi * x := by nlinarith [(div_le_iff₀ h4pi).mp hx.1]
    have hy2 : 4 * Real.pi * y ≤ 2 * Real.pi + θ₀ := by nlinarith [(le_div_iff₀ h4pi).mp hy.2]
    exact Real.strictAntiOn_cos
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    rw [hS_eq x, hS_eq y]; refine mul_lt_mul_of_pos_left ?_ hA_pos
    rw [← Real.cos_sub_two_pi (4 * Real.pi * x - θ₀),
      ← Real.cos_sub_two_pi (4 * Real.pi * y - θ₀)]
    have hx1 : 2 * Real.pi + θ₀ ≤ 4 * Real.pi * x := by nlinarith [(div_le_iff₀ h4pi).mp hx.1]
    have hy2 : 4 * Real.pi * y ≤ 3 * Real.pi + θ₀ := by nlinarith [(le_div_iff₀ h4pi).mp hy.2]
    exact Real.strictAntiOn_cos
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    rw [hS_eq x, hS_eq y]; refine mul_lt_mul_of_pos_left ?_ hA_pos
    have hcos4 : ∀ u : ℝ, Real.cos u = Real.cos (4 * Real.pi - u) := fun u ↦ by
      rw [show 4 * Real.pi - u = 2 * Real.pi - (u - 2 * Real.pi) by ring,
        Real.cos_two_pi_sub, Real.cos_sub_two_pi]
    rw [hcos4 (4 * Real.pi * x - θ₀), hcos4 (4 * Real.pi * y - θ₀)]
    have hx1 : 3 * Real.pi + θ₀ ≤ 4 * Real.pi * x := by nlinarith [(div_le_iff₀ h4pi).mp hx.1]
    exact Real.strictAntiOn_cos
      ⟨by nlinarith [hy.2, Real.pi_pos, hθ₀_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [hx.2, Real.pi_pos, hθ₀_pos], by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])

/-- **Joint non-vacuity witness with oscillating noise**: the non-degenerate $1$-periodic
function $f(x) = \cos(2\pi x)$, linear reparametrization $\gamma(t) = 2t$ ($N = 2$), and
oscillating additive noise $W(t) = \frac{1}{10} \sin(4\pi t)$ with parameters $\delta = 1$,
$\varepsilon = \frac{1}{10}$, and $\tau = \frac{1}{4}$ jointly satisfy all hypotheses of the
noisy odometric stability and step-estimator theorems, with $K = 1$,
$|\hat{\mathcal{C}}_\tau| = 2$, $0 < R(\tau + 2\varepsilon) \le \frac{1}{4}$, non-cumulative
odometric stability, and uniform step-estimator error at most $1 + 2 R(\tau + 2\varepsilon)$ on
$[0, 1]$. -/
theorem prop_odometry_nonvacuity :
    let f : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let N : ℕ := 2
    let δ : ℝ := 1
    let ε : ℝ := 1 / 10
    let τ : ℝ := 1 / 4
    let W : ℝ → ℝ := fun t ↦ (1 / 10) * Real.sin (4 * Real.pi * t)
    Function.Periodic f 1 ∧ Continuous f ∧ (∀ x, f x ≤ f 0) ∧
      HasFiniteLocalExtremaOn 0 1 f ∧ IsReparametrization γ N ∧
      ContinuousOn W (Set.Icc 0 1) ∧ HasFiniteLocalExtremaOn 0 1 (noisySignal f γ W) ∧
      0 ≤ ε ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, |W t| ≤ ε) ∧
      δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) ∧
      2 * ε < τ ∧ τ < δ / 3 ∧
      Nat.card (LocalMinSet 0 1 f) = 1 ∧
      Nat.card (prominentLocalMinSet (noisySignal f γ W) τ) = N ∧
      0 < odometryEscapeBound f (τ + 2 * ε) ∧
      odometryEscapeBound f (τ + 2 * ε) ≤ 1 / 4 ∧
      ∃ tHat : Fin N → ℝ, StrictMono tHat ∧
        Set.range tHat = prominentLocalMinSet (noisySignal f γ W) τ ∧
        (∀ n m : Fin N,
          |γ (tHat n) - γ (tHat m) - ((n.1 : ℝ) - (m.1 : ℝ))| ≤
            2 * odometryEscapeBound f (τ + 2 * ε)) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          |γ s - odometricStepEstimator tHat s| ≤ 1 + 2 * odometryEscapeBound f (τ + 2 * ε) := by
  intro f γ N δ ε τ W
  have hf_per : Function.Periodic f 1 := fun x ↦ by
    dsimp [f]; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hf_cont : Continuous f := by fun_prop
  have hf_max : ∀ x, f x ≤ f 0 := fun x ↦ by
    dsimp [f]; rw [mul_zero, Real.cos_zero]; exact Real.cos_le_one _
  have hf_fin : HasFiniteLocalExtremaOn 0 1 f := cos_two_pi_hasFiniteLocalExtremaOn
  have hγ : IsReparametrization γ N := by
    rw [isReparametrization_iff]
    exact ⟨by norm_num, fun _ _ _ _ hxy ↦ by dsimp [γ]; linarith, by fun_prop,
      by dsimp [γ]; ring, by dsimp [γ]; norm_num⟩
  have hW_cont : ContinuousOn W (Set.Icc 0 1) := by fun_prop
  have hS_fin : HasFiniteLocalExtremaOn 0 1 (noisySignal f γ W) :=
    noisy_cos_two_pi_hasFiniteLocalExtremaOn
  have hε_nonneg : 0 ≤ ε := by norm_num [ε]
  have hW_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |W t| ≤ ε := fun t _ ↦ by
    dsimp [W, ε]; rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num)).trans (by norm_num)
  have hfg_per : Function.Periodic (f ∘ γ) 1 := fun t ↦ by
    dsimp [Function.comp_apply, γ]; rw [mul_add, mul_one]; simpa using hf_per.nat_mul 2 (2 * t)
  have hfg_cont : Continuous (f ∘ γ) := hf_cont.comp (by fun_prop)
  have hfg_max : ∀ t ∈ Set.Icc (0 : ℝ) 1, (f ∘ γ) t ≤ (f ∘ γ) 0 := fun t _ ↦ by
    dsimp [Function.comp_apply, γ]; rw [mul_zero]; exact hf_max _
  have hdiag_fg :
      sublevelDiagram 0 1 (f ∘ γ) = 2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    have hcomp_eq : f ∘ γ = fun t ↦ f ((2 : ℝ) * t) := rfl
    rw [← circleSublevelDiagram_eq_sublevelDiagram_zero_one hfg_per hfg_cont hfg_max, hcomp_eq,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, circleSublevelDiagram_mul_nat hf_per hf_cont 2,
      circleSublevelDiagram_cos_two_pi]
  have hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) := by
    rw [hdiag_fg, diagramSeparation_smul_nat (by norm_num)]
    refine (le_diagramSeparation_iff ⟨(-1, 1), by simp⟩ δ).mpr ⟨fun p hp q hq hne ↦ ?_,
      fun p hp ↦ ?_⟩
    · simp only [LocallyFiniteDiagram.supp_single, Set.mem_singleton_iff] at hp hq
      exact absurd (hp.trans hq.symm) hne
    · simp only [LocallyFiniteDiagram.supp_single, Set.mem_singleton_iff] at hp
      subst hp
      rw [AlgebraicTopology.dist_diagonalProj]
      norm_num [δ]
  have hετ : 2 * ε < τ := by norm_num [ε, τ]
  have hτδ : τ < δ / 3 := by norm_num [τ, δ]
  have hK : Nat.card (LocalMinSet 0 1 f) = 1 := by
    rw [localMinSet_cos_two_pi, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hesc : 0 < odometryEscapeBound f (τ + 2 * ε) ∧
      odometryEscapeBound f (τ + 2 * ε) ≤ 1 / 4 := by
    rw [show τ + 2 * ε = 9 / 20 by norm_num [τ, ε]]
    exact odometryEscapeBound_cos_two_pi_bounds
  obtain ⟨_, hcard_prom, _⟩ := odometry_cardinality_and_stability hf_per hf_cont hf_max
    ((hasFiniteLocalExtremaOn_iff 0 1 f).mp hf_fin) hγ hW_cont
    ((hasFiniteLocalExtremaOn_iff 0 1 (noisySignal f γ W)).mp hS_fin)
    hε_nonneg hW_bound hδ_le hετ hτδ
  have hcard_prom' : Nat.card (prominentLocalMinSet (noisySignal f γ W) τ) = N := by
    rw [hcard_prom, hK, mul_one]
  obtain ⟨tHat₀, htHat₀_mono, htHat₀_range, hnoncum, _⟩ :=
    exists_ordered_prominentLocalMin_odometry hf_per hf_cont hf_max
      ((hasFiniteLocalExtremaOn_iff 0 1 f).mp hf_fin) hγ hW_cont
      ((hasFiniteLocalExtremaOn_iff 0 1 (noisySignal f γ W)).mp hS_fin)
      hε_nonneg hW_bound hδ_le hετ hτδ
  have hstep := noisy_odometricStepEstimator_bound hf_per hf_cont hf_max hf_fin hγ hW_cont
    hS_fin hε_nonneg hW_bound hδ_le hετ hτδ tHat₀ htHat₀_mono htHat₀_range
  let K := Nat.card (LocalMinSet 0 1 f)
  have hK' : K = 1 := hK
  let castFin : Fin N → Fin (N * K) := fun n ↦ ⟨n.1, lt_of_lt_of_eq n.2 (by rw [hK', mul_one])⟩
  let uncastFin : Fin (N * K) → Fin N := fun i ↦ ⟨i.1, lt_of_lt_of_eq i.2 (by rw [hK', mul_one])⟩
  have hcast_surj : Function.Surjective castFin := fun j ↦ ⟨uncastFin j, Fin.ext rfl⟩
  let tHat : Fin N → ℝ := tHat₀ ∘ castFin
  let k₀ : Fin K := ⟨0, by rw [hK']; exact Nat.one_pos⟩
  have htHat_subseq :
      (fun n : Fin N ↦ tHat₀ ⟨n.1 * K + k₀.1, by nlinarith [n.2, k₀.2]⟩) = tHat := by
    funext n; refine congrArg tHat₀ (Fin.ext ?_)
    change n.1 * K + 0 = n.1; rw [hK', mul_one, add_zero]
  refine ⟨hf_per, hf_cont, hf_max, hf_fin, hγ, hW_cont, hS_fin, hε_nonneg, hW_bound, hδ_le,
    hετ, hτδ, hK, hcard_prom', hesc.1, hesc.2, tHat,
    fun i j hij ↦ htHat₀_mono (Fin.mk_lt_mk.mpr hij),
    (hcast_surj.range_comp tHat₀).trans htHat₀_range, fun n m ↦ ?_, fun s hs ↦ ?_⟩
  · have hnm := hnoncum n m k₀
    have hn_eq : tHat₀ ⟨n.1 * K + k₀.1, by nlinarith [n.2, k₀.2]⟩ = tHat n :=
      congrFun htHat_subseq n
    have hm_eq : tHat₀ ⟨m.1 * K + k₀.1, by nlinarith [m.2, k₀.2]⟩ = tHat m :=
      congrFun htHat_subseq m
    rwa [hn_eq, hm_eq] at hnm
  · have hs_bound := hstep k₀ hs
    rwa [htHat_subseq] at hs_bound

end Papers.arxiv_2205_14390
