module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, Saurabh
   Verma, "Vector-valued fractal functions: Fractal dimension and Fractional calculus",
   arXiv:2205.00892, https://arxiv.org/abs/2205.00892. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00892.Setup
public import Papers.arxiv_2205_00892.HolderDimensions
public import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.RandomMeasures
public import PaperLib.MeasureTheory.Geometric.GraphDimension.Basic
public import PaperLib.MeasureTheory.Geometric.GraphDimension.BoundedVariation
public import PaperLib.MeasureTheory.Geometric.GraphDimension.FalconerFraser
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Section 3: Bounded Variation, Absolute Continuity, and Falconer–Fraser Oscillation Spaces

Formalizes Section 3 results on bounded variation, absolute continuity, and Falconer–Fraser dyadic
oscillation spaces from Manuj Verma, Amit Priyadarshi, and Saurabh Verma, *"Vector-valued fractal
functions: Fractal dimension and Fractional calculus"* (`arXiv:2205.00892`, lines 742–892):

- `theorem_3_14` (Section 3, Theorem `\ref{th3.14}`, L804): if every $q_k$ has bounded variation on
  $J$ and $N |\alpha_k| < 1$ for all $k$, then $h$ has bounded variation on $J$ and
  $\dim_{\mathrm{H}}(G(h)) = \overline{\dim}_{\mathrm{B}}(G(h)) =
  \underline{\dim}_{\mathrm{B}}(G(h)) = 1$.
- `theorem_3_14_measure_counterexample`: disproves the auxiliary dichotomy
  $\dim_{\mathrm{H}}(\mu_*) = 1 \lor \mathcal{H}^1 \ll \mu_*$ asserted at the end of Theorem
  `\ref{th3.14}` using a non-degenerate two-branch FIF with $\alpha_k = 1 / 4$ and degenerate
  probability weights $p = (1, 0)$.
- `theorem_3_15` (Section 3, Theorem L836): if every $q_k$ is absolutely continuous on $J$ and
  $N |\alpha_k| < a_{\min}$ for all $k$, then $h$ is absolutely continuous on $J$ and
  $\dim_{\mathrm{H}}(G(h)) = \overline{\dim}_{\mathrm{B}}(G(h)) = 1$.
- `lemma_RFD` (Section 3, Lemma `\ref{RFD}`, L848), `theorem_hinV` (Section 3, Theorem
  `\ref{hinV}`, L855), and `theorem_3_18` (Section 3, Theorem L885): dyadic subinterval partition
  identity when $|P_k(J)| = 2^{-r_k}$ and $\sum_k 2^{-r_k} = 1$, invariance of the vector-valued
  dyadic oscillation space $V_\alpha(J, \mathbb{R}^M)$ (bridged to canonical
  `MeasureTheory.FalconerFraserSpace` with smooth index $2 - \alpha$) when $\sum_k |\alpha_k| < 1$,
  and the upper box-counting dimension bound $\overline{\dim}_{\mathrm{B}}(G(h)) \le \alpha$ for
  real-valued FIFs ($M = 1$).
-/

@[expose] public section

namespace Papers.arxiv_2205_00892

open Dynamics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Part 1: Read–Bajraktarević Iterates and Partition Variation Identities -/

private lemma domain_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    S.domain = Icc (S.x 0) (S.x (Fin.last N)) := rfl

private lemma subInterval_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) :
    S.subInterval k = Icc (S.x k.castSucc) (S.x k.succ) := rfl

private lemma a_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) :
    S.a k = fifScaleCoeff S.x k := rfl

private lemma P_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) (t : ℝ) :
    S.P k t = fifSubMap S.x k t := rfl

private lemma PInv_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) (t : ℝ) :
    S.PInv k t = fifSubInvMap S.x k t := rfl

private lemma W_eq {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N)
    (p : ℝ × EuclideanSpace ℝ (Fin M)) :
    S.W k p = (fifSubMap S.x k p.1, S.α k • p.2 + S.q k p.1) := rfl

private lemma sub_PInv {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) (t₁ t₂ : ℝ) :
    S.PInv k t₁ - S.PInv k t₂ = (t₁ - t₂) / S.a k := by
  simp only [PInv_eq, fifSubInvMap_apply, a_eq]
  ring

private lemma dist_PInv {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) (t₁ t₂ : ℝ) :
    dist (S.PInv k t₁) (S.PInv k t₂) = dist t₁ t₂ / S.a k := by
  rw [Real.dist_eq, Real.dist_eq, sub_PInv S k t₁ t₂, abs_div, abs_of_pos (S.a_pos k)]

private noncomputable def rbIter {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin M)
  | 0 => fifBanachBoundaryInterp S.x S.y
  | n + 1 => rbOperator S.domain S.P S.PInv S.α S.q (rbIter S n)

private lemma rbIter_nodes {N M : ℕ} [NeZero N] (S : FIFSetup N M) (n : ℕ) :
    rbIter S n (S.x 0) = S.y 0 ∧ rbIter S n (S.x (Fin.last N)) = S.y (Fin.last N) := by
  induction n with
  | zero =>
    exact ⟨fifBanachBoundaryInterp_zero S.x S.y,
      fifBanachBoundaryInterp_last S.hx_strict S.y⟩
  | succ n ih =>
    exact ⟨rbOperator_univariateBanachFIF_node S.hx_strict S.hq_join ih.1 ih.2 0,
      rbOperator_univariateBanachFIF_node S.hx_strict S.hq_join ih.1 ih.2 (Fin.last N)⟩

private lemma rbIter_subInterval {N M : ℕ} [NeZero N] (S : FIFSetup N M) (n : ℕ) (k : Fin N)
    {t : ℝ} (ht : t ∈ S.subInterval k) :
    rbIter S (n + 1) t = S.α k • rbIter S n (S.PInv k t) + S.q k (S.PInv k t) := by
  exact rbOperator_univariateBanachFIF_eq_rbBranch S.hx_strict S.hq_join
    (rbIter_nodes S n).1 (rbIter_nodes S n).2 ht

private lemma tendsto_rbIter {N M : ℕ} [NeZero N] (S : FIFSetup N M) {t : ℝ}
    (ht : t ∈ S.domain) :
    Tendsto (fun n ↦ rbIter S n t) atTop (𝓝 (S.h t)) := by
  have hcont0 : ContinuousOn (fun u ↦ ‖rbIter S 0 u - S.h u‖) S.domain :=
    ((continuous_fifBanachBoundaryInterp S.x S.y).continuousOn.sub S.continuousOn_h).norm
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn S.domain_nonempty hcont0
  let C₀ : ℝ := ‖rbIter S 0 u₀ - S.h u₀‖
  have hbound : ∀ (n : ℕ) {u : ℝ}, u ∈ S.domain →
      ‖rbIter S n u - S.h u‖ ≤ S.αMax ^ n * C₀ := by
    intro n; induction n with
    | zero =>
      intro u hu; rw [pow_zero, one_mul]; exact hmax hu
    | succ n ih =>
      intro u hu
      obtain ⟨k, hku⟩ := S.exists_mem_subInterval hu
      have hs : S.PInv k u ∈ S.domain := S.PInv_mem_domain k hku
      have hdiff : rbIter S (n + 1) u - S.h u =
          S.α k • (rbIter S n (S.PInv k u) - S.h (S.PInv k u)) := by
        rw [rbIter_subInterval S n k hku, S.h_selfRef k hku, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      calc |S.α k| * ‖rbIter S n (S.PInv k u) - S.h (S.PInv k u)‖
          ≤ S.αMax * (S.αMax ^ n * C₀) :=
            mul_le_mul (S.abs_α_le_αMax k) (ih hs) (norm_nonneg _) S.αMax_nonneg
        _ = S.αMax ^ (n + 1) * C₀ := by rw [pow_succ']; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hbound n ht) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one S.αMax_nonneg S.αMax_lt_one).mul_const C₀

private lemma eVariationOn_congr_set {E : Type*} [PseudoEMetricSpace E] {f g : ℝ → E}
    {s : Set ℝ} (hfg : EqOn f g s) : eVariationOn f s = eVariationOn g s := by
  unfold eVariationOn
  refine iSup_congr fun ⟨m, u, _, hu_mem⟩ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfg (hu_mem (i + 1)), hfg (hu_mem i)]

private lemma eVariationOn_partition_Icc {E : Type*} [PseudoEMetricSpace E] (f : ℝ → E) :
    ∀ {K : ℕ} {p : Fin (K + 1) → ℝ}, Monotone p →
      eVariationOn f (Icc (p 0) (p (Fin.last K))) =
        ∑ k : Fin K, eVariationOn f (Icc (p k.castSucc) (p k.succ)) := by
  intro K; induction K with
  | zero =>
    intro p _
    simp [Fin.last]
  | succ K ih =>
    intro p hp
    let a := p 0
    let b := p (Fin.last K).castSucc
    let c := p (Fin.last (K + 1))
    have hab : a ≤ b := hp (Fin.zero_le _)
    have hbc : b ≤ c := hp (Fin.le_last _)
    have hadd := eVariationOn.Icc_add_Icc f (s := Icc a c) hab hbc ⟨hab, hbc⟩
    have hi1 : Icc a c ∩ Icc a b = Icc a b :=
      inter_eq_right.mpr (Icc_subset_Icc_right hbc)
    have hi2 : Icc a c ∩ Icc b c = Icc b c :=
      inter_eq_right.mpr (Icc_subset_Icc_left hab)
    rw [hi1, hi2, inter_self] at hadd
    change eVariationOn f (Icc a c) = _
    rw [← hadd, Fin.sum_univ_castSucc]
    have hp' : Monotone (fun j : Fin (K + 1) ↦ p j.castSucc) :=
      fun _ _ hij ↦ hp (Fin.castSucc_le_castSucc_iff.mpr hij)
    refine congrArg₂ (· + ·) (by simpa [a, b] using ih hp') rfl

private lemma eVariationOn_smul_eq {M : ℕ} (c : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin M))
    (s : Set ℝ) :
    eVariationOn (fun t ↦ c • g t) s = ENNReal.ofReal |c| * eVariationOn g s := by
  unfold eVariationOn
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun ⟨m, u, _, _⟩ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg c)]

private lemma image_PInv_subInterval {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) :
    S.PInv k '' S.subInterval k = S.domain := by
  ext u
  refine ⟨?_, fun hu ↦ ⟨S.P k u, S.image_P_domain k ▸ mem_image_of_mem _ hu, S.PInv_P k u⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact S.PInv_mem_domain k ht

private lemma monotoneOn_PInv {N M : ℕ} [NeZero N] (S : FIFSetup N M) (k : Fin N) :
    MonotoneOn (S.PInv k) (S.subInterval k) := fun t₁ _ t₂ _ h12 ↦ by
  have hsub := sub_PInv S k t₂ t₁
  have hnn : 0 ≤ (t₂ - t₁) / S.a k := div_nonneg (sub_nonneg.mpr h12) (S.a_pos k).le
  linarith

private lemma eVariationOn_comp_PInv {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (g : ℝ → EuclideanSpace ℝ (Fin M)) (k : Fin N) :
    eVariationOn (fun t ↦ g (S.PInv k t)) (S.subInterval k) = eVariationOn g S.domain := by
  change eVariationOn (g ∘ S.PInv k) (S.subInterval k) = eVariationOn g S.domain
  rw [eVariationOn.comp_eq_of_monotoneOn g (S.PInv k) (monotoneOn_PInv S k),
    image_PInv_subInterval S k]

private lemma eVariationOn_rbIter_succ_le {N M : ℕ} [NeZero N] (S : FIFSetup N M) (n : ℕ) :
    eVariationOn (rbIter S (n + 1)) S.domain ≤
      (∑ k : Fin N, ENNReal.ofReal |S.α k|) * eVariationOn (rbIter S n) S.domain +
        ∑ k : Fin N, eVariationOn (S.q k) S.domain := by
  rw [domain_eq, eVariationOn_partition_Icc _ S.hx_strict.monotone]
  have hterm : ∀ k : Fin N, eVariationOn (rbIter S (n + 1)) (S.subInterval k) ≤
      ENNReal.ofReal |S.α k| * eVariationOn (rbIter S n) S.domain +
        eVariationOn (S.q k) S.domain := fun k ↦ by
    have heq : EqOn (rbIter S (n + 1))
        ((fun t ↦ S.α k • rbIter S n (S.PInv k t)) + (fun t ↦ S.q k (S.PInv k t)))
        (S.subInterval k) := fun t ht ↦ rbIter_subInterval S n k ht
    rw [eVariationOn_congr_set heq]
    refine eVariationOn.add_le.trans (add_le_add ?_ ?_)
    · rw [eVariationOn_comp_PInv S (fun u ↦ S.α k • rbIter S n u) k,
        eVariationOn_smul_eq (S.α k) (rbIter S n) S.domain]
    · rw [eVariationOn_comp_PInv S (S.q k) k]
  calc ∑ k : Fin N, eVariationOn (rbIter S (n + 1)) (S.subInterval k)
      ≤ ∑ k : Fin N, (ENNReal.ofReal |S.α k| * eVariationOn (rbIter S n) S.domain +
          eVariationOn (S.q k) S.domain) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin N, ENNReal.ofReal |S.α k|) * eVariationOn (rbIter S n) S.domain +
          ∑ k : Fin N, eVariationOn (S.q k) S.domain := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]

private lemma eVariationOn_rbIter_diff_succ_le {N M : ℕ} [NeZero N] (S : FIFSetup N M) (n : ℕ) :
    eVariationOn (rbIter S (n + 2) - rbIter S (n + 1)) S.domain ≤
      (∑ k : Fin N, ENNReal.ofReal |S.α k|) *
        eVariationOn (rbIter S (n + 1) - rbIter S n) S.domain := by
  rw [domain_eq, eVariationOn_partition_Icc _ S.hx_strict.monotone]
  have hterm : ∀ k : Fin N,
      eVariationOn (rbIter S (n + 2) - rbIter S (n + 1)) (S.subInterval k) ≤
        ENNReal.ofReal |S.α k| * eVariationOn (rbIter S (n + 1) - rbIter S n) S.domain :=
    fun k ↦ by
      have heq : EqOn (rbIter S (n + 2) - rbIter S (n + 1))
          (fun t ↦ S.α k • (rbIter S (n + 1) - rbIter S n) (S.PInv k t)) (S.subInterval k) :=
        fun t ht ↦ by
          simp only [Pi.sub_apply, rbIter_subInterval S (n + 1) k ht,
            rbIter_subInterval S n k ht, smul_sub]
          abel
      rw [eVariationOn_congr_set heq,
        eVariationOn_comp_PInv S (fun u ↦ S.α k • (rbIter S (n + 1) - rbIter S n) u) k,
        eVariationOn_smul_eq]
  calc ∑ k : Fin N, eVariationOn (rbIter S (n + 2) - rbIter S (n + 1)) (S.subInterval k)
      ≤ ∑ k : Fin N, ENNReal.ofReal |S.α k| *
          eVariationOn (rbIter S (n + 1) - rbIter S n) S.domain :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin N, ENNReal.ofReal |S.α k|) *
          eVariationOn (rbIter S (n + 1) - rbIter S n) S.domain := (Finset.sum_mul _ _ _).symm

private lemma absolutelyContinuousOnInterval_rbIter_zero {N M : ℕ} [NeZero N]
    (S : FIFSetup N M) :
    AbsolutelyContinuousOnInterval (rbIter S 0) (S.x 0) (S.x (Fin.last N)) := by
  let Δ := S.x (Fin.last N) - S.x 0
  let d := S.y (Fin.last N) - S.y 0
  refine (TauCeti.absolutelyContinuousOnInterval_add_smul
    (S.y 0 - (S.x 0 / Δ) • d) (Δ⁻¹ • d) (S.x 0) (S.x (Fin.last N))).congr fun t _ ↦ ?_
  dsimp only [rbIter, Δ, d]
  rw [fifBanachBoundaryInterp_apply, ← mul_smul, ← div_eq_mul_inv, sub_div, sub_smul]
  abel

/-! ### Part 2: Section 3, Theorem `\ref{th3.14}` — Bounded Variation and Counterexample -/

private lemma sum_abs_α_lt_one_of_mul_lt {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (hcontr : ∀ k : Fin N, (N : ℝ) * |S.α k| < 1) :
    ∑ k : Fin N, |S.α k| < 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk_lt : ∀ k ∈ (Finset.univ : Finset (Fin N)), |S.α k| < 1 / (N : ℝ) := fun k _ ↦
    (lt_div_iff₀' hN_pos).mpr (hcontr k)
  calc ∑ k : Fin N, |S.α k|
      < ∑ _k : Fin N, (1 / (N : ℝ)) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hk_lt
    _ = (N : ℝ) * (1 / (N : ℝ)) := by simp
    _ = 1 := mul_one_div_cancel hN_pos.ne'

/-- Bounded variation of `S.h` on `S.domain` whenever every `S.q k` has bounded variation and
$\sum_{k \in \mathrm{Fin}\,N} |\alpha_k| < 1$. -/
theorem boundedVariationOn_h_of_sum_abs_lt_one {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (hq : ∀ k : Fin N, BoundedVariationOn (S.q k) S.domain)
    (hsum : ∑ k : Fin N, |S.α k| < 1) :
    BoundedVariationOn S.h S.domain := by
  let r : ℝ := ∑ k : Fin N, |S.α k|
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have h1r : 0 < 1 - r := sub_pos.mpr hsum
  have hbv0 : BoundedVariationOn (rbIter S 0) S.domain := by
    simpa [domain_eq, uIcc_of_le S.x_zero_lt_last.le] using
      (absolutelyContinuousOnInterval_rbIter_zero S).boundedVariationOn
  let V₀ : ℝ := (eVariationOn (rbIter S 0) S.domain).toReal
  let Qsum : ℝ := ∑ k : Fin N, (eVariationOn (S.q k) S.domain).toReal
  have hQ_eq : ∑ k : Fin N, eVariationOn (S.q k) S.domain = ENNReal.ofReal Qsum := by
    dsimp [Qsum]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_toReal (hq k)).symm
  have hr_eq : ∑ k : Fin N, ENNReal.ofReal |S.α k| = ENNReal.ofReal r :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm
  let MBV : ℝ := max V₀ (Qsum / (1 - r))
  have hMBV_nn : 0 ≤ MBV := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have hMBV_step : r * MBV + Qsum ≤ MBV := by
    have hQ_le : Qsum ≤ MBV * (1 - r) :=
      (div_le_iff₀ h1r).mp (le_max_right V₀ (Qsum / (1 - r)))
    linarith
  have hiter_le : ∀ n : ℕ, eVariationOn (rbIter S n) S.domain ≤ ENNReal.ofReal MBV := by
    intro n; induction n with
    | zero =>
      rw [← ENNReal.ofReal_toReal hbv0]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    | succ n ih =>
      calc eVariationOn (rbIter S (n + 1)) S.domain
          ≤ (∑ k : Fin N, ENNReal.ofReal |S.α k|) * eVariationOn (rbIter S n) S.domain +
              ∑ k : Fin N, eVariationOn (S.q k) S.domain := eVariationOn_rbIter_succ_le S n
        _ ≤ ENNReal.ofReal r * ENNReal.ofReal MBV + ENNReal.ofReal Qsum := by
            rw [hr_eq, hQ_eq]; gcongr
        _ = ENNReal.ofReal (r * MBV + Qsum) := by
            rw [← ENNReal.ofReal_mul hr_nn,
              ← ENNReal.ofReal_add (mul_nonneg hr_nn hMBV_nn)
                (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
        _ ≤ ENNReal.ofReal MBV := ENNReal.ofReal_le_ofReal hMBV_step
  have hlim := TauCeti.eVariationOn_le_liminf_of_eventually_le
    (Eventually.of_forall hiter_le) (fun t ht ↦ tendsto_rbIter S ht)
  rw [liminf_const] at hlim
  exact (hlim.trans_lt ENNReal.ofReal_lt_top).ne

/-- **Section 3, Theorem `\ref{th3.14}`** (L804): if every vertical perturbation $q_k$ has bounded
variation on $J = [x_0, x_N]$ and $N |\alpha_k| < 1$ for all $k \in \mathrm{Fin}\,N$, then the
vector-valued FIF $h$ has bounded variation on $J$ and its graph $G(h)$ has Hausdorff, upper box,
and lower box-counting dimensions all equal to $1$. -/
theorem theorem_3_14 {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (hq : ∀ k : Fin N, BoundedVariationOn (S.q k) S.domain)
    (hcontr : ∀ k : Fin N, (N : ℝ) * |S.α k| < 1) :
    BoundedVariationOn S.h S.domain ∧
      dimH S.graph = 1 ∧
      Metric.upperBoxDim S.graph = 1 ∧
      Metric.lowerBoxDim S.graph = 1 := by
  have hbv : BoundedVariationOn S.h S.domain :=
    boundedVariationOn_h_of_sum_abs_lt_one S hq (sum_abs_α_lt_one_of_mul_lt S hcontr)
  exact ⟨hbv,
    dimH_graphOn_Icc_eq_one_of_boundedVariationOn S.x_zero_lt_last hbv,
    upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn S.x_zero_lt_last hbv,
    lowerBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn S.x_zero_lt_last hbv⟩

/-- **Counterexample to the measure dichotomy in Theorem `\ref{th3.14}`** (L805, L825):
there exist a two-branch FIF `S : FIFSetup 2 1` on `[0, 1]` with nonzero vertical scaling
$\alpha_k = 1 / 4$ (satisfying $2 |\alpha_k| = 1 / 2 < 1$ and $q_k \in \mathcal{BV}([0, 1])$),
a probability vector $p = (1, 0)$, and an IFS invariant probability measure $\mu_*$ concentrated
on $G(h)$ for which $\dim_{\mathrm{H}}(\mu_*) = 0 \ne 1$ and neither $\mathcal{H}^1|_{G(h)}$ nor
$\mathcal{H}^1$ is absolutely continuous with respect to $\mu_*$. -/
theorem theorem_3_14_measure_counterexample :
    ∃ (S : FIFSetup 2 1) (p : Fin 2 → ℝ) (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 1))),
      (∀ k : Fin 2, S.α k ≠ 0) ∧
      (∀ k : Fin 2, BoundedVariationOn (S.q k) S.domain) ∧
      (∀ k : Fin 2, (2 : ℝ) * |S.α k| < 1) ∧
      IsIFSInvariantMeasure S.W p μ ∧
      μ S.graphᶜ = 0 ∧
      lowerMeasureHausdorffDim μ = 0 ∧
      upperMeasureHausdorffDim μ = 0 ∧
      ¬ ((μH[1] : Measure (ℝ × EuclideanSpace ℝ (Fin 1))).restrict S.graph ≪ μ) ∧
      ¬ ((μH[1] : Measure (ℝ × EuclideanSpace ℝ (Fin 1))) ≪ μ) := by
  let vec1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  let S : FIFSetup 2 1 :=
    { x := fun i ↦ (i : ℝ) / 2
      y := fun i ↦ vec1 ((i : ℝ) / 2)
      α := fun _ ↦ 1 / 4
      q := fun k t ↦ vec1 (((t + (k : ℝ)) / 2) - t / 4)
      hx_strict := fun i j hij ↦ by
        have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
        linarith
      hα_contr := isRBVerticallyContractive_iff.mpr fun _ ↦ by norm_num
      hq_cont := fun k ↦
        (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp_continuousOn
          (continuousOn_pi.mpr fun _ ↦ by fun_prop)
      hq_join := ⟨fun k ↦ by ext j; fin_cases k <;> simp [vec1],
        fun k ↦ by ext j; fin_cases k <;> simp [vec1]⟩ }
  let p : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  let p₀ : ℝ × EuclideanSpace ℝ (Fin 1) := (0, vec1 0)
  let μ : Measure (ℝ × EuclideanSpace ℝ (Fin 1)) := Measure.dirac p₀
  have hx0_eq : S.x 0 = 0 := by simp [S]
  have hxlast_eq : S.x (Fin.last 2) = 1 := by simp [S]
  have hh_id : EqOn vec1 S.h S.domain := by
    refine (S.eqOn_h_iff ?_).mpr fun k t _ ↦ ?_
    · exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun _ ↦ continuousOn_id)
    · have ha_half : S.a k = 1 / 2 := by
        rw [a_eq, fifScaleCoeff_apply, hx0_eq, hxlast_eq]
        fin_cases k <;> simp [S]; norm_num
      have hPk : S.P k t = (t + (k : ℝ)) / 2 := by
        rw [P_eq, fifSubMap_apply, fifShiftCoeff_apply, hx0_eq]
        change S.a k * t + (S.x k.castSucc - S.a k * 0) = _
        rw [ha_half]; fin_cases k <;> simp [S] <;> ring
      rw [hPk]; ext j; simp [S, vec1]; ring
  have h0_mem : (0 : ℝ) ∈ S.domain := by
    rw [domain_eq, hx0_eq, hxlast_eq]; exact ⟨le_rfl, zero_le_one⟩
  have hp₀_graph : p₀ ∈ S.graph := mem_graphOn.mpr ⟨h0_mem, (hh_id h0_mem).symm⟩
  have hW0_p₀ : S.W 0 p₀ = p₀ := by
    rw [W_eq]; ext
    · simpa [P_eq, hx0_eq, p₀] using S.P_zero 0
    · simp [S, p₀, vec1]
  have hq_bv : ∀ k : Fin 2, BoundedVariationOn (S.q k) S.domain := fun k ↦ by
    have hlip : LipschitzOnWith 1 (S.q k) (uIcc (S.x 0) (S.x (Fin.last 2))) := by
      refine LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ ?_
      rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, Real.dist_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.dist_eq,
        S, vec1]
      rw [Real.sqrt_sq_eq_abs, show ((u + (k : ℝ)) / 2 - u / 4) - ((v + (k : ℝ)) / 2 - v / 4) =
        (u - v) / 4 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (div_nonneg (abs_nonneg _) (by norm_num))]
      linarith [abs_nonneg (u - v)]
    have hbv := hlip.absolutelyContinuousOnInterval.boundedVariationOn
    rwa [uIcc_of_le S.x_zero_lt_last.le] at hbv
  have hinv : IsIFSInvariantMeasure S.W p μ := by
    refine ⟨Measure.dirac.isProbabilityMeasure, fun k ↦ by fin_cases k <;> simp [p],
      by simp [p], ?_⟩
    have hmeas0 : Measurable (S.W 0) := by
      have hWeq : S.W 0 = fun z ↦ (fifSubMap S.x 0 z.1, S.α 0 • z.2 + S.q 0 z.1) := by
        ext z <;> simp [W_eq]
      have hq0_cont : Continuous (S.q 0) :=
        (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp
          (continuous_pi fun _ ↦ by fun_prop)
      have hsmul : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ S.α 0 • z.2) :=
        (continuous_snd.const_smul (S.α 0)).measurable
      rw [hWeq]
      exact ((continuous_fifSubMap S.x 0).measurable.comp measurable_fst).prodMk
        (hsmul.add (hq0_cont.measurable.comp measurable_fst))
    rw [Fin.sum_univ_two, show p 1 = 0 by simp [p]]
    simp only [p, ↓reduceIte, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul,
      add_zero]
    dsimp only [μ]
    rw [Measure.map_dirac' hmeas0, hW0_p₀]
  have hcompl0 : μ S.graphᶜ = 0 := by simp [μ, hp₀_graph]
  have hlow0 : lowerMeasureHausdorffDim μ = 0 := by
    refine le_antisymm ?_ zero_le
    simpa [dimH_singleton] using lowerMeasureHausdorffDim_le_of_measurableSet_of_pos
      (μ := μ) (B := {p₀}) (MeasurableSet.singleton p₀) (by simp [μ])
  have hup0 : upperMeasureHausdorffDim μ = 0 := by
    refine le_antisymm ?_ zero_le
    simpa [dimH_singleton] using upperMeasureHausdorffDim_le_of_compl_eq_zero
      (μ := μ) (B := {p₀}) (by simp [μ])
  have hnot_ac : ¬ ((μH[1] : Measure (ℝ × EuclideanSpace ℝ (Fin 1))).restrict S.graph ≪ μ) := by
    intro hac
    let A : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := Set.graphOn S.h (Icc (1 / 2 : ℝ) 1)
    have hA_sub : A ⊆ S.graph := graphOn_mono S.h
      (by rw [domain_eq, hx0_eq, hxlast_eq]; exact Icc_subset_Icc (by norm_num) le_rfl)
    have hμA0 : μ A = 0 := by
      have hnot : p₀ ∉ A := fun hp ↦ by
        have hmem := (mem_graphOn.mp hp).1.1; dsimp [p₀] at hmem; linarith
      simp [μ, hnot]
    have hHA0 : (μH[1] : Measure (ℝ × EuclideanSpace ℝ (Fin 1))).restrict S.graph A = 0 := hac hμA0
    have hG_meas : MeasurableSet S.graph := by
      rw [S.graph_def, S.domain_def]
      exact (graphOn_Icc_compact S.continuousOn_h).isClosed.measurableSet
    rw [Measure.restrict_apply' hG_meas, inter_eq_left.mpr hA_sub] at hHA0
    have hfst_holder : HolderOnWith 1 1 (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) A :=
      holderOnWith_one.mpr (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
        rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_left _ _)
    have hvol_le := hfst_holder.hausdorffMeasure_image_le zero_lt_one zero_le_one
    rw [NNReal.coe_one, one_mul, image_fst_graphOn S.h (Icc (1 / 2 : ℝ) 1),
      hausdorffMeasure_real, Real.volume_Icc, hHA0] at hvol_le
    simp only [ENNReal.coe_one, ENNReal.one_rpow, mul_zero, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hvol_le
    linarith
  exact ⟨S, p, μ, fun _ ↦ by simp [S], hq_bv,
    fun _ ↦ by simp only [S, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num,
    hinv, hcompl0, hlow0, hup0, hnot_ac,
    fun hac ↦ hnot_ac (Measure.absolutelyContinuous_restrict.trans hac)⟩

/-! ### Part 3: Section 3, Theorem L836 — Absolute Continuity of Vector-Valued FIFs -/

private lemma sum_subInterval_len {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    ∑ k : Fin N, (S.x k.succ - S.x k.castSucc) = S.x (Fin.last N) - S.x 0 := by
  let xExt : ℕ → ℝ := fun i ↦ if hi : i < N + 1 then S.x ⟨i, hi⟩ else 0
  have hbij : ∑ k : Fin N, (S.x k.succ - S.x k.castSucc) =
      ∑ i ∈ Finset.range N, (xExt (i + 1) - xExt i) := by
    refine Finset.sum_bij (fun (k : Fin N) _ ↦ k.1)
      (fun k _ ↦ Finset.mem_range.mpr k.2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
    have h1 : k.1 < N + 1 := Nat.lt_succ_of_lt k.2
    have h2 : k.1 + 1 < N + 1 := Nat.succ_lt_succ k.2
    simp only [xExt, h1, h2, ↓reduceDIte]; rfl
  rw [hbij, Finset.sum_range_sub xExt N]
  have hN : N < N + 1 := Nat.lt_succ_self N
  have h0 : 0 < N + 1 := Nat.zero_lt_succ N
  simp only [xExt, hN, h0, ↓reduceDIte]; rfl

private lemma sum_a_eq_one {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    ∑ k : Fin N, S.a k = 1 := by
  simp only [a_eq, fifScaleCoeff_apply, ← Finset.sum_div, sum_subInterval_len S,
    div_self (sub_pos.mpr S.x_zero_lt_last).ne']

private lemma aMin_le_one {N M : ℕ} [NeZero N] (S : FIFSetup N M) : S.aMin ≤ 1 := by
  let k₀ : Fin N := ⟨0, NeZero.pos N⟩
  calc S.aMin ≤ S.a k₀ := S.aMin_le k₀
    _ ≤ ∑ k : Fin N, S.a k :=
        Finset.single_le_sum (fun k _ ↦ (S.a_pos k).le) (Finset.mem_univ k₀)
    _ = 1 := sum_a_eq_one S

private lemma absolutelyContinuousOnInterval_comp_PInv {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {g : ℝ → EuclideanSpace ℝ (Fin M)} (hg : AbsolutelyContinuousOnInterval g (S.x 0)
      (S.x (Fin.last N))) (k : Fin N) :
    AbsolutelyContinuousOnInterval (fun t ↦ g (S.PInv k t)) (S.x k.castSucc) (S.x k.succ) := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hg ε hε
  refine ⟨S.a k * δ, mul_pos (S.a_pos k) hδ_pos, fun E hE hlen ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (S.PInv k (E.2 i).1, S.PInv k (E.2 i).2))
  have hE'_mem : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (S.x 0) (S.x (Fin.last N)) := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi_mem := hE.1 i hi
      rw [uIcc_of_le (S.hx_strict k.castSucc_lt_succ).le] at hi_mem
      rw [uIcc_of_le S.x_zero_lt_last.le]
      exact ⟨S.PInv_mem_domain k hi_mem.1, S.PInv_mem_domain k hi_mem.2⟩
    · intro i hi j hj hij
      have hdisj : Disjoint (uIoc (E.2 i).1 (E.2 i).2) (uIoc (E.2 j).1 (E.2 j).2) :=
        hE.2 hi hj hij
      change Disjoint (uIoc (E'.2 i).1 (E'.2 i).2) (uIoc (E'.2 j).1 (E'.2 j).2)
      rw [Set.disjoint_left] at hdisj ⊢
      intro s hs₁ hs₂
      have hmono : StrictMono (S.P k) := fun u₁ u₂ hu ↦ by
        rw [P_eq, P_eq, fifSubMap_apply, fifSubMap_apply, ← a_eq]
        linarith [mul_lt_mul_of_pos_left hu (S.a_pos k)]
      have hmap : ∀ u v : ℝ, s ∈ uIoc (S.PInv k u) (S.PInv k v) → S.P k s ∈ uIoc u v := by
        intro u v hs
        have hle_pinv : ∀ x y : ℝ, x ≤ y → S.PInv k x ≤ S.PInv k y := fun x y hxy ↦ by
          have := sub_PInv S k y x
          have : 0 ≤ (y - x) / S.a k := div_nonneg (sub_nonneg.mpr hxy) (S.a_pos k).le
          linarith
        rcases le_total u v with huv | hvu
        · rw [uIoc_of_le (hle_pinv u v huv)] at hs; rw [uIoc_of_le huv]
          exact ⟨by simpa [S.P_PInv k u] using hmono hs.1,
            by simpa [S.P_PInv k v] using hmono.monotone hs.2⟩
        · rw [uIoc_of_ge (hle_pinv v u hvu)] at hs; rw [uIoc_of_ge hvu]
          exact ⟨by simpa [S.P_PInv k v] using hmono hs.1,
            by simpa [S.P_PInv k u] using hmono.monotone hs.2⟩
      exact hdisj (hmap _ _ hs₁) (hmap _ _ hs₂)
  have hE'_len : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ := by
    have hsum : ∑ i ∈ Finset.range E.1, dist (S.PInv k (E.2 i).1) (S.PInv k (E.2 i).2) =
        (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) / S.a k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ dist_PInv S k (E.2 i).1 (E.2 i).2
    dsimp only [E']; rwa [hsum, div_lt_iff₀' (S.a_pos k)]
  exact hδ E' hE'_mem hE'_len

private lemma absolutelyContinuousOnInterval_rbIter {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (hq : ∀ k : Fin N, AbsolutelyContinuousOnInterval (S.q k) (S.x 0) (S.x (Fin.last N)))
    (n : ℕ) :
    AbsolutelyContinuousOnInterval (rbIter S n) (S.x 0) (S.x (Fin.last N)) := by
  induction n with
  | zero => exact absolutelyContinuousOnInterval_rbIter_zero S
  | succ n ih =>
    refine AbsolutelyContinuousOnInterval.of_subdivision fun k ↦ ?_
    have h1 := (absolutelyContinuousOnInterval_comp_PInv S ih k).const_smul (S.α k)
    have h2 := absolutelyContinuousOnInterval_comp_PInv S (hq k) k
    refine (h1.add h2).congr fun t ht ↦ ?_
    rw [uIcc_of_le (S.hx_strict k.castSucc_lt_succ).le] at ht
    exact (rbIter_subInterval S n k ht).symm

private lemma sum_edist_disjWithin_le_eVariationOn_card {E : Type*} [PseudoMetricSpace E]
    (g : ℝ → E) {I : ℕ → ℝ × ℝ} :
    ∀ (k : ℕ) (F : Finset ℕ), F.card = k → ∀ {a b : ℝ}, a ≤ b →
      (∀ i ∈ F, min (I i).1 (I i).2 < max (I i).1 (I i).2) →
      (∀ i ∈ F, (I i).1 ∈ Icc a b ∧ (I i).2 ∈ Icc a b) →
      Set.Pairwise (F : Set ℕ)
        (fun i j ↦ Disjoint (uIoc (I i).1 (I i).2) (uIoc (I j).1 (I j).2)) →
      ∑ i ∈ F, edist (g (I i).1) (g (I i).2) ≤ eVariationOn g (Icc a b) := by
  intro k; induction k with
  | zero => intro F hk _ _ _ _ _ _; rw [Finset.card_eq_zero.mp hk]; simp
  | succ k ih =>
    intro F hk a b _ hlt hmem hdisj
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmax_min⟩ := Finset.exists_max_image F (fun i ↦ min (I i).1 (I i).2) hne
    let c : ℝ := min (I i₀).1 (I i₀).2
    let d : ℝ := max (I i₀).1 (I i₀).2
    have hi₀_mem := hmem i₀ hi₀
    have hac : a ≤ c := le_min hi₀_mem.1.1 hi₀_mem.2.1
    have hcb : c ≤ b := (min_le_left _ _).trans hi₀_mem.1.2
    have hcd : c < d := hlt i₀ hi₀
    let F' : Finset ℕ := F.erase i₀
    have hF'_card : F'.card = k := by rw [Finset.card_erase_of_mem hi₀, hk]; rfl
    have hF'_mem : ∀ j ∈ F', (I j).1 ∈ Icc a c ∧ (I j).2 ∈ Icc a c := by
      intro j hj
      have hjF : j ∈ F := Finset.mem_of_mem_erase hj
      have hne_j : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hj_ab := hmem j hjF
      have hmax_le : max (I j).1 (I j).2 ≤ c := by
        by_contra hnot
        have hgt : c < max (I j).1 (I j).2 := not_le.mp hnot
        have hlj : min (I j).1 (I j).2 ≤ c := hmax_min j hjF
        let x : ℝ := min (max (I j).1 (I j).2) d
        have hx₁ : x ∈ uIoc (I j).1 (I j).2 := by
          rw [uIoc, mem_Ioc]
          exact ⟨lt_min (hlj.trans_lt hgt) (hlj.trans_lt hcd), min_le_left _ _⟩
        have hx₂ : x ∈ uIoc (I i₀).1 (I i₀).2 := by
          rw [uIoc, mem_Ioc]; exact ⟨lt_min hgt hcd, min_le_right _ _⟩
        exact Set.disjoint_left.mp (hdisj hjF hi₀ hne_j) hx₁ hx₂
      exact ⟨⟨hj_ab.1.1, (le_max_left _ _).trans hmax_le⟩,
        ⟨hj_ab.2.1, (le_max_right _ _).trans hmax_le⟩⟩
    have hih := ih F' hF'_card hac (fun j hj ↦ hlt j (Finset.mem_of_mem_erase hj)) hF'_mem
      (hdisj.mono fun j hj ↦ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hj)))
    have hed₀ : edist (g (I i₀).1) (g (I i₀).2) ≤ eVariationOn g (Icc c b) :=
      eVariationOn.edist_le g ⟨min_le_left _ _, hi₀_mem.1.2⟩ ⟨min_le_right _ _, hi₀_mem.2.2⟩
    have hsplit := eVariationOn.Icc_add_Icc g (s := Icc a b) hac hcb ⟨hac, hcb⟩
    rw [inter_eq_right.mpr (Icc_subset_Icc_right hcb),
      inter_eq_right.mpr (Icc_subset_Icc_left hac), inter_self] at hsplit
    rw [← Finset.add_sum_erase F _ hi₀, add_comm]
    exact (add_le_add hih hed₀).trans_eq hsplit

private lemma sum_dist_disjWithin_le_toReal_eVariationOn {E : Type*} [PseudoMetricSpace E]
    {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hbv : BoundedVariationOn g (Icc a b))
    {E_seq : ℕ × (ℕ → ℝ × ℝ)} (hE : E_seq ∈ AbsolutelyContinuousOnInterval.disjWithin a b) :
    ∑ i ∈ Finset.range E_seq.1, dist (g (E_seq.2 i).1) (g (E_seq.2 i).2) ≤
      (eVariationOn g (Icc a b)).toReal := by
  classical
  let F : Finset ℕ := (Finset.range E_seq.1).filter fun i ↦ (E_seq.2 i).1 ≠ (E_seq.2 i).2
  have hed_eq : ∑ i ∈ Finset.range E_seq.1, edist (g (E_seq.2 i).1) (g (E_seq.2 i).2) =
      ∑ i ∈ F, edist (g (E_seq.2 i).1) (g (E_seq.2 i).2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range E_seq.1)
      (fun i ↦ (E_seq.2 i).1 ≠ (E_seq.2 i).2)]
    have hzero : ∑ i ∈ (Finset.range E_seq.1).filter (fun i ↦ ¬ (E_seq.2 i).1 ≠ (E_seq.2 i).2),
        edist (g (E_seq.2 i).1) (g (E_seq.2 i).2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero]
  have hed_le : ∑ i ∈ Finset.range E_seq.1, edist (g (E_seq.2 i).1) (g (E_seq.2 i).2) ≤
      eVariationOn g (Icc a b) := by
    rw [hed_eq]
    refine sum_edist_disjWithin_le_eVariationOn_card g F.card F rfl hab ?_ ?_ ?_
    · intro i hi
      rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi).2 with hlt | hgt
      · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
      · rwa [min_eq_right hgt.le, max_eq_left hgt.le]
    · intro i hi; have hm := hE.1 i (Finset.mem_filter.mp hi).1; rwa [uIcc_of_le hab] at hm
    · intro i hi j hj hij
      exact hE.2 (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1) hij
  have hreal := ENNReal.toReal_mono hbv hed_le
  rwa [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _),
    Finset.sum_congr rfl fun i _ ↦ (dist_edist _ _).symm] at hreal

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr1)]
  have hid : (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [hid]; linarith [pow_nonneg hr0 k]

/-- Absolute continuity of `S.h` on `[S.x 0, S.x (Fin.last N)]` whenever every perturbation `S.q k`
is absolutely continuous and $\sum_{k \in \mathrm{Fin}\,N} |\alpha_k| < 1$. -/
theorem absolutelyContinuousOnInterval_h_of_sum_abs_lt_one {N M : ℕ} [NeZero N]
    (S : FIFSetup N M)
    (hq : ∀ k : Fin N, AbsolutelyContinuousOnInterval (S.q k) (S.x 0) (S.x (Fin.last N)))
    (hsum : ∑ k : Fin N, |S.α k| < 1) :
    AbsolutelyContinuousOnInterval S.h (S.x 0) (S.x (Fin.last N)) := by
  let r : ℝ := ∑ k : Fin N, |S.α k|
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1r : 0 < 1 - r := sub_pos.mpr hsum
  have hr_eq : ∑ k : Fin N, ENNReal.ofReal |S.α k| = ENNReal.ofReal r :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm
  have hbv0 : BoundedVariationOn (rbIter S 0) S.domain := by
    simpa [domain_eq, uIcc_of_le S.x_zero_lt_last.le] using
      (absolutelyContinuousOnInterval_rbIter S hq 0).boundedVariationOn
  have hbv1 : BoundedVariationOn (rbIter S 1) S.domain := by
    simpa [domain_eq, uIcc_of_le S.x_zero_lt_last.le] using
      (absolutelyContinuousOnInterval_rbIter S hq 1).boundedVariationOn
  have hbv10 : BoundedVariationOn (rbIter S 1 - rbIter S 0) S.domain := hbv1.sub hbv0
  let V₁₀ : ℝ := (eVariationOn (rbIter S 1 - rbIter S 0) S.domain).toReal
  have hV₁₀_nn : 0 ≤ V₁₀ := ENNReal.toReal_nonneg
  have hstep : ∀ m : ℕ,
      eVariationOn (rbIter S (m + 1) - rbIter S m) S.domain ≤ ENNReal.ofReal (r ^ m * V₁₀) := by
    intro m; induction m with
    | zero => rw [pow_zero, one_mul]; exact (ENNReal.ofReal_toReal hbv10).symm.le
    | succ m ih =>
      calc eVariationOn (rbIter S (m + 2) - rbIter S (m + 1)) S.domain
          ≤ (∑ k : Fin N, ENNReal.ofReal |S.α k|) *
              eVariationOn (rbIter S (m + 1) - rbIter S m) S.domain :=
            eVariationOn_rbIter_diff_succ_le S m
        _ ≤ ENNReal.ofReal r * ENNReal.ofReal (r ^ m * V₁₀) := by rw [hr_eq]; gcongr
        _ = ENNReal.ofReal (r ^ (m + 1) * V₁₀) := by
            rw [← ENNReal.ofReal_mul hr0, pow_succ']; ring_nf
  have htele : ∀ n k : ℕ, eVariationOn (rbIter S (n + k) - rbIter S n) S.domain ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range k, r ^ j) * (r ^ n * V₁₀)) := by
    intro n k; induction k with
    | zero =>
      simp only [Nat.add_zero, sub_self, Finset.range_zero, Finset.sum_empty, zero_mul,
        ENNReal.ofReal_zero]; simp [eVariationOn]
    | succ k ih =>
      have hdecomp : rbIter S (n + (k + 1)) - rbIter S n =
          (rbIter S (n + k + 1) - rbIter S (n + k)) + (rbIter S (n + k) - rbIter S n) := by
        ext t; simp [Nat.add_assoc]
      rw [hdecomp]
      calc eVariationOn ((rbIter S (n + k + 1) - rbIter S (n + k)) +
              (rbIter S (n + k) - rbIter S n)) S.domain
          ≤ eVariationOn (rbIter S (n + k + 1) - rbIter S (n + k)) S.domain +
              eVariationOn (rbIter S (n + k) - rbIter S n) S.domain := eVariationOn.add_le
        _ ≤ ENNReal.ofReal (r ^ (n + k) * V₁₀) +
              ENNReal.ofReal ((∑ j ∈ Finset.range k, r ^ j) * (r ^ n * V₁₀)) :=
            add_le_add (hstep (n + k)) ih
        _ = ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), r ^ j) * (r ^ n * V₁₀)) := by
            rw [← ENNReal.ofReal_add (by positivity)
              (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _) (by positivity))]
            congr 1; rw [Finset.sum_range_succ, pow_add]; ring
  have htail : ∀ n : ℕ, eVariationOn (S.h - rbIter S n) S.domain ≤
      ENNReal.ofReal (r ^ n / (1 - r) * V₁₀) := fun n ↦ by
    have hev : ∀ k : ℕ, eVariationOn (rbIter S (n + k) - rbIter S n) S.domain ≤
        ENNReal.ofReal (r ^ n / (1 - r) * V₁₀) := fun k ↦ by
      refine (htele n k).trans (ENNReal.ofReal_le_ofReal ?_)
      calc (∑ j ∈ Finset.range k, r ^ j) * (r ^ n * V₁₀)
          ≤ (1 / (1 - r)) * (r ^ n * V₁₀) :=
            mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hr0 hsum k)
              (mul_nonneg (pow_nonneg hr0 n) hV₁₀_nn)
        _ = r ^ n / (1 - r) * V₁₀ := by ring
    have hpt : ∀ t ∈ S.domain,
        Tendsto (fun k ↦ (rbIter S (n + k) - rbIter S n) t) atTop
          (𝓝 ((S.h - rbIter S n) t)) := fun t ht ↦ by
      have h1 : Tendsto (fun k ↦ rbIter S (n + k) t) atTop (𝓝 (S.h t)) := by
        simpa [Function.comp_def, Nat.add_comm] using
          (tendsto_rbIter S ht).comp (tendsto_add_atTop_nat n)
      exact h1.sub tendsto_const_nhds
    have hlim := TauCeti.eVariationOn_le_liminf_of_eventually_le (Eventually.of_forall hev) hpt
    rwa [liminf_const] at hlim
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  have htend0 : Tendsto (fun n : ℕ ↦ r ^ n / (1 - r) * V₁₀) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hsum).mul_const (1 - r)⁻¹).mul_const V₁₀
  obtain ⟨n, hn⟩ := (htend0.eventually (gt_mem_nhds (half_pos hε))).exists
  have hac_n := absolutelyContinuousOnInterval_rbIter S hq n
  rw [absolutelyContinuousOnInterval_iff] at hac_n
  obtain ⟨δ, hδ_pos, hδ⟩ := hac_n (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun E_seq hE hlen ↦ ?_⟩
  have hbv_tail : BoundedVariationOn (S.h - rbIter S n) S.domain :=
    ((htail n).trans_lt ENNReal.ofReal_lt_top).ne
  have hvar_sum := sum_dist_disjWithin_le_toReal_eVariationOn S.x_zero_lt_last.le hbv_tail hE
  rw [← domain_eq] at hvar_sum
  have htoReal_le : (eVariationOn (S.h - rbIter S n) S.domain).toReal ≤
      r ^ n / (1 - r) * V₁₀ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (htail n)
  have htri : ∑ i ∈ Finset.range E_seq.1, dist (S.h (E_seq.2 i).1) (S.h (E_seq.2 i).2) ≤
      (∑ i ∈ Finset.range E_seq.1,
        dist ((S.h - rbIter S n) (E_seq.2 i).1) ((S.h - rbIter S n) (E_seq.2 i).2)) +
      ∑ i ∈ Finset.range E_seq.1,
        dist (rbIter S n (E_seq.2 i).1) (rbIter S n (E_seq.2 i).2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have heq : S.h (E_seq.2 i).1 - S.h (E_seq.2 i).2 =
        ((S.h - rbIter S n) (E_seq.2 i).1 - (S.h - rbIter S n) (E_seq.2 i).2) +
          (rbIter S n (E_seq.2 i).1 - rbIter S n (E_seq.2 i).2) := by
      simp only [Pi.sub_apply]; abel
    rw [heq]; exact norm_add_le _ _
  linarith [hδ E_seq hE hlen]

/-- **Section 3, Theorem L836** (`theorem_3_15`): if every vertical perturbation $q_k$ is
absolutely continuous on $J = [x_0, x_N]$ and $N |\alpha_k| < a_{\min}$ for all
$k \in \mathrm{Fin}\,N$, then the vector-valued FIF $h$ is absolutely continuous on $J$ and its
graph $G(h)$ has Hausdorff, upper box, and lower box-counting dimensions all equal to $1$. -/
theorem theorem_3_15 {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (hq : ∀ k : Fin N, AbsolutelyContinuousOnInterval (S.q k) (S.x 0) (S.x (Fin.last N)))
    (hcontr : ∀ k : Fin N, (N : ℝ) * |S.α k| < S.aMin) :
    AbsolutelyContinuousOnInterval S.h (S.x 0) (S.x (Fin.last N)) ∧
      dimH S.graph = 1 ∧
      Metric.upperBoxDim S.graph = 1 ∧
      Metric.lowerBoxDim S.graph = 1 := by
  have hcontr1 : ∀ k : Fin N, (N : ℝ) * |S.α k| < 1 :=
    fun k ↦ (hcontr k).trans_le (aMin_le_one S)
  have hac : AbsolutelyContinuousOnInterval S.h (S.x 0) (S.x (Fin.last N)) :=
    absolutelyContinuousOnInterval_h_of_sum_abs_lt_one S hq (sum_abs_α_lt_one_of_mul_lt S hcontr1)
  have hbv : BoundedVariationOn S.h S.domain := by
    simpa [domain_eq, uIcc_of_le S.x_zero_lt_last.le] using hac.boundedVariationOn
  exact ⟨hac,
    dimH_graphOn_Icc_eq_one_of_absolutelyContinuousOnInterval S.x_zero_lt_last hac,
    upperBoxDim_graphOn_Icc_eq_one_of_absolutelyContinuousOnInterval S.x_zero_lt_last hac,
    lowerBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn S.x_zero_lt_last hbv⟩

/-! ### Part 4: Falconer–Fraser Dyadic Oscillation Spaces (`lemma_RFD`, `theorem_hinV`, L885) -/

/-- Level-`n` vector-valued dyadic oscillation sum
$\sum_{j=0}^{2^n - 1} R_f(I_{n,j}(a, b))$, where $R_f(O) = \mathrm{diam}(f(O))$ (`main.tex` L846).
-/
noncomputable def vectorDyadicOscSum {M : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin M)) (a b : ℝ)
    (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), Metric.diam (f '' ffDyadicCell a b n j)

/-- Membership predicate for the paper's vector-valued dyadic oscillation space
$V_\alpha([a, b], \mathbb{R}^M)$ (`main.tex` L845–847): `f` is continuous on `[a, b]` and
$\sup_{n \in \mathbb{N}} 2^{-n(\alpha - 1)} \sum_{j=0}^{2^n - 1} R_f(I_{n,j}(a, b)) < \infty$.
Note that `main.tex` places $2^{n(\alpha - 1)}$ in the denominator ($\alpha \ge 1$), corresponding
to smoothness index $\gamma = 2 - \alpha \le 1$ in `MeasureTheory.FalconerFraserSpace a b (2 - α)`.
-/
def MemVectorOscSpace {M : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin M)) (a b α : ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧
    BddAbove (Set.range fun n : ℕ ↦ vectorDyadicOscSum f a b n / (2 : ℝ) ^ ((n : ℝ) * (α - 1)))

private lemma setOsc_eq_of_bdd {g : ℝ → ℝ} {O : Set ℝ}
    (hO_ne : O.Nonempty) (hup : BddAbove (g '' O)) (hlo : BddBelow (g '' O)) :
    setOsc g O = sSup (g '' O) - sInf (g '' O) := by
  have hdef : setOsc g O =
      (by classical
          exact if O.Nonempty ∧ BddAbove (g '' O) ∧ BddBelow (g '' O) then
            sSup (g '' O) - sInf (g '' O)
          else 0) := rfl
  rw [hdef]; split_ifs with h
  · rfl
  · exact (h ⟨hO_ne, hup, hlo⟩).elim

private lemma dyadicOscSum_eq_sum (g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    dyadicOscSum g a b n = ∑ j ∈ Finset.range (2 ^ n), setOsc g (ffDyadicCell a b n j) := rfl

private lemma setOsc_eq_diam_image {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    {O : Set ℝ} (hO_ne : O.Nonempty) (hO_sub : O ⊆ Icc a b) :
    setOsc g O = Metric.diam (g '' O) := by
  have hcomp : IsCompact (g '' Icc a b) := isCompact_Icc.image_of_continuousOn hg
  have hbdd_O : Bornology.IsBounded (g '' O) := hcomp.isBounded.subset (image_mono hO_sub)
  have hup : BddAbove (g '' O) := hcomp.bddAbove.mono (image_mono hO_sub)
  have hlo : BddBelow (g '' O) := hcomp.bddBelow.mono (image_mono hO_sub)
  rw [setOsc_eq_of_bdd hO_ne hup hlo]
  apply le_antisymm
  · have h1 : ∀ y ∈ g '' O, sSup (g '' O) - y ≤ Metric.diam (g '' O) := fun y hy ↦ by
      rw [sub_le_iff_le_add]
      refine csSup_le (hO_ne.image g) fun x hx ↦ ?_
      have hd := Metric.dist_le_diam_of_mem hbdd_O hx hy
      rw [Real.dist_eq] at hd
      linarith [le_abs_self (x - y)]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    exact le_csInf (hO_ne.image g) fun y hy ↦ sub_le_comm.mp (h1 y hy)
  · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr ?_) fun x hx y hy ↦ ?_
    · rcases hO_ne with ⟨t₀, ht₀⟩
      exact (csInf_le hlo ⟨t₀, ht₀, rfl⟩).trans (le_csSup hup ⟨t₀, ht₀, rfl⟩)
    · rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [csInf_le hlo hx, le_csSup hup hy],
        by linarith [le_csSup hup hx, csInf_le hlo hy]⟩

private lemma euclidean_norm_le_sum_abs {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    ‖v‖ ≤ ∑ i : Fin M, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsq : ∑ i : Fin M, ‖v i‖ ^ 2 = ∑ i : Fin M, |v i| ^ 2 := by simp
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private lemma dyadicOscSum_coord_le_vectorDyadicOscSum {M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin M)} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (i : Fin M) (n : ℕ) :
    dyadicOscSum (fun t ↦ f t i) a b n ≤ vectorDyadicOscSum f a b n := by
  rw [dyadicOscSum_eq_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hsub := ffDyadicCell_subset_Icc hab (Finset.mem_range.mp hj)
  have hne := ffDyadicCell_nonempty hab n j
  have hf_coord : ContinuousOn (fun t ↦ f t i) (Icc a b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).comp_continuousOn hf
  rw [setOsc_eq_diam_image hf_coord hne hsub]
  have hbdd_f : Bornology.IsBounded (f '' ffDyadicCell a b n j) :=
    (isCompact_Icc.image_of_continuousOn hf).isBounded.subset (image_mono hsub)
  refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
  calc dist (f t₁ i) (f t₂ i)
      = ‖(f t₁ - f t₂) i‖ := by rw [dist_eq_norm]; rfl
    _ ≤ ‖f t₁ - f t₂‖ := PiLp.norm_apply_le (f t₁ - f t₂) i
    _ ≤ Metric.diam (f '' ffDyadicCell a b n j) := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hbdd_f ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩

private lemma vectorDyadicOscSum_le_sum_dyadicOscSum {M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin M)} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (n : ℕ) :
    vectorDyadicOscSum f a b n ≤ ∑ i : Fin M, dyadicOscSum (fun t ↦ f t i) a b n := by
  simp only [dyadicOscSum_eq_sum]
  dsimp only [vectorDyadicOscSum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hsub := ffDyadicCell_subset_Icc hab (Finset.mem_range.mp hj)
  have hne := ffDyadicCell_nonempty hab n j
  refine Metric.diam_le_of_forall_dist_le
    (Finset.sum_nonneg fun i _ ↦ setOsc_nonneg (fun t ↦ f t i) _) ?_
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
  rw [dist_eq_norm]
  refine (euclidean_norm_le_sum_abs (f t₁ - f t₂)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hf_coord : ContinuousOn (fun t ↦ f t i) (Icc a b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).comp_continuousOn hf
  have hbdd_i : Bornology.IsBounded ((fun t ↦ f t i) '' ffDyadicCell a b n j) :=
    (isCompact_Icc.image_of_continuousOn hf_coord).isBounded.subset (image_mono hsub)
  rw [setOsc_eq_diam_image hf_coord hne hsub]
  simpa [Real.dist_eq] using
    Metric.dist_le_diam_of_mem hbdd_i ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩

/-- **Canonical Carrier Equivalence**: a function `f : ℝ → EuclideanSpace ℝ (Fin M)` belongs to
the vector-valued oscillation space `MemVectorOscSpace f a b α` ($V_\alpha([a, b], \mathbb{R}^M)$)
if and only if `f` is continuous on `[a, b]` and every coordinate `t ↦ f t i` belongs to
`MeasureTheory.FalconerFraserSpace a b (2 - α)`. -/
theorem memVectorOscSpace_iff_forall_falconerFraserSpace {M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin M)} {a b α : ℝ} (hab : a ≤ b) :
    MemVectorOscSpace f a b α ↔
      ContinuousOn f (Icc a b) ∧
        ∀ i : Fin M, ∃ g : FalconerFraserSpace a b (2 - α),
          ∀ x (hx : x ∈ Icc a b), g ⟨x, hx⟩ = f x i := by
  have hw : ∀ (n : ℕ) (v : ℝ),
      v / (2 : ℝ) ^ ((n : ℝ) * (α - 1)) = (2 : ℝ) ^ ((n : ℝ) * ((2 - α) - 1)) * v := fun n v ↦ by
    rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]
    congr 2; ring
  constructor
  · rintro ⟨hf, C, hC⟩
    refine ⟨hf, fun i ↦ ?_⟩
    have hf_i : ContinuousOn (fun t ↦ f t i) (Icc a b) :=
      (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).comp_continuousOn hf
    rw [mem_falconerFraserSpace_iff hab hf_i]
    refine ⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    dsimp only
    rw [← hw n]
    exact (div_le_div_of_nonneg_right
      (dyadicOscSum_coord_le_vectorDyadicOscSum hab hf i n) (by positivity)).trans (hC ⟨n, rfl⟩)
  · rintro ⟨hf, hcoord⟩
    refine ⟨hf, ?_⟩
    have hbdd_i : ∀ i : Fin M, BddAbove (Set.range fun n : ℕ ↦
        (2 : ℝ) ^ ((n : ℝ) * ((2 - α) - 1)) * dyadicOscSum (fun t ↦ f t i) a b n) := fun i ↦ by
      have hf_i : ContinuousOn (fun t ↦ f t i) (Icc a b) :=
        (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).comp_continuousOn hf
      exact (mem_falconerFraserSpace_iff hab hf_i).mp (hcoord i)
    choose B hB using hbdd_i
    refine ⟨∑ i : Fin M, B i, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    dsimp only
    rw [hw n]
    calc (2 : ℝ) ^ ((n : ℝ) * ((2 - α) - 1)) * vectorDyadicOscSum f a b n
        ≤ (2 : ℝ) ^ ((n : ℝ) * ((2 - α) - 1)) *
            ∑ i : Fin M, dyadicOscSum (fun t ↦ f t i) a b n :=
          mul_le_mul_of_nonneg_left (vectorDyadicOscSum_le_sum_dyadicOscSum hab hf n)
            (by positivity)
      _ = ∑ i : Fin M, (2 : ℝ) ^ ((n : ℝ) * ((2 - α) - 1)) *
            dyadicOscSum (fun t ↦ f t i) a b n := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin M, B i := Finset.sum_le_sum fun i _ ↦ hB i ⟨n, rfl⟩

private def dyadicBlockOffset {N : ℕ} (r : Fin N → ℕ) (n : ℕ) (k : Fin N) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < k.1), 2 ^ (n - r j)

private lemma x_sub_x_zero_eq_prefix_sum {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    ∀ (m : ℕ) (hm : m < N + 1),
      S.x ⟨m, hm⟩ - S.x 0 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), (S.x j.succ - S.x j.castSucc) := by
  intro m; induction m with
  | zero => intro hm; change S.x 0 - S.x 0 = _; simp
  | succ m ih =>
    intro hm
    let k₀ : Fin N := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.1 < m + 1) =
        insert k₀ (Finset.univ.filter (fun j : Fin N ↦ j.1 < m)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun heq ↦ Or.inl (Fin.ext heq)),
        fun h ↦ h.elim (fun heq ↦ heq ▸ Nat.lt_succ_self m) Nat.lt_succ_of_lt⟩
    rw [hfilt, Finset.sum_insert (by simp [k₀] : k₀ ∉ _), ← ih (Nat.lt_of_succ_lt hm)]
    change S.x k₀.succ - S.x 0 = (S.x k₀.succ - S.x k₀.castSucc) + (S.x k₀.castSucc - S.x 0); ring

private lemma domain_len_eq_one_of_dyadic {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {r : Fin N → ℕ}
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k))
    (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1) :
    S.x (Fin.last N) - S.x 0 = 1 := by
  rw [← sum_subInterval_len S, Finset.sum_congr rfl fun k _ ↦ hsub_len k, hsum_len]

private lemma sum_pow_sub_eq_pow {N : ℕ} {r : Fin N → ℕ} {n : ℕ}
    (hn : ∀ k : Fin N, r k ≤ n) (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1) :
    ∑ k : Fin N, 2 ^ (n - r k) = 2 ^ n := by
  have hreal : ((∑ k : Fin N, 2 ^ (n - r k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    have hterm : ∀ k : Fin N, (2 : ℝ) ^ (n - r k) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (r k) := fun k ↦ by
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - r k) * (2 : ℝ) ^ (r k) := by
        rw [← pow_add, Nat.sub_add_cancel (hn k)]
      rw [hpow, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    simp only [hterm, ← Finset.mul_sum, hsum_len, mul_one]
  exact_mod_cast hreal

private lemma x_castSucc_eq_dyadicBlockOffset {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {r : Fin N → ℕ} {n : ℕ} (hn : ∀ k : Fin N, r k ≤ n)
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k)) (k : Fin N) :
    S.x k.castSucc = S.x 0 + (dyadicBlockOffset r n k : ℝ) / (2 : ℝ) ^ n := by
  have hx := x_sub_x_zero_eq_prefix_sum S k.1 (Nat.lt_succ_of_lt k.2)
  change S.x k.castSucc - S.x 0 = _ at hx
  have hsum : (dyadicBlockOffset r n k : ℝ) / (2 : ℝ) ^ n =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < k.1), (S.x j.succ - S.x j.castSucc) := by
    dsimp [dyadicBlockOffset]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - r j) * (2 : ℝ) ^ (r j) := by
      rw [← pow_add, Nat.sub_add_cancel (hn j)]
    rw [hsub_len j, hpow, one_div, inv_pow]; field_simp
  linarith

private lemma ffDyadicCell_offset_eq_image_P {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {r : Fin N → ℕ} {n : ℕ} (hn : ∀ k : Fin N, r k ≤ n)
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k))
    (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1) (k : Fin N) (m : ℕ) :
    ffDyadicCell (S.x 0) (S.x (Fin.last N)) n (dyadicBlockOffset r n k + m) =
      S.P k '' ffDyadicCell (S.x 0) (S.x (Fin.last N)) (n - r k) m := by
  have hlen1 := domain_len_eq_one_of_dyadic S hsub_len hsum_len
  have hak : S.a k = (1 / 2 : ℝ) ^ (r k) := by
    rw [a_eq, fifScaleCoeff_apply, hsub_len k, hlen1, div_one]
  have hPk_apply : ∀ u : ℝ, S.P k u = S.x k.castSucc + (1 / 2 : ℝ) ^ (r k) * (u - S.x 0) :=
    fun u ↦ by
      rw [P_eq, fifSubMap_apply, fifShiftCoeff_apply]
      change S.a k * u + (S.x k.castSucc - S.a k * S.x 0) = _; rw [hak]; ring
  let u : ℝ := S.x 0 + (m : ℝ) * (S.x (Fin.last N) - S.x 0) / (2 : ℝ) ^ (n - r k)
  let v : ℝ := S.x 0 + ((m : ℝ) + 1) * (S.x (Fin.last N) - S.x 0) / (2 : ℝ) ^ (n - r k)
  have himg_Icc : S.P k '' Icc u v = Icc (S.P k u) (S.P k v) := by
    ext t; constructor
    · rintro ⟨s, ⟨hsu, hsv⟩, rfl⟩
      rw [hPk_apply u, hPk_apply s, hPk_apply v]
      exact ⟨by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (r k)],
        by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (r k)]⟩
    · intro ht
      refine ⟨S.PInv k t, ?_, S.P_PInv k t⟩
      have h1 := sub_PInv S k t (S.P k u); rw [S.PInv_P k u] at h1
      have h2 := sub_PInv S k (S.P k v) t; rw [S.PInv_P k v] at h2
      have hd1 : 0 ≤ (t - S.P k u) / S.a k := div_nonneg (sub_nonneg.mpr ht.1) (S.a_pos k).le
      have hd2 : 0 ≤ (S.P k v - t) / S.a k := div_nonneg (sub_nonneg.mpr ht.2) (S.a_pos k).le
      exact ⟨by linarith, by linarith⟩
  rw [ffDyadicCell_def, ffDyadicCell_def, himg_Icc]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (r k) * (2 : ℝ) ^ (n - r k) := by
    rw [← pow_add, Nat.add_sub_of_le (hn k)]
  have hx_off := x_castSucc_eq_dyadicBlockOffset S hn hsub_len k
  congr 1
  · dsimp [u]; rw [hPk_apply, hx_off, hlen1, one_div, inv_pow, hpow]
    push_cast; field_simp; ring
  · dsimp [v]; rw [hPk_apply, hx_off, hlen1, one_div, inv_pow, hpow]
    push_cast; field_simp; ring

private lemma mem_dyadic_subInterval_iff_Ico {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {r : Fin N → ℕ} {n : ℕ} (hn : ∀ k : Fin N, r k ≤ n)
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k))
    (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1) (k : Fin N) (j : ℕ) :
    (j < 2 ^ n ∧ ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j ⊆ S.P k '' S.domain) ↔
      j ∈ Finset.Ico (dyadicBlockOffset r n k) (dyadicBlockOffset r n k + 2 ^ (n - r k)) := by
  have hlen1 := domain_len_eq_one_of_dyadic S hsub_len hsum_len
  have htot := sum_pow_sub_eq_pow hn hsum_len
  have hoff_bound : dyadicBlockOffset r n k + 2 ^ (n - r k) ≤ 2 ^ n := by
    have hnot : k ∉ Finset.univ.filter (fun j : Fin N ↦ j.1 < k.1) := by simp
    rw [← htot]; dsimp only [dyadicBlockOffset]
    rw [add_comm, ← Finset.sum_insert (f := fun j : Fin N ↦ 2 ^ (n - r j)) hnot]
    exact Finset.sum_le_sum_of_subset fun j _ ↦ Finset.mem_univ j
  have hx_L := x_castSucc_eq_dyadicBlockOffset S hn hsub_len k
  have hx_R : S.x k.succ =
      S.x 0 + ((dyadicBlockOffset r n k + 2 ^ (n - r k) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - r k) * (2 : ℝ) ^ (r k) := by
      rw [← pow_add, Nat.sub_add_cancel (hn k)]
    have hstep : (2 : ℝ) ^ (n - r k) / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (r k) := by
      rw [hpow, one_div, inv_pow]; field_simp
    have h1 := hsub_len k; push_cast; rw [add_div, hstep]; linarith
  rw [Finset.mem_Ico, S.image_P_domain k, subInterval_eq, ffDyadicCell_def, hlen1, mul_one,
    mul_one, hx_L, hx_R]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hj_le : S.x 0 + (j : ℝ) / (2 : ℝ) ^ n ≤ S.x 0 + ((j : ℝ) + 1) / (2 : ℝ) ^ n :=
    add_le_add_right (div_le_div_of_nonneg_right (by linarith) h2n.le) _
  rw [Set.Icc_subset_Icc_iff hj_le]
  constructor
  · rintro ⟨_, h1, h2⟩
    have h1' : (dyadicBlockOffset r n k : ℝ) ≤ j :=
      (div_le_div_iff_of_pos_right h2n).mp ((add_le_add_iff_left (S.x 0)).mp h1)
    have h2' : (j : ℝ) + 1 ≤ ((dyadicBlockOffset r n k + 2 ^ (n - r k) : ℕ) : ℝ) :=
      (div_le_div_iff_of_pos_right h2n).mp ((add_le_add_iff_left (S.x 0)).mp h2)
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨lt_of_lt_of_le h2 hoff_bound,
      add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast h1) h2n.le) _,
      add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast h2) h2n.le) _⟩

/-- **Section 3, Lemma `\ref{RFD}`** (L848): if $|P_k(J)| = x_{k+1} - x_k = 2^{-r_k}$ with
$\sum_{k \in \mathrm{Fin}\,N} 2^{-r_k} = 1$, then for every level $n \ge \max_k r_k$ and any
metric-space-valued function `f : ℝ → E`, the level-$n$ dyadic diameter sum over $J$ partitions
additively across the subintervals $P_k(J)$. -/
theorem lemma_RFD {N M : ℕ} [NeZero N] {E : Type*} [PseudoMetricSpace E]
    (S : FIFSetup N M) (f : ℝ → E) {r : Fin N → ℕ} {n : ℕ}
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k))
    (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1)
    (hn : ∀ k : Fin N, r k ≤ n) :
    ∑ j ∈ Finset.range (2 ^ n),
        Metric.diam (f '' ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j) =
      ∑ k : Fin N,
        ∑ᶠ j ∈ {j : ℕ | j < 2 ^ n ∧
            ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j ⊆ S.P k '' S.domain},
          Metric.diam (f '' ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j) := by
  have htot := sum_pow_sub_eq_pow hn hsum_len
  let block : Fin N → Finset ℕ := fun k ↦
    Finset.Ico (dyadicBlockOffset r n k) (dyadicBlockOffset r n k + 2 ^ (n - r k))
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) block := by
    intro k₁ _ k₂ _ hne
    have hlt_disj : ∀ {a b : Fin N}, a < b → Disjoint (block a) (block b) := by
      intro a b hab
      have hsub : insert a (Finset.univ.filter (fun j : Fin N ↦ j.1 < a.1)) ⊆
          Finset.univ.filter (fun j : Fin N ↦ j.1 < b.1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.elim (fun heq ↦ heq ▸ hab) (fun hja ↦ lt_trans hja hab)
      have hnot : a ∉ Finset.univ.filter (fun j : Fin N ↦ j.1 < a.1) := by simp
      have hle : dyadicBlockOffset r n a + 2 ^ (n - r a) ≤ dyadicBlockOffset r n b := by
        dsimp only [dyadicBlockOffset]
        rw [add_comm, ← Finset.sum_insert (f := fun j : Fin N ↦ 2 ^ (n - r j)) hnot]
        exact Finset.sum_le_sum_of_subset hsub
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Ico] at hj1 hj2; omega
    exact (lt_or_gt_of_ne hne).elim hlt_disj (fun hgt ↦ (hlt_disj hgt).symm)
  have hbiU : Finset.univ.biUnion block = Finset.range (2 ^ n) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨k, _, hjk⟩
      exact Finset.mem_range.mpr ((mem_dyadic_subInterval_iff_Ico S hn hsub_len hsum_len k j).mpr
        hjk).1
    · rw [Finset.card_biUnion hdisj, Finset.card_range]
      have hcards : ∑ k : Fin N, (block k).card = ∑ k : Fin N, 2 ^ (n - r k) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [block]
      rw [hcards, htot]
  conv_lhs => rw [← hbiU, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hset : {j : ℕ | j < 2 ^ n ∧
      ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j ⊆ S.P k '' S.domain} = (block k : Set ℕ) := by
    ext j; exact mem_dyadic_subInterval_iff_Ico S hn hsub_len hsum_len k j
  rw [hset, finsum_mem_coe_finset]

/-- Rescaled form of `lemma_RFD`: each subinterval sum over $O \subseteq P_k(J)$ with
$|O| = 2^{-n}$ equals the sum over the $2^{n - r_k}$ dyadic images $P_k(I_{n - r_k, m})$. -/
theorem lemma_RFD_rescaled {N M : ℕ} [NeZero N] {E : Type*} [PseudoMetricSpace E]
    (S : FIFSetup N M) (f : ℝ → E) {r : Fin N → ℕ} {n : ℕ}
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k))
    (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1)
    (hn : ∀ k : Fin N, r k ≤ n) :
    ∑ j ∈ Finset.range (2 ^ n),
        Metric.diam (f '' ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j) =
      ∑ k : Fin N, ∑ m ∈ Finset.range (2 ^ (n - r k)),
        Metric.diam (f '' (S.P k '' ffDyadicCell (S.x 0) (S.x (Fin.last N)) (n - r k) m)) := by
  rw [lemma_RFD S f hsub_len hsum_len hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hset : {j : ℕ | j < 2 ^ n ∧
      ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j ⊆ S.P k '' S.domain} =
      (Finset.Ico (dyadicBlockOffset r n k) (dyadicBlockOffset r n k + 2 ^ (n - r k)) : Set ℕ) := by
    ext j; exact mem_dyadic_subInterval_iff_Ico S hn hsub_len hsum_len k j
  rw [hset, finsum_mem_coe_finset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [ffDyadicCell_offset_eq_image_P S hn hsub_len hsum_len k m]

/-- Scalar `MeasureTheory.dyadicOscSum` form of `lemma_RFD` for continuous real-valued functions.
-/
theorem lemma_RFD_dyadicOscSum {N M : ℕ} [NeZero N] (S : FIFSetup N M) {g : ℝ → ℝ}
    (hg : ContinuousOn g S.domain) {r : Fin N → ℕ} {n : ℕ}
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k))
    (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1)
    (hn : ∀ k : Fin N, r k ≤ n) :
    dyadicOscSum g (S.x 0) (S.x (Fin.last N)) n =
      ∑ k : Fin N,
        ∑ᶠ j ∈ {j : ℕ | j < 2 ^ n ∧
            ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j ⊆ S.P k '' S.domain},
          setOsc g (ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j) := by
  have hab : S.x 0 ≤ S.x (Fin.last N) := S.x_zero_lt_last.le
  have hcell_eq : ∀ j : ℕ, j < 2 ^ n →
      setOsc g (ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j) =
        Metric.diam (g '' ffDyadicCell (S.x 0) (S.x (Fin.last N)) n j) := fun j hj ↦
    setOsc_eq_diam_image hg (ffDyadicCell_nonempty hab n j) (ffDyadicCell_subset_Icc hab hj)
  rw [dyadicOscSum_eq_sum,
    Finset.sum_congr rfl fun j hj ↦ hcell_eq j (Finset.mem_range.mp hj),
    lemma_RFD S g hsub_len hsum_len hn]
  refine Finset.sum_congr rfl fun k _ ↦ finsum_mem_congr rfl fun j hj ↦ ?_
  exact (hcell_eq j hj.1).symm

/-- **Section 3, Theorem `\ref{hinV}`** (L855): for $\alpha \ge 1$, if every perturbation $q_k$
belongs to $V_\alpha(J, \mathbb{R}^M)$ (`MemVectorOscSpace`), $|P_k(J)| = 2^{-r_k}$ with
$\sum_{k \in \mathrm{Fin}\,N} 2^{-r_k} = 1$, and $\sum_{k \in \mathrm{Fin}\,N} |\alpha_k| < 1$,
then the vector-valued FIF $h$ belongs to $V_\alpha(J, \mathbb{R}^M)$. -/
theorem theorem_hinV {N M : ℕ} [NeZero N] (S : FIFSetup N M) {α : ℝ} {r : Fin N → ℕ}
    (hα : 1 ≤ α)
    (hq : ∀ k : Fin N, MemVectorOscSpace (S.q k) (S.x 0) (S.x (Fin.last N)) α)
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k))
    (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1)
    (hcontr : ∑ k : Fin N, |S.α k| < 1) :
    MemVectorOscSpace S.h (S.x 0) (S.x (Fin.last N)) α := by
  refine ⟨S.continuousOn_h, ?_⟩
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) with hN1 | hN2
  · subst hN1
    have h1_ne : 1 - S.α 0 ≠ 0 := by
      have := S.hα_contr.abs_lt_one 0; linarith [(abs_lt.mp this).2]
    have hP0_id : ∀ t : ℝ, S.P 0 t = t := fun t ↦ by
      have ha0 : S.a 0 = 1 := by
        have := sum_a_eq_one S
        simpa [Finset.univ_unique, Fin.default_eq_zero] using this
      rw [P_eq, fifSubMap_apply, fifShiftCoeff_apply]
      change S.a 0 * t + (S.x 0 - S.a 0 * S.x 0) = t
      rw [ha0]; ring
    have hh_eq : ∀ t ∈ S.domain, S.h t = (1 - S.α 0)⁻¹ • S.q 0 t := fun t ht ↦ by
      have hfn := S.h_functional 0 ht
      rw [hP0_id t] at hfn
      have hsub : (1 - S.α 0) • S.h t = S.q 0 t := by
        rw [sub_smul, one_smul]; nth_rw 1 [hfn]; abel
      rw [← hsub, smul_smul, inv_mul_cancel₀ h1_ne, one_smul]
    rcases (hq 0).2 with ⟨B₀, hB₀⟩
    let C : ℝ := |(1 - S.α 0)⁻¹| * max B₀ 0
    refine ⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    have hosc_le : vectorDyadicOscSum S.h (S.x 0) (S.x (Fin.last 1)) n ≤
        |(1 - S.α 0)⁻¹| * vectorDyadicOscSum (S.q 0) (S.x 0) (S.x (Fin.last 1)) n := by
      dsimp only [vectorDyadicOscSum]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hsub := ffDyadicCell_subset_Icc S.x_zero_lt_last.le (Finset.mem_range.mp hj)
      have hbdd_q : Bornology.IsBounded
          (S.q 0 '' ffDyadicCell (S.x 0) (S.x (Fin.last 1)) n j) :=
        (isCompact_Icc.image_of_continuousOn (S.hq_cont 0)).isBounded.subset (image_mono hsub)
      refine Metric.diam_le_of_forall_dist_le
        (mul_nonneg (abs_nonneg _) Metric.diam_nonneg) ?_
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      rw [hh_eq t₁ (hsub ht₁), hh_eq t₂ (hsub ht₂), dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hbdd_q ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩) (abs_nonneg _)
    dsimp only
    calc vectorDyadicOscSum S.h (S.x 0) (S.x (Fin.last 1)) n / (2 : ℝ) ^ ((n : ℝ) * (α - 1))
        ≤ |(1 - S.α 0)⁻¹| *
            (vectorDyadicOscSum (S.q 0) (S.x 0) (S.x (Fin.last 1)) n /
              (2 : ℝ) ^ ((n : ℝ) * (α - 1))) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hosc_le (by positivity)
      _ ≤ |(1 - S.α 0)⁻¹| * max B₀ 0 :=
          mul_le_mul_of_nonneg_left ((hB₀ ⟨n, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
  · have hr_pos : ∀ k : Fin N, 1 ≤ r k := fun k ↦ by
      let k' : Fin N := if k.1 = 0 then ⟨1, hN2⟩ else ⟨0, NeZero.pos N⟩
      have hne : k' ≠ k := by
        dsimp [k']; split_ifs with hk0
        · intro heq; have hval : 1 = k.1 := congrArg Fin.val heq; omega
        · intro heq; have hval : 0 = k.1 := congrArg Fin.val heq; omega
      have hlt1 : (1 / 2 : ℝ) ^ (r k) < 1 := by
        have hpair : (1 / 2 : ℝ) ^ (r k) + (1 / 2 : ℝ) ^ (r k') ≤ 1 := by
          have hsub : ({k, k'} : Finset (Fin N)) ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
          calc (1 / 2 : ℝ) ^ (r k) + (1 / 2 : ℝ) ^ (r k')
              = ∑ j ∈ ({k, k'} : Finset (Fin N)), (1 / 2 : ℝ) ^ (r j) := by
                rw [Finset.sum_pair hne.symm]
            _ ≤ ∑ j : Fin N, (1 / 2 : ℝ) ^ (r j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ = 1 := hsum_len
        have hk'_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (r k') := by positivity
        linarith
      by_contra h0
      have hr0 : r k = 0 := by omega
      rw [hr0, pow_zero] at hlt1
      exact lt_irrefl _ hlt1
    let cell := ffDyadicCell (S.x 0) (S.x (Fin.last N))
    let oscH := vectorDyadicOscSum S.h (S.x 0) (S.x (Fin.last N))
    let oscQ : Fin N → ℕ → ℝ := fun k ↦ vectorDyadicOscSum (S.q k) (S.x 0) (S.x (Fin.last N))
    choose B₀ hB₀ using fun k ↦ (hq k).2
    let B : Fin N → ℝ := fun k ↦ max (B₀ k) 0
    let Bsum : ℝ := ∑ k : Fin N, B k
    let ρ : ℝ := ∑ k : Fin N, |S.α k|
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hcontr
    let A : ℕ → ℝ := fun n ↦ oscH n / (2 : ℝ) ^ ((n : ℝ) * (α - 1))
    let rMax : ℕ := Finset.univ.sup r
    have hne_init : (Finset.range (rMax + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    let M₀ : ℝ := max ((Finset.range (rMax + 1)).sup' hne_init A) 0
    let Mstar : ℝ := max M₀ (Bsum / (1 - ρ))
    have hA_bound : ∀ n : ℕ, A n ≤ Mstar := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hn_le : n ≤ rMax
        · exact ((Finset.le_sup' A (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le))).trans
            (le_max_left _ _)).trans (le_max_left _ _)
        · have hn_gt : rMax < n := not_le.mp hn_le
          have hr_le_n : ∀ k : Fin N, r k ≤ n :=
            fun k ↦ (Finset.le_sup (f := r) (Finset.mem_univ k)).trans hn_gt.le
          have hresc := lemma_RFD_rescaled S S.h hsub_len hsum_len hr_le_n
          have hbranch : ∀ (k : Fin N) (m : ℕ), m ∈ Finset.range (2 ^ (n - r k)) →
              Metric.diam (S.h '' (S.P k '' cell (n - r k) m)) ≤
                |S.α k| * Metric.diam (S.h '' cell (n - r k) m) +
                  Metric.diam (S.q k '' cell (n - r k) m) := by
            intro k m hm
            let O' := cell (n - r k) m
            have hO'_sub : O' ⊆ S.domain :=
              ffDyadicCell_subset_Icc S.x_zero_lt_last.le (Finset.mem_range.mp hm)
            have hbdd_h : Bornology.IsBounded (S.h '' O') :=
              (isCompact_Icc.image_of_continuousOn S.continuousOn_h).isBounded.subset
                (image_mono hO'_sub)
            have hbdd_q : Bornology.IsBounded (S.q k '' O') :=
              (isCompact_Icc.image_of_continuousOn (S.hq_cont k)).isBounded.subset
                (image_mono hO'_sub)
            refine Metric.diam_le_of_forall_dist_le
              (add_nonneg (mul_nonneg (abs_nonneg _) Metric.diam_nonneg) Metric.diam_nonneg) ?_
            rintro _ ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ _ ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩
            rw [S.h_functional k (hO'_sub hu₁), S.h_functional k (hO'_sub hu₂), dist_eq_norm]
            have hdiff : (S.α k • S.h u₁ + S.q k u₁) - (S.α k • S.h u₂ + S.q k u₂) =
                S.α k • (S.h u₁ - S.h u₂) + (S.q k u₁ - S.q k u₂) := by rw [smul_sub]; abel
            rw [hdiff]
            calc ‖S.α k • (S.h u₁ - S.h u₂) + (S.q k u₁ - S.q k u₂)‖
                ≤ ‖S.α k • (S.h u₁ - S.h u₂)‖ + ‖S.q k u₁ - S.q k u₂‖ := norm_add_le _ _
              _ = |S.α k| * dist (S.h u₁) (S.h u₂) + dist (S.q k u₁) (S.q k u₂) := by
                  rw [norm_smul, Real.norm_eq_abs, dist_eq_norm, dist_eq_norm]
              _ ≤ |S.α k| * Metric.diam (S.h '' O') + Metric.diam (S.q k '' O') :=
                  add_le_add (mul_le_mul_of_nonneg_left
                    (Metric.dist_le_diam_of_mem hbdd_h ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩)
                    (abs_nonneg _))
                    (Metric.dist_le_diam_of_mem hbdd_q ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩)
          have hsum_osc : oscH n ≤ ∑ k : Fin N, (|S.α k| * oscH (n - r k) + oscQ k (n - r k)) := by
            dsimp only [oscH, oscQ, vectorDyadicOscSum]
            rw [hresc]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact (Finset.sum_le_sum (hbranch k)).trans_eq
              (by rw [Finset.sum_add_distrib, Finset.mul_sum])
          have hdiv_step : A n ≤ ∑ k : Fin N, (|S.α k| * A (n - r k) + B k) := by
            dsimp only [A]
            refine (div_le_div_of_nonneg_right hsum_osc (by positivity)).trans ?_
            rw [Finset.sum_div]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hpow_split : (2 : ℝ) ^ ((n : ℝ) * (α - 1)) =
                (2 : ℝ) ^ ((r k : ℝ) * (α - 1)) * (2 : ℝ) ^ (((n - r k : ℕ) : ℝ) * (α - 1)) := by
              rw [← Real.rpow_add zero_lt_two, Nat.cast_sub (hr_le_n k)]; congr 1; ring
            have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((r k : ℝ) * (α - 1)) :=
              Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hα))
            have hqk_le : oscQ k (n - r k) / (2 : ℝ) ^ (((n - r k : ℕ) : ℝ) * (α - 1)) ≤ B k :=
              (hB₀ k ⟨n - r k, rfl⟩).trans (le_max_left _ _)
            have hnum_nn : 0 ≤ |S.α k| * oscH (n - r k) + oscQ k (n - r k) :=
              add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦
                Metric.diam_nonneg)) (Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg)
            rw [hpow_split, div_mul_eq_div_div]
            calc (|S.α k| * oscH (n - r k) + oscQ k (n - r k)) /
                    (2 : ℝ) ^ ((r k : ℝ) * (α - 1)) / (2 : ℝ) ^ (((n - r k : ℕ) : ℝ) * (α - 1))
                ≤ (|S.α k| * oscH (n - r k) + oscQ k (n - r k)) /
                    (2 : ℝ) ^ (((n - r k : ℕ) : ℝ) * (α - 1)) :=
                  div_le_div_of_nonneg_right (div_le_self hnum_nn hpow_ge1) (by positivity)
              _ = |S.α k| * A (n - r k) +
                    oscQ k (n - r k) / (2 : ℝ) ^ (((n - r k : ℕ) : ℝ) * (α - 1)) := by
                  rw [add_div, mul_div_assoc]
              _ ≤ |S.α k| * A (n - r k) + B k := add_le_add le_rfl hqk_le
          have hih_all : ∀ k : Fin N, A (n - r k) ≤ Mstar := fun k ↦
            ih (n - r k) (Nat.sub_lt (Nat.zero_lt_of_lt hn_gt) (hr_pos k))
          have hstep_M : ρ * Mstar + Bsum ≤ Mstar := by
            have hB_le : Bsum ≤ Mstar * (1 - ρ) :=
              (div_le_iff₀ h1ρ).mp (le_max_right M₀ (Bsum / (1 - ρ)))
            linarith
          calc A n ≤ ∑ k : Fin N, (|S.α k| * A (n - r k) + B k) := hdiv_step
            _ ≤ ∑ k : Fin N, (|S.α k| * Mstar + B k) :=
                Finset.sum_le_sum fun k _ ↦
                  add_le_add (mul_le_mul_of_nonneg_left (hih_all k) (abs_nonneg _)) le_rfl
            _ = ρ * Mstar + Bsum := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            _ ≤ Mstar := hstep_M
    exact ⟨Mstar, fun _ ⟨n, hn⟩ ↦ hn ▸ hA_bound n⟩

/-- Specialization of `theorem_hinV` directly on `MeasureTheory.FalconerFraserSpace 0 1 γ`
(`γ ≤ 1`) when $J = [0, 1]$ (`S.x 0 = 0`, `S.x (Fin.last N) = 1`) and $a_k = 2^{-r_k}$. -/
theorem theorem_hinV_falconerFraser {N M : ℕ} [NeZero N] (S : FIFSetup N M) {γ : ℝ}
    {r : Fin N → ℕ}
    (hx0 : S.x 0 = 0) (hxN : S.x (Fin.last N) = 1) (hγ : γ ≤ 1)
    (ha : ∀ k : Fin N, S.a k = (1 / 2 : ℝ) ^ (r k))
    (hcontr : ∑ k : Fin N, |S.α k| < 1)
    (hq : ∀ (k : Fin N) (i : Fin M), ∃ g : FalconerFraserSpace 0 1 γ,
      ∀ x (hx : x ∈ Icc (0 : ℝ) 1), g ⟨x, hx⟩ = S.q k x i) :
    ∀ i : Fin M, ∃ g : FalconerFraserSpace 0 1 γ,
      ∀ x (hx : x ∈ Icc (0 : ℝ) 1), g ⟨x, hx⟩ = S.h x i := by
  have hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k) := fun k ↦ by
    have hak := ha k
    rw [a_eq, fifScaleCoeff_apply, hx0, hxN, sub_zero, div_one] at hak
    exact hak
  have hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1 :=
    (Finset.sum_congr rfl fun k _ ↦ (ha k).symm).trans (sum_a_eq_one S)
  have hq_vec : ∀ k : Fin N, MemVectorOscSpace (S.q k) (S.x 0) (S.x (Fin.last N)) (2 - γ) := by
    intro k
    rw [memVectorOscSpace_iff_forall_falconerFraserSpace S.x_zero_lt_last.le]
    refine ⟨S.hq_cont k, fun i ↦ ?_⟩
    rw [hx0, hxN, show 2 - (2 - γ) = γ by ring]
    exact hq k i
  have hh_vec := theorem_hinV S (by linarith : 1 ≤ 2 - γ) hq_vec hsub_len hsum_len hcontr
  have hh_ff :=
    ((memVectorOscSpace_iff_forall_falconerFraserSpace S.x_zero_lt_last.le).mp hh_vec).2
  intro i
  have hi := hh_ff i
  rw [hx0, hxN, show 2 - (2 - γ) = γ by ring] at hi
  exact hi

/-- **Falconer–Fraser Proposition 3.4 in the paper's $V_{\alpha + 1/(n+1)}$ parameterization**
(`main.tex` L889–890): for `a < b`, `1 ≤ α ≤ 2`, and `ContinuousOn f (Icc a b)`,
`upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal α` if and only if `f` lies in
`FalconerFraserSpace a b (2 - (α + 1 / ((n : ℝ) + 1)))` for every `n : ℕ`. -/
theorem upperBoxDim_graphOn_Icc_le_iff_forall_nat_falconerFraserSpace {f : ℝ → ℝ}
    {a b α : ℝ} (hab : a < b) (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hf : ContinuousOn f (Icc a b)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal α ↔
      ∀ n : ℕ, ∃ g : FalconerFraserSpace a b (2 - (α + 1 / ((n : ℝ) + 1))),
        ∀ x (hx : x ∈ Icc a b), g ⟨x, hx⟩ = f x := by
  have h1β : ENNReal.ofReal α = ENNReal.ofReal (1 + (α - 1)) := by ring_nf
  rw [h1β, upperBoxDim_graphOn_Icc_le_iff_forall_falconerFraserSpace hab
    (sub_nonneg.mpr hα1) (by linarith) hf]
  constructor
  · intro hforall n
    refine hforall (2 - (α + 1 / ((n : ℝ) + 1))) ?_
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro hseq γ hγ
    have hgap : 0 < (2 - α) - γ := by linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
    have hγ_le : γ ≤ 2 - (α + 1 / ((n : ℝ) + 1)) := by linarith
    rw [mem_falconerFraserSpace_iff hab.le hf]
    rcases (mem_falconerFraserSpace_iff hab.le hf).mp (hseq n) with ⟨M, hM⟩
    refine ⟨max M 0, fun _ ⟨m, hm⟩ ↦ hm ▸ ?_⟩
    dsimp only
    calc (2 : ℝ) ^ ((m : ℝ) * (γ - 1)) * dyadicOscSum f a b m
        ≤ (2 : ℝ) ^ ((m : ℝ) * ((2 - (α + 1 / ((n : ℝ) + 1))) - 1)) * dyadicOscSum f a b m := by
          refine mul_le_mul_of_nonneg_right ?_ (dyadicOscSum_nonneg f a b m)
          exact Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
      _ ≤ M := hM ⟨m, rfl⟩
      _ ≤ max M 0 := le_max_left _ _

/-- **Section 3, Theorem L885** (`theorem_3_18`): for a real-valued FIF (`S : FIFSetup N 1`) and
$\alpha \ge 1$, if $q_k \in V_{\alpha + \frac{1}{n+1}}(J, \mathbb{R})$ for all
$k \in \mathrm{Fin}\,N$ and $n \in \mathbb{N}$, $|P_k(J)| = 2^{-r_k}$ with $\sum_k 2^{-r_k} = 1$,
and $\sum_k |\alpha_k| < 1$, then $\overline{\dim}_{\mathrm{B}}(G(h)) \le \alpha$. -/
theorem theorem_3_18 {N : ℕ} [NeZero N] (S : FIFSetup N 1) {α : ℝ} {r : Fin N → ℕ}
    (hα : 1 ≤ α)
    (hq : ∀ (n : ℕ) (k : Fin N),
      MemVectorOscSpace (S.q k) (S.x 0) (S.x (Fin.last N)) (α + 1 / ((n : ℝ) + 1)))
    (hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k))
    (hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1)
    (hcontr : ∑ k : Fin N, |S.α k| < 1) :
    Metric.upperBoxDim S.graph ≤ ENNReal.ofReal α := by
  have hh_osc : ∀ n : ℕ,
      MemVectorOscSpace S.h (S.x 0) (S.x (Fin.last N)) (α + 1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hαn : 1 ≤ α + 1 / ((n : ℝ) + 1) := le_add_of_le_of_nonneg hα (by positivity)
    exact theorem_hinV S hαn (hq n) hsub_len hsum_len hcontr
  have hgraph_eq : Metric.upperBoxDim S.graph =
      Metric.upperBoxDim (graphOn (fun t ↦ S.h t 0) S.domain) :=
    upperBoxDim_graphOn_eq_coord (i := 0) (L := 0) fun j hj ↦ (hj (Subsingleton.elim j 0)).elim
  rw [hgraph_eq]
  have hf0_cont : ContinuousOn (fun t ↦ S.h t 0) S.domain :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn S.continuousOn_h
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  let γn : ℝ := 2 - (α + 1 / ((n : ℝ) + 1))
  have hγn_le1 : γn ≤ 1 := by
    dsimp [γn]
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hff_n :=
    ((memVectorOscSpace_iff_forall_falconerFraserSpace S.x_zero_lt_last.le).mp (hh_osc n)).2 0
  have hbdd_n := (mem_falconerFraserSpace_iff S.x_zero_lt_last.le hf0_cont).mp hff_n
  have hdim_n :=
    upperBoxDim_graphOn_Icc_le_of_bddAbove_dyadicOscSum S.x_zero_lt_last.le hγn_le1 hf0_cont hbdd_n
  refine hdim_n.trans ?_
  rw [show 2 - γn = α + 1 / ((n : ℝ) + 1) by dsimp [γn]; ring,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by linarith) ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Specialization of `theorem_3_18` on `[0, 1]` directly in terms of
`MeasureTheory.FalconerFraserSpace 0 1 (2 - (α + 1 / ((n : ℝ) + 1)))`. -/
theorem theorem_3_18_falconerFraser {N : ℕ} [NeZero N] (S : FIFSetup N 1) {α : ℝ}
    {r : Fin N → ℕ}
    (hx0 : S.x 0 = 0) (hxN : S.x (Fin.last N) = 1) (hα : 1 ≤ α)
    (ha : ∀ k : Fin N, S.a k = (1 / 2 : ℝ) ^ (r k))
    (hcontr : ∑ k : Fin N, |S.α k| < 1)
    (hq : ∀ (n : ℕ) (k : Fin N),
      ∃ g : FalconerFraserSpace 0 1 (2 - (α + 1 / ((n : ℝ) + 1))),
        ∀ x (hx : x ∈ Icc (0 : ℝ) 1), g ⟨x, hx⟩ = S.q k x 0) :
    Metric.upperBoxDim S.graph ≤ ENNReal.ofReal α := by
  have hsub_len : ∀ k : Fin N, S.x k.succ - S.x k.castSucc = (1 / 2 : ℝ) ^ (r k) := fun k ↦ by
    have hak := ha k
    rw [a_eq, fifScaleCoeff_apply, hx0, hxN, sub_zero, div_one] at hak
    exact hak
  have hsum_len : ∑ k : Fin N, (1 / 2 : ℝ) ^ (r k) = 1 :=
    (Finset.sum_congr rfl fun k _ ↦ (ha k).symm).trans (sum_a_eq_one S)
  refine theorem_3_18 S hα (fun n k ↦ ?_) hsub_len hsum_len hcontr
  rw [memVectorOscSpace_iff_forall_falconerFraserSpace S.x_zero_lt_last.le]
  refine ⟨S.hq_cont k, fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0, hx0, hxN]
  exact hq n k

end Papers.arxiv_2205_00892
