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

public import Papers.arxiv_2205_00892.FractionalFIF
public import Papers.arxiv_2205_00892.HolderDimensions
public import Papers.arxiv_2205_00892.GraphAndMeasureBounds
public import PaperLib.MeasureTheory.Geometric.GraphDimension.FalconerFraser

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 4: Bounded-Variation and Hardy–Littlewood Fractional Dimensions of FIFs

Formalizes Section 4, Theorem 4.5(1) and Theorem 4.5(2i) (lines 960–968) of Manuj Verma, Amit
Priyadarshi, and Saurabh Verma, *"Vector-valued fractal functions: Fractal dimension and
Fractional calculus"* (`arXiv:2205.00892`):

- `FIFSetup.boundedVariationOn_h` and `theorem_4_5_part1` (Theorem 4.5(1), L964): if each
  perturbation $q_k \in \mathcal{BV}(J, \mathbb{R}^M)$ and $N \cdot \alpha_{\max} < 1$ (more
  generally $\sum_{k=0}^{N-1} |\alpha_k| < 1$), then $h \in \mathcal{C}(J) \cap \mathcal{BV}(J)$
  and for every $\beta > 0$, ${}_{x_0}\mathfrak{I}^\beta h \in \mathcal{C}(J) \cap
  \mathcal{BV}(J)$ with $\dim_H = \underline{\dim}_B = \overline{\dim}_B = 1$.
- `holderOnWith_rlIntegral_of_zero_left`, `theorem_4_5_part2i`,
  `theorem_4_5_part2i_endpoint_counterexample`, and
  `theorem_4_5_part2i_critical_counterexample` (Theorem 4.5(2i), L967): under
  $q_k \in \mathcal{HC}^\sigma(J)$ ($0 < \sigma < 1$) and $|\alpha_k| / a_k^\sigma < 1$:
  - Unconditionally for $0 < \beta < 1$ and $\beta + \sigma \le 1$, every coordinate graph
    satisfies $1 \le \dim_H(G({}_{x_0}\mathfrak{I}^\beta h_i)) \le
    \overline{\dim}_B(G({}_{x_0}\mathfrak{I}^\beta h_i)) \le 2 - \beta - \sigma$.
  - When $h(x_0) = \mathbf{0}$ and $\beta + \sigma < 1$, ${}_{x_0}\mathfrak{I}^\beta h$ is
    $(\beta + \sigma)$-Hölder on all of $J$; for general $h(x_0)$ and $\beta + \sigma < 1$, it is
    $(\beta + \sigma)$-Hölder on every $[c, x_N]$ with $c \in (x_0, x_N)$. Counterexample
    `h ≡ 1` shows $(\beta + \sigma)$-Hölder continuity on $[0, 1]$ fails at $x_0$ when
    $h(x_0) \ne 0$, and `criticalSetup` ($\beta = \sigma = 1/2$, $h(0) = 0$) shows
    $(\beta + \sigma)$-Hölder continuity fails even on interior subintervals $[c, x_N]$ and on
    $J$ at the critical boundary $\beta + \sigma = 1$.

Theorem 4.5(2ii) and Theorem 4.5(3) are formalized in `FractionalDerivativeAndMeasure.lean` and
`FractionalMeasureAndDeriv.lean`.

## Source correspondence

- `main.tex`, Section 4, Theorem (lines 960–968).

## Formalization notes

- In Theorem 4.5(2i) (L967), the paper omits the vanishing initial condition $h(x_0) = \mathbf{0}$
  (and strictness $\beta + \sigma < 1$ for Hardy–Littlewood Hölder continuity vs. the Zygmund class
  at $\beta + \sigma = 1$). We formalize the unconditional coordinate graph dimension bounds for
  all $\beta + \sigma \le 1$, the full-$J$ $(\beta + \sigma)$-Hölder bound under $h(x_0) = 0$ and
  $\beta + \sigma < 1$, interior $[c, x_N]$ $(\beta + \sigma)$-Hölder continuity for arbitrary
  $h(x_0)$, and explicit counterexamples both for $h(x_0) \ne 0$ (`h ≡ 1`) and for the critical
  line $\beta + \sigma = 1$ with $h(x_0) = 0$ (`criticalSetup`).
-/

public section

namespace Papers.arxiv_2205_00892

open Dynamics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Part 1: Bounded Variation FIFs and Theorem 4.5(1) -/

private lemma eVariationOn_add_le {E : Type*} [NormedAddCommGroup E] (f₁ f₂ : ℝ → E) (s : Set ℝ) :
    eVariationOn (fun t ↦ f₁ t + f₂ t) s ≤ eVariationOn f₁ s + eVariationOn f₂ s := by
  refine iSup_le ?_
  rintro ⟨m, u, hu_mono, hu_mem⟩
  have hterm : ∀ i ∈ Finset.range m,
      edist (f₁ (u (i + 1)) + f₂ (u (i + 1))) (f₁ (u i) + f₂ (u i)) ≤
        edist (f₁ (u (i + 1))) (f₁ (u i)) + edist (f₂ (u (i + 1))) (f₂ (u i)) := fun i _ ↦ by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_add_comm]
    exact norm_add_le _ _
  calc ∑ i ∈ Finset.range m, edist (f₁ (u (i + 1)) + f₂ (u (i + 1))) (f₁ (u i) + f₂ (u i))
      ≤ ∑ i ∈ Finset.range m,
          (edist (f₁ (u (i + 1))) (f₁ (u i)) + edist (f₂ (u (i + 1))) (f₂ (u i))) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range m, edist (f₁ (u (i + 1))) (f₁ (u i))) +
          ∑ i ∈ Finset.range m, edist (f₂ (u (i + 1))) (f₂ (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f₁ s + eVariationOn f₂ s :=
        add_le_add (eVariationOn.sum_le hu_mono hu_mem) (eVariationOn.sum_le hu_mono hu_mem)

private lemma eVariationOn_smul_const_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ → E) (s : Set ℝ) :
    eVariationOn (fun t ↦ c • f t) s ≤ ENNReal.ofReal |c| * eVariationOn f s := by
  refine iSup_le ?_
  rintro ⟨m, u, hu_mono, hu_mem⟩
  have hterm : ∀ i ∈ Finset.range m,
      edist (c • f (u (i + 1))) (c • f (u i)) =
        ENNReal.ofReal |c| * edist (f (u (i + 1))) (f (u i)) := fun i _ ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg c)]
  simp_rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (eVariationOn.sum_le hu_mono hu_mem) zero_le

private lemma eVariationOn_congr {E : Type*} [PseudoEMetricSpace E] {f₁ f₂ : ℝ → E}
    {s : Set ℝ} (h : EqOn f₁ f₂ s) : eVariationOn f₁ s = eVariationOn f₂ s := by
  unfold eVariationOn
  refine iSup_congr fun ⟨m, u, _, hu⟩ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h (hu (i + 1)), h (hu i)]

private lemma eVariationOn_comp_PInv_le {N : ℕ} [NeZero N] {E : Type*} [PseudoEMetricSpace E]
    {M : ℕ} (S : FIFSetup N M) (k : Fin N) (f : ℝ → E) :
    eVariationOn (fun t ↦ f (S.PInv k t)) (S.subInterval k) ≤ eVariationOn f S.domain := by
  refine iSup_le ?_
  rintro ⟨m, u, hu_mono, hu_mem⟩
  have hmono_PInv : Monotone (S.PInv k) := fun s₁ s₂ hs ↦ by
    change fifSubInvMap S.x k s₁ ≤ fifSubInvMap S.x k s₂
    rw [fifSubInvMap_apply, fifSubInvMap_apply, ← S.a_def k]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hs _) (S.a_pos k).le)
  exact eVariationOn.sum_le (hmono_PInv.comp hu_mono) fun i ↦ S.PInv_mem_domain k (hu_mem i)

private lemma eVariationOn_Icc_partition {E : Type*} [PseudoEMetricSpace E] {N : ℕ}
    (x : Fin (N + 1) → ℝ) (hx : Monotone x) (f : ℝ → E) :
    ∀ m : ℕ, (hm : m ≤ N) →
      eVariationOn f (Icc (x 0) (x ⟨m, Nat.lt_succ_of_le hm⟩)) =
        ∑ k : Fin m, eVariationOn f (Icc (x ⟨k.1, Nat.lt_succ_of_le (k.2.le.trans hm)⟩)
          (x ⟨k.1 + 1, Nat.lt_succ_of_le ((Nat.succ_le_of_lt k.2).trans hm)⟩)) := by
  intro m hm
  induction m with
  | zero =>
    simp only [Fin.zero_eta, Icc_self, Finset.univ_eq_empty, Finset.sum_empty]
    exact eVariationOn.subsingleton _ fun _ ha _ hb ↦
      (mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    have h0m : x 0 ≤ x ⟨m, Nat.lt_succ_of_le hm'⟩ := hx (Fin.zero_le _)
    have hmm1 : x ⟨m, Nat.lt_succ_of_le hm'⟩ ≤ x ⟨m + 1, Nat.lt_succ_of_le hm⟩ :=
      hx (Fin.le_iff_val_le_val.mpr (Nat.le_succ m))
    have hsplit := eVariationOn.Icc_add_Icc f (s := univ) h0m hmm1 (mem_univ _)
    simp only [univ_inter] at hsplit
    rw [← hsplit, ih hm', Fin.sum_univ_castSucc]
    rfl

private lemma eVariationOn_domain_eq_sum {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (f : ℝ → EuclideanSpace ℝ (Fin M)) :
    eVariationOn f S.domain = ∑ k : Fin N, eVariationOn f (S.subInterval k) :=
  eVariationOn_Icc_partition S.x S.hx_strict.monotone f N le_rfl

private noncomputable def rbIter {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin M)
  | 0 => fifBanachBoundaryInterp S.x S.y
  | n + 1 => rbOperator S.domain (fifSubMap S.x) (fifSubInvMap S.x) S.α S.q (rbIter S n)

private lemma rbIter_nodes_and_subInterval {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    ∀ n : ℕ,
      (rbIter S n (S.x 0) = S.y 0 ∧ rbIter S n (S.x (Fin.last N)) = S.y (Fin.last N)) ∧
      (∀ k : Fin N, ∀ t ∈ S.subInterval k,
        rbIter S (n + 1) t = S.α k • rbIter S n (S.PInv k t) + S.q k (S.PInv k t)) := by
  intro n
  induction n with
  | zero =>
    have hb : rbIter S 0 (S.x 0) = S.y 0 ∧ rbIter S 0 (S.x (Fin.last N)) = S.y (Fin.last N) :=
      ⟨fifBanachBoundaryInterp_zero S.x S.y, fifBanachBoundaryInterp_last S.hx_strict S.y⟩
    exact ⟨hb, fun _ _ ht ↦
      rbOperator_univariateBanachFIF_eq_rbBranch S.hx_strict S.hq_join hb.1 hb.2 ht⟩
  | succ n ih =>
    have hb : rbIter S (n + 1) (S.x 0) = S.y 0 ∧
        rbIter S (n + 1) (S.x (Fin.last N)) = S.y (Fin.last N) :=
      ⟨rbOperator_univariateBanachFIF_node S.hx_strict S.hq_join ih.1.1 ih.1.2 0,
       rbOperator_univariateBanachFIF_node S.hx_strict S.hq_join ih.1.1 ih.1.2 (Fin.last N)⟩
    exact ⟨hb, fun _ _ ht ↦
      rbOperator_univariateBanachFIF_eq_rbBranch S.hx_strict S.hq_join hb.1 hb.2 ht⟩

private lemma tendsto_rbIter_h {N M : ℕ} [NeZero N] (S : FIFSetup N M) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ n : ℕ, ∀ t ∈ S.domain,
      dist (rbIter S n t) (S.h t) ≤ B₀ * S.αMax ^ n := by
  have hB_ex : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ t ∈ S.domain, dist (rbIter S 0 t) (S.h t) ≤ B₀ := by
    have hcont : ContinuousOn (fun t ↦ dist (rbIter S 0 t) (S.h t)) S.domain := by
      simp_rw [dist_eq_norm]
      exact ((continuous_fifBanachBoundaryInterp S.x S.y).continuousOn.sub S.continuousOn_h).norm
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hB0 : 0 ≤ max 0 B := le_max_left 0 B
    refine ⟨max 0 B, hB0, fun t ht ↦ ?_⟩
    have h1 := hB t ht
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h1
    exact h1.trans (le_max_right 0 B)
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := hB_ex
  refine ⟨B₀, hB₀_nn, fun n ↦ ?_⟩
  induction n with
  | zero => intro t ht; simpa using hB₀ t ht
  | succ n ih =>
    intro t ht
    obtain ⟨k, htk⟩ := S.exists_mem_subInterval ht
    have hs : S.PInv k t ∈ S.domain := S.PInv_mem_domain k htk
    have h1 := (rbIter_nodes_and_subInterval S n).2 k t htk
    have h2 := S.h_selfRef k htk
    rw [dist_eq_norm, h1, h2, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, ← dist_eq_norm]
    calc |S.α k| * dist (rbIter S n (S.PInv k t)) (S.h (S.PInv k t))
        ≤ S.αMax * (B₀ * S.αMax ^ n) :=
          mul_le_mul (S.abs_α_le_αMax k) (ih _ hs) dist_nonneg S.αMax_nonneg
      _ = B₀ * S.αMax ^ (n + 1) := by rw [pow_succ]; ring

/-- If each perturbation $q_k$ has bounded variation on $J = [x_0, x_N]$ and
$\sum_{k \in \mathrm{Fin}\,N} |\alpha_k| < 1$, then the vector-valued FIF $h$ has bounded variation
on $J$. -/
theorem FIFSetup.boundedVariationOn_h {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (hq_bv : ∀ k : Fin N, BoundedVariationOn (S.q k) S.domain)
    (hα_sum : ∑ k : Fin N, |S.α k| < 1) :
    BoundedVariationOn S.h S.domain := by
  let r : ℝ := ∑ k : Fin N, |S.α k|
  have h1mr : 0 < 1 - r := sub_pos.mpr hα_sum
  let Qsum : ℝ := ∑ k : Fin N, (eVariationOn (S.q k) S.domain).toReal
  have h0_bv : BoundedVariationOn (rbIter S 0) S.domain := by
    let c : EuclideanSpace ℝ (Fin M) :=
      (S.x (Fin.last N) - S.x 0)⁻¹ • (S.y (Fin.last N) - S.y 0)
    have hlip : LipschitzWith (‖c‖₊) (rbIter S 0) :=
      LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
        dsimp [rbIter, c]
        rw [fifBanachBoundaryInterp_apply, fifBanachBoundaryInterp_apply]
        have hdiff : ((t₁ - S.x 0) / (S.x (Fin.last N) - S.x 0)) • (S.y (Fin.last N) - S.y 0) -
            ((t₂ - S.x 0) / (S.x (Fin.last N) - S.x 0)) • (S.y (Fin.last N) - S.y 0) =
            (t₁ - t₂) • ((S.x (Fin.last N) - S.x 0)⁻¹ • (S.y (Fin.last N) - S.y 0)) := by
          rw [← sub_smul, smul_smul]
          congr 1; ring
        rw [dist_eq_norm, add_sub_add_left_eq_sub, hdiff, norm_smul, Real.norm_eq_abs,
          ← Real.dist_eq, mul_comm]
    have hid_bv : BoundedVariationOn (id : ℝ → ℝ) S.domain := by
      rw [BoundedVariationOn, S.domain_def, eVariationOn_id_Icc]; exact ENNReal.ofReal_ne_top
    exact hlip.comp_boundedVariationOn hid_bv
  let V₀ : ℝ := (eVariationOn (rbIter S 0) S.domain).toReal
  let MBV : ℝ := max V₀ (Qsum / (1 - r))
  have hMBV_nn : 0 ≤ MBV := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have hiter_le : ∀ n : ℕ, eVariationOn (rbIter S n) S.domain ≤ ENNReal.ofReal MBV := by
    intro n
    induction n with
    | zero =>
      rw [← ENNReal.ofReal_toReal h0_bv]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    | succ n ih =>
      rw [eVariationOn_domain_eq_sum S]
      have hk_le : ∀ k : Fin N, eVariationOn (rbIter S (n + 1)) (S.subInterval k) ≤
          ENNReal.ofReal (|S.α k| * MBV + (eVariationOn (S.q k) S.domain).toReal) := fun k ↦ by
        have hcongr := eVariationOn_congr (s := S.subInterval k)
          (f₂ := fun t ↦ S.α k • rbIter S n (S.PInv k t) + S.q k (S.PInv k t))
          (fun t ht ↦ (rbIter_nodes_and_subInterval S n).2 k t ht)
        rw [hcongr]
        have hadd := eVariationOn_add_le
          (fun t ↦ S.α k • rbIter S n (S.PInv k t)) (fun t ↦ S.q k (S.PInv k t)) (S.subInterval k)
        have hsm := (eVariationOn_smul_const_le (S.α k)
          (fun t ↦ rbIter S n (S.PInv k t)) (S.subInterval k)).trans
          (mul_le_mul_of_nonneg_left
            ((eVariationOn_comp_PInv_le S k (rbIter S n)).trans ih) zero_le)
        have hqk := (eVariationOn_comp_PInv_le S k (S.q k)).trans_eq
          (ENNReal.ofReal_toReal (hq_bv k)).symm
        calc eVariationOn (fun t ↦ S.α k • rbIter S n (S.PInv k t) + S.q k (S.PInv k t))
              (S.subInterval k)
            ≤ ENNReal.ofReal |S.α k| * ENNReal.ofReal MBV +
                ENNReal.ofReal (eVariationOn (S.q k) S.domain).toReal :=
              hadd.trans (add_le_add hsm hqk)
          _ = ENNReal.ofReal (|S.α k| * MBV + (eVariationOn (S.q k) S.domain).toReal) := by
              rw [← ENNReal.ofReal_mul (abs_nonneg _),
                ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hMBV_nn) ENNReal.toReal_nonneg]
      calc ∑ k : Fin N, eVariationOn (rbIter S (n + 1)) (S.subInterval k)
          ≤ ∑ k : Fin N, ENNReal.ofReal (|S.α k| * MBV + (eVariationOn (S.q k) S.domain).toReal) :=
            Finset.sum_le_sum fun k _ ↦ hk_le k
        _ = ENNReal.ofReal (r * MBV + Qsum) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              add_nonneg (mul_nonneg (abs_nonneg _) hMBV_nn) ENNReal.toReal_nonneg]
            congr 1
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ ENNReal.ofReal MBV := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hQ_le : Qsum ≤ MBV * (1 - r) :=
              (div_le_iff₀ h1mr).mp (le_max_right V₀ (Qsum / (1 - r)))
            linarith
  have hvar_h : eVariationOn S.h S.domain ≤ ENNReal.ofReal MBV := by
    refine iSup_le ?_
    rintro ⟨m, u, hu_mono, hu_mem⟩
    obtain ⟨B₀, _, hconv⟩ := tendsto_rbIter_h S
    have hpt : ∀ t ∈ S.domain, Tendsto (fun n ↦ rbIter S n t) atTop (𝓝 (S.h t)) := fun t ht ↦ by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hconv n t ht) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one S.αMax_nonneg S.αMax_lt_one).const_mul B₀
    have hsum_tend : ∀ k : ℕ, Tendsto
        (fun n ↦ ∑ i ∈ Finset.range k, dist (rbIter S n (u (i + 1))) (rbIter S n (u i))) atTop
        (𝓝 (∑ i ∈ Finset.range k, dist (S.h (u (i + 1))) (S.h (u i)))) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((hpt _ (hu_mem (k + 1))).dist (hpt _ (hu_mem k)))
    have hsum_le : ∑ i ∈ Finset.range m, dist (S.h (u (i + 1))) (S.h (u i)) ≤ MBV := by
      refine le_of_tendsto' (hsum_tend m) fun n ↦ ?_
      have hed : ENNReal.ofReal
          (∑ i ∈ Finset.range m, dist (rbIter S n (u (i + 1))) (rbIter S n (u i))) ≤
          ENNReal.ofReal MBV := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
        have heq : (∑ i ∈ Finset.range m,
            ENNReal.ofReal (dist (rbIter S n (u (i + 1))) (rbIter S n (u i)))) =
            ∑ i ∈ Finset.range m, edist (rbIter S n (u (i + 1))) (rbIter S n (u i)) :=
          Finset.sum_congr rfl fun _ _ ↦ (edist_dist _ _).symm
        rw [heq]
        exact (eVariationOn.sum_le hu_mono hu_mem).trans (hiter_le n)
      exact (ENNReal.ofReal_le_ofReal_iff hMBV_nn).mp hed
    calc ∑ i ∈ Finset.range m, edist (S.h (u (i + 1))) (S.h (u i))
        = ENNReal.ofReal (∑ i ∈ Finset.range m, dist (S.h (u (i + 1))) (S.h (u i))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
          exact Finset.sum_congr rfl fun _ _ ↦ edist_dist _ _
      _ ≤ ENNReal.ofReal MBV := ENNReal.ofReal_le_ofReal hsum_le
  exact (hvar_h.trans_lt ENNReal.ofReal_lt_top).ne

/-- **Section 4, Theorem 4.5(1)** (L964): if each perturbation $q_k$ has bounded variation on
$J = [x_0, x_N]$ and $N \cdot |\alpha_k| < 1$ for all $k \in \mathrm{Fin}\,N$ (i.e.
$\alpha_{\max} < 1 / N$, where `N` is the number of subintervals $N_{\text{paper}} - 1$), then for
every $\beta > 0$ (in particular $0 < \beta < 1$), ${}_{x_0}\mathfrak{I}^\beta h$ is continuous and
of bounded variation on $J$, and $\dim_H(G({}_{x_0}\mathfrak{I}^\beta h)) =
\underline{\dim}_B(G({}_{x_0}\mathfrak{I}^\beta h)) =
\overline{\dim}_B(G({}_{x_0}\mathfrak{I}^\beta h)) = 1$. -/
theorem theorem_4_5_part1 {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    (hq_bv : ∀ k : Fin N, BoundedVariationOn (S.q k) S.domain)
    (hα_contr : ∀ k : Fin N, (N : ℝ) * |S.α k| < 1)
    {β : ℝ} (hβ0 : 0 < β) :
    ContinuousOn (rlIntegral β (S.x 0) S.h) S.domain ∧
      BoundedVariationOn (rlIntegral β (S.x 0) S.h) S.domain ∧
      dimH (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain) = 1 ∧
      Metric.lowerBoxDim (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain) = 1 ∧
      Metric.upperBoxDim (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain) = 1 := by
  have hsum_lt : ∑ k : Fin N, |S.α k| < 1 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hlt_each : ∀ k ∈ (Finset.univ : Finset (Fin N)), |S.α k| < 1 / (N : ℝ) := fun k _ ↦ by
      rw [lt_div_iff₀ hN_pos, mul_comm]; exact hα_contr k
    calc ∑ k : Fin N, |S.α k|
        < ∑ _k : Fin N, (1 / (N : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt_each
      _ = 1 := by simp [hN_pos.ne']
  have hh_bv : BoundedVariationOn S.h S.domain := S.boundedVariationOn_h hq_bv hsum_lt
  obtain ⟨hrl_cont, hrl_bv⟩ :=
    boundedVariationOn_rlIntegral hβ0 S.x_zero_lt_last.le S.continuousOn_h hh_bv
  exact ⟨hrl_cont, hrl_bv,
    dimH_graphOn_Icc_eq_one_of_boundedVariationOn S.x_zero_lt_last hrl_bv,
    lowerBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn S.x_zero_lt_last hrl_bv,
    upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn S.x_zero_lt_last hrl_bv⟩

/-! ### Part 2: Hardy–Littlewood Fractional Integration and Theorem 4.5(2i) -/

private lemma rpow_add_sub_le_deriv {β U δ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hU : 0 < U) (hδ : 0 ≤ δ) :
    (U + δ) ^ β - U ^ β ≤ β * δ * U ^ (β - 1) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  · have hderiv : ∀ x ∈ Icc U (U + δ),
        HasDerivAt (fun x : ℝ ↦ x ^ β) (β * x ^ (β - 1)) x := fun x hx ↦ by
      have hx_pos : 0 < x := hU.trans_le hx.1
      simpa using (hasDerivAt_id' x).rpow_const (p := β) (Or.inl hx_pos.ne')
    have hint : IntervalIntegrable (fun x : ℝ ↦ β * x ^ (β - 1)) volume U (U + δ) := by
      have hc : ContinuousOn (fun x : ℝ ↦ β * x ^ (β - 1)) (Icc U (U + δ)) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun x hx ↦ Or.inl (hU.trans_le hx.1).ne')
      exact hc.intervalIntegrable_of_Icc (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hderiv x (by rwa [uIcc_of_le (by linarith)] at hx)) hint
    have hle_int : (∫ x in U..(U + δ), β * x ^ (β - 1)) ≤
        ∫ _x in U..(U + δ), β * U ^ (β - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
        fun x hx ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hU hx.1 (by linarith)) hβ0.le
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hle_int
    linarith

private lemma kernel_diff_le_deriv {β v δ : ℝ} (hβ1 : β ≤ 1) (hv : 0 < v) (hδ : 0 ≤ δ) :
    0 ≤ v ^ (β - 1) - (v + δ) ^ (β - 1) ∧
      v ^ (β - 1) - (v + δ) ^ (β - 1) ≤ (1 - β) * δ * v ^ (β - 2) := by
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hv (by linarith) (by linarith)), ?_⟩
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  · rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt1
    · simp
    · have hderiv : ∀ x ∈ Icc v (v + δ),
          HasDerivAt (fun x : ℝ ↦ -x ^ (β - 1)) ((1 - β) * x ^ (β - 2)) x := fun x hx ↦ by
        have hx_pos : 0 < x := hv.trans_le hx.1
        have hd := ((hasDerivAt_id' x).rpow_const (p := β - 1) (Or.inl hx_pos.ne')).neg
        exact hd.congr_deriv (by rw [one_mul, show β - 1 - 1 = β - 2 by ring]; ring)
      have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - β) * x ^ (β - 2)) volume v (v + δ) := by
        have hc : ContinuousOn (fun x : ℝ ↦ (1 - β) * x ^ (β - 2)) (Icc v (v + δ)) :=
          continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun x hx ↦ Or.inl (hv.trans_le hx.1).ne')
        exact hc.intervalIntegrable_of_Icc (by linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hderiv x (by rwa [uIcc_of_le (by linarith)] at hx)) hint
      have hle_int : (∫ x in v..(v + δ), (1 - β) * x ^ (β - 2)) ≤
          ∫ _x in v..(v + δ), (1 - β) * v ^ (β - 2) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
          fun x hx ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hv hx.1 (by linarith)) (by linarith)
      rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hle_int
      linarith

/-- **Hardy–Littlewood fractional integration theorem with anchored vanishing**: if
$0 < \beta$, $0 < \mu$, $\beta + \mu < 1$, and $g : \mathbb{R} \to \mathbb{R}^M$ is continuous on
$[a, b]$ with $g(a) = 0$ and $\|g(s) - g(t)\| \le L |s - t|^\mu$ on $[a, b]$ ($L \ge 0$), then
${}_a\mathfrak{I}^\beta g$ is $(\beta + \mu)$-Hölder continuous on $[a, b]$. -/
theorem holderOnWith_rlIntegral_of_zero_left {M : ℕ} {β μ a b L : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin M)} (hβ0 : 0 < β) (hμ0 : 0 < μ)
    (hβμ1 : β + μ < 1) (hg_cont : ContinuousOn g (Icc a b)) (hga : g a = 0)
    (hL_nn : 0 ≤ L) (hg_hold : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖g s - g t‖ ≤ L * |s - t| ^ μ) :
    ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (β + μ)) (rlIntegral β a g) (Icc a b) := by
  have hβ1 : β < 1 := by linarith
  have hβμ_pos : 0 < β + μ := add_pos hβ0 hμ0
  have h1mβμ : 0 < 1 - (β + μ) := sub_pos.mpr hβμ1
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG1_eq : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ0.ne'
  let C : ℝ := L / Real.Gamma β * (3 / β + 1 / (β + μ) + (1 - β) / (1 - (β + μ)))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hg_from_a : ∀ t ∈ Icc a b, ‖g t‖ ≤ L * (t - a) ^ μ := fun t ht ↦ by
    have h := hg_hold t ht a ⟨le_rfl, ht.1.trans ht.2⟩
    rwa [hga, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
  have hwlog : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
      ‖rlIntegral β a g t₂ - rlIntegral β a g t₁‖ ≤ C * (t₂ - t₁) ^ (β + μ) := by
    intro t₁ t₂ ht₁ ht₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt12
    · simp [Real.zero_rpow hβμ_pos.ne']
    · let δ : ℝ := t₂ - t₁
      have hδ_pos : 0 < δ := sub_pos.mpr hlt12
      rcases eq_or_lt_of_le ht₁.1 with ht1_eq | hat₁
      · rw [← ht1_eq, rlIntegral_same, sub_zero]
        have hlt_at2 : a < t₂ := ht1_eq ▸ hlt12
        have hbd := norm_riemannLiouvilleIntegral_le (a := a) (x := t₂) (M := L * δ ^ μ)
          hβ0 hlt_at2.le fun s hs ↦
            (hg_from_a s ⟨hs.1.le, hs.2.le.trans ht₂.2⟩).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (sub_pos.mpr hs.1).le
                  (by dsimp [δ]; linarith [hs.2, ht1_eq]) hμ0.le) hL_nn)
        rw [← rlIntegral_def, show t₂ - a = δ by dsimp [δ]; linarith] at hbd
        refine hbd.trans ?_
        have hcomb : L * δ ^ μ * δ ^ β / Real.Gamma (β + 1) =
            (L / Real.Gamma β * (1 / β)) * δ ^ (β + μ) := by
          rw [hG1_eq, mul_assoc L, ← Real.rpow_add hδ_pos, add_comm μ β]
          field_simp [hβ0.ne', hG.ne']
        rw [hcomb, show t₂ - a = δ by dsimp [δ]; linarith]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hδ_pos _).le
        dsimp [C]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hL_nn hG.le)
        have hpos : 0 ≤ 2 / β + 1 / (β + μ) + (1 - β) / (1 - (β + μ)) := by positivity
        have hring : 3 / β - 1 / β = 2 / β := by ring
        linarith
      · let U : ℝ := t₁ - a
        have hU_pos : 0 < U := sub_pos.mpr hat₁
        let c_fn : ℝ → EuclideanSpace ℝ (Fin M) := fun _ ↦ g t₁
        let d_fn : ℝ → EuclideanSpace ℝ (Fin M) := fun s ↦ g s - g t₁
        have hdecomp : ∀ {w : ℝ}, w ∈ Icc a b →
            rlIntegral β a g w =
              ((w - a) ^ β / Real.Gamma (β + 1)) • g t₁ + rlIntegral β a d_fn w := fun {w} hw ↦ by
          have h1 : RiemannLiouvilleIntegrable β a c_fn w :=
            ContinuousOn.riemannLiouvilleIntegrable hβ0 continuousOn_const
          have h2 : RiemannLiouvilleIntegrable β a d_fn w :=
            ContinuousOn.riemannLiouvilleIntegrable hβ0
              ((hg_cont.mono (Icc_subset_Icc_right hw.2)).sub continuousOn_const)
          have hg_eq : g = c_fn + d_fn := by funext s; simp [c_fn, d_fn]
          calc rlIntegral β a g w
              = riemannLiouvilleIntegral β a (c_fn + d_fn) w := by rw [rlIntegral_def, hg_eq]
            _ = ((w - a) ^ β / Real.Gamma (β + 1)) • g t₁ + rlIntegral β a d_fn w := by
                rw [riemannLiouvilleIntegral_add h1 h2,
                  riemannLiouvilleIntegral_const hβ0 hw.1 (g t₁), rlIntegral_def]
        have hint_d : ∀ {u v w : ℝ}, a ≤ u → u ≤ v → v ≤ w → w ≤ b →
            IntervalIntegrable (fun s ↦ ((w - s) ^ (β - 1) / Real.Gamma β) • d_fn s)
              volume u v := by
          intro u v w hau huv hvw hwb
          rcases eq_or_lt_of_le huv with rfl | _
          · exact IntervalIntegrable.refl
          · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
            exact (ContinuousOn.riemannLiouvilleIntegrable hβ0
              ((hg_cont.mono (Icc_subset_Icc_right hwb)).sub continuousOn_const)).mono_set
                fun s hs ↦ ⟨hau.trans_lt hs.1, hs.2.trans_le hvw⟩
        have hd_split : rlIntegral β a d_fn t₂ - rlIntegral β a d_fn t₁ =
            (∫ s in Ioo a t₁,
              (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • d_fn s) +
            ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • d_fn s := by
          have hrl_w : ∀ {w : ℝ}, w ∈ Icc a b → rlIntegral β a d_fn w =
              ∫ s in a..w, ((w - s) ^ (β - 1) / Real.Gamma β) • d_fn s := fun {w} hw ↦ by
            rw [rlIntegral_def, riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hw.1,
              integral_Ioc_eq_integral_Ioo]
          rw [hrl_w ht₂, hrl_w ht₁,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint_d le_rfl ht₁.1 hlt12.le ht₂.2) (hint_d ht₁.1 hlt12.le le_rfl ht₂.2),
            add_sub_right_comm,
            ← intervalIntegral.integral_sub
              (hint_d le_rfl ht₁.1 hlt12.le ht₂.2) (hint_d le_rfl ht₁.1 le_rfl ht₁.2),
            intervalIntegral.integral_of_le ht₁.1, intervalIntegral.integral_of_le hlt12.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [sub_div, sub_smul]
        have hfull_eq : rlIntegral β a g t₂ - rlIntegral β a g t₁ =
            (((t₂ - a) ^ β - (t₁ - a) ^ β) / Real.Gamma (β + 1)) • g t₁ +
            ((∫ s in Ioo a t₁,
              (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • d_fn s) +
            ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • d_fn s) := by
          rw [hdecomp ht₂, hdecomp ht₁, ← hd_split, sub_div, sub_smul]; abel
        have hT1 : ‖(((t₂ - a) ^ β - (t₁ - a) ^ β) / Real.Gamma (β + 1)) • g t₁‖ ≤
            (L / Real.Gamma β * (2 / β)) * δ ^ (β + μ) := by
          have ht2a : t₂ - a = U + δ := by dsimp [U, δ]; ring
          have hnonneg_diff : 0 ≤ (U + δ) ^ β - U ^ β :=
            sub_nonneg.mpr (Real.rpow_le_rpow hU_pos.le (by linarith) hβ0.le)
          rw [ht2a, show t₁ - a = U from rfl, norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_nonneg hnonneg_diff, abs_of_pos hG1]
          have hg1 : ‖g t₁‖ ≤ L * U ^ μ := hg_from_a t₁ ht₁
          rcases le_or_gt U δ with hU_le | hU_gt
          · have h2δ : (U + δ) ^ β - U ^ β ≤ 2 * δ ^ β := by
              have h1 : (U + δ) ^ β ≤ (2 * δ) ^ β :=
                Real.rpow_le_rpow (by positivity) (by linarith) hβ0.le
              have h2 : (2 * δ) ^ β ≤ 2 * δ ^ β := by
                rw [Real.mul_rpow zero_le_two hδ_pos.le]
                exact mul_le_mul_of_nonneg_right
                  (by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hβ1.le)
                  (Real.rpow_pos_of_pos hδ_pos β).le
              linarith [Real.rpow_pos_of_pos hU_pos β]
            have hUμ : U ^ μ ≤ δ ^ μ := Real.rpow_le_rpow hU_pos.le hU_le hμ0.le
            calc ((U + δ) ^ β - U ^ β) / Real.Gamma (β + 1) * ‖g t₁‖
                ≤ (2 * δ ^ β) / Real.Gamma (β + 1) * (L * δ ^ μ) :=
                  mul_le_mul (div_le_div_of_nonneg_right h2δ hG1.le)
                    (hg1.trans (mul_le_mul_of_nonneg_left hUμ hL_nn))
                    (norm_nonneg _) (by positivity)
              _ = (2 * L / Real.Gamma (β + 1)) * (δ ^ β * δ ^ μ) := by ring
              _ = (L / Real.Gamma β * (2 / β)) * δ ^ (β + μ) := by
                  rw [hG1_eq, ← Real.rpow_add hδ_pos]; field_simp [hβ0.ne', hG.ne']
          · have hder := rpow_add_sub_le_deriv hβ0 hβ1.le hU_pos hδ_pos.le
            have hU_exp : U ^ (β - 1) * U ^ μ ≤ δ ^ (β + μ - 1) := by
              rw [← Real.rpow_add hU_pos, show β - 1 + μ = β + μ - 1 by ring]
              exact Real.rpow_le_rpow_of_nonpos hδ_pos hU_gt.le (by linarith)
            calc ((U + δ) ^ β - U ^ β) / Real.Gamma (β + 1) * ‖g t₁‖
                ≤ (β * δ * U ^ (β - 1)) / Real.Gamma (β + 1) * (L * U ^ μ) :=
                  mul_le_mul (div_le_div_of_nonneg_right hder hG1.le) hg1
                    (norm_nonneg _) (by positivity)
              _ = (L / Real.Gamma β) * (δ * (U ^ (β - 1) * U ^ μ)) := by
                  rw [hG1_eq]; field_simp [hβ0.ne', hG.ne']
              _ ≤ (L / Real.Gamma β) * (δ * δ ^ (β + μ - 1)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hU_exp hδ_pos.le) (div_nonneg hL_nn hG.le)
              _ = (L / Real.Gamma β * 1) * δ ^ (β + μ) := by
                  conv_lhs => rhs; lhs; rw [← Real.rpow_one δ]
                  rw [← Real.rpow_add hδ_pos, show 1 + (β + μ - 1) = β + μ by ring, mul_one]
              _ ≤ (L / Real.Gamma β * (2 / β)) * δ ^ (β + μ) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hδ_pos _).le
                  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hL_nn hG.le)
                  rw [le_div_iff₀ hβ0]; linarith
        have hT2 : ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • d_fn s‖ ≤
            (L / Real.Gamma β * (1 / β)) * δ ^ (β + μ) := by
          have hbd := norm_riemannLiouvilleIntegral_le (a := t₁) (x := t₂) (M := L * δ ^ μ)
            hβ0 hlt12.le fun s hs ↦ by
              have h1 := hg_hold s ⟨ht₁.1.trans hs.1.le, hs.2.le.trans ht₂.2⟩ t₁ ht₁
              rw [abs_of_pos (sub_pos.mpr hs.1)] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (sub_pos.mpr hs.1).le (by dsimp [δ]; linarith [hs.2]) hμ0.le)
                hL_nn)
          rw [riemannLiouvilleIntegral_def] at hbd
          refine hbd.trans_eq ?_
          rw [hG1_eq, mul_assoc L, ← Real.rpow_add hδ_pos, add_comm μ β]
          dsimp [δ]; field_simp [hβ0.ne', hG.ne']
        have hT3 : ‖∫ s in Ioo a t₁,
            (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • d_fn s‖ ≤
            (L / Real.Gamma β * (1 / (β + μ) + (1 - β) / (1 - (β + μ)))) * δ ^ (β + μ) := by
          let m₀ : ℝ := max a (t₁ - δ)
          have hm₀_ge_a : a ≤ m₀ := le_max_left _ _
          have hm₀_lt_t₁ : m₀ < t₁ := max_lt hat₁ (by linarith)
          have hker_int : IntervalIntegrable
              (fun s : ℝ ↦
                (L / Real.Gamma β) * (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ))
              volume a t₁ := by
            have h0 : IntervalIntegrable
                (fun v : ℝ ↦ (v ^ (β - 1) - (v + δ) ^ (β - 1)) * v ^ μ) volume 0 U := by
              have hc1 : IntervalIntegrable (fun v : ℝ ↦ v ^ (β + μ - 1)) volume 0 U :=
                intervalIntegral.intervalIntegrable_rpow' (by linarith)
              have hc2 : ContinuousOn (fun v : ℝ ↦ (v + δ) ^ (β - 1) * v ^ μ) (Icc 0 U) :=
                (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
                  fun v (hv : v ∈ Icc 0 U) ↦ Or.inl (by dsimp; linarith [hv.1, hδ_pos])).mul
                  (ContinuousOn.rpow_const continuousOn_id fun v _ ↦ Or.inr hμ0.le)
              have hsub_i := hc1.sub (hc2.intervalIntegrable_of_Icc hU_pos.le)
              rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hU_pos.le] at hsub_i ⊢
              refine hsub_i.congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
              rw [sub_mul, ← Real.rpow_add hv.1, show β - 1 + μ = β + μ - 1 by ring]
            have h1 := ((h0.const_mul (L / Real.Gamma β)).comp_sub_left t₁).symm
            rw [sub_zero, show t₁ - U = a by dsimp [U]; ring] at h1
            refine h1.congr fun s _ ↦ ?_
            have : t₁ - s + δ = t₂ - s := by dsimp [δ]; ring
            rw [this]
          have hnorm3 : ‖∫ s in Ioo a t₁,
              (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • d_fn s‖ ≤
              ∫ s in a..t₁,
                (L / Real.Gamma β) *
                  (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ) := by
            rw [intervalIntegral.integral_of_le hat₁.le, integral_Ioc_eq_integral_Ioo]
            refine norm_integral_le_of_norm_le
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat₁.le).mp hker_int) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts1 : 0 < t₁ - s := sub_pos.mpr hs.2
            have hk_nn : 0 ≤ (t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1) := by
              rw [show t₂ - s = (t₁ - s) + δ by dsimp [δ]; ring]
              exact (kernel_diff_le_deriv hβ1.le hts1 hδ_pos.le).1
            have hd_s : ‖d_fn s‖ ≤ L * (t₁ - s) ^ μ := by
              have h := hg_hold s ⟨hs.1.le, hs.2.le.trans ht₁.2⟩ t₁ ht₁
              rwa [abs_of_neg (sub_neg.mpr hs.2), neg_sub] at h
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hG,
              abs_of_nonpos (by linarith), neg_sub]
            calc ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) / Real.Gamma β * ‖d_fn s‖
                ≤ ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) / Real.Gamma β *
                    (L * (t₁ - s) ^ μ) :=
                  mul_le_mul_of_nonneg_left hd_s (div_nonneg hk_nn hG.le)
              _ = (L / Real.Gamma β) *
                    (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ) := by ring
          have hker_left : IntervalIntegrable
              (fun s : ℝ ↦
                (L / Real.Gamma β) * (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ))
              volume a m₀ :=
            hker_int.mono_set (by
              rw [uIcc_of_le hm₀_ge_a, uIcc_of_le hat₁.le]
              exact Icc_subset_Icc_right hm₀_lt_t₁.le)
          have hker_right : IntervalIntegrable
              (fun s : ℝ ↦
                (L / Real.Gamma β) * (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ))
              volume m₀ t₁ :=
            hker_int.mono_set (by
              rw [uIcc_of_le hm₀_lt_t₁.le, uIcc_of_le hat₁.le]
              exact Icc_subset_Icc_left hm₀_ge_a)
          have hnear : (∫ s in m₀..t₁,
                (L / Real.Gamma β) *
                  (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ)) ≤
              (L / Real.Gamma β * (1 / (β + μ))) * δ ^ (β + μ) := by
            have hmaj : IntervalIntegrable
                (fun s : ℝ ↦ (L / Real.Gamma β) * (t₁ - s) ^ (β + μ - 1)) volume m₀ t₁ := by
              have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (β + μ - 1)) volume 0 (t₁ - m₀) :=
                intervalIntegral.intervalIntegrable_rpow' (by linarith)
              simpa [sub_self] using ((h0.const_mul (L / Real.Gamma β)).comp_sub_left t₁).symm
            have hmono : (∫ s in m₀..t₁,
                  (L / Real.Gamma β) *
                    (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ)) ≤
                ∫ s in m₀..t₁, (L / Real.Gamma β) * (t₁ - s) ^ (β + μ - 1) := by
              rw [intervalIntegral.integral_of_le hm₀_lt_t₁.le,
                intervalIntegral.integral_of_le hm₀_lt_t₁.le,
                integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
              refine setIntegral_mono_on
                ((intervalIntegrable_iff_integrableOn_Ioo_of_le hm₀_lt_t₁.le).mp hker_right)
                ((intervalIntegrable_iff_integrableOn_Ioo_of_le hm₀_lt_t₁.le).mp hmaj)
                measurableSet_Ioo fun s hs ↦ ?_
              have hts1 : 0 < t₁ - s := sub_pos.mpr hs.2
              have hts2 : 0 < t₂ - s := by linarith
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hL_nn hG.le)
              calc ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ
                  ≤ (t₁ - s) ^ (β - 1) * (t₁ - s) ^ μ :=
                    mul_le_mul_of_nonneg_right
                      (sub_le_self _ (Real.rpow_pos_of_pos hts2 _).le)
                      (Real.rpow_pos_of_pos hts1 _).le
                _ = (t₁ - s) ^ (β + μ - 1) := by
                    rw [← Real.rpow_add hts1, show β - 1 + μ = β + μ - 1 by ring]
            have heval : (∫ s in m₀..t₁, (L / Real.Gamma β) * (t₁ - s) ^ (β + μ - 1)) =
                (L / Real.Gamma β) * ((t₁ - m₀) ^ (β + μ) / (β + μ)) := by
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (β + μ - 1)) t₁,
                sub_self, integral_rpow (Or.inl (by linarith)),
                show β + μ - 1 + 1 = β + μ by ring, Real.zero_rpow hβμ_pos.ne', sub_zero]
            have htm_le : t₁ - m₀ ≤ δ := by
              dsimp [m₀]; linarith [le_max_right a (t₁ - δ)]
            refine hmono.trans (heval.trans_le ?_)
            have hrp : (t₁ - m₀) ^ (β + μ) ≤ δ ^ (β + μ) :=
              Real.rpow_le_rpow (sub_pos.mpr hm₀_lt_t₁).le htm_le hβμ_pos.le
            calc (L / Real.Gamma β) * ((t₁ - m₀) ^ (β + μ) / (β + μ))
                ≤ (L / Real.Gamma β) * (δ ^ (β + μ) / (β + μ)) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp hβμ_pos.le)
                    (div_nonneg hL_nn hG.le)
              _ = (L / Real.Gamma β * (1 / (β + μ))) * δ ^ (β + μ) := by ring
          have hfar : (∫ s in a..m₀,
                (L / Real.Gamma β) *
                  (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ)) ≤
              (L / Real.Gamma β * ((1 - β) / (1 - (β + μ)))) * δ ^ (β + μ) := by
            rcases eq_or_lt_of_le hm₀_ge_a with hm₀_eq | hm₀_gt
            · rw [← hm₀_eq, intervalIntegral.integral_same]
              exact mul_nonneg (mul_nonneg (div_nonneg hL_nn hG.le)
                (div_nonneg (by linarith) h1mβμ.le)) (Real.rpow_pos_of_pos hδ_pos _).le
            · have hm₀_val : m₀ = t₁ - δ :=
                max_eq_right ((not_le.mp fun hle ↦ hm₀_gt.ne' (max_eq_left hle)).le)
              have hmaj_far : IntervalIntegrable
                  (fun s : ℝ ↦ (L / Real.Gamma β * ((1 - β) * δ)) * (t₁ - s) ^ (β + μ - 2))
                  volume a m₀ := by
                have hc : ContinuousOn (fun s : ℝ ↦ (t₁ - s) ^ (β + μ - 2)) (Icc a m₀) :=
                  ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                    fun s hs ↦ Or.inl (by linarith [hs.2, hm₀_lt_t₁])
                exact (hc.intervalIntegrable_of_Icc hm₀_gt.le).const_mul _
              have hmono_far : (∫ s in a..m₀,
                    (L / Real.Gamma β) *
                      (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ)) ≤
                  ∫ s in a..m₀,
                    (L / Real.Gamma β * ((1 - β) * δ)) * (t₁ - s) ^ (β + μ - 2) := by
                refine intervalIntegral.integral_mono_on hm₀_gt.le hker_left hmaj_far fun s hs ↦ ?_
                have hts1 : 0 < t₁ - s := by linarith [hs.2, hm₀_lt_t₁]
                have hder := (kernel_diff_le_deriv hβ1.le hts1 hδ_pos.le).2
                rw [show t₁ - s + δ = t₂ - s by dsimp [δ]; ring] at hder
                calc (L / Real.Gamma β) *
                      (((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) * (t₁ - s) ^ μ)
                    ≤ (L / Real.Gamma β) *
                        (((1 - β) * δ * (t₁ - s) ^ (β - 2)) * (t₁ - s) ^ μ) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right hder (Real.rpow_pos_of_pos hts1 _).le)
                        (div_nonneg hL_nn hG.le)
                  _ = (L / Real.Gamma β * ((1 - β) * δ)) *
                        ((t₁ - s) ^ (β - 2) * (t₁ - s) ^ μ) := by ring
                  _ = (L / Real.Gamma β * ((1 - β) * δ)) * (t₁ - s) ^ (β + μ - 2) := by
                      rw [← Real.rpow_add hts1, show β - 2 + μ = β + μ - 2 by ring]
              have heval_far : (∫ s in a..m₀,
                    (L / Real.Gamma β * ((1 - β) * δ)) * (t₁ - s) ^ (β + μ - 2)) =
                  (L / Real.Gamma β * ((1 - β) * δ)) *
                    ((δ ^ (β + μ - 1) - U ^ (β + μ - 1)) / (1 - (β + μ))) := by
                have h0_notMem : (0 : ℝ) ∉ uIcc δ U := fun h0 ↦ by
                  rw [uIcc_of_le (by dsimp [U]; linarith : δ ≤ U)] at h0
                  linarith [h0.1]
                rw [intervalIntegral.integral_const_mul,
                  intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (β + μ - 2)) t₁,
                  show t₁ - m₀ = δ by linarith, show t₁ - a = U from rfl,
                  integral_rpow (Or.inr ⟨by linarith, h0_notMem⟩)]
                congr 1
                have hexp : β + μ - 2 + 1 = β + μ - 1 := by ring
                rw [hexp]
                field_simp [show β + μ - 1 ≠ 0 by linarith, h1mβμ.ne']
                ring
              refine hmono_far.trans (heval_far.trans_le ?_)
              have hdrop : (δ ^ (β + μ - 1) - U ^ (β + μ - 1)) / (1 - (β + μ)) ≤
                  δ ^ (β + μ - 1) / (1 - (β + μ)) :=
                div_le_div_of_nonneg_right
                  (sub_le_self _ (Real.rpow_pos_of_pos hU_pos _).le) h1mβμ.le
              calc (L / Real.Gamma β * ((1 - β) * δ)) *
                    ((δ ^ (β + μ - 1) - U ^ (β + μ - 1)) / (1 - (β + μ)))
                  ≤ (L / Real.Gamma β * ((1 - β) * δ)) *
                      (δ ^ (β + μ - 1) / (1 - (β + μ))) :=
                    mul_le_mul_of_nonneg_left hdrop (by positivity)
                _ = (L / Real.Gamma β * ((1 - β) / (1 - (β + μ)))) *
                      (δ * δ ^ (β + μ - 1)) := by ring
                _ = (L / Real.Gamma β * ((1 - β) / (1 - (β + μ)))) * δ ^ (β + μ) := by
                    congr 1
                    conv_lhs => lhs; rw [← Real.rpow_one δ]
                    rw [← Real.rpow_add hδ_pos, show 1 + (β + μ - 1) = β + μ by ring]
          refine hnorm3.trans ?_
          rw [← intervalIntegral.integral_add_adjacent_intervals hker_left hker_right]
          exact (add_le_add hfar hnear).trans_eq (by ring)
        rw [hfull_eq]
        calc ‖(((t₂ - a) ^ β - (t₁ - a) ^ β) / Real.Gamma (β + 1)) • g t₁ +
                ((∫ s in Ioo a t₁,
                  (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • d_fn s) +
                ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • d_fn s)‖
            ≤ ‖(((t₂ - a) ^ β - (t₁ - a) ^ β) / Real.Gamma (β + 1)) • g t₁‖ +
                (‖∫ s in Ioo a t₁,
                  (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • d_fn s‖ +
                ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • d_fn s‖) :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
          _ ≤ (L / Real.Gamma β * (2 / β)) * δ ^ (β + μ) +
                ((L / Real.Gamma β * (1 / (β + μ) + (1 - β) / (1 - (β + μ)))) * δ ^ (β + μ) +
                (L / Real.Gamma β * (1 / β)) * δ ^ (β + μ)) :=
              add_le_add hT1 (add_le_add hT3 hT2)
          _ = C * (t₂ - t₁) ^ (β + μ) := by dsimp [C, δ]; ring
  refine ⟨Real.toNNReal C, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rw [edist_dist, edist_dist]
  have hd : dist (rlIntegral β a g t₁) (rlIntegral β a g t₂) ≤ C * dist t₁ t₂ ^ (β + μ) := by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [dist_comm (rlIntegral _ _ _ _), dist_eq_norm, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hwlog ht₁ ht₂ h12
    · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hwlog ht₂ ht₁ h21
  refine (ENNReal.ofReal_le_ofReal hd).trans_eq ?_
  symm
  rw [ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal C hC_nn, Real.coe_toNNReal (β + μ) hβμ_pos.le,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβμ_pos.le]

private lemma upperBoxDim_graphOn_Icc_add_le {f₁ f₂ : ℝ → ℝ} {a b γ₁ γ₂ : ℝ}
    (hab : a < b) (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b))
    (hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ ≤ 1) (hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ ≤ 1)
    (h1 : Metric.upperBoxDim (Set.graphOn f₁ (Icc a b)) ≤ ENNReal.ofReal (1 + γ₁))
    (h2 : Metric.upperBoxDim (Set.graphOn f₂ (Icc a b)) ≤ ENNReal.ofReal (1 + γ₂)) :
    Metric.upperBoxDim (Set.graphOn (fun t ↦ f₁ t + f₂ t) (Icc a b)) ≤
      ENNReal.ofReal (1 + max γ₁ γ₂) := by
  have h1_ff := (upperBoxDim_graphOn_Icc_le_iff_forall_falconerFraserSpace hab hγ₁0 hγ₁1 hf₁).mp h1
  have h2_ff := (upperBoxDim_graphOn_Icc_le_iff_forall_falconerFraserSpace hab hγ₂0 hγ₂1 hf₂).mp h2
  change Metric.upperBoxDim (Set.graphOn (f₁ + f₂) (Icc a b)) ≤ _
  rw [upperBoxDim_graphOn_Icc_le_iff_forall_falconerFraserSpace hab
    (hγ₁0.trans (le_max_left _ _)) (max_le hγ₁1 hγ₂1) (hf₁.add hf₂)]
  intro α hα
  obtain ⟨g₁, hg₁⟩ := h1_ff α (by linarith [le_max_left γ₁ γ₂])
  obtain ⟨g₂, hg₂⟩ := h2_ff α (by linarith [le_max_right γ₁ γ₂])
  refine ⟨g₁ + g₂, fun x hx ↦ ?_⟩
  change (g₁ + g₂).toContinuousMap ⟨x, hx⟩ = f₁ x + f₂ x
  change g₁ ⟨x, hx⟩ + g₂ ⟨x, hx⟩ = f₁ x + f₂ x
  rw [hg₁ x hx, hg₂ x hx]

/-- **Section 4, Theorem 4.5(2i)** (L967): if $0 < \sigma < 1$, each perturbation $q_k$ is
$\sigma$-Hölder continuous on $J = [x_0, x_N]$, and $|\alpha_k| / a_k^\sigma < 1$ for all
$k \in \mathrm{Fin}\,N$ (in particular when $\alpha_{\max} / a_{\min}^\sigma < 1$), then for every
$0 < \beta < 1$ with $\beta + \sigma \le 1$:
1. **Unconditional coordinate graph dimension bounds**: for every coordinate
   $i \in \mathrm{Fin}\,M$,
   $1 \le \dim_H(G({}_{x_0}\mathfrak{I}^\beta h_i)) \le
   \overline{\dim}_B(G({}_{x_0}\mathfrak{I}^\beta h_i)) \le 2 - \beta - \sigma$.
2. **Anchored $(\beta + \sigma)$-Hölder continuity on $J$**: if $h(x_0) = 0$ (i.e. $y_0 = 0$) and
   $\beta + \sigma < 1$, then ${}_{x_0}\mathfrak{I}^\beta h$ is $(\beta + \sigma)$-Hölder on $J$.
3. **Interior $(\beta + \sigma)$-Hölder continuity**: for any $h(x_0)$ and $\beta + \sigma < 1$,
   ${}_{x_0}\mathfrak{I}^\beta h$ is $(\beta + \sigma)$-Hölder on $[c, x_N]$ for every
   $c \in (x_0, x_N)$. -/
theorem theorem_4_5_part2i {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {C_q σ : ℝ≥0} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hq : ∀ k : Fin N, HolderOnWith C_q σ (S.q k) S.domain)
    (hcontr : ∀ k : Fin N, |S.α k| / S.a k ^ (σ : ℝ) < 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβσ : β + (σ : ℝ) ≤ 1) :
    (∀ i : Fin M,
      1 ≤ dimH (Set.graphOn (fun t ↦ rlIntegral β (S.x 0) S.h t i) S.domain) ∧
        dimH (Set.graphOn (fun t ↦ rlIntegral β (S.x 0) S.h t i) S.domain) ≤
          Metric.upperBoxDim (Set.graphOn (fun t ↦ rlIntegral β (S.x 0) S.h t i) S.domain) ∧
        Metric.upperBoxDim (Set.graphOn (fun t ↦ rlIntegral β (S.x 0) S.h t i) S.domain) ≤
          ENNReal.ofReal (2 - β - (σ : ℝ))) ∧
    (S.h (S.x 0) = 0 → β + (σ : ℝ) < 1 →
      ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (β + (σ : ℝ)))
        (rlIntegral β (S.x 0) S.h) S.domain) ∧
    (β + (σ : ℝ) < 1 → ∀ c ∈ Ioo (S.x 0) (S.x (Fin.last N)),
      ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (β + (σ : ℝ)))
        (rlIntegral β (S.x 0) S.h) (Icc c (S.x (Fin.last N)))) := by
  have hσ0_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ0
  obtain ⟨C_h, hCh⟩ := theorem_BBVL3 S hσ0 hσ1.le hq hcontr
  let a := S.x 0
  let b := S.x (Fin.last N)
  have hab : a < b := S.x_zero_lt_last
  let g : ℝ → EuclideanSpace ℝ (Fin M) := fun t ↦ S.h t - S.h a
  have hg_cont : ContinuousOn g (Icc a b) := S.continuousOn_h.sub continuousOn_const
  have hga : g a = 0 := sub_self _
  have hg_hold_σ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖g s - g t‖ ≤ (C_h : ℝ) * |s - t| ^ (σ : ℝ) := by
    intro s hs t ht
    have h := hCh.dist_le hs ht
    simpa [g, sub_sub_sub_cancel_right, dist_eq_norm, Real.dist_eq] using h
  have hdecomp : ∀ t ∈ Icc a b,
      rlIntegral β a S.h t =
        ((t - a) ^ β / Real.Gamma (β + 1)) • S.h a + rlIntegral β a g t := fun t ht ↦ by
    have h1 : RiemannLiouvilleIntegrable β a (fun _ ↦ S.h a) t :=
      ContinuousOn.riemannLiouvilleIntegrable hβ0 continuousOn_const
    have h2 : RiemannLiouvilleIntegrable β a g t :=
      ContinuousOn.riemannLiouvilleIntegrable hβ0 (hg_cont.mono (Icc_subset_Icc_right ht.2))
    calc rlIntegral β a S.h t
        = riemannLiouvilleIntegral β a ((fun _ ↦ S.h a) + g) t :=
            riemannLiouvilleIntegral_congr fun s _ ↦ by simp [g]
      _ = ((t - a) ^ β / Real.Gamma (β + 1)) • S.h a + rlIntegral β a g t := by
          rw [riemannLiouvilleIntegral_add h1 h2,
            riemannLiouvilleIntegral_const hβ0 ht.1 (S.h a), rlIntegral_def]
  refine ⟨fun i ↦ ?_, fun hh0 hlt ↦ ?_, fun hlt c hc ↦ ?_⟩
  · -- Part 2i(1): unconditional coordinate graph dimension bounds
    refine ⟨one_le_dimH_graphOn_Icc hab, Metric.dimH_le_upperBoxDim _, ?_⟩
    let b_i : ℝ → ℝ := fun t ↦ ((t - a) ^ β / Real.Gamma (β + 1)) * S.h a i
    let d_i : ℝ → ℝ := fun t ↦ rlIntegral β a g t i
    have hb_cont : ContinuousOn b_i (Icc a b) :=
      ((ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
        fun _ _ ↦ Or.inr hβ0.le).div_const _).mul continuousOn_const
    have hd_cont : ContinuousOn d_i (Icc a b) := by
      have hc := continuousOn_riemannLiouvilleIntegral hβ0 hab.le hg_cont
      exact (EuclideanSpace.proj i).continuous.comp_continuousOn hc
    have hb_bv : BoundedVariationOn b_i (Icc a b) := by
      let sc : ℝ → ℝ := fun t ↦ (t - a) ^ β / Real.Gamma (β + 1)
      have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hmono : MonotoneOn sc (Icc a b) := fun x hx y _ hxy ↦
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (sub_le_sub_right hxy a) hβ0.le) hG1.le
      have hbdd : ∀ x ∈ Icc a b, |sc x| ≤ (b - a) ^ β / Real.Gamma (β + 1) := fun x hx ↦ by
        dsimp [sc]
        rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.1) β) hG1.le)]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 a) hβ0.le) hG1.le
      have hlip : LipschitzWith (‖S.h a i‖₊) (fun r : ℝ ↦ r * S.h a i) :=
        LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
          rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, coe_nnNorm, Real.norm_eq_abs,
            mul_comm]
      exact hlip.comp_boundedVariationOn (hmono.boundedVariationOn hbdd)
    have hb_dim : Metric.upperBoxDim (Set.graphOn b_i (Icc a b)) ≤ ENNReal.ofReal (1 + 0) := by
      rw [add_zero, upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn hab hb_bv,
        ENNReal.ofReal_one]
    have hd_dim : Metric.upperBoxDim (Set.graphOn d_i (Icc a b)) ≤
        ENNReal.ofReal (1 + (1 - β - (σ : ℝ))) := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let μ : ℝ := max ((σ : ℝ) / 2) ((σ : ℝ) - (ε : ℝ) / 2)
      have hμ_pos : 0 < μ := (half_pos hσ0_r).trans_le (le_max_left _ _)
      have hμ_lt_σ : μ < (σ : ℝ) :=
        max_lt (half_lt_self hσ0_r) (by linarith [NNReal.coe_pos.mpr hε])
      have hβμ_lt1 : β + μ < 1 := by linarith
      let M_dom : ℝ := max 1 (b - a) ^ ((σ : ℝ) - μ)
      have hM_pos : 0 < M_dom :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
      have hg_hold_μ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
          ‖g s - g t‖ ≤ ((C_h : ℝ) * M_dom) * |s - t| ^ μ := fun s hs t ht ↦ by
        rcases eq_or_ne s t with rfl | hne
        · simp [Real.zero_rpow hμ_pos.ne']
        · have hd_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
          have hd_le : |s - t| ≤ max 1 (b - a) :=
            (abs_sub_le_iff.mpr ⟨by linarith [hs.1, hs.2, ht.1, ht.2],
              by linarith [hs.1, hs.2, ht.1, ht.2]⟩).trans (le_max_right _ _)
          have hrp : |s - t| ^ (σ : ℝ) ≤ M_dom * |s - t| ^ μ := by
            rw [show (σ : ℝ) = ((σ : ℝ) - μ) + μ by ring, Real.rpow_add hd_pos]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hd_pos.le hd_le (by linarith))
              (Real.rpow_pos_of_pos hd_pos μ).le
          calc ‖g s - g t‖ ≤ (C_h : ℝ) * |s - t| ^ (σ : ℝ) := hg_hold_σ s hs t ht
            _ ≤ (C_h : ℝ) * (M_dom * |s - t| ^ μ) :=
                mul_le_mul_of_nonneg_left hrp C_h.coe_nonneg
            _ = ((C_h : ℝ) * M_dom) * |s - t| ^ μ := by ring
      obtain ⟨K, hK⟩ := holderOnWith_rlIntegral_of_zero_left hβ0 hμ_pos hβμ_lt1 hg_cont hga
        (mul_nonneg C_h.coe_nonneg hM_pos.le) hg_hold_μ
      have hK_i : HolderOnWith K (Real.toNNReal (β + μ)) d_i (Icc a b) := fun x hx y hy ↦ by
        have hc_le : edist (d_i x) (d_i y) ≤ edist (rlIntegral β a g x) (rlIntegral β a g y) := by
          rw [edist_dist, edist_dist]
          exact ENNReal.ofReal_le_ofReal
            (by simpa [d_i, Real.dist_eq, dist_eq_norm] using
              PiLp.norm_apply_le (rlIntegral β a g x - rlIntegral β a g y) i)
        exact hc_le.trans (hK x hx y hy)
      have hbox := upperBoxDim_graphOn_Icc_le_of_holderOnWith
        (Real.toNNReal_pos.mpr (add_pos hβ0 hμ_pos))
        (Real.toNNReal_le_one.mpr hβμ_lt1.le) hK_i
      rw [Real.coe_toNNReal _ (add_pos hβ0 hμ_pos).le] at hbox
      refine hbox.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (by linarith) ε.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hμ_ge : (σ : ℝ) - (ε : ℝ) / 2 ≤ μ := le_max_right _ _
      linarith
    have hsum_dim := upperBoxDim_graphOn_Icc_add_le hab hb_cont hd_cont
      le_rfl zero_le_one (by linarith) (by linarith) hb_dim hd_dim
    have hgraph_congr : Set.graphOn (fun t ↦ rlIntegral β a S.h t i) (Icc a b) =
        Set.graphOn (fun t ↦ b_i t + d_i t) (Icc a b) := by
      ext ⟨t, z⟩
      simp only [Set.mem_graphOn]
      refine and_congr_right fun ht ↦ ?_
      rw [hdecomp t ht]; rfl
    rw [show S.domain = Icc a b from rfl, hgraph_congr]
    refine hsum_dim.trans_eq ?_
    rw [max_eq_right (by linarith)]
    congr 1; ring
  · -- Part 2i(2): full-domain (β + σ)-Hölder when h(x_0) = 0 and β + σ < 1
    obtain ⟨K, hK⟩ := holderOnWith_rlIntegral_of_zero_left hβ0 hσ0_r hlt hg_cont hga
      C_h.coe_nonneg hg_hold_σ
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    have hx_eq : rlIntegral β a S.h x = rlIntegral β a g x := by
      rw [hdecomp x hx, hh0, smul_zero, zero_add]
    have hy_eq : rlIntegral β a S.h y = rlIntegral β a g y := by
      rw [hdecomp y hy, hh0, smul_zero, zero_add]
    rw [hx_eq, hy_eq]
    exact hK x hx y hy
  · -- Part 2i(3): interior [c, x_N] (β + σ)-Hölder for any h(x_0) when β + σ < 1
    obtain ⟨K_g, hKg⟩ := holderOnWith_rlIntegral_of_zero_left hβ0 hσ0_r hlt hg_cont hga
      C_h.coe_nonneg hg_hold_σ
    have hKg_c : HolderOnWith K_g (Real.toNNReal (β + (σ : ℝ))) (rlIntegral β a g) (Icc c b) :=
      hKg.mono (Icc_subset_Icc_left hc.1.le)
    let L_b : ℝ := β * (c - a) ^ (β - 1) / Real.Gamma (β + 1) * ‖S.h a‖ *
      max 1 (b - c) ^ (1 - (β + (σ : ℝ)))
    have hca_pos : 0 < c - a := sub_pos.mpr hc.1
    have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hLb_nn : 0 ≤ L_b := by dsimp [L_b]; positivity
    let b_vec : ℝ → EuclideanSpace ℝ (Fin M) :=
      fun t ↦ ((t - a) ^ β / Real.Gamma (β + 1)) • S.h a
    have hb_hold : HolderOnWith (Real.toNNReal L_b) (Real.toNNReal (β + (σ : ℝ)))
        b_vec (Icc c b) := by
      have hw : ∀ {x y : ℝ}, x ∈ Icc c b → y ∈ Icc c b → x ≤ y →
          ‖b_vec y - b_vec x‖ ≤ L_b * (y - x) ^ (β + (σ : ℝ)) := fun {x y} hx hy hxy ↦ by
        rcases eq_or_lt_of_le hxy with rfl | hlt_xy
        · simp [Real.zero_rpow (add_pos hβ0 hσ0_r).ne']
        · have hxa_pos : 0 < x - a := hca_pos.trans_le (sub_le_sub_right hx.1 a)
          have hder := rpow_add_sub_le_deriv hβ0 hβ1.le hxa_pos (sub_pos.mpr hlt_xy).le
          rw [show x - a + (y - x) = y - a by ring] at hder
          have hx_le : (x - a) ^ (β - 1) ≤ (c - a) ^ (β - 1) :=
            Real.rpow_le_rpow_of_nonpos hca_pos (sub_le_sub_right hx.1 a) (by linarith)
          have hdiff_nn : 0 ≤ (y - a) ^ β - (x - a) ^ β :=
            sub_nonneg.mpr (Real.rpow_le_rpow hxa_pos.le (sub_le_sub_right hxy a) hβ0.le)
          have hyx_split : y - x ≤ max 1 (b - c) ^ (1 - (β + (σ : ℝ))) *
              (y - x) ^ (β + (σ : ℝ)) := by
            have hyx_pos : 0 < y - x := sub_pos.mpr hlt_xy
            have hyx_le : y - x ≤ max 1 (b - c) :=
              (by linarith [hx.1, hy.2] : y - x ≤ b - c).trans (le_max_right _ _)
            conv_lhs => rw [← Real.rpow_one (y - x),
              show (1 : ℝ) = (1 - (β + (σ : ℝ))) + (β + (σ : ℝ)) by ring,
              Real.rpow_add hyx_pos]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hyx_pos.le hyx_le (by linarith))
              (Real.rpow_pos_of_pos hyx_pos _).le
          dsimp [b_vec]
          rw [← sub_smul, ← sub_div, norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_nonneg hdiff_nn, abs_of_pos hG1]
          calc ((y - a) ^ β - (x - a) ^ β) / Real.Gamma (β + 1) * ‖S.h a‖
              ≤ (β * (y - x) * (x - a) ^ (β - 1)) / Real.Gamma (β + 1) * ‖S.h a‖ :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hder hG1.le) (norm_nonneg _)
            _ ≤ (β * (y - x) * (c - a) ^ (β - 1)) / Real.Gamma (β + 1) * ‖S.h a‖ :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hx_le (by positivity)) hG1.le)
                  (norm_nonneg _)
            _ = (β * (c - a) ^ (β - 1) / Real.Gamma (β + 1) * ‖S.h a‖) * (y - x) := by ring
            _ ≤ (β * (c - a) ^ (β - 1) / Real.Gamma (β + 1) * ‖S.h a‖) *
                  (max 1 (b - c) ^ (1 - (β + (σ : ℝ))) * (y - x) ^ (β + (σ : ℝ))) :=
                mul_le_mul_of_nonneg_left hyx_split (by positivity)
            _ = L_b * (y - x) ^ (β + (σ : ℝ)) := by dsimp [L_b]; ring
      intro x hx y hy
      rw [edist_dist, edist_dist]
      have hd : dist (b_vec x) (b_vec y) ≤ L_b * dist x y ^ (β + (σ : ℝ)) := by
        rcases le_total x y with hxy | hyx
        · rw [dist_comm (b_vec x), dist_eq_norm, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hxy)]
          exact hw hx hy hxy
        · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
          exact hw hy hx hyx
      refine (ENNReal.ofReal_le_ofReal hd).trans_eq ?_
      symm
      rw [ENNReal.ofReal_mul hLb_nn, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal L_b hLb_nn, Real.coe_toNNReal _ (add_pos hβ0 hσ0_r).le,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (add_pos hβ0 hσ0_r).le]
    refine ⟨Real.toNNReal L_b + K_g, fun x hx y hy ↦ ?_⟩
    have hx_dom : x ∈ Icc a b := ⟨hc.1.le.trans hx.1, hx.2⟩
    have hy_dom : y ∈ Icc a b := ⟨hc.1.le.trans hy.1, hy.2⟩
    rw [edist_dist, dist_eq_norm, hdecomp x hx_dom, hdecomp y hy_dom, add_sub_add_comm]
    have htri : ENNReal.ofReal ‖(b_vec x - b_vec y) + (rlIntegral β a g x - rlIntegral β a g y)‖ ≤
        edist (b_vec x) (b_vec y) + edist (rlIntegral β a g x) (rlIntegral β a g y) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    calc ENNReal.ofReal ‖(b_vec x - b_vec y) + (rlIntegral β a g x - rlIntegral β a g y)‖
        ≤ edist (b_vec x) (b_vec y) + edist (rlIntegral β a g x) (rlIntegral β a g y) := htri
      _ ≤ (Real.toNNReal L_b : ℝ≥0∞) * edist x y ^ (Real.toNNReal (β + (σ : ℝ)) : ℝ) +
            (K_g : ℝ≥0∞) * edist x y ^ (Real.toNNReal (β + (σ : ℝ)) : ℝ) :=
          add_le_add (hb_hold x hx y hy) (hKg_c x hx y hy)
      _ = ↑(Real.toNNReal L_b + K_g) * edist x y ^ (Real.toNNReal (β + (σ : ℝ)) : ℝ) := by
          rw [ENNReal.coe_add, add_mul]

/-- **Endpoint counterexample for Theorem 4.5(2i)**: for `example44Setup` ($h \equiv 1$ on $[0, 1]$,
which satisfies all hypotheses of Theorem 4.5(2) with $C_q = 0$ and $\alpha_k = 0$ for every
$\sigma \in (0, 1)$), whenever $0 < \beta$, $0 < \sigma$, and $\beta + \sigma \le 1$,
${}_0\mathfrak{I}^\beta h(t) = t^\beta / \Gamma(\beta + 1)$ is **not** $(\beta + \sigma)$-Hölder on
$[0, 1]$ because $t^{-\sigma} \to +\infty$ as $t \to 0^+$. -/
theorem theorem_4_5_part2i_endpoint_counterexample {β : ℝ} {σ : ℝ≥0}
    (hβ0 : 0 < β) (hσ0 : 0 < σ) :
    (∀ k : Fin 2, HolderOnWith 0 σ (example44Setup.q k) example44Setup.domain) ∧
    (∀ k : Fin 2, |example44Setup.α k| / example44Setup.a k ^ (σ : ℝ) < 1) ∧
    ¬ ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (β + (σ : ℝ)))
        (rlIntegral β (example44Setup.x 0) example44Setup.h) example44Setup.domain := by
  have hσ0_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ0
  refine ⟨fun k x _ y _ ↦ by simp [example44Setup_q], fun k ↦ ?_, ?_⟩
  · have ha : 0 < example44Setup.a k ^ (σ : ℝ) := Real.rpow_pos_of_pos (example44Setup.a_pos k) _
    rw [example44Setup_α_zero k, abs_zero, zero_div]; exact zero_lt_one
  · rintro ⟨K, hK⟩
    have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
    let M : ℝ := (K : ℝ) * Real.Gamma (β + 1) + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    let t : ℝ := min (1 / 2) ((M ^ (-(1 / (σ : ℝ)))) / 2)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_mem : t ∈ example44Setup.domain := by
      rw [example44Setup_domain]
      exact ⟨ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩
    have h0_mem : (0 : ℝ) ∈ example44Setup.domain := by
      rw [example44Setup_domain]; exact ⟨le_rfl, zero_le_one⟩
    have hdist := hK.dist_le ht_mem h0_mem
    have hx0 : example44Setup.x 0 = 0 := rfl
    rw [hx0, (example_4_4.1 hβ0 ⟨ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩),
      rlIntegral_same, dist_zero_right, Real.dist_eq, sub_zero, abs_of_pos ht_pos,
      Real.coe_toNNReal _ (add_pos hβ0 hσ0_r).le] at hdist
    have hnorm_eq : ‖(WithLp.toLp 2 ![t ^ β / Real.Gamma (β + 1)] : EuclideanSpace ℝ (Fin 1))‖ =
        t ^ β / Real.Gamma (β + 1) := by
      have hx_nn : 0 ≤ t ^ β / Real.Gamma (β + 1) :=
        (div_pos (Real.rpow_pos_of_pos ht_pos β) hG1).le
      rw [PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Real.norm_eq_abs]
      rw [abs_of_nonneg hx_nn, Real.sqrt_sq hx_nn]
    rw [hnorm_eq, div_le_iff₀ hG1, Real.rpow_add ht_pos] at hdist
    have cancel_tβ : 1 ≤ ((K : ℝ) * Real.Gamma (β + 1)) * t ^ (σ : ℝ) := by
      have hpos_tβ : 0 < t ^ β := Real.rpow_pos_of_pos ht_pos β
      nlinarith [show (K : ℝ) * (t ^ β * t ^ (σ : ℝ)) * Real.Gamma (β + 1) =
        t ^ β * (((K : ℝ) * Real.Gamma (β + 1)) * t ^ (σ : ℝ)) by ring]
    have ht_le : t ≤ M ^ (-(1 / (σ : ℝ))) := by
      have : 0 < M ^ (-(1 / (σ : ℝ))) := Real.rpow_pos_of_pos hM_pos _
      exact (min_le_right _ _).trans (by linarith)
    have htσ_le : t ^ (σ : ℝ) ≤ M⁻¹ := by
      calc t ^ (σ : ℝ) ≤ (M ^ (-(1 / (σ : ℝ)))) ^ (σ : ℝ) :=
            Real.rpow_le_rpow ht_pos.le ht_le hσ0_r.le
        _ = M ^ (-1 : ℝ) := by
            rw [← Real.rpow_mul hM_pos.le,
              show -(1 / (σ : ℝ)) * (σ : ℝ) = -1 by field_simp [hσ0_r.ne']]
        _ = M⁻¹ := Real.rpow_neg_one M
    have hlt_one : ((K : ℝ) * Real.Gamma (β + 1)) * t ^ (σ : ℝ) < 1 := by
      calc ((K : ℝ) * Real.Gamma (β + 1)) * t ^ (σ : ℝ)
          ≤ ((K : ℝ) * Real.Gamma (β + 1)) * M⁻¹ :=
            mul_le_mul_of_nonneg_left htσ_le (by positivity)
        _ < M * M⁻¹ := by
            refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hM_pos)
            dsimp [M]; linarith
        _ = 1 := mul_inv_cancel₀ hM_pos.ne'
    linarith

end Papers.arxiv_2205_00892
