module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Mujahid Abbas, Sergei
   Silvestrov, "Perov type T-contractive Mappings on Cone b-Metric Spaces with Generalized
   c-Distance", arXiv:2208.12575 (v1), https://arxiv.org/abs/2208.12575. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.ConeBMetric
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.GeneralizedCDistance
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.SequentialMaps
public import Papers.arxiv_2208_12575.ContractionDefs

/-!
# Perov $THR_2$ and $HR_2$ Fixed-Point Theorems and Planar Unit-Interval Benchmark

This module formalizes the repaired fixed-point theorems for Perov $THR_2$-contractive and
$HR_2$-contractive mappings on complete cone $b$-metric spaces equipped with generalized
$c$-distances over solid cones (without assuming cone normality), together with the planar
$\ell^\infty(\mathrm{Fin}\ 2)$ unit-interval benchmark, following Nazir, Abbas, and Silvestrov
(`arXiv:2208.12575v1`):

1. **Perov $THR_2$ fixed-point theorems**:
   - `existsUnique_fixedPt_perovTHR2`: existence and uniqueness of a fixed point $u^{\ast}$,
     convergence of all Picard orbits $f^n(x_0) \to u^{\ast}$, and $q(T u^{\ast}, T u^{\ast}) = 0$
     when $T$ is injective, cone-sequentially continuous, and cone-subsequentially convergent,
     and $q$ is sequentially continuous.
   - `existsUnique_fixedPt_perovTHR2_of_seqConvergent`: specialization assuming cone sequential
     convergence of $T$.
   - `existsUnique_fixedPt_perovTHR2_of_comp_seqContinuous`: alternative regularity variant
     replacing sequential continuity of $q$ with cone sequential continuity of $T \circ f$.
2. **Perov $HR_2$ fixed-point corollaries ($T = \mathrm{id}$)**:
   - `existsUnique_fixedPt_perovHR2` and `existsUnique_fixedPt_perovHR2_of_seqContinuous`.
3. **Planar $\ell^\infty(\mathrm{Fin}\ 2)$ unit-interval benchmark**:
   - Operators `example2_8_A₁`, `example2_8_A₂`, `example2_8_A₃` and discontinuous self-map
     `example2_8_map` on $[0, 1]$.
   - Exact operator norms `example2_8_norms` ($\|A_1\| = 11/30$, $\|A_2\| = 1/7$, $\|A_3\| = 2/9$,
     $\|A_1\| + \|A_2\| + \|A_3\| < 1$) and spectral-radius bounds `example2_8_spectralRadius`
     ($r(A_3) < 1$ and $r(2 (I - A_3)^{-1} (A_1 + A_2)) < 1$, even though
     $2(\|A_1\| + \|A_2\| + \|A_3\|) > 1$).
   - Contraction and fixed-point theorems `example2_8_perovHR2`, `example2_8_fixedPoint`, and
     `example2_8_perovTHR2` for every $\alpha \ge 1$ and $\lambda \in (0, 1]$.

## Main declarations

- `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovTHR2`,
  `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovTHR2_of_seqConvergent`,
  `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovTHR2_of_comp_seqContinuous`.
- `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovHR2`,
  `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovHR2_of_seqContinuous`.
- `Papers.arxiv_2208_12575.example2_8_A₁`,
  `Papers.arxiv_2208_12575.example2_8_A₂`,
  `Papers.arxiv_2208_12575.example2_8_A₃`,
  `Papers.arxiv_2208_12575.example2_8_map`,
  `Papers.arxiv_2208_12575.example2_8_norms`,
  `Papers.arxiv_2208_12575.example2_8_spectralRadius`,
  `Papers.arxiv_2208_12575.example2_8_perovHR2`,
  `Papers.arxiv_2208_12575.example2_8_fixedPoint`,
  `Papers.arxiv_2208_12575.example2_8_perovTHR2`,
  `Papers.arxiv_2208_12575.example2_8_thr2_fixedPoint`.

## Source correspondence

- `main.tex` (`arXiv:2208.12575v1`), Section 3:
  - Theorem 3.6 (`\label{t2.6}`, fixed-point theorem for Perov $THR_2$-contractions):
    `existsUnique_fixedPt_perovTHR2`, `existsUnique_fixedPt_perovTHR2_of_seqConvergent`,
    `existsUnique_fixedPt_perovTHR2_of_comp_seqContinuous`.
  - Corollary 3.7 (`\label{c2.7}`, fixed-point corollary for Perov $HR_2$-contractions):
    `existsUnique_fixedPt_perovHR2`, `existsUnique_fixedPt_perovHR2_of_seqContinuous`.
  - Example 3.8 (`\label{ex2.8}`, planar $\ell^\infty(\mathrm{Fin}\ 2)$ unit-interval contraction
    example): `example2_8_A₁`, `example2_8_A₂`, `example2_8_A₃`, `example2_8_map`,
    `example2_8_norms`, `example2_8_spectralRadius`, `example2_8_perovHR2`,
    `example2_8_fixedPoint`, `example2_8_perovTHR2`, `example2_8_thr2_fixedPoint`.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2208_12575

/-! ### Fixed-Point Theorems for Perov $THR_2$-Contractions -/

section PerovTHR2FixedPoint

private lemma convergesTo_const_bMetric {X E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {P : Set E} {b : ℝ} {d : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (z : X) :
    ConeMetric.ConvergesTo P d (fun _ ↦ z) z :=
  fun _ hc ↦ ⟨0, fun _ _ ↦ by simpa only [hd.self z] using hc⟩

private lemma convergesTo_shift_nat {X E : Type*} [TopologicalSpace E] [AddCommGroup E]
    {P : Set E} {d : X → X → E} {u : ℕ → X} {x : X}
    (hu : ConeMetric.ConvergesTo P d u x) (k : ℕ) :
    ConeMetric.ConvergesTo P d (fun n ↦ u (n + k)) x := by
  intro c hc
  obtain ⟨N, hN⟩ := hu c hc
  exact ⟨N, fun n hn ↦ hN (n + k) (by omega)⟩

private lemma convergesTo_of_image_subseq {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {b : ℝ} {d : X → X → E} (hd : ConeMetric.IsConeBMetric P b d)
    {T : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    {y : ℕ → X} {uStar : X}
    (hyT : ConeMetric.ConvergesTo P d (fun n ↦ T (y n)) (T uStar)) :
    ConeMetric.ConvergesTo P d y uStar := by
  by_contra hnot
  rw [ConeMetric.convergesTo_iff] at hnot
  push Not at hnot
  obtain ⟨c₀, hc₀, hbad⟩ := hnot
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hbad 0)) fun _ prev ↦ Classical.choose (hbad prev)
  have hφ_step : ∀ m : ℕ, φ m < φ (m + 1) :=
    fun m ↦ (Classical.choose_spec (hbad (φ m))).1
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ hφ_step
  have hφ_bad : ∀ m : ℕ, ¬ ConeMetric.coneLl P (d (y (φ m)) uStar) c₀ := by
    intro m
    induction m with
    | zero => exact (Classical.choose_spec (hbad 0)).2
    | succ m _ => exact (Classical.choose_spec (hbad (φ m))).2
  let z : ℕ → X := fun m ↦ y (φ m)
  have hzT : ConeMetric.ConvergesTo P d (fun m ↦ T (z m)) (T uStar) :=
    hyT.comp_strictMono hφ
  obtain ⟨zStar, ψ, hψ, hz_sub⟩ := hT_seq z ⟨T uStar, hzT⟩
  have hTz_sub1 : ConeMetric.ConvergesTo P d (fun j ↦ T (z (ψ j))) (T zStar) :=
    hT_cont (fun j ↦ z (ψ j)) zStar hz_sub
  have hTz_sub2 : ConeMetric.ConvergesTo P d (fun j ↦ T (z (ψ j))) (T uStar) :=
    hzT.comp_strictMono hψ
  have hzStar_eq : zStar = uStar :=
    hT_inj (hd.convergesTo_unique hP hsolid hTz_sub1 hTz_sub2)
  have hy_sub : ConeMetric.ConvergesTo P d (fun j ↦ y (φ (ψ j))) uStar := by
    simpa only [z, hzStar_eq] using hz_sub
  obtain ⟨j₀, hj₀⟩ := hy_sub c₀ hc₀
  exact hφ_bad (ψ (j₀ + 1)) (hj₀ (j₀ + 1) (Nat.lt_succ_self j₀))

private lemma thr2_operator_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Set E} (hP : ConeMetric.IsCone P) {b : ℝ} (hb : 1 ≤ b)
    {A₁ A₂ A₃ : E →L[ℝ] E}
    (hA₁P : ∀ x ∈ P, A₁ x ∈ P) (hA₂P : ∀ x ∈ P, A₂ x ∈ P) (hA₃P : ∀ x ∈ P, A₃ x ∈ P)
    (hr_A₃ : gelfandRadius A₃ < 1)
    (hr_C : gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1) :
    let S₃ : E →L[ℝ] E := ∑' k : ℕ, A₃ ^ k
    let C : E →L[ℝ] E := S₃ * (A₁ + A₂)
    (∀ u ∈ P, C u ∈ P) ∧
    gelfandRadius (b • C) < 1 ∧
    gelfandRadius C < 1 ∧
    (∀ u ∈ P, ConeMetric.coneLe P (A₁ u) (C u)) ∧
    (∀ u ∈ P, ConeMetric.coneLe P (b • A₁ u) ((b • C) u)) := by
  intro S₃ C
  have hS₃_eq : Ring.inverse (1 - A₃) = S₃ := ConeMetric.one_sub_inv_eq_tsum hr_A₃
  have hA₁₂P : ∀ u ∈ P, (A₁ + A₂) u ∈ P :=
    fun u hu ↦ hP.add_mem (hA₁P u hu) (hA₂P u hu)
  have hS₃P : ∀ u ∈ P, S₃ u ∈ P :=
    fun u hu ↦ ConeMetric.tsum_pow_apply_mem_cone hP hA₃P hr_A₃ hu
  have hCP : ∀ u ∈ P, C u ∈ P :=
    fun u hu ↦ hS₃P ((A₁ + A₂) u) (hA₁₂P u hu)
  have hr_bC : gelfandRadius (b • C) < 1 := by
    simpa only [C, ← hS₃_eq] using hr_C
  have hr_C' : gelfandRadius C < 1 :=
    ConeMetric.gelfandRadius_lt_one_of_smul_lt_one hb hr_bC
  have hA₁_le_C : ∀ u ∈ P, ConeMetric.coneLe P (A₁ u) (C u) := by
    intro u hu
    have h1 : ConeMetric.coneLe P (A₁ u) ((A₁ + A₂) u) := by
      rw [ConeMetric.coneLe_iff]
      simpa [add_sub_cancel_left] using hA₂P u hu
    have h2 : ConeMetric.coneLe P ((A₁ + A₂) u) (C u) := by
      change ConeMetric.coneLe P ((A₁ + A₂) u) (S₃ ((A₁ + A₂) u))
      simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, one_apply_eq_self] using
        ConeMetric.geom_sum_coneLe_tsum_pow hP hA₃P hr_A₃ (hA₁₂P u hu) 1
    exact hP.coneLe_trans h1 h2
  have hbA₁_le_bC : ∀ u ∈ P, ConeMetric.coneLe P (b • A₁ u) ((b • C) u) := by
    intro u hu
    simpa only [smul_apply] using hP.coneLe_smul (zero_le_one.trans hb) (hA₁_le_C u hu)
  exact ⟨hCP, hr_bC, hr_C', hA₁_le_C, hbA₁_le_bC⟩

private lemma thr2_picard_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {T f : X → X}
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    {A₁ A₂ A₃ : E →L[ℝ] E}
    (hA₁P : ∀ x ∈ P, A₁ x ∈ P) (hA₂P : ∀ x ∈ P, A₂ x ∈ P) (hA₃P : ∀ x ∈ P, A₃ x ∈ P)
    (hr_A₃ : gelfandRadius A₃ < 1)
    (hr_C : gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
        (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂)))))
    (x₀ : X) :
    let C : E →L[ℝ] E := (∑' k : ℕ, A₃ ^ k) * (A₁ + A₂)
    let w₀ : E := q (T x₀) (T (f x₀))
    let u₀ : E := (∑' j : ℕ, (b • C) ^ j) w₀
    ∃ (xStar : X) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ConeMetric.ConvergesTo P d (fun k ↦ (f^[φ k]) x₀) xStar ∧
      ConeMetric.ConvergesTo P d (fun n ↦ T ((f^[n]) x₀)) (T xStar) ∧
      (∀ n : ℕ, ConeMetric.coneLe P (q (T ((f^[n]) x₀)) (T ((f^[n + 1]) x₀))) ((C ^ n) w₀)) ∧
      (∀ n : ℕ, ConeMetric.coneLe P (q (T ((f^[n]) x₀)) (T xStar)) (b ^ 2 • (C ^ n) u₀)) := by
  intro C w₀ u₀
  obtain ⟨hCP, hr_bC, hr_C', _, _⟩ :=
    thr2_operator_props hP hd.one_le hA₁P hA₂P hA₃P hr_A₃ hr_C
  let x : ℕ → X := fun n ↦ (f^[n]) x₀
  have hw₀P : w₀ ∈ P := hq.mem_cone (T x₀) (T (f x₀))
  have hbCP : ∀ u ∈ P, (b • C) u ∈ P := fun u hu ↦ hP.smul_mem hd.b_nonneg (hCP u hu)
  have hu₀P : u₀ ∈ P := ConeMetric.tsum_pow_apply_mem_cone hP hbCP hr_bC hw₀P
  have hstep : ∀ n : ℕ,
      ConeMetric.coneLe P (q (T (x n)) (T (x (n + 1)))) ((C ^ n) w₀) := by
    intro n
    induction n with
    | zero =>
      simpa only [x, w₀, zero_add, Function.iterate_zero, id_eq, Function.iterate_one,
        pow_zero, one_apply_eq_self] using hP.coneLe_refl w₀
    | succ n ih =>
      have hn := hcontr (x n) (x (n + 1))
      have hx1 : f (x n) = x (n + 1) := (Function.iterate_succ_apply' f n x₀).symm
      have hx2 : f (x (n + 1)) = x (n + 2) := (Function.iterate_succ_apply' f (n + 1) x₀).symm
      rw [hx1, hx2] at hn
      have hadd : ConeMetric.coneLe P (q (T (x (n + 1))) (T (x (n + 2))))
          ((A₁ + A₂) (q (T (x n)) (T (x (n + 1)))) + A₃ (q (T (x (n + 1))) (T (x (n + 2))))) := by
        simpa only [add_apply, add_assoc] using hn
      have hle := ConeMetric.coneLe_tsum_pow_apply_of_coneLe_add hP hA₃P hr_A₃
        (hq.mem_cone (T (x (n + 1))) (T (x (n + 2)))) hadd
      have hmono : ConeMetric.coneLe P (C (q (T (x n)) (T (x (n + 1))))) (C ((C ^ n) w₀)) :=
        ConeMetric.coneLe_apply_of_mapsTo hCP ih
      have hpow : C ((C ^ n) w₀) = (C ^ (n + 1)) w₀ := by
        rw [pow_succ']
        rfl
      exact hP.coneLe_trans hle (hpow ▸ hmono)
  have hrange : ∀ r n : ℕ,
      ConeMetric.coneLe P (q (T (x n)) (T (x (n + r + 1))))
        (∑ j ∈ Finset.range (r + 1), b ^ (j + 1) • (C ^ (n + j)) w₀) := by
    intro r
    induction r with
    | zero =>
      intro n
      have hle1 := hstep n
      have hCnP : (C ^ n) w₀ ∈ P := ConeMetric.pow_apply_mem_of_mapsTo hCP hw₀P n
      have hle2 : ConeMetric.coneLe P ((C ^ n) w₀) (b • (C ^ n) w₀) := by
        rw [ConeMetric.coneLe_iff, show b • (C ^ n) w₀ - (C ^ n) w₀ = (b - 1) • (C ^ n) w₀ by
          rw [sub_smul, one_smul]]
        exact hP.smul_mem (sub_nonneg.mpr hd.one_le) hCnP
      simpa only [Finset.range_one, Finset.sum_singleton, zero_add, add_zero, pow_one] using
        hP.coneLe_trans hle1 hle2
    | succ r ih =>
      intro n
      have htri := hq.triangle (T (x n)) (T (x (n + 1))) (T (x (n + (r + 1) + 1)))
      have h1 := hstep n
      have h2 : ConeMetric.coneLe P (q (T (x (n + 1))) (T (x (n + (r + 1) + 1))))
          (∑ j ∈ Finset.range (r + 1), b ^ (j + 1) • (C ^ (n + 1 + j)) w₀) := by
        rw [show n + (r + 1) + 1 = n + 1 + r + 1 by omega]
        exact ih (n + 1)
      have hsum_le : ConeMetric.coneLe P
          (b • (q (T (x n)) (T (x (n + 1))) + q (T (x (n + 1))) (T (x (n + (r + 1) + 1)))))
          (b • ((C ^ n) w₀ +
            ∑ j ∈ Finset.range (r + 1), b ^ (j + 1) • (C ^ (n + 1 + j)) w₀)) :=
        hP.coneLe_smul hd.b_nonneg (hP.coneLe_add_add h1 h2)
      have hsum_eq :
          b • ((C ^ n) w₀ + ∑ j ∈ Finset.range (r + 1), b ^ (j + 1) • (C ^ (n + 1 + j)) w₀) =
            ∑ j ∈ Finset.range (r + 2), b ^ (j + 1) • (C ^ (n + j)) w₀ := by
        rw [smul_add, Finset.smul_sum, Finset.sum_range_succ' _ (r + 1), add_comm]
        simp only [zero_add, pow_one]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, ← pow_succ', show n + (j + 1) = n + 1 + j by omega]
      exact hP.coneLe_trans htri (hsum_eq ▸ hsum_le)
  have hnm_bound : ∀ n m : ℕ, n < m →
      ConeMetric.coneLe P (q (T (x n)) (T (x m))) (b • (C ^ n) u₀) := by
    intro n m hnm
    let r : ℕ := m - n - 1
    have hm_eq : m = n + r + 1 := by omega
    rw [hm_eq]
    have hr := hrange r n
    have hsum_rewrite :
        ∑ j ∈ Finset.range (r + 1), b ^ (j + 1) • (C ^ (n + j)) w₀ =
          b • (C ^ n) (∑ j ∈ Finset.range (r + 1), ((b • C) ^ j) w₀) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_pow, smul_apply, map_smul, smul_smul, pow_succ, mul_comm (b ^ j) b, pow_add C n j]
      rfl
    have hgeom : ConeMetric.coneLe P (∑ j ∈ Finset.range (r + 1), ((b • C) ^ j) w₀) u₀ :=
      ConeMetric.geom_sum_coneLe_tsum_pow hP hbCP hr_bC hw₀P (r + 1)
    have hCn_u₀ : ConeMetric.coneLe P
        (b • (C ^ n) (∑ j ∈ Finset.range (r + 1), ((b • C) ^ j) w₀)) (b • (C ^ n) u₀) :=
      hP.coneLe_smul hd.b_nonneg
        (ConeMetric.coneLe_pow_apply_of_mapsTo hCP hgeom n)
    exact hP.coneLe_trans hr (hsum_rewrite ▸ hCn_u₀)
  have hlim_bu : Tendsto (fun n : ℕ ↦ b • (C ^ n) u₀) atTop (𝓝 0) := by
    simpa only [smul_zero] using
      (tendsto_const_nhds (x := b)).smul
        (ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one hr_C' u₀)
  have hcauchy_T : ConeMetric.IsCauchySeq P d (fun n ↦ T (x n)) :=
    hq.isCauchySeq_of_tendsto_zero hP hd.one_le hlim_bu hnm_bound
  obtain ⟨v, hv⟩ := hd_comp (fun n ↦ T (x n)) hcauchy_T
  obtain ⟨xStar, φ, hφ, hx_sub⟩ := hT_seq x ⟨v, hv⟩
  have hTx_sub1 : ConeMetric.ConvergesTo P d (fun k ↦ T (x (φ k))) (T xStar) :=
    hT_cont (fun k ↦ x (φ k)) xStar hx_sub
  have hTx_sub2 : ConeMetric.ConvergesTo P d (fun k ↦ T (x (φ k))) v :=
    hv.comp_strictMono hφ
  have hv_eq : T xStar = v := hd.convergesTo_unique hP hsolid hTx_sub1 hTx_sub2
  have hTx_conv : ConeMetric.ConvergesTo P d (fun n ↦ T ((f^[n]) x₀)) (T xStar) :=
    hv_eq ▸ hv
  have hq_xStar : ∀ n : ℕ, ConeMetric.coneLe P (q (T ((f^[n]) x₀)) (T xStar))
      (b ^ 2 • (C ^ n) u₀) := by
    intro n
    have hshift : ConeMetric.ConvergesTo P d (fun m ↦ T (x (m + (n + 1)))) (T xStar) :=
      convergesTo_shift_nat hTx_conv (n + 1)
    have hle_m : ∀ m : ℕ, ConeMetric.coneLe P (q (T (x n)) (T (x (m + (n + 1)))))
        (b • (C ^ n) u₀) :=
      fun m ↦ hnm_bound n (m + (n + 1)) (by omega)
    have hbuP : b • (C ^ n) u₀ ∈ P :=
      hP.smul_mem hd.b_nonneg (ConeMetric.pow_apply_mem_of_mapsTo hCP hu₀P n)
    have hlim := hq.lim_le hbuP hshift hle_m
    simpa only [smul_smul, ← sq] using hlim
  exact ⟨xStar, φ, hφ, hx_sub, hTx_conv, hstep, hq_xStar⟩

private lemma thr2_fixedPt_self_zero_and_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} {b : ℝ} {d q : X → X → E} (hd : ConeMetric.IsConeBMetric P b d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {T f : X → X} (hT_inj : Function.Injective T)
    {A₁ A₂ A₃ : E →L[ℝ] E}
    (hA₁P : ∀ x ∈ P, A₁ x ∈ P) (hA₂P : ∀ x ∈ P, A₂ x ∈ P) (hA₃P : ∀ x ∈ P, A₃ x ∈ P)
    (hr_A₃ : gelfandRadius A₃ < 1)
    (hr_C : gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
        (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂))))) :
    (∀ y : X, f y = y → q (T y) (T y) = 0) ∧
    (∀ y₁ y₂ : X, f y₁ = y₁ → f y₂ = y₂ → y₁ = y₂) := by
  obtain ⟨hCP, _, hr_C', hA₁_le_C, _⟩ :=
    thr2_operator_props hP hd.one_le hA₁P hA₂P hA₃P hr_A₃ hr_C
  have hself : ∀ y : X, f y = y → q (T y) (T y) = 0 := by
    intro y hy
    have h0 := hcontr y y
    rw [hy] at h0
    have hadd : ConeMetric.coneLe P (q (T y) (T y))
        ((A₁ + A₂) (q (T y) (T y)) + A₃ (q (T y) (T y))) := by
      simpa only [add_apply, add_assoc] using h0
    have hle := ConeMetric.coneLe_tsum_pow_apply_of_coneLe_add hP hA₃P hr_A₃
      (hq.mem_cone (T y) (T y)) hadd
    exact ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hCP hr_C'
      (hq.mem_cone (T y) (T y)) hle
  refine ⟨hself, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  have h0 := hcontr y₁ y₂
  rw [hy₁, hy₂, hself y₁ hy₁, hself y₂ hy₂, map_zero, map_zero, add_zero, add_zero] at h0
  have hleC := hP.coneLe_trans h0 (hA₁_le_C (q (T y₁) (T y₂)) (hq.mem_cone (T y₁) (T y₂)))
  have hq12 : q (T y₁) (T y₂) = 0 :=
    ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hCP hr_C'
      (hq.mem_cone (T y₁) (T y₂)) hleC
  have hTy : T y₂ = T y₁ :=
    hq.eq_of_eq_zero hP hsolid hd.coneLe_zero (fun _ _ ↦ hd.eq_zero_iff.mp)
      hq12 (hself y₁ hy₁)
  exact (hT_inj hTy).symm

private lemma thr2_fixedPt_of_hq_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    (hq_cont : ∀ u v : ℕ → X, ∀ x y : X,
      ConeMetric.ConvergesTo P d u x → ConeMetric.ConvergesTo P d v y →
        Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (q x y)))
    {T f : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    {A₁ A₂ A₃ : E →L[ℝ] E}
    (hA₁P : ∀ x ∈ P, A₁ x ∈ P) (hA₂P : ∀ x ∈ P, A₂ x ∈ P) (hA₃P : ∀ x ∈ P, A₃ x ∈ P)
    (hr_A₃ : gelfandRadius A₃ < 1)
    (hr_C : gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
        (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂)))))
    (x₀ : X) :
    ∃ xStar : X,
      f xStar = xStar ∧ ConeMetric.ConvergesTo P d (fun n ↦ T ((f^[n]) x₀)) (T xStar) := by
  let C : E →L[ℝ] E := (∑' k : ℕ, A₃ ^ k) * (A₁ + A₂)
  let w₀ : E := q (T x₀) (T (f x₀))
  let u₀ : E := (∑' j : ℕ, (b • C) ^ j) w₀
  obtain ⟨hCP, hr_bC, hr_C', _, hbA₁_le_bC⟩ :=
    thr2_operator_props hP hd.one_le hA₁P hA₂P hA₃P hr_A₃ hr_C
  have hbCP : ∀ u ∈ P, (b • C) u ∈ P :=
    fun u hu ↦ hP.smul_mem hd.b_nonneg (hCP u hu)
  obtain ⟨xStar, _, _, _, hTx_conv, hstep, hq_xStar⟩ :=
    thr2_picard_orbit hP hsolid hd hd_comp hq hT_cont hT_seq
      hA₁P hA₂P hA₃P hr_A₃ hr_C hcontr x₀
  let x : ℕ → X := fun n ↦ (f^[n]) x₀
  have hTx_conv' : ConeMetric.ConvergesTo P d (fun n ↦ T (x n)) (T xStar) := hTx_conv
  have hTx_shift : ConeMetric.ConvergesTo P d (fun n ↦ T (x (n + 1))) (T xStar) :=
    convergesTo_shift_nat hTx_conv' 1
  have hlim_u₀ : Tendsto (fun n : ℕ ↦ (C ^ n) u₀) atTop (𝓝 0) :=
    ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one hr_C' u₀
  have hlim_w₀ : Tendsto (fun n : ℕ ↦ (C ^ n) w₀) atTop (𝓝 0) :=
    ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one hr_C' w₀
  have hq_xfx : q (T xStar) (T (f xStar)) = 0 := by
    have hbound : ∀ n : ℕ,
        ConeMetric.coneLe P (q (T (x (n + 1))) (T (f xStar)))
          (b ^ 2 • A₁ ((C ^ n) u₀) + A₂ ((C ^ n) w₀) + A₃ (q (T xStar) (T (f xStar)))) := by
      intro n
      have hn := hcontr (x n) xStar
      have hx1 : f (x n) = x (n + 1) := (Function.iterate_succ_apply' f n x₀).symm
      rw [hx1] at hn
      have h1 : ConeMetric.coneLe P (A₁ (q (T (x n)) (T xStar))) (b ^ 2 • A₁ ((C ^ n) u₀)) := by
        have h1' : ConeMetric.coneLe P (q (T (x n)) (T xStar)) (b ^ 2 • (C ^ n) u₀) := hq_xStar n
        exact (map_smul A₁ (b ^ 2) ((C ^ n) u₀)) ▸ ConeMetric.coneLe_apply_of_mapsTo hA₁P h1'
      have h2 : ConeMetric.coneLe P (A₂ (q (T (x n)) (T (x (n + 1))))) (A₂ ((C ^ n) w₀)) :=
        ConeMetric.coneLe_apply_of_mapsTo hA₂P (hstep n)
      have h3 := hP.coneLe_refl (A₃ (q (T xStar) (T (f xStar))))
      exact hP.coneLe_trans hn (hP.coneLe_add_add (hP.coneLe_add_add h1 h2) h3)
    have hlhs : Tendsto (fun n : ℕ ↦ q (T (x (n + 1))) (T (f xStar))) atTop
        (𝓝 (q (T xStar) (T (f xStar)))) :=
      hq_cont (fun n ↦ T (x (n + 1))) (fun _ ↦ T (f xStar)) (T xStar) (T (f xStar))
        hTx_shift (convergesTo_const_bMetric hd (T (f xStar)))
    have hrhs1 : Tendsto (fun n : ℕ ↦ b ^ 2 • A₁ ((C ^ n) u₀)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, smul_zero] using
        (tendsto_const_nhds (x := b ^ 2)).smul ((A₁.continuous.tendsto 0).comp hlim_u₀)
    have hrhs2 : Tendsto (fun n : ℕ ↦ A₂ ((C ^ n) w₀)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (A₂.continuous.tendsto 0).comp hlim_w₀
    have hrhs : Tendsto
        (fun n : ℕ ↦ b ^ 2 • A₁ ((C ^ n) u₀) + A₂ ((C ^ n) w₀) + A₃ (q (T xStar) (T (f xStar))))
        atTop (𝓝 (A₃ (q (T xStar) (T (f xStar))))) := by
      simpa only [zero_add] using (hrhs1.add hrhs2).add tendsto_const_nhds
    have hmem : A₃ (q (T xStar) (T (f xStar))) - q (T xStar) (T (f xStar)) ∈ P :=
      hP.isClosed.mem_of_tendsto (hrhs.sub hlhs) (Eventually.of_forall hbound)
    exact ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hA₃P hr_A₃
      (hq.mem_cone (T xStar) (T (f xStar))) (ConeMetric.coneLe_iff.mpr hmem)
  have hq_fxx : ConeMetric.coneLe P (q (T (f xStar)) (T xStar)) (A₁ (q (T xStar) (T xStar))) := by
    have hbound : ∀ n : ℕ,
        ConeMetric.coneLe P (q (T (f xStar)) (T (x (n + 1))))
          (A₁ (q (T xStar) (T (x n))) + A₃ ((C ^ n) w₀)) := by
      intro n
      have hn := hcontr xStar (x n)
      have hx1 : f (x n) = x (n + 1) := (Function.iterate_succ_apply' f n x₀).symm
      rw [hx1, hq_xfx, map_zero, add_zero] at hn
      have h1 := hP.coneLe_refl (A₁ (q (T xStar) (T (x n))))
      have h3 : ConeMetric.coneLe P (A₃ (q (T (x n)) (T (x (n + 1))))) (A₃ ((C ^ n) w₀)) :=
        ConeMetric.coneLe_apply_of_mapsTo hA₃P (hstep n)
      exact hP.coneLe_trans hn (hP.coneLe_add_add h1 h3)
    have hlhs : Tendsto (fun n : ℕ ↦ q (T (f xStar)) (T (x (n + 1)))) atTop
        (𝓝 (q (T (f xStar)) (T xStar))) :=
      hq_cont (fun _ ↦ T (f xStar)) (fun n ↦ T (x (n + 1))) (T (f xStar)) (T xStar)
        (convergesTo_const_bMetric hd (T (f xStar))) hTx_shift
    have hq_xx : Tendsto (fun n : ℕ ↦ q (T xStar) (T (x n))) atTop
        (𝓝 (q (T xStar) (T xStar))) :=
      hq_cont (fun _ ↦ T xStar) (fun n ↦ T (x n)) (T xStar) (T xStar)
        (convergesTo_const_bMetric hd (T xStar)) hTx_conv'
    have hrhs1 : Tendsto (fun n : ℕ ↦ A₁ (q (T xStar) (T (x n)))) atTop
        (𝓝 (A₁ (q (T xStar) (T xStar)))) :=
      (A₁.continuous.tendsto (q (T xStar) (T xStar))).comp hq_xx
    have hrhs3 : Tendsto (fun n : ℕ ↦ A₃ ((C ^ n) w₀)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (A₃.continuous.tendsto 0).comp hlim_w₀
    have hrhs : Tendsto (fun n : ℕ ↦ A₁ (q (T xStar) (T (x n))) + A₃ ((C ^ n) w₀)) atTop
        (𝓝 (A₁ (q (T xStar) (T xStar)))) := by
      simpa only [add_zero] using hrhs1.add hrhs3
    exact ConeMetric.coneLe_iff.mpr
      (hP.isClosed.mem_of_tendsto (hrhs.sub hlhs) (Eventually.of_forall hbound))
  have hq_xx_zero : q (T xStar) (T xStar) = 0 := by
    have htri := hq.triangle (T xStar) (T (f xStar)) (T xStar)
    rw [hq_xfx, zero_add] at htri
    have hle1 : ConeMetric.coneLe P (b • q (T (f xStar)) (T xStar))
        (b • A₁ (q (T xStar) (T xStar))) :=
      hP.coneLe_smul hd.b_nonneg hq_fxx
    have hle2 := hbA₁_le_bC (q (T xStar) (T xStar)) (hq.mem_cone (T xStar) (T xStar))
    have hle := hP.coneLe_trans htri (hP.coneLe_trans hle1 hle2)
    exact ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hbCP hr_bC
      (hq.mem_cone (T xStar) (T xStar)) hle
  have hTfx_eq : T (f xStar) = T xStar :=
    hq.eq_of_eq_zero hP hsolid hd.coneLe_zero (fun _ _ ↦ hd.eq_zero_iff.mp) hq_xfx hq_xx_zero
  exact ⟨xStar, hT_inj hTfx_eq, hTx_conv⟩

/-- **Repaired Perov $THR_2$ fixed-point theorem**: let $(X, d)$ be a nonempty complete cone
$b$-metric space over a solid cone $P \subseteq E$, let $q : X \times X \to E$ be a sequentially
continuous generalized $c$-distance on $X$, and let $T : X \to X$ be injective,
cone-sequentially continuous, and cone-subsequentially convergent. If $f : X \to X$ is a Perov
$THR_2$-contraction with respect to $T$ and $q$, then $f$ admits a unique fixed point
$u^{\ast} \in X$, every Picard sequence $f^n(x_0)$ cone-converges to $u^{\ast}$, and
$q(T u^{\ast}, T u^{\ast}) = 0$. -/
theorem existsUnique_fixedPt_perovTHR2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} [Nonempty X]
    {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    (hq_cont : ∀ u v : ℕ → X, ∀ x y : X,
      ConeMetric.ConvergesTo P d u x → ConeMetric.ConvergesTo P d v y →
        Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (q x y)))
    {T f : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    (hf : IsPerovTHR2Contraction P b q T f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q (T uStar) (T uStar) = 0 := by
  obtain ⟨A₁, A₂, A₃, hA₁P, hA₂P, hA₃P, hr_A₃, hr_C, hcontr⟩ := hf
  obtain ⟨hself, huniq⟩ := thr2_fixedPt_self_zero_and_unique hP hsolid hd hq hT_inj
    hA₁P hA₂P hA₃P hr_A₃ hr_C hcontr
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨uStar, huStar_fix, _⟩ := thr2_fixedPt_of_hq_cont hP hsolid hd hd_comp hq hq_cont
    hT_inj hT_cont hT_seq hA₁P hA₂P hA₃P hr_A₃ hr_C hcontr x₀
  refine ⟨uStar, huStar_fix, fun y hy ↦ huniq y uStar hy huStar_fix, fun y₀ ↦ ?_,
    hself uStar huStar_fix⟩
  obtain ⟨yStar, hyStar_fix, hyT⟩ := thr2_fixedPt_of_hq_cont hP hsolid hd hd_comp hq hq_cont
    hT_inj hT_cont hT_seq hA₁P hA₂P hA₃P hr_A₃ hr_C hcontr y₀
  have hyStar_eq : yStar = uStar := huniq yStar uStar hyStar_fix huStar_fix
  exact convergesTo_of_image_subseq hP hsolid hd hT_inj hT_cont hT_seq (hyStar_eq ▸ hyT)

/-- Specialization of `existsUnique_fixedPt_perovTHR2` when $T$ is cone-sequentially
convergent. -/
theorem existsUnique_fixedPt_perovTHR2_of_seqConvergent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} [Nonempty X]
    {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    (hq_cont : ∀ u v : ℕ → X, ∀ x y : X,
      ConeMetric.ConvergesTo P d u x → ConeMetric.ConvergesTo P d v y →
        Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (q x y)))
    {T f : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSequentiallyConvergent P d T)
    (hf : IsPerovTHR2Contraction P b q T f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q (T uStar) (T uStar) = 0 :=
  existsUnique_fixedPt_perovTHR2 hP hsolid hd hd_comp hq hq_cont hT_inj hT_cont
    hT_seq.isConeSubsequentiallyConvergent hf

private lemma thr2_fixedPt_of_comp_seqContinuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : Set E} (hP : ConeMetric.IsCone P)
    (hsolid : (interior P).Nonempty) {X : Type*} {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {T f : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    (hTf_cont : ConeMetric.IsConeSeqContinuous P d (T ∘ f))
    {A₁ A₂ A₃ : E →L[ℝ] E}
    (hA₁P : ∀ x ∈ P, A₁ x ∈ P) (hA₂P : ∀ x ∈ P, A₂ x ∈ P) (hA₃P : ∀ x ∈ P, A₃ x ∈ P)
    (hr_A₃ : gelfandRadius A₃ < 1)
    (hr_C : gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
        (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂)))))
    (x₀ : X) :
    ∃ xStar : X,
      f xStar = xStar ∧ ConeMetric.ConvergesTo P d (fun n ↦ T ((f^[n]) x₀)) (T xStar) := by
  obtain ⟨xStar, φ, hφ, hx_sub, hTx_conv, _, _⟩ :=
    thr2_picard_orbit hP hsolid hd hd_comp hq hT_cont hT_seq
      hA₁P hA₂P hA₃P hr_A₃ hr_C hcontr x₀
  have h1 : ConeMetric.ConvergesTo P d (fun k ↦ T ((f^[φ k + 1]) x₀)) (T (f xStar)) := by
    have hcomp := hTf_cont (fun k ↦ (f^[φ k]) x₀) xStar hx_sub
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using hcomp
  have h2 : ConeMetric.ConvergesTo P d (fun k ↦ T ((f^[φ k + 1]) x₀)) (T xStar) :=
    hTx_conv.comp_strictMono (fun _ _ hab ↦ Nat.succ_lt_succ (hφ hab))
  have hTfx_eq : T (f xStar) = T xStar := hd.convergesTo_unique hP hsolid h1 h2
  exact ⟨xStar, hT_inj hTfx_eq, hTx_conv⟩

/-- Alternative regularity variant of `existsUnique_fixedPt_perovTHR2`, replacing sequential
continuity of $q$ with cone sequential continuity of $T \circ f$. -/
theorem existsUnique_fixedPt_perovTHR2_of_comp_seqContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} [Nonempty X]
    {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {T f : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    (hTf_cont : ConeMetric.IsConeSeqContinuous P d (T ∘ f))
    (hf : IsPerovTHR2Contraction P b q T f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q (T uStar) (T uStar) = 0 := by
  obtain ⟨A₁, A₂, A₃, hA₁P, hA₂P, hA₃P, hr_A₃, hr_C, hcontr⟩ := hf
  obtain ⟨hself, huniq⟩ := thr2_fixedPt_self_zero_and_unique hP hsolid hd hq hT_inj
    hA₁P hA₂P hA₃P hr_A₃ hr_C hcontr
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨uStar, huStar_fix, _⟩ := thr2_fixedPt_of_comp_seqContinuous hP hsolid hd hd_comp hq
    hT_inj hT_cont hT_seq hTf_cont hA₁P hA₂P hA₃P hr_A₃ hr_C hcontr x₀
  refine ⟨uStar, huStar_fix, fun y hy ↦ huniq y uStar hy huStar_fix, fun y₀ ↦ ?_,
    hself uStar huStar_fix⟩
  obtain ⟨yStar, hyStar_fix, hyT⟩ := thr2_fixedPt_of_comp_seqContinuous hP hsolid hd hd_comp hq
    hT_inj hT_cont hT_seq hTf_cont hA₁P hA₂P hA₃P hr_A₃ hr_C hcontr y₀
  have hyStar_eq : yStar = uStar := huniq yStar uStar hyStar_fix huStar_fix
  exact convergesTo_of_image_subseq hP hsolid hd hT_inj hT_cont hT_seq (hyStar_eq ▸ hyT)

end PerovTHR2FixedPoint

/-! ### Fixed-Point Corollaries for Perov $HR_2$-Contractions -/

section PerovHR2FixedPoint

/-- **Repaired Perov $HR_2$ fixed-point corollary**: taking $T = \mathrm{id}$ in
`existsUnique_fixedPt_perovTHR2`, any Perov $HR_2$-contraction $f : X \to X$ on a nonempty
complete cone $b$-metric space over a solid cone with sequentially continuous generalized
$c$-distance $q$ has a unique fixed point $u^{\ast}$, every Picard sequence $f^n(x_0)$
cone-converges to $u^{\ast}$, and $q(u^{\ast}, u^{\ast}) = 0$. -/
theorem existsUnique_fixedPt_perovHR2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} [Nonempty X]
    {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    (hq_cont : ∀ u v : ℕ → X, ∀ x y : X,
      ConeMetric.ConvergesTo P d u x → ConeMetric.ConvergesTo P d v y →
        Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (q x y)))
    {f : X → X} (hf : IsPerovHR2Contraction P b q f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q uStar uStar = 0 :=
  existsUnique_fixedPt_perovTHR2 hP hsolid hd hd_comp hq hq_cont Function.injective_id
    (ConeMetric.isConeSeqContinuous_id P d)
    (ConeMetric.isConeSubsequentiallyConvergent_id P d) hf

/-- Cone-sequentially continuous variant of `existsUnique_fixedPt_perovHR2` (replacing sequential
continuity of $q$ with cone sequential continuity of $f$). -/
theorem existsUnique_fixedPt_perovHR2_of_seqContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} [Nonempty X]
    {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {f : X → X}
    (hf_cont : ConeMetric.IsConeSeqContinuous P d f)
    (hf : IsPerovHR2Contraction P b q f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q uStar uStar = 0 :=
  existsUnique_fixedPt_perovTHR2_of_comp_seqContinuous hP hsolid hd hd_comp hq
    Function.injective_id (ConeMetric.isConeSeqContinuous_id P d)
    (ConeMetric.isConeSubsequentiallyConvergent_id P d) hf_cont hf

end PerovHR2FixedPoint

/-! ### Planar $\ell^\infty(\mathrm{Fin}\ 2)$ Unit-Interval Benchmark -/

section PlanarExample

/-- First planar matrix operator $A_1 = \begin{pmatrix} 1/5 & 1/6 \\ 0 & 3/13 \end{pmatrix}$
on $\ell^\infty(\mathrm{Fin}\ 2)$. -/
noncomputable def example2_8_A₁ :
    PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  ConeMetric.mat2CLM (1 / 5) (1 / 6) 0 (3 / 13)

private lemma example2_8_A₁_def :
    example2_8_A₁ = ConeMetric.mat2CLM (1 / 5) (1 / 6) 0 (3 / 13) := rfl

/-- Second planar matrix operator $A_2 = \begin{pmatrix} 1/7 & 0 \\ 0 & 1/8 \end{pmatrix}$
on $\ell^\infty(\mathrm{Fin}\ 2)$. -/
noncomputable def example2_8_A₂ :
    PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  ConeMetric.mat2CLM (1 / 7) 0 0 (1 / 8)

private lemma example2_8_A₂_def :
    example2_8_A₂ = ConeMetric.mat2CLM (1 / 7) 0 0 (1 / 8) := rfl

/-- Third planar matrix operator $A_3 = \begin{pmatrix} 1/6 & 0 \\ 0 & 2/9 \end{pmatrix}$
on $\ell^\infty(\mathrm{Fin}\ 2)$. -/
noncomputable def example2_8_A₃ :
    PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  ConeMetric.mat2CLM (1 / 6) 0 0 (2 / 9)

private lemma example2_8_A₃_def :
    example2_8_A₃ = ConeMetric.mat2CLM (1 / 6) 0 0 (2 / 9) := rfl

/-- Discontinuous self-mapping $f : [0, 1] \to [0, 1]$ defined by $f(x) = x^2 / 4$ for
$x \ne 1$ and $f(1) = 1/4$. -/
noncomputable def example2_8_map (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) = 1 then
    ⟨1 / 4, by norm_num⟩
  else
    ⟨(x : ℝ) ^ 2 / 4, ⟨by positivity, by nlinarith [x.2.1, x.2.2]⟩⟩

/-- Definitional unfolding of `example2_8_map`. -/
lemma example2_8_map_def (x : Set.Icc (0 : ℝ) 1) :
    example2_8_map x =
      if (x : ℝ) = 1 then
        ⟨1 / 4, by norm_num⟩
      else
        ⟨(x : ℝ) ^ 2 / 4, ⟨by positivity, by nlinarith [x.2.1, x.2.2]⟩⟩ := rfl

private lemma example2_8_map_coe (x : Set.Icc (0 : ℝ) 1) :
    ((example2_8_map x : Set.Icc (0 : ℝ) 1) : ℝ) = (x : ℝ) ^ 2 / 4 := by
  dsimp only [example2_8_map]
  split_ifs with hx
  · rw [hx]
    norm_num
  · rfl

private lemma mat2CLM_one :
    ConeMetric.mat2CLM 1 0 0 1 =
      (1 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := by
  ext x i
  fin_cases i <;> simp

private lemma mat2CLM_add (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) :
    ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ + ConeMetric.mat2CLM b₁₁ b₁₂ b₂₁ b₂₂ =
      ConeMetric.mat2CLM (a₁₁ + b₁₁) (a₁₂ + b₁₂) (a₂₁ + b₂₁) (a₂₂ + b₂₂) := by
  ext x i
  fin_cases i <;> simp <;> ring

private lemma mat2CLM_sub (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) :
    ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ - ConeMetric.mat2CLM b₁₁ b₁₂ b₂₁ b₂₂ =
      ConeMetric.mat2CLM (a₁₁ - b₁₁) (a₁₂ - b₁₂) (a₂₁ - b₂₁) (a₂₂ - b₂₂) := by
  ext x i
  fin_cases i <;> simp <;> ring

private lemma mat2CLM_smul (r a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    r • ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ =
      ConeMetric.mat2CLM (r * a₁₁) (r * a₁₂) (r * a₂₁) (r * a₂₂) := by
  ext x i
  fin_cases i <;> simp <;> ring

private lemma mat2CLM_mul (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) :
    ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ * ConeMetric.mat2CLM b₁₁ b₁₂ b₂₁ b₂₂ =
      ConeMetric.mat2CLM (a₁₁ * b₁₁ + a₁₂ * b₂₁) (a₁₁ * b₁₂ + a₁₂ * b₂₂)
        (a₂₁ * b₁₁ + a₂₂ * b₂₁) (a₂₁ * b₁₂ + a₂₂ * b₂₂) := by
  ext x i
  fin_cases i <;> simp <;> ring

/-- Exact $\ell^\infty \to \ell^\infty$ operator norms of `example2_8_A₁`, `example2_8_A₂`, and
`example2_8_A₃`, together with $\|A_1\| + \|A_2\| + \|A_3\| < 1$. -/
theorem example2_8_norms :
    ‖example2_8_A₁‖ = 11 / 30 ∧
    ‖example2_8_A₂‖ = 1 / 7 ∧
    ‖example2_8_A₃‖ = 2 / 9 ∧
    ‖example2_8_A₁‖ + ‖example2_8_A₂‖ + ‖example2_8_A₃‖ < 1 := by
  have h1 : ‖example2_8_A₁‖ = 11 / 30 := by
    rw [example2_8_A₁_def,
      ConeMetric.norm_mat2CLM_eq (by norm_num) (by norm_num) le_rfl (by norm_num)]
    norm_num
  have h2 : ‖example2_8_A₂‖ = 1 / 7 := by
    rw [example2_8_A₂_def, ConeMetric.norm_mat2CLM_eq (by norm_num) le_rfl le_rfl (by norm_num)]
    norm_num
  have h3 : ‖example2_8_A₃‖ = 2 / 9 := by
    rw [example2_8_A₃_def, ConeMetric.norm_mat2CLM_eq (by norm_num) le_rfl le_rfl (by norm_num)]
    norm_num
  refine ⟨h1, h2, h3, ?_⟩
  linarith

/-- Gelfand spectral radius conditions $r(A_3) < 1$ and
$r(2 (I - A_3)^{-1} (A_1 + A_2)) < 1$ for `example2_8_A₁`, `example2_8_A₂`, and `example2_8_A₃`. -/
theorem example2_8_spectralRadius :
    gelfandRadius example2_8_A₃ < 1 ∧
    gelfandRadius
      ((2 : ℝ) • (Ring.inverse (1 - example2_8_A₃) * (example2_8_A₁ + example2_8_A₂))) < 1 := by
  have hrA₃ : gelfandRadius example2_8_A₃ < 1 := by
    rw [example2_8_A₃_def]
    exact ConeMetric.gelfandRadius_upperTriMat2CLM_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hsub : 1 - example2_8_A₃ = ConeMetric.mat2CLM (5 / 6) 0 0 (7 / 9) := by
    rw [← mat2CLM_one, example2_8_A₃_def, mat2CLM_sub]
    norm_num
  have hinv_left :
      ConeMetric.mat2CLM (5 / 6) 0 0 (7 / 9) * ConeMetric.mat2CLM (6 / 5) 0 0 (9 / 7) = 1 := by
    rw [mat2CLM_mul, ← mat2CLM_one]
    norm_num
  have hinv_right :
      ConeMetric.mat2CLM (6 / 5) 0 0 (9 / 7) * ConeMetric.mat2CLM (5 / 6) 0 0 (7 / 9) = 1 := by
    rw [mat2CLM_mul, ← mat2CLM_one]
    norm_num
  let u : (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))ˣ :=
    ⟨ConeMetric.mat2CLM (5 / 6) 0 0 (7 / 9), ConeMetric.mat2CLM (6 / 5) 0 0 (9 / 7),
      hinv_left, hinv_right⟩
  have hinv : Ring.inverse (1 - example2_8_A₃) = ConeMetric.mat2CLM (6 / 5) 0 0 (9 / 7) := by
    rw [hsub]
    exact Ring.inverse_unit u
  have hC :
      (2 : ℝ) • (Ring.inverse (1 - example2_8_A₃) * (example2_8_A₁ + example2_8_A₂)) =
        ConeMetric.mat2CLM (144 / 175) (2 / 5) 0 (333 / 364) := by
    rw [hinv, example2_8_A₁_def, example2_8_A₂_def, mat2CLM_add, mat2CLM_mul, mat2CLM_smul]
    norm_num
  refine ⟨hrA₃, ?_⟩
  rw [hC]
  exact ConeMetric.gelfandRadius_upperTriMat2CLM_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma example2_8_pointwise_ineq {α : ℝ} (hα : 1 ≤ α) (x y : Set.Icc (0 : ℝ) 1) :
    ConeMetric.coneLe ConeMetric.posConePiLpTwo
      (unitIntervalCDist 1 α 2 (example2_8_map x) (example2_8_map y))
      (example2_8_A₁ (unitIntervalCDist 1 α 2 x y) +
        example2_8_A₂ (unitIntervalCDist 1 α 2 x (example2_8_map x)) +
        example2_8_A₃ (unitIntervalCDist 1 α 2 y (example2_8_map y))) := by
  rw [ConeMetric.coneLe_posConePiLpTwo_iff, Fin.forall_fin_two]
  have hα_nonneg : 0 ≤ α := zero_le_one.trans hα
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hy0 : 0 ≤ (y : ℝ) := y.2.1
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  have hy4_le_hy2 : (y : ℝ) ^ 4 ≤ (y : ℝ) ^ 2 := by
    have hy_sq : (y : ℝ) ^ 2 ≤ 1 := by nlinarith
    calc (y : ℝ) ^ 4 = (y : ℝ) ^ 2 * (y : ℝ) ^ 2 := by ring
      _ ≤ (y : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hy_sq (sq_nonneg _)
      _ = (y : ℝ) ^ 2 := mul_one _
  have hfx_sq : ((example2_8_map x : Set.Icc (0 : ℝ) 1) : ℝ) ^ 2 = (x : ℝ) ^ 4 / 16 := by
    rw [example2_8_map_coe]
    ring
  have hfy_sq : ((example2_8_map y : Set.Icc (0 : ℝ) 1) : ℝ) ^ 2 = (y : ℝ) ^ 4 / 16 := by
    rw [example2_8_map_coe]
    ring
  simp only [PiLp.add_apply, example2_8_A₁_def, example2_8_A₂_def, example2_8_A₃_def,
    ConeMetric.mat2CLM_apply_zero, ConeMetric.mat2CLM_apply_one,
    unitIntervalCDist_apply_zero, unitIntervalCDist_apply_one, Real.rpow_two,
    hfx_sq, hfy_sq]
  refine ⟨?_, ?_⟩
  · have hlead : 1 * ((y : ℝ) ^ 4 / 16) ≤ 1 / 5 * (1 * (y : ℝ) ^ 2) := by
      linarith [hy4_le_hy2, sq_nonneg (y : ℝ)]
    have hrest1 : 0 ≤ 1 / 6 * (α * 1 * (y : ℝ) ^ 2) := by positivity
    have hrest2 : 0 ≤ 1 / 7 * (1 * ((x : ℝ) ^ 4 / 16)) + 0 * (α * 1 * ((x : ℝ) ^ 4 / 16)) := by
      positivity
    have hrest3 : 0 ≤ 1 / 6 * (1 * ((y : ℝ) ^ 4 / 16)) + 0 * (α * 1 * ((y : ℝ) ^ 4 / 16)) := by
      positivity
    linarith
  · have hlead : α * 1 * ((y : ℝ) ^ 4 / 16) ≤ 3 / 13 * (α * 1 * (y : ℝ) ^ 2) := by
      nlinarith [hy4_le_hy2]
    have hrest1 : 0 ≤ (0 : ℝ) * (1 * (y : ℝ) ^ 2) := by norm_num
    have hrest2 : 0 ≤ (0 : ℝ) * (1 * ((x : ℝ) ^ 4 / 16)) +
        1 / 8 * (α * 1 * ((x : ℝ) ^ 4 / 16)) := by
      positivity
    have hrest3 : 0 ≤ (0 : ℝ) * (1 * ((y : ℝ) ^ 4 / 16)) +
        2 / 9 * (α * 1 * ((y : ℝ) ^ 4 / 16)) := by
      positivity
    linarith

/-- For every $\alpha \ge 1$, `example2_8_map` is a Perov $HR_2$-contraction on $([0, 1], q)$
with constant $b = 2$ and operators `example2_8_A₁`, `example2_8_A₂`, `example2_8_A₃`. -/
theorem example2_8_perovHR2 {α : ℝ} (hα : 1 ≤ α) :
    IsPerovHR2Contraction ConeMetric.posConePiLpTwo 2
      (unitIntervalCDist 1 α 2) example2_8_map := by
  refine ⟨example2_8_A₁, example2_8_A₂, example2_8_A₃, ?_, ?_, ?_,
    example2_8_spectralRadius.1, example2_8_spectralRadius.2, example2_8_pointwise_ineq hα⟩
  · rw [example2_8_A₁_def]
    exact ConeMetric.mat2CLM_mapsTo_posCone (by norm_num) (by norm_num) le_rfl (by norm_num)
  · rw [example2_8_A₂_def]
    exact ConeMetric.mat2CLM_mapsTo_posCone (by norm_num) le_rfl le_rfl (by norm_num)
  · rw [example2_8_A₃_def]
    exact ConeMetric.mat2CLM_mapsTo_posCone (by norm_num) le_rfl le_rfl (by norm_num)

/-- For every $\alpha \ge 1$, $u^{\ast} = 0 \in [0, 1]$ is the unique fixed point of
`example2_8_map`, every Picard orbit converges to $0$ in $([0, 1], d_{\alpha, 2})$, and
$q_{1, \alpha, 2}(0, 0) = 0$. -/
theorem example2_8_fixedPoint {α : ℝ} (hα : 1 ≤ α) :
    let uStar : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    example2_8_map uStar = uStar ∧
    (∀ y : Set.Icc (0 : ℝ) 1, example2_8_map y = y → y = uStar) ∧
    (∀ x₀ : Set.Icc (0 : ℝ) 1,
      ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo
        (unitIntervalRpowDist α 2) (fun n ↦ (example2_8_map^[n]) x₀) uStar) ∧
    unitIntervalCDist 1 α 2 uStar uStar = 0 := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hb_eq : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  have hd : ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo 2 (unitIntervalRpowDist α 2) := by
    simpa only [hb_eq] using unitIntervalRpowDist_isConeBMetric hα0 (p := 2) (by norm_num)
  have hd_comp : ConeMetric.IsComplete ConeMetric.posConePiLpTwo (unitIntervalRpowDist α 2) :=
    unitIntervalRpowDist_isComplete hα0 (by norm_num)
  have hq : ConeMetric.IsGeneralizedCDistance ConeMetric.posConePiLpTwo 2
      (unitIntervalRpowDist α 2) (unitIntervalCDist 1 α 2) := by
    simpa only [hb_eq] using
      unitIntervalCDist_isGeneralizedCDistance hα zero_lt_one hα (p := 2) (by norm_num)
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨uStar, huStar_fix, huStar_uniq, huStar_conv, huStar_self⟩ :=
    existsUnique_fixedPt_perovHR2 ConeMetric.isCone_posConePiLpTwo
      ConeMetric.interior_posConePiLpTwo_nonempty hd hd_comp hq
      (fun _ _ _ _ hu hv ↦ unitIntervalCDist_seqContinuous hα0 (by norm_num) hu hv)
      (example2_8_perovHR2 hα)
  have hzero_fix : example2_8_map ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by
    ext
    rw [example2_8_map_coe]
    norm_num
  have huStar_eq : uStar = ⟨0, by norm_num⟩ := (huStar_uniq ⟨0, by norm_num⟩ hzero_fix).symm
  subst huStar_eq
  exact ⟨hzero_fix, huStar_uniq, huStar_conv, huStar_self⟩

/-- For every $\alpha \ge 1$ and $\lambda \in (0, 1]$, the scaling map $T(x) = \lambda x$ on
$[0, 1]$ is injective, cone-sequentially continuous, and cone-subsequentially convergent, and
`example2_8_map` is a Perov $THR_2$-contraction relative to $T$ and $q_{1, \alpha, 2}$. -/
theorem example2_8_perovTHR2 {α lam : ℝ} (hα : 1 ≤ α) (hlam : lam ∈ Set.Ioc 0 1) :
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨lam * (x : ℝ), ⟨mul_nonneg hlam.1.le x.2.1, by nlinarith [hlam.1, hlam.2, x.2.1, x.2.2]⟩⟩
    IsPerovTHR2Contraction ConeMetric.posConePiLpTwo 2
      (unitIntervalCDist 1 α 2) T example2_8_map ∧
    Function.Injective T ∧
    ConeMetric.IsConeSeqContinuous ConeMetric.posConePiLpTwo
      (unitIntervalRpowDist α 2) T ∧
    ConeMetric.IsConeSubsequentiallyConvergent ConeMetric.posConePiLpTwo
      (unitIntervalRpowDist α 2) T := by
  intro T
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hlam_pos : 0 < lam := hlam.1
  have hlam_le : lam ≤ 1 := hlam.2
  have hq_scale : ∀ u v : Set.Icc (0 : ℝ) 1,
      unitIntervalCDist 1 α 2 (T u) (T v) = lam ^ 2 • unitIntervalCDist 1 α 2 u v := by
    intro u v
    ext i
    fin_cases i
    · change unitIntervalCDist 1 α 2 (T u) (T v) 0 = (lam ^ 2 • unitIntervalCDist 1 α 2 u v) 0
      simp only [T, unitIntervalCDist_apply_zero, PiLp.smul_apply, smul_eq_mul, Real.rpow_two]
      ring
    · change unitIntervalCDist 1 α 2 (T u) (T v) 1 = (lam ^ 2 • unitIntervalCDist 1 α 2 u v) 1
      simp only [T, unitIntervalCDist_apply_one, PiLp.smul_apply, smul_eq_mul, Real.rpow_two]
      ring
  have hcontr : IsPerovTHR2Contraction ConeMetric.posConePiLpTwo 2
      (unitIntervalCDist 1 α 2) T example2_8_map := by
    obtain ⟨A₁, A₂, A₃, h1, h2, h3, hr3, hrC, hineq⟩ := example2_8_perovHR2 hα
    refine ⟨A₁, A₂, A₃, h1, h2, h3, hr3, hrC, fun x₁ x₂ ↦ ?_⟩
    rw [hq_scale (example2_8_map x₁) (example2_8_map x₂), hq_scale x₁ x₂,
      hq_scale x₁ (example2_8_map x₁), hq_scale x₂ (example2_8_map x₂),
      map_smul, map_smul, map_smul, ← smul_add, ← smul_add]
    exact ConeMetric.isCone_posConePiLpTwo.coneLe_smul (sq_nonneg lam) (hineq x₁ x₂)
  have hT_inj : Function.Injective T := by
    intro x y hxy
    ext
    exact mul_left_cancel₀ hlam_pos.ne' (congr_arg Subtype.val hxy)
  have hT_cont : ConeMetric.IsConeSeqContinuous ConeMetric.posConePiLpTwo
      (unitIntervalRpowDist α 2) T := by
    intro u x hu c hc
    obtain ⟨k, hk⟩ := hu c hc
    refine ⟨k, fun n hn ↦ ?_⟩
    have hll := ConeMetric.coneLl_posConePiLpTwo_iff.mp (hk n hn)
    rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
    have hlam_sq_le : lam ^ 2 ≤ 1 := by nlinarith
    have hdiff : |(T (u n) : ℝ) - (T x : ℝ)| ^ (2 : ℝ) =
        lam ^ 2 * |(u n : ℝ) - (x : ℝ)| ^ (2 : ℝ) := by
      simp only [T, Real.rpow_two, sq_abs]
      ring
    refine ⟨?_, ?_⟩
    · rw [unitIntervalRpowDist_apply_zero, hdiff]
      have h0 := hll 0
      rw [unitIntervalRpowDist_apply_zero] at h0
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hlam_sq_le).trans_lt h0
    · rw [unitIntervalRpowDist_apply_one, hdiff, ← mul_assoc, mul_comm α (lam ^ 2), mul_assoc]
      have h1 := hll 1
      rw [unitIntervalRpowDist_apply_one] at h1
      exact (mul_le_of_le_one_left (mul_nonneg hα0 (Real.rpow_nonneg (abs_nonneg _) _))
        hlam_sq_le).trans_lt h1
  have hT_seq : ConeMetric.IsConeSubsequentiallyConvergent ConeMetric.posConePiLpTwo
      (unitIntervalRpowDist α 2) T := by
    intro y ⟨w, hw⟩
    have hTy_tend : Tendsto (fun n : ℕ ↦ (T (y n) : ℝ)) atTop (𝓝 (w : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let c : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![ε ^ 2, (α + 1) * ε ^ 2]
      have hc : ConeMetric.coneLl ConeMetric.posConePiLpTwo 0 c := by
        rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
        exact ⟨by simpa [c] using sq_pos_of_pos hε,
          by simpa [c] using mul_pos (by linarith) (sq_pos_of_pos hε)⟩
      obtain ⟨k, hk⟩ := hw c hc
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      have hll0 := ConeMetric.coneLl_posConePiLpTwo_iff.mp (hk n (by omega)) 0
      simp only [unitIntervalRpowDist_apply_zero, Real.rpow_two, c, Matrix.cons_val_zero] at hll0
      rw [Real.dist_eq]
      by_contra! hle
      have hsq : ε ^ 2 ≤ |(T (y n) : ℝ) - (w : ℝ)| ^ 2 :=
        sq_le_sq' (by linarith) hle
      linarith
    have hw_le : (w : ℝ) ≤ lam := by
      refine le_of_tendsto hTy_tend (Eventually.of_forall fun n ↦ ?_)
      change lam * ((y n : Set.Icc (0 : ℝ) 1) : ℝ) ≤ lam
      exact mul_le_of_le_one_right hlam_pos.le (y n).2.2
    let z : Set.Icc (0 : ℝ) 1 :=
      ⟨(w : ℝ) / lam, ⟨div_nonneg w.2.1 hlam_pos.le, (div_le_one hlam_pos).mpr hw_le⟩⟩
    refine ⟨z, fun n ↦ n, strictMono_id, fun c hc ↦ ?_⟩
    have hll := ConeMetric.coneLl_posConePiLpTwo_iff.mp hc
    have hy_tend : Tendsto (fun n : ℕ ↦ (y n : ℝ)) atTop (𝓝 (z : ℝ)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (T (y n) : ℝ) / lam) atTop (𝓝 ((w : ℝ) / lam)) :=
        hTy_tend.div_const lam
      refine hdiv.congr fun n ↦ ?_
      change lam * ((y n : Set.Icc (0 : ℝ) 1) : ℝ) / lam = ((y n : Set.Icc (0 : ℝ) 1) : ℝ)
      exact mul_div_cancel_left₀ _ hlam_pos.ne'
    have hdiff_tend : Tendsto (fun n : ℕ ↦ |(y n : ℝ) - (z : ℝ)| ^ (2 : ℝ)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ ((y n : ℝ) - (z : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (hy_tend.sub_const (z : ℝ)).pow 2
      simpa only [Real.rpow_two, sq_abs] using hsub
    have h0_ev := (Metric.tendsto_atTop.mp hdiff_tend) (c 0) (by simpa using hll 0)
    have h1_ev := (Metric.tendsto_atTop.mp (hdiff_tend.const_mul α)) (c 1)
      (by simpa using hll 1)
    obtain ⟨N₀, hN₀⟩ := h0_ev
    obtain ⟨N₁, hN₁⟩ := h1_ev
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have h0 := hN₀ n (le_trans (le_max_left N₀ N₁) (Nat.le_of_lt hn))
      rw [unitIntervalRpowDist_apply_zero]
      rwa [dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at h0
    · have h1 := hN₁ n (le_trans (le_max_right N₀ N₁) (Nat.le_of_lt hn))
      rw [unitIntervalRpowDist_apply_one]
      simpa only [mul_zero, dist_zero_right,
        Real.norm_of_nonneg (mul_nonneg hα0 (Real.rpow_nonneg (abs_nonneg _) _))] using h1
  exact ⟨hcontr, hT_inj, hT_cont, hT_seq⟩

/-- For every $\alpha \ge 1$ and $\lambda \in (0, 1]$, applying `existsUnique_fixedPt_perovTHR2`
to $T(x) = \lambda x$ and `example2_8_map` yields $u^{\ast} = 0 \in [0, 1]$ as the unique fixed
point of `example2_8_map`, convergence of all Picard orbits to $0$, and
$q_{1, \alpha, 2}(T(0), T(0)) = 0$. -/
theorem example2_8_thr2_fixedPoint {α lam : ℝ} (hα : 1 ≤ α) (hlam : lam ∈ Set.Ioc 0 1) :
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨lam * (x : ℝ), ⟨mul_nonneg hlam.1.le x.2.1, by nlinarith [hlam.1, hlam.2, x.2.1, x.2.2]⟩⟩
    let uStar : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    example2_8_map uStar = uStar ∧
    (∀ y : Set.Icc (0 : ℝ) 1, example2_8_map y = y → y = uStar) ∧
    (∀ x₀ : Set.Icc (0 : ℝ) 1,
      ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo
        (unitIntervalRpowDist α 2) (fun n ↦ (example2_8_map^[n]) x₀) uStar) ∧
    unitIntervalCDist 1 α 2 (T uStar) (T uStar) = 0 := by
  intro T _
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hb_eq : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  have hd : ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo 2 (unitIntervalRpowDist α 2) := by
    simpa only [hb_eq] using unitIntervalRpowDist_isConeBMetric hα0 (p := 2) (by norm_num)
  have hd_comp : ConeMetric.IsComplete ConeMetric.posConePiLpTwo (unitIntervalRpowDist α 2) :=
    unitIntervalRpowDist_isComplete hα0 (by norm_num)
  have hq : ConeMetric.IsGeneralizedCDistance ConeMetric.posConePiLpTwo 2
      (unitIntervalRpowDist α 2) (unitIntervalCDist 1 α 2) := by
    simpa only [hb_eq] using
      unitIntervalCDist_isGeneralizedCDistance hα zero_lt_one hα (p := 2) (by norm_num)
  obtain ⟨hcontr, hT_inj, hT_cont, hT_seq⟩ := example2_8_perovTHR2 hα hlam
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨uStar, huStar_fix, huStar_uniq, huStar_conv, huStar_self⟩ :=
    existsUnique_fixedPt_perovTHR2 ConeMetric.isCone_posConePiLpTwo
      ConeMetric.interior_posConePiLpTwo_nonempty hd hd_comp hq
      (fun _ _ _ _ hu hv ↦ unitIntervalCDist_seqContinuous hα0 (by norm_num) hu hv)
      hT_inj hT_cont hT_seq hcontr
  have hzero_fix : example2_8_map ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by
    ext
    rw [example2_8_map_coe]
    norm_num
  have huStar_eq : uStar = ⟨0, by norm_num⟩ := (huStar_uniq ⟨0, by norm_num⟩ hzero_fix).symm
  subst huStar_eq
  exact ⟨hzero_fix, huStar_uniq, huStar_conv, huStar_self⟩

end PlanarExample

end Papers.arxiv_2208_12575
