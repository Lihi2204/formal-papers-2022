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
# Perov $THR_1$, $HR_1$, and $T$-Contraction Fixed-Point Theorems

This module formalizes the fixed-point theory and unit-interval planar examples for Perov
$THR_1$-contractive, $HR_1$-contractive, and Perov $T$-contractive mappings on complete cone
$b$-metric spaces equipped with generalized $c$-distances, following Nazir, Abbas, and Silvestrov
(`arXiv:2208.12575v1`):

1. **Repaired Perov $THR_1$ fixed-point theorem (`existsUnique_fixedPt_perovTHR1`)**: over any
   solid cone $P$ in a Banach space (without assuming cone normality), if $(X, d)$ is a complete
   cone $b$-metric space, $q$ is a sequentially continuous generalized $c$-distance on $X$,
   $T : X \to X$ is injective, cone-sequentially continuous, and cone-subsequentially convergent,
   and $f : X \to X$ is a Perov $THR_1$-contraction, then $f$ admits a unique fixed point
   $u^{\ast} \in X$, every Picard orbit $\{f^n x_0\}$ cone-converges to $u^{\ast}$, and
   $q(T u^{\ast}, T u^{\ast}) = 0$. Variants for cone-sequentially convergent $T$
   (`existsUnique_fixedPt_perovTHR1_of_seqConvergent`) and cone-sequentially continuous $T \circ f$
   (`existsUnique_fixedPt_perovTHR1_of_comp_seqContinuous`) are also provided.
2. **Unit-interval planar $THR_1$ example (`example2_2_norm_A`, `example2_2_perovTHR1`,
   `example2_2_fixedPoint`, `example2_2_concrete`)**: explicit operator-norm formula, $THR_1$
   verification, uniqueness of the fixed point $0$, regularity of $T(x) = \lambda x$, and an
   unconditional rational parameter instantiation.
3. **Repaired Perov $HR_1$ corollary (`existsUnique_fixedPt_perovHR1`,
   `existsUnique_fixedPt_perovHR1_of_seqContinuous`)**: specialization to $T = \mathrm{id}$.
4. **Unit-interval planar $HR_1$ example (`example2_44_norm_A`, `example2_44_perovHR1`,
   `example2_44_fixedPoint`)**: verification for arbitrary $\alpha \ge 1$ with corrected operator
   norm $\|A\| = 4 / 10$.
5. **Repaired Perov $T$-contraction corollary (`existsUnique_fixedPt_perovTContraction`)**:
   unconditional fixed-point existence, uniqueness, orbit convergence, and $q(T u^{\ast},
   T u^{\ast}) = 0$ under $q(T(f x_1), T(f x_2)) \le_P A(q(T x_1, T x_2))$ without continuity
   assumptions on $q$ or $f$.

## Main declarations

- `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovTHR1`
- `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovTHR1_of_seqConvergent`
- `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovTHR1_of_comp_seqContinuous`
- `Papers.arxiv_2208_12575.example2_2_norm_A`
- `Papers.arxiv_2208_12575.example2_2_perovTHR1`
- `Papers.arxiv_2208_12575.example2_2_fixedPoint`
- `Papers.arxiv_2208_12575.example2_2_concrete`
- `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovHR1`
- `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovHR1_of_seqContinuous`
- `Papers.arxiv_2208_12575.example2_44_norm_A`
- `Papers.arxiv_2208_12575.example2_44_perovHR1`
- `Papers.arxiv_2208_12575.example2_44_fixedPoint`
- `Papers.arxiv_2208_12575.existsUnique_fixedPt_perovTContraction`

## Source correspondence

- `main.tex` (`arXiv:2208.12575v1`), Section 3:
  - Theorem 3.1 (Perov $THR_1$ fixed-point theorem):
    `existsUnique_fixedPt_perovTHR1`, `existsUnique_fixedPt_perovTHR1_of_seqConvergent`,
    `existsUnique_fixedPt_perovTHR1_of_comp_seqContinuous`.
  - Example 3.2 (planar unit-interval $THR_1$ example): `example2_2_norm_A`,
    `example2_2_perovTHR1`, `example2_2_fixedPoint`, `example2_2_concrete`.
  - Corollary 3.3 (Perov $HR_1$ specialization):
    `existsUnique_fixedPt_perovHR1`, `existsUnique_fixedPt_perovHR1_of_seqContinuous`.
  - Example 3.4 (planar unit-interval $HR_1$ example): `example2_44_norm_A`,
    `example2_44_perovHR1`, `example2_44_fixedPoint`.
  - Corollary 3.5 (Perov $T$-contraction specialization):
    `existsUnique_fixedPt_perovTContraction`.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2208_12575

/-! ### Private Cone and Orbit Helpers -/

section PrivateHelpers

private lemma coneLe_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) {x y : E}
    (hxy : ConeMetric.coneLe P x y) : ConeMetric.coneLe P (A x) (A y) :=
  ConeMetric.coneLe_apply_of_mapsTo (A := (A : E →ₗ[ℝ] E)) hAP hxy

private lemma coneLe_add_right_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) {x a b : E}
    (hxa : ConeMetric.coneLe P x a) (hb : b ∈ P) : ConeMetric.coneLe P x (a + b) := by
  have h1 : ConeMetric.coneLe P (x + 0) (a + b) :=
    hP.coneLe_add_add hxa (ConeMetric.coneLe_zero_left.mpr hb)
  simpa only [add_zero] using h1

private lemma coneLe_add_left_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) {x a b : E}
    (hxb : ConeMetric.coneLe P x b) (ha : a ∈ P) : ConeMetric.coneLe P x (a + b) := by
  rw [add_comm]
  exact coneLe_add_right_of_nonneg hP hxb ha

private lemma coneLe_smul_self_of_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) {b : ℝ} (hb : 1 ≤ b) {x : E} (hx : x ∈ P) :
    ConeMetric.coneLe P x (b • x) := by
  rw [ConeMetric.coneLe_iff, show b • x - x = (b - 1) • x by rw [sub_smul, one_smul]]
  exact hP.smul_mem (sub_nonneg.mpr hb) hx

private lemma pow_commute_tsum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} {b : ℝ} (hr : gelfandRadius (b • A) < 1)
    (w₀ : E) (n : ℕ) :
    (A ^ n) ((∑' j : ℕ, (b • A) ^ j) w₀) = (∑' j : ℕ, (b • A) ^ j) ((A ^ n) w₀) := by
  set B : E →L[ℝ] E := b • A
  have hsum : Summable (fun j : ℕ ↦ B ^ j) := ConeMetric.summable_pow_of_gelfandRadius_lt_one hr
  let ev₁ : (E →L[ℝ] E) →L[ℝ] E :=
    { toFun := fun T ↦ (A ^ n) (T w₀)
      map_add' := fun T₁ T₂ ↦ by simp
      map_smul' := fun r T ↦ by simp
      cont := (A ^ n).continuous.comp (continuous_eval_const w₀) }
  let ev₂ : (E →L[ℝ] E) →L[ℝ] E :=
    { toFun := fun T ↦ T ((A ^ n) w₀)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const ((A ^ n) w₀) }
  have hcomm : Commute A B := by
    ext x
    simp [B]
  calc (A ^ n) ((∑' j : ℕ, B ^ j) w₀)
      = ev₁ (∑' j : ℕ, B ^ j) := rfl
    _ = ∑' j : ℕ, (A ^ n) ((B ^ j) w₀) := ev₁.map_tsum hsum
    _ = ∑' j : ℕ, (B ^ j) ((A ^ n) w₀) := by
      refine tsum_congr fun j ↦ ?_
      change ((A ^ n) * (B ^ j)) w₀ = ((B ^ j) * (A ^ n)) w₀
      rw [(hcomm.pow_pow n j).eq]
    _ = ev₂ (∑' j : ℕ, B ^ j) := (ev₂.map_tsum hsum).symm
    _ = (∑' j : ℕ, B ^ j) ((A ^ n) w₀) := rfl

private lemma convergesTo_of_convergesTo_map {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {b : ℝ} {d : X → X → E} (hd : ConeMetric.IsConeBMetric P b d)
    {T : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    {y : ℕ → X} {zStar : X}
    (hyT : ConeMetric.ConvergesTo P d (fun n ↦ T (y n)) (T zStar)) :
    ConeMetric.ConvergesTo P d y zStar := by
  by_contra hnot
  rw [ConeMetric.convergesTo_iff] at hnot
  push Not at hnot
  obtain ⟨c, hc, hbad⟩ := hnot
  let ψ : ℕ → ℕ := Nat.rec (hbad 0).choose fun _ k ↦ (hbad k).choose
  have hψ_lt : ∀ k : ℕ, ψ k < ψ (k + 1) := fun k ↦ (hbad (ψ k)).choose_spec.1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_lt
  have hψ_bad : ∀ k : ℕ, ¬ ConeMetric.coneLl P (d (y (ψ k)) zStar) c := by
    intro k
    cases k with
    | zero => exact (hbad 0).choose_spec.2
    | succ k => exact (hbad (ψ k)).choose_spec.2
  have hy'T : ConeMetric.ConvergesTo P d (fun k ↦ T (y (ψ k))) (T zStar) :=
    hyT.comp_strictMono hψ_mono
  obtain ⟨w, φ, hφ_mono, hw⟩ := hT_seq (fun k ↦ y (ψ k)) ⟨T zStar, hy'T⟩
  have hTw : ConeMetric.ConvergesTo P d (fun j ↦ T (y (ψ (φ j)))) (T w) :=
    hT_cont (fun k ↦ y (ψ (φ k))) w hw
  have hTz : ConeMetric.ConvergesTo P d (fun j ↦ T (y (ψ (φ j)))) (T zStar) :=
    hy'T.comp_strictMono hφ_mono
  have hwz : w = zStar := hT_inj (hd.convergesTo_unique hP hsolid hTw hTz)
  rw [hwz] at hw
  obtain ⟨j₀, hj₀⟩ := hw c hc
  exact hψ_bad (φ (j₀ + 1)) (hj₀ (j₀ + 1) (Nat.lt_succ_self j₀))

private lemma perovTHR1_step_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) {b : ℝ} {d q : X → X → E}
    (hq : ConeMetric.IsGeneralizedCDistance P b d q) {T f : X → X} {A : E →L[ℝ] E}
    (hAP : ∀ x ∈ P, A x ∈ P) (hrA : gelfandRadius A < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))))
    (x₀ : X) (n : ℕ) :
    ConeMetric.coneLe P (q (T ((f^[n + 1]) x₀)) (T ((f^[n + 2]) x₀)))
      (A (q (T ((f^[n]) x₀)) (T ((f^[n + 1]) x₀)))) := by
  have h1 : (f^[n + 1]) x₀ = f ((f^[n]) x₀) := Function.iterate_succ_apply' f n x₀
  have h2 : (f^[n + 2]) x₀ = f ((f^[n + 1]) x₀) := Function.iterate_succ_apply' f (n + 1) x₀
  rcases hcontr ((f^[n]) x₀) ((f^[n + 1]) x₀) with h | h | h
  · simpa only [← h1, ← h2] using h
  · simpa only [← h1, ← h2] using h
  · have hself : ConeMetric.coneLe P (q (T ((f^[n + 1]) x₀)) (T ((f^[n + 2]) x₀)))
        (A (q (T ((f^[n + 1]) x₀)) (T ((f^[n + 2]) x₀)))) := by
      rw [← h1, ← h2] at h
      exact h
    have hzero : q (T ((f^[n + 1]) x₀)) (T ((f^[n + 2]) x₀)) = 0 :=
      ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hAP hrA
        (hq.mem_cone _ _) hself
    rw [hzero]
    exact ConeMetric.coneLe_zero_left.mpr (hAP _ (hq.mem_cone _ _))

private lemma perovTHR1_iter_succ_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) {b : ℝ} {d q : X → X → E}
    (hq : ConeMetric.IsGeneralizedCDistance P b d q) {T f : X → X} {A : E →L[ℝ] E}
    (hAP : ∀ x ∈ P, A x ∈ P) (hrA : gelfandRadius A < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))))
    (x₀ : X) (n : ℕ) :
    ConeMetric.coneLe P (q (T ((f^[n]) x₀)) (T ((f^[n + 1]) x₀)))
      ((A ^ n) (q (T x₀) (T (f x₀)))) := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one, pow_zero,
      one_apply_eq_self] using hP.coneLe_refl (q (T x₀) (T (f x₀)))
  | succ n ih =>
    have hstep := perovTHR1_step_le hP hq hAP hrA hcontr x₀ n
    have hmono := coneLe_clm_apply hAP ih
    rw [pow_succ']
    exact hP.coneLe_trans hstep hmono

private lemma perovTHR1_iter_add_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {T f : X → X} {A : E →L[ℝ] E} (hAP : ∀ x ∈ P, A x ∈ P) (hrA : gelfandRadius A < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))))
    (x₀ : X) (m n : ℕ) :
    ConeMetric.coneLe P (q (T ((f^[n]) x₀)) (T ((f^[n + (m + 1)]) x₀)))
      (b • ∑ j ∈ Finset.range (m + 1), ((b • A) ^ j) ((A ^ n) (q (T x₀) (T (f x₀))))) := by
  set B : E →L[ℝ] E := b • A
  set w₀ : E := q (T x₀) (T (f x₀))
  have hw₀ : w₀ ∈ P := hq.mem_cone _ _
  induction m generalizing n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_apply_eq_self]
    exact hP.coneLe_trans (perovTHR1_iter_succ_le hP hq hAP hrA hcontr x₀ n)
      (coneLe_smul_self_of_one_le hP hd.one_le (ConeMetric.pow_apply_mem_of_mapsTo hAP hw₀ n))
  | succ m ih =>
    have htri := hq.triangle (T ((f^[n]) x₀)) (T ((f^[n + 1]) x₀))
      (T ((f^[n + 1 + (m + 1)]) x₀))
    have h1 := perovTHR1_iter_succ_le hP hq hAP hrA hcontr x₀ n
    have h2 := ih (n + 1)
    have hrew : b • ∑ j ∈ Finset.range (m + 1), (B ^ j) ((A ^ (n + 1)) w₀) =
        ∑ j ∈ Finset.range (m + 1), (B ^ (j + 1)) ((A ^ n) w₀) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAn : (A ^ (n + 1)) w₀ = A ((A ^ n) w₀) := by rw [pow_succ']; rfl
      have hBj : b • (B ^ j) (A ((A ^ n) w₀)) = (B ^ j) (B ((A ^ n) w₀)) := by
        rw [← map_smul (B ^ j)]
        rfl
      have hBpow : (B ^ j) (B ((A ^ n) w₀)) = (B ^ (j + 1)) ((A ^ n) w₀) := by
        rw [pow_succ]; rfl
      rw [hAn, hBj, hBpow]
    rw [hrew] at h2
    have hsum : ConeMetric.coneLe P
        (q (T ((f^[n]) x₀)) (T ((f^[n + 1]) x₀)) +
          q (T ((f^[n + 1]) x₀)) (T ((f^[n + 1 + (m + 1)]) x₀)))
        (∑ j ∈ Finset.range (m + 2), (B ^ j) ((A ^ n) w₀)) := by
      have hadd := hP.coneLe_add_add h1 h2
      have hrange : (A ^ n) w₀ + ∑ j ∈ Finset.range (m + 1), (B ^ (j + 1)) ((A ^ n) w₀) =
          ∑ j ∈ Finset.range (m + 2), (B ^ j) ((A ^ n) w₀) := by
        symm
        rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self, add_comm]
      exact hrange ▸ hadd
    have hidx : n + (m + 1 + 1) = n + 1 + (m + 1) := by omega
    rw [hidx]
    exact hP.coneLe_trans htri (hP.coneLe_smul hd.b_nonneg hsum)

private lemma perovTHR1_orbit_converges {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {b : ℝ} {d q : X → X → E} (hd : ConeMetric.IsConeBMetric P b d)
    (hd_comp : ConeMetric.IsComplete P d) (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {T f : X → X} (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    {A : E →L[ℝ] E} (hr_bA : gelfandRadius (b • A) < 1) (hAP : ∀ x ∈ P, A x ∈ P)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))))
    (x₀ : X) :
    ∃ (xStar : X) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ConeMetric.ConvergesTo P d (fun k ↦ (f^[φ k]) x₀) xStar ∧
      ConeMetric.ConvergesTo P d (fun n ↦ T ((f^[n]) x₀)) (T xStar) ∧
      ∀ n : ℕ, ConeMetric.coneLe P (q (T ((f^[n]) x₀)) (T xStar))
        (b ^ 2 • (A ^ n) ((∑' j : ℕ, (b • A) ^ j) (q (T x₀) (T (f x₀))))) := by
  have hrA : gelfandRadius A < 1 := ConeMetric.gelfandRadius_lt_one_of_smul_lt_one hd.one_le hr_bA
  set B : E →L[ℝ] E := b • A
  have hBP : ∀ x ∈ P, B x ∈ P := fun x hx ↦ hP.smul_mem hd.b_nonneg (hAP x hx)
  set w₀ : E := q (T x₀) (T (f x₀))
  have hw₀ : w₀ ∈ P := hq.mem_cone _ _
  set u₀ : E := (∑' j : ℕ, B ^ j) w₀
  have hu₀ : u₀ ∈ P := ConeMetric.tsum_pow_apply_mem_cone hP hBP hr_bA hw₀
  have hnm_bound : ∀ n m : ℕ, n < m →
      ConeMetric.coneLe P (q (T ((f^[n]) x₀)) (T ((f^[m]) x₀))) (b • (A ^ n) u₀) := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h1 := perovTHR1_iter_add_le hP hd hq hAP hrA hcontr x₀ k n
    have hAn_mem : (A ^ n) w₀ ∈ P := ConeMetric.pow_apply_mem_of_mapsTo hAP hw₀ n
    have h2 : ConeMetric.coneLe P (∑ j ∈ Finset.range (k + 1), (B ^ j) ((A ^ n) w₀))
        ((∑' j : ℕ, B ^ j) ((A ^ n) w₀)) :=
      ConeMetric.geom_sum_coneLe_tsum_pow hP hBP hr_bA hAn_mem (k + 1)
    rw [← pow_commute_tsum_smul hr_bA w₀ n] at h2
    have hidx : n + k + 1 = n + (k + 1) := by omega
    rw [hidx]
    exact hP.coneLe_trans h1 (hP.coneLe_smul hd.b_nonneg h2)
  have hlim_zero : Tendsto (fun n : ℕ ↦ b • (A ^ n) u₀) atTop (𝓝 0) := by
    simpa only [smul_zero] using (tendsto_const_nhds (x := b)).smul
      (ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one hrA u₀)
  have hcauchy : ConeMetric.IsCauchySeq P d (fun n ↦ T ((f^[n]) x₀)) :=
    hq.isCauchySeq_of_tendsto_zero hP hd.one_le hlim_zero hnm_bound
  obtain ⟨v, hv⟩ := hd_comp (fun n ↦ T ((f^[n]) x₀)) hcauchy
  obtain ⟨xStar, φ, hφ_mono, hxStar⟩ := hT_seq (fun n ↦ (f^[n]) x₀) ⟨v, hv⟩
  have hTxStar : ConeMetric.ConvergesTo P d (fun k ↦ T ((f^[φ k]) x₀)) (T xStar) :=
    hT_cont (fun k ↦ (f^[φ k]) x₀) xStar hxStar
  have hv_sub : ConeMetric.ConvergesTo P d (fun k ↦ T ((f^[φ k]) x₀)) v :=
    hv.comp_strictMono hφ_mono
  have hv_eq : v = T xStar := hd.convergesTo_unique hP hsolid hv_sub hTxStar
  rw [hv_eq] at hv
  refine ⟨xStar, φ, hφ_mono, hxStar, hv, fun n ↦ ?_⟩
  have hshift_mono : StrictMono (fun k : ℕ ↦ n + k) := fun i j hij ↦ Nat.add_lt_add_left hij n
  have hv_shift : ConeMetric.ConvergesTo P d (fun k ↦ T ((f^[n + k]) x₀)) (T xStar) :=
    hv.comp_strictMono hshift_mono
  have hb_mem : b • (A ^ n) u₀ ∈ P :=
    hP.smul_mem hd.b_nonneg (ConeMetric.pow_apply_mem_of_mapsTo hAP hu₀ n)
  have hlim := hq.lim_le_of_ge_one hb_mem hv_shift fun k hk ↦
    hnm_bound n (n + k) (Nat.lt_add_of_pos_right hk)
  rwa [smul_smul, ← sq] at hlim

private lemma perovTHR1_eq_zero_at_fixedPt {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) {b : ℝ} {d q : X → X → E}
    (hq : ConeMetric.IsGeneralizedCDistance P b d q) {T f : X → X} {A : E →L[ℝ] E}
    (hAP : ∀ x ∈ P, A x ∈ P) (hrA : gelfandRadius A < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))))
    {y : X} (hy : f y = y) : q (T y) (T y) = 0 := by
  have hself : ConeMetric.coneLe P (q (T y) (T y)) (A (q (T y) (T y))) := by
    rcases hcontr y y with h | h | h <;> simpa only [hy] using h
  exact ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hAP hrA
    (hq.mem_cone _ _) hself

private lemma perovTHR1_unique_fixedPt {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {b : ℝ} {d q : X → X → E} (hd : ConeMetric.IsConeBMetric P b d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q) {T f : X → X}
    (hT_inj : Function.Injective T) {A : E →L[ℝ] E}
    (hAP : ∀ x ∈ P, A x ∈ P) (hrA : gelfandRadius A < 1)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))))
    {y₁ y₂ : X} (hy₁ : f y₁ = y₁) (hy₂ : f y₂ = y₂) : y₁ = y₂ := by
  have hq1 : q (T y₁) (T y₁) = 0 := perovTHR1_eq_zero_at_fixedPt hP hq hAP hrA hcontr hy₁
  have hq2 : q (T y₂) (T y₂) = 0 := perovTHR1_eq_zero_at_fixedPt hP hq hAP hrA hcontr hy₂
  have hle : ConeMetric.coneLe P (q (T y₁) (T y₂)) (A (q (T y₁) (T y₂))) := by
    rcases hcontr y₁ y₂ with h | h | h
    · simpa only [hy₁, hy₂] using h
    · rw [hy₁, hy₂, hq1, map_zero] at h
      exact hP.coneLe_trans h (ConeMetric.coneLe_zero_left.mpr (hAP _ (hq.mem_cone _ _)))
    · rw [hy₁, hy₂, hq2, map_zero] at h
      exact hP.coneLe_trans h (ConeMetric.coneLe_zero_left.mpr (hAP _ (hq.mem_cone _ _)))
  have hq12 : q (T y₁) (T y₂) = 0 :=
    ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hAP hrA (hq.mem_cone _ _) hle
  exact hT_inj (hq.eq_of_eq_zero hP hsolid hd.coneLe_zero (fun _ _ ↦ hd.eq_zero_iff.mp) hq1 hq12)

end PrivateHelpers

/-! ### Repaired Perov $THR_1$, $HR_1$, and $T$-Contraction Fixed-Point Theorems -/

section FixedPointTheorems

private lemma perovTHR1_fixedPt_of_q_seqCont
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    (hq_cont : ∀ u v : ℕ → X, ∀ x y : X,
      ConeMetric.ConvergesTo P d u x → ConeMetric.ConvergesTo P d v y →
        Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (q x y)))
    {T f : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    {A : E →L[ℝ] E} (hr_bA : gelfandRadius (b • A) < 1) (hAP : ∀ x ∈ P, A x ∈ P)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))))
    (x₀ : X) :
    ∃ xStar : X,
      f xStar = xStar ∧
      ConeMetric.ConvergesTo P d (fun n ↦ T ((f^[n]) x₀)) (T xStar) := by
  have hrA : gelfandRadius A < 1 := ConeMetric.gelfandRadius_lt_one_of_smul_lt_one hd.one_le hr_bA
  set B : E →L[ℝ] E := b • A
  have hBP : ∀ x ∈ P, B x ∈ P := fun x hx ↦ hP.smul_mem hd.b_nonneg (hAP x hx)
  obtain ⟨xStar, _, _, _, hTxStar, hbound⟩ := perovTHR1_orbit_converges hP hsolid hd hd_comp hq
    hT_cont hT_seq hr_bA hAP hcontr x₀
  set x : ℕ → X := fun n ↦ (f^[n]) x₀
  set w₀ : E := q (T x₀) (T (f x₀))
  have hw₀ : w₀ ∈ P := hq.mem_cone _ _
  set u₀ : E := (∑' j : ℕ, B ^ j) w₀
  have hu₀ : u₀ ∈ P := ConeMetric.tsum_pow_apply_mem_cone hP hBP hr_bA hw₀
  have hconst_conv : ∀ z : X, ConeMetric.ConvergesTo P d (fun _ ↦ z) z :=
    fun z c hc ↦ ⟨0, fun _ _ ↦ by simpa only [hd.self z] using hc⟩
  have hshift_conv : ConeMetric.ConvergesTo P d (fun n ↦ T (x (n + 1))) (T xStar) :=
    hTxStar.comp_strictMono fun i j hij ↦ Nat.add_lt_add_right hij 1
  have hq_fx : q (T xStar) (T (f xStar)) = 0 := by
    have hle_n : ∀ n : ℕ, ConeMetric.coneLe P (q (T (x (n + 1))) (T (f xStar)))
        (b ^ 2 • (A ^ (n + 1)) u₀ + (A ^ (n + 1)) w₀ + A (q (T xStar) (T (f xStar)))) := by
      intro n
      have hu_mem : b ^ 2 • (A ^ (n + 1)) u₀ ∈ P :=
        hP.smul_mem (sq_nonneg b) (ConeMetric.pow_apply_mem_of_mapsTo hAP hu₀ (n + 1))
      have hw_mem : (A ^ (n + 1)) w₀ ∈ P :=
        ConeMetric.pow_apply_mem_of_mapsTo hAP hw₀ (n + 1)
      have hfx_mem : A (q (T xStar) (T (f xStar))) ∈ P := hAP _ (hq.mem_cone _ _)
      have hsucc : f (x n) = x (n + 1) := (Function.iterate_succ_apply' f n x₀).symm
      rcases hcontr (x n) xStar with h | h | h
      · rw [hsucc] at h
        have h1 : ConeMetric.coneLe P (A (q (T (x n)) (T xStar))) (b ^ 2 • (A ^ (n + 1)) u₀) := by
          have hm := coneLe_clm_apply hAP (hbound n)
          have heq : A (b ^ 2 • (A ^ n) u₀) = b ^ 2 • (A ^ (n + 1)) u₀ := by
            rw [map_smul, pow_succ' A n]
            rfl
          exact heq ▸ hm
        exact coneLe_add_right_of_nonneg hP
          (coneLe_add_right_of_nonneg hP (hP.coneLe_trans h h1) hw_mem) hfx_mem
      · rw [hsucc] at h
        have h1 : ConeMetric.coneLe P (A (q (T (x n)) (T (x (n + 1))))) ((A ^ (n + 1)) w₀) := by
          have hm := coneLe_clm_apply hAP (perovTHR1_iter_succ_le hP hq hAP hrA hcontr x₀ n)
          have heq : A ((A ^ n) w₀) = (A ^ (n + 1)) w₀ := by rw [pow_succ']; rfl
          exact heq ▸ hm
        exact coneLe_add_right_of_nonneg hP
          (coneLe_add_left_of_nonneg hP (hP.coneLe_trans h h1) hu_mem) hfx_mem
      · rw [hsucc] at h
        exact coneLe_add_left_of_nonneg hP h (hP.add_mem hu_mem hw_mem)
    have hlim_lhs : Tendsto (fun n : ℕ ↦ q (T (x (n + 1))) (T (f xStar))) atTop
        (𝓝 (q (T xStar) (T (f xStar)))) :=
      hq_cont (fun n ↦ T (x (n + 1))) (fun _ ↦ T (f xStar)) (T xStar) (T (f xStar))
        hshift_conv (hconst_conv (T (f xStar)))
    have hlim_u : Tendsto (fun n : ℕ ↦ b ^ 2 • (A ^ (n + 1)) u₀) atTop (𝓝 0) := by
      have hpow := (ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one hrA u₀).comp
        (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, smul_zero] using hpow.const_smul (b ^ 2)
    have hlim_w : Tendsto (fun n : ℕ ↦ (A ^ (n + 1)) w₀) atTop (𝓝 0) :=
      (ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one hrA w₀).comp
        (tendsto_add_atTop_nat 1)
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        b ^ 2 • (A ^ (n + 1)) u₀ + (A ^ (n + 1)) w₀ + A (q (T xStar) (T (f xStar))))
        atTop (𝓝 (A (q (T xStar) (T (f xStar))))) := by
      simpa only [add_zero, zero_add] using (hlim_u.add hlim_w).add_const _
    have hclosed : ConeMetric.coneLe P (q (T xStar) (T (f xStar)))
        (A (q (T xStar) (T (f xStar)))) :=
      hP.isClosed.mem_of_tendsto (hlim_rhs.sub hlim_lhs) (Eventually.of_forall hle_n)
    exact ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hAP hrA
      (hq.mem_cone _ _) hclosed
  have hq_xx : q (T xStar) (T xStar) = 0 := by
    have hle_n : ∀ n : ℕ, ConeMetric.coneLe P (q (T (f xStar)) (T (x (n + 1))))
        (A (q (T xStar) (T (x n))) + (A ^ (n + 1)) w₀) := by
      intro n
      have hAx_mem : A (q (T xStar) (T (x n))) ∈ P := hAP _ (hq.mem_cone _ _)
      have hw_mem : (A ^ (n + 1)) w₀ ∈ P :=
        ConeMetric.pow_apply_mem_of_mapsTo hAP hw₀ (n + 1)
      have hsucc : f (x n) = x (n + 1) := (Function.iterate_succ_apply' f n x₀).symm
      rcases hcontr xStar (x n) with h | h | h
      · rw [hsucc] at h
        exact coneLe_add_right_of_nonneg hP h hw_mem
      · rw [hsucc, hq_fx, map_zero] at h
        have h0 : ConeMetric.coneLe P (q (T (f xStar)) (T (x (n + 1))))
            (A (q (T xStar) (T (x n)))) :=
          hP.coneLe_trans h (ConeMetric.coneLe_zero_left.mpr hAx_mem)
        exact coneLe_add_right_of_nonneg hP h0 hw_mem
      · rw [hsucc] at h
        have h1 : ConeMetric.coneLe P (A (q (T (x n)) (T (x (n + 1))))) ((A ^ (n + 1)) w₀) := by
          have hm := coneLe_clm_apply hAP (perovTHR1_iter_succ_le hP hq hAP hrA hcontr x₀ n)
          have heq : A ((A ^ n) w₀) = (A ^ (n + 1)) w₀ := by rw [pow_succ']; rfl
          exact heq ▸ hm
        exact coneLe_add_left_of_nonneg hP (hP.coneLe_trans h h1) hAx_mem
    have hlim_lhs : Tendsto (fun n : ℕ ↦ q (T (f xStar)) (T (x (n + 1)))) atTop
        (𝓝 (q (T (f xStar)) (T xStar))) :=
      hq_cont (fun _ ↦ T (f xStar)) (fun n ↦ T (x (n + 1))) (T (f xStar)) (T xStar)
        (hconst_conv (T (f xStar))) hshift_conv
    have hlim_A : Tendsto (fun n : ℕ ↦ A (q (T xStar) (T (x n)))) atTop
        (𝓝 (A (q (T xStar) (T xStar)))) :=
      (A.continuous.tendsto _).comp
        (hq_cont (fun _ ↦ T xStar) (fun n ↦ T (x n)) (T xStar) (T xStar)
          (hconst_conv (T xStar)) hTxStar)
    have hlim_w : Tendsto (fun n : ℕ ↦ (A ^ (n + 1)) w₀) atTop (𝓝 0) :=
      (ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one hrA w₀).comp
        (tendsto_add_atTop_nat 1)
    have hlim_rhs : Tendsto (fun n : ℕ ↦ A (q (T xStar) (T (x n))) + (A ^ (n + 1)) w₀)
        atTop (𝓝 (A (q (T xStar) (T xStar)))) := by
      simpa only [add_zero] using hlim_A.add hlim_w
    have hfx_x : ConeMetric.coneLe P (q (T (f xStar)) (T xStar))
        (A (q (T xStar) (T xStar))) :=
      hP.isClosed.mem_of_tendsto (hlim_rhs.sub hlim_lhs) (Eventually.of_forall hle_n)
    have htri := hq.triangle (T xStar) (T (f xStar)) (T xStar)
    rw [hq_fx, zero_add] at htri
    have hsmul : ConeMetric.coneLe P (b • q (T (f xStar)) (T xStar))
        ((b • A) (q (T xStar) (T xStar))) := by
      simpa only [smul_apply] using hP.coneLe_smul hd.b_nonneg hfx_x
    exact ConeMetric.eq_zero_of_coneLe_apply_of_gelfandRadius_lt_one hP hBP hr_bA
      (hq.mem_cone _ _) (hP.coneLe_trans htri hsmul)
  have hfix : f xStar = xStar :=
    (hT_inj (hq.eq_of_eq_zero hP hsolid hd.coneLe_zero
      (fun _ _ ↦ hd.eq_zero_iff.mp) hq_xx hq_fx)).symm
  exact ⟨xStar, hfix, hTxStar⟩

/-- **Perov $THR_1$ fixed-point theorem** (repaired with sequential continuity of $q$):
let $(X, d)$ be a complete cone $b$-metric space over a solid cone $P$ in a real Banach space $E$,
and let $q : X \times X \to E$ be a sequentially continuous generalized $c$-distance on $(X, d)$.
If $T : X \to X$ is injective, cone-sequentially continuous, and cone-subsequentially convergent,
and $f : X \to X$ is a Perov $THR_1$-contraction, then:
1. $f$ has a unique fixed point $u^{\ast} \in X$;
2. for every $x_0 \in X$, the Picard sequence $\{f^n x_0\}$ cone-converges to $u^{\ast}$;
3. $q(T u^{\ast}, T u^{\ast}) = 0$. -/
theorem existsUnique_fixedPt_perovTHR1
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
    (hf : IsPerovTHR1Contraction P b q T f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q (T uStar) (T uStar) = 0 := by
  obtain ⟨A, hr_bA, hAP, hcontr⟩ := hf
  have hrA : gelfandRadius A < 1 := ConeMetric.gelfandRadius_lt_one_of_smul_lt_one hd.one_le hr_bA
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨uStar, hfix, _⟩ := perovTHR1_fixedPt_of_q_seqCont hP hsolid hd hd_comp hq hq_cont
    hT_inj hT_cont hT_seq hr_bA hAP hcontr x₀
  have huniq : ∀ y : X, f y = y → y = uStar := fun y hy ↦
    perovTHR1_unique_fixedPt hP hsolid hd hq hT_inj hAP hrA hcontr hy hfix
  refine ⟨uStar, hfix, huniq, fun y₀ ↦ ?_,
    perovTHR1_eq_zero_at_fixedPt hP hq hAP hrA hcontr hfix⟩
  obtain ⟨yStar, hyStar_fix, hyStar_conv⟩ := perovTHR1_fixedPt_of_q_seqCont hP hsolid hd hd_comp
    hq hq_cont hT_inj hT_cont hT_seq hr_bA hAP hcontr y₀
  rw [huniq yStar hyStar_fix] at hyStar_conv
  exact convergesTo_of_convergesTo_map hP hsolid hd hT_inj hT_cont hT_seq hyStar_conv

/-- Variant of `existsUnique_fixedPt_perovTHR1` assuming `T` is cone-sequentially convergent. -/
theorem existsUnique_fixedPt_perovTHR1_of_seqConvergent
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
    (hf : IsPerovTHR1Contraction P b q T f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q (T uStar) (T uStar) = 0 :=
  existsUnique_fixedPt_perovTHR1 hP hsolid hd hd_comp hq hq_cont hT_inj hT_cont
    hT_seq.isConeSubsequentiallyConvergent hf

/-- Variant of `existsUnique_fixedPt_perovTHR1` replacing sequential continuity of `q` with
cone-sequential continuity of `T ∘ f`. -/
theorem existsUnique_fixedPt_perovTHR1_of_comp_seqContinuous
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
    (hf : IsPerovTHR1Contraction P b q T f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q (T uStar) (T uStar) = 0 := by
  obtain ⟨A, hr_bA, hAP, hcontr⟩ := hf
  have hrA : gelfandRadius A < 1 := ConeMetric.gelfandRadius_lt_one_of_smul_lt_one hd.one_le hr_bA
  have horbit_fix : ∀ x₀ : X, ∃ xStar : X,
      f xStar = xStar ∧ ConeMetric.ConvergesTo P d (fun n ↦ T ((f^[n]) x₀)) (T xStar) := by
    intro x₀
    obtain ⟨xStar, φ, hφ_mono, hxStar, hTxStar, _⟩ := perovTHR1_orbit_converges hP hsolid hd
      hd_comp hq hT_cont hT_seq hr_bA hAP hcontr x₀
    have h1 : ConeMetric.ConvergesTo P d (fun k ↦ T ((f^[φ k + 1]) x₀)) (T (f xStar)) := by
      simpa only [Function.comp_apply, Function.iterate_succ_apply'] using
        hTf_cont (fun k ↦ (f^[φ k]) x₀) xStar hxStar
    have h2 : ConeMetric.ConvergesTo P d (fun k ↦ T ((f^[φ k + 1]) x₀)) (T xStar) :=
      hTxStar.comp_strictMono fun i j hij ↦ Nat.add_lt_add_right (hφ_mono hij) 1
    exact ⟨xStar, hT_inj (hd.convergesTo_unique hP hsolid h1 h2), hTxStar⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨uStar, hfix, _⟩ := horbit_fix x₀
  have huniq : ∀ y : X, f y = y → y = uStar := fun y hy ↦
    perovTHR1_unique_fixedPt hP hsolid hd hq hT_inj hAP hrA hcontr hy hfix
  refine ⟨uStar, hfix, huniq, fun y₀ ↦ ?_,
    perovTHR1_eq_zero_at_fixedPt hP hq hAP hrA hcontr hfix⟩
  obtain ⟨yStar, hyStar_fix, hyStar_conv⟩ := horbit_fix y₀
  rw [huniq yStar hyStar_fix] at hyStar_conv
  exact convergesTo_of_convergesTo_map hP hsolid hd hT_inj hT_cont hT_seq hyStar_conv

/-- **Perov $HR_1$ fixed-point theorem** (repaired with sequential continuity of $q$):
specialization of `existsUnique_fixedPt_perovTHR1` to $T = \mathrm{id}$. -/
theorem existsUnique_fixedPt_perovHR1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} [Nonempty X]
    {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    (hq_cont : ∀ u v : ℕ → X, ∀ x y : X,
      ConeMetric.ConvergesTo P d u x → ConeMetric.ConvergesTo P d v y →
        Tendsto (fun n ↦ q (u n) (v n)) atTop (𝓝 (q x y)))
    {f : X → X} (hf : IsPerovHR1Contraction P b q f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q uStar uStar = 0 :=
  existsUnique_fixedPt_perovTHR1 hP hsolid hd hd_comp hq hq_cont Function.injective_id
    (ConeMetric.isConeSeqContinuous_id P d) (ConeMetric.isConeSubsequentiallyConvergent_id P d) hf

/-- Variant of `existsUnique_fixedPt_perovHR1` replacing sequential continuity of $q$ with
cone-sequential continuity of $f$. -/
theorem existsUnique_fixedPt_perovHR1_of_seqContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} [Nonempty X]
    {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {f : X → X} (hf_cont : ConeMetric.IsConeSeqContinuous P d f)
    (hf : IsPerovHR1Contraction P b q f) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q uStar uStar = 0 :=
  existsUnique_fixedPt_perovTHR1_of_comp_seqContinuous hP hsolid hd hd_comp hq
    Function.injective_id (ConeMetric.isConeSeqContinuous_id P d)
    (ConeMetric.isConeSubsequentiallyConvergent_id P d) hf_cont hf

/-- **Perov $T$-contraction fixed-point theorem** (with restored $T$ on the right-hand side):
for any complete cone $b$-metric space $(X, d)$ over a solid cone $P$, generalized $c$-distance $q$,
injective, cone-sequentially continuous, and cone-subsequentially convergent $T : X \to X$, and
bounded linear operator $A : E \to_L E$ with $r(b A) < 1$ and $A(P) \subseteq P$ such that
$q(T(f x_1), T(f x_2)) \le_P A(q(T x_1, T x_2))$ for all $x_1, x_2 \in X$, $f$ has a unique
fixed point $u^{\ast} \in X$, every Picard orbit $\{f^n x_0\}$ cone-converges to $u^{\ast}$, and
$q(T u^{\ast}, T u^{\ast}) = 0$, without continuity assumptions on $q$ or $f$. -/
theorem existsUnique_fixedPt_perovTContraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty)
    {X : Type*} [Nonempty X]
    {b : ℝ} {d q : X → X → E}
    (hd : ConeMetric.IsConeBMetric P b d) (hd_comp : ConeMetric.IsComplete P d)
    (hq : ConeMetric.IsGeneralizedCDistance P b d q)
    {T f : X → X} (hT_inj : Function.Injective T)
    (hT_cont : ConeMetric.IsConeSeqContinuous P d T)
    (hT_seq : ConeMetric.IsConeSubsequentiallyConvergent P d T)
    {A : E →L[ℝ] E} (hr_bA : gelfandRadius (b • A) < 1) (hAP : ∀ x ∈ P, A x ∈ P)
    (hcontr : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂)))) :
    ∃ uStar : X,
      f uStar = uStar ∧
      (∀ y : X, f y = y → y = uStar) ∧
      (∀ x₀ : X, ConeMetric.ConvergesTo P d (fun n ↦ (f^[n]) x₀) uStar) ∧
      q (T uStar) (T uStar) = 0 := by
  have hrA : gelfandRadius A < 1 := ConeMetric.gelfandRadius_lt_one_of_smul_lt_one hd.one_le hr_bA
  have hcontr_thr1 : ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))) :=
    fun x₁ x₂ ↦ Or.inl (hcontr x₁ x₂)
  have horbit_fix : ∀ x₀ : X, ∃ xStar : X,
      f xStar = xStar ∧ ConeMetric.ConvergesTo P d (fun n ↦ T ((f^[n]) x₀)) (T xStar) := by
    intro x₀
    obtain ⟨xStar, _, _, _, hTxStar, hbound⟩ := perovTHR1_orbit_converges hP hsolid hd hd_comp hq
      hT_cont hT_seq hr_bA hAP hcontr_thr1 x₀
    set u₀ : E := (∑' j : ℕ, (b • A) ^ j) (q (T x₀) (T (f x₀)))
    let a : ℕ → E := fun n ↦ b ^ 2 • (A ^ (n + 1)) u₀
    have ha_tend : Tendsto a atTop (𝓝 0) := by
      have hpow := (ConeMetric.tendsto_pow_apply_zero_of_gelfandRadius_lt_one hrA u₀).comp
        (tendsto_add_atTop_nat 1)
      simpa only [a, Function.comp_def, smul_zero] using hpow.const_smul (b ^ 2)
    have h1 : ∀ n : ℕ, ConeMetric.coneLe P (q (T ((f^[n + 1]) x₀)) (T xStar)) (a n) :=
      fun n ↦ hbound (n + 1)
    have h2 : ∀ n : ℕ, ConeMetric.coneLe P (q (T ((f^[n + 1]) x₀)) (T (f xStar))) (a n) := by
      intro n
      rw [Function.iterate_succ_apply']
      have hc := hcontr ((f^[n]) x₀) xStar
      have hm := coneLe_clm_apply hAP (hbound n)
      have heq : A (b ^ 2 • (A ^ n) u₀) = a n := by
        simp only [a]
        rw [map_smul, pow_succ' A n]
        rfl
      exact hP.coneLe_trans hc (heq ▸ hm)
    have hTeq : T xStar = T (f xStar) :=
      hq.eq_of_tendsto_zero hP hsolid hd.coneLe_zero (fun _ _ ↦ hd.eq_zero_iff.mp)
        ha_tend ha_tend h1 h2
    exact ⟨xStar, (hT_inj hTeq).symm, hTxStar⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨uStar, hfix, _⟩ := horbit_fix x₀
  have huniq : ∀ y : X, f y = y → y = uStar := fun y hy ↦
    perovTHR1_unique_fixedPt hP hsolid hd hq hT_inj hAP hrA hcontr_thr1 hy hfix
  refine ⟨uStar, hfix, huniq, fun y₀ ↦ ?_,
    perovTHR1_eq_zero_at_fixedPt hP hq hAP hrA hcontr_thr1 hfix⟩
  obtain ⟨yStar, hyStar_fix, hyStar_conv⟩ := horbit_fix y₀
  rw [huniq yStar hyStar_fix] at hyStar_conv
  exact convergesTo_of_convergesTo_map hP hsolid hd hT_inj hT_cont hT_seq hyStar_conv

end FixedPointTheorems

/-! ### Unit-Interval Planar $THR_1$ and $HR_1$ Examples -/

section UnitIntervalExamples

/-- Scaling self-map $T_\lambda(x) = \lambda x$ on $[0, 1]$ for $0 \le \lambda \le 1$. -/
@[expose] def unitIntervalScale (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  fun x ↦ ⟨lam * (x : ℝ), Set.mem_Icc.mpr
    ⟨mul_nonneg hlam0 x.2.1, (mul_le_mul hlam1 x.2.2 x.2.1 zero_le_one).trans_eq (one_mul 1)⟩⟩

/-- Definitional unfolding of `unitIntervalScale`. -/
lemma unitIntervalScale_def (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalScale lam hlam0 hlam1 x = ⟨lam * (x : ℝ), Set.mem_Icc.mpr
      ⟨mul_nonneg hlam0 x.2.1,
       (mul_le_mul hlam1 x.2.2 x.2.1 zero_le_one).trans_eq (one_mul 1)⟩⟩ := rfl

/-- Value of `unitIntervalScale lam hlam0 hlam1 x` as a real number. -/
@[simp]
lemma unitIntervalScale_coe (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalScale lam hlam0 hlam1 x : ℝ) = lam * (x : ℝ) := rfl

/-- Piecewise quadratic-linear self-map on $[0, 1]$ sending $x \mapsto \beta x$ if $x = 1$ and
$x \mapsto \beta x^2$ if $x \ne 1$, for $0 \le \beta \le 1$. -/
@[expose] noncomputable def unitIntervalQuadPiecewise (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  fun x ↦ if (x : ℝ) = 1 then
    ⟨β * (x : ℝ), Set.mem_Icc.mpr
      ⟨mul_nonneg hβ0 x.2.1, (mul_le_mul hβ1 x.2.2 x.2.1 zero_le_one).trans_eq (one_mul 1)⟩⟩
  else
    ⟨β * (x : ℝ) ^ 2, Set.mem_Icc.mpr
      ⟨mul_nonneg hβ0 (sq_nonneg _),
       (mul_le_mul hβ1 ((sq_le_one_iff₀ x.2.1).mpr x.2.2) (sq_nonneg _) zero_le_one).trans_eq
         (one_mul 1)⟩⟩

/-- Definitional unfolding of `unitIntervalQuadPiecewise`. -/
lemma unitIntervalQuadPiecewise_def (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalQuadPiecewise β hβ0 hβ1 x = if (x : ℝ) = 1 then
      ⟨β * (x : ℝ), Set.mem_Icc.mpr
        ⟨mul_nonneg hβ0 x.2.1, (mul_le_mul hβ1 x.2.2 x.2.1 zero_le_one).trans_eq (one_mul 1)⟩⟩
    else
      ⟨β * (x : ℝ) ^ 2, Set.mem_Icc.mpr
        ⟨mul_nonneg hβ0 (sq_nonneg _),
         (mul_le_mul hβ1 ((sq_le_one_iff₀ x.2.1).mpr x.2.2) (sq_nonneg _) zero_le_one).trans_eq
           (one_mul 1)⟩⟩ := rfl

/-- Evaluation of `unitIntervalQuadPiecewise` at $x = 1$. -/
lemma unitIntervalQuadPiecewise_coe_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) = 1) :
    (unitIntervalQuadPiecewise β hβ0 hβ1 x : ℝ) = β := by
  rw [unitIntervalQuadPiecewise_def]
  split_ifs
  simp [hx]

/-- Evaluation of `unitIntervalQuadPiecewise` for $x \ne 1$. -/
lemma unitIntervalQuadPiecewise_coe_ne_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) ≠ 1) :
    (unitIntervalQuadPiecewise β hβ0 hβ1 x : ℝ) = β * (x : ℝ) ^ 2 := by
  rw [unitIntervalQuadPiecewise_def]
  split_ifs with h
  · exact absurd h hx
  · rfl

private lemma gelfandRadius_smul_mat2CLM_lt_one {b a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hb : 0 ≤ b) (h₁₁ : 0 ≤ a₁₁) (h₁₂ : 0 ≤ a₁₂) (h₂₁ : 0 ≤ a₂₁) (h₂₂ : 0 ≤ a₂₂)
    (hlt : b * max (a₁₁ + a₁₂) (a₂₁ + a₂₂) < 1) :
    gelfandRadius (b • ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) < 1 := by
  have hle : gelfandRadius (b • ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) ≤
      ‖b • ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ := by
    simpa using gelfandRadius_le_norm_pow (b • ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) one_ne_zero
  rw [norm_smul, Real.norm_of_nonneg hb, ConeMetric.norm_mat2CLM_eq h₁₁ h₁₂ h₂₁ h₂₂] at hle
  exact hle.trans_lt hlt

/-- Operator norm of an entrywise nonnegative $2 \times 2$ matrix operator on
$\ell^\infty(\mathrm{Fin}\ 2)$. -/
theorem example2_2_norm_A {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (h₁₁ : 0 ≤ a₁₁) (h₁₂ : 0 ≤ a₁₂) (h₂₁ : 0 ≤ a₂₁) (h₂₂ : 0 ≤ a₂₂) :
    ‖ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ = max (a₁₁ + a₁₂) (a₂₁ + a₂₂) :=
  ConeMetric.norm_mat2CLM_eq h₁₁ h₁₂ h₂₁ h₂₂

/-- For $\lambda \in (0, 1]$, the scaling map $T_\lambda(x) = \lambda x$ on $[0, 1]$ is
injective. -/
theorem example2_2_T_injective {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Function.Injective (unitIntervalScale lam hlam0.le hlam1) := by
  intro x y hxy
  ext
  exact mul_left_cancel₀ hlam0.ne' (congrArg Subtype.val hxy)

/-- For $\alpha \ge 0$, $p \ge 1$, and $\lambda \in (0, 1]$, the scaling map
$T_\lambda(x) = \lambda x$ is cone-sequentially continuous on $([0, 1], d_{\alpha, p})$. -/
theorem example2_2_T_seqContinuous {α p lam : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ConeMetric.IsConeSeqContinuous ConeMetric.posConePiLpTwo (unitIntervalRpowDist α p)
      (unitIntervalScale lam hlam0.le hlam1) := by
  intro u x hu c hc
  obtain ⟨k, hk⟩ := hu c hc
  refine ⟨k, fun n hn ↦ ?_⟩
  refine ConeMetric.isCone_posConePiLpTwo.coneLl_of_coneLe_of_coneLl ?_ (hk n hn)
  rw [ConeMetric.coneLe_posConePiLpTwo_iff]
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp
  have hlam_pow : lam ^ p ≤ 1 := Real.rpow_le_one hlam0.le hlam1 hp_nonneg
  have hdist_le : |(lam * (u n : ℝ)) - (lam * (x : ℝ))| ^ p ≤ |(u n : ℝ) - (x : ℝ)| ^ p := by
    rw [← mul_sub, abs_mul, abs_of_pos hlam0, Real.mul_rpow hlam0.le (abs_nonneg _)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hlam_pow (Real.rpow_nonneg (abs_nonneg _) p)
  intro i
  fin_cases i
  · simpa only [Fin.zero_eta, Fin.isValue, unitIntervalRpowDist_apply_zero,
      unitIntervalScale_coe] using hdist_le
  · simp only [Fin.mk_one, Fin.isValue, unitIntervalRpowDist_apply_one, unitIntervalScale_coe]
    exact mul_le_mul_of_nonneg_left hdist_le hα

/-- For $\alpha \ge 0$, $p \ge 1$, and $\lambda \in (0, 1]$, the scaling map
$T_\lambda(x) = \lambda x$ is cone-sequentially convergent on $([0, 1], d_{\alpha, p})$. -/
theorem example2_2_T_seqConvergent {α p lam : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ConeMetric.IsConeSequentiallyConvergent ConeMetric.posConePiLpTwo (unitIntervalRpowDist α p)
      (unitIntervalScale lam hlam0.le hlam1) := by
  intro y ⟨w, hw⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have htend_Ty : Tendsto (fun n : ℕ ↦ (unitIntervalScale lam hlam0.le hlam1 (y n) : ℝ))
      atTop (𝓝 (w : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let c : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![ε ^ p, (α + 1) * ε ^ p]
    have hc : ConeMetric.coneLl ConeMetric.posConePiLpTwo 0 c := by
      rw [ConeMetric.coneLl_posConePiLpTwo_iff]
      intro i
      fin_cases i
      · simpa [c] using Real.rpow_pos_of_pos hε p
      · simpa [c] using mul_pos (by linarith) (Real.rpow_pos_of_pos hε p)
    obtain ⟨k, hk⟩ := hw c hc
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    have hll := ConeMetric.coneLl_posConePiLpTwo_iff.mp (hk n (by omega)) 0
    simp only [unitIntervalRpowDist_apply_zero, c, Matrix.cons_val_zero] at hll
    rw [Real.dist_eq]
    by_contra! hle
    exact absurd (Real.rpow_le_rpow hε.le hle hp_pos.le) (not_le.mpr hll)
  have htend_y : Tendsto (fun n : ℕ ↦ (y n : ℝ)) atTop (𝓝 (lam⁻¹ * (w : ℝ))) := by
    have h1 := htend_Ty.const_mul lam⁻¹
    simpa only [unitIntervalScale_coe, inv_mul_cancel_left₀ hlam0.ne'] using h1
  have hz_mem : lam⁻¹ * (w : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto htend_y (Eventually.of_forall fun n ↦ (y n).2)
  let z : Set.Icc (0 : ℝ) 1 := ⟨lam⁻¹ * (w : ℝ), hz_mem⟩
  refine ⟨z, ConeMetric.convergesTo_of_tendsto_dist_zero ?_⟩
  have hzero_real : Tendsto (fun n : ℕ ↦ |(y n : ℝ) - (z : ℝ)| ^ p) atTop (𝓝 0) := by
    have hdist : Tendsto (fun n : ℕ ↦ dist (y n : ℝ) (z : ℝ)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp htend_y
    simpa only [Real.dist_eq] using hdist.rpow_const_nhds_zero hp_pos
  have hzero_vec : Tendsto (fun n : ℕ ↦
      ![|(y n : ℝ) - (z : ℝ)| ^ p, α * |(y n : ℝ) - (z : ℝ)| ^ p])
      atTop (𝓝 ![0, 0]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using hzero_real
    · simpa using hzero_real.const_mul α
  have hcomp := ((PiLp.continuous_toLp ⊤ (fun _ : Fin 2 ↦ ℝ)).tendsto ![0, 0]).comp hzero_vec
  have h0 : WithLp.toLp ⊤ (![(0 : ℝ), 0]) = (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := by
    ext i
    fin_cases i <;> rfl
  simpa only [Function.comp_def, h0, ← unitIntervalRpowDist_def] using hcomp

private lemma example2_2_tContraction_ineq {a η p lam β a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha : 0 < a) (hη : 1 ≤ η) (hp : 1 < p)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hrow1 : β ^ p ≤ a₁₁ + η * a₁₂) (hrow2 : η * β ^ p ≤ a₂₁ + η * a₂₂)
    (x y : Set.Icc (0 : ℝ) 1) :
    let T := unitIntervalScale lam hlam0.le hlam1
    let f := unitIntervalQuadPiecewise β hβ0.le hβ1
    ConeMetric.coneLe ConeMetric.posConePiLpTwo
      (unitIntervalCDist a η p (T (f x)) (T (f y)))
      (ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ (unitIntervalCDist a η p (T x) (T y))) := by
  rw [ConeMetric.coneLe_posConePiLpTwo_iff]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  let f := unitIntervalQuadPiecewise β hβ0.le hβ1
  have hfy_rpow : (lam * (f y : ℝ)) ^ p ≤ β ^ p * (lam * (y : ℝ)) ^ p := by
    by_cases hy1 : (y : ℝ) = 1
    · rw [unitIntervalQuadPiecewise_coe_one hβ0.le hβ1 hy1, hy1, mul_one,
        Real.mul_rpow hlam0.le hβ0.le, mul_comm (lam ^ p) (β ^ p)]
    · rw [unitIntervalQuadPiecewise_coe_ne_one hβ0.le hβ1 hy1]
      have hy_sq : (y : ℝ) ^ 2 ≤ (y : ℝ) := by
        nlinarith [y.2.1, y.2.2]
      have hmul_le : lam * (y : ℝ) ^ 2 ≤ lam * (y : ℝ) :=
        mul_le_mul_of_nonneg_left hy_sq hlam0.le
      have hrpow_le : (lam * (y : ℝ) ^ 2) ^ p ≤ (lam * (y : ℝ)) ^ p :=
        Real.rpow_le_rpow (mul_nonneg hlam0.le (sq_nonneg _)) hmul_le hp_pos.le
      rw [show lam * (β * (y : ℝ) ^ 2) = β * (lam * (y : ℝ) ^ 2) by ring,
        Real.mul_rpow hβ0.le (mul_nonneg hlam0.le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hβ0.le p)
  have hbase_nonneg : 0 ≤ a * (lam * (y : ℝ)) ^ p :=
    mul_nonneg ha.le (Real.rpow_nonneg (mul_nonneg hlam0.le y.2.1) p)
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, unitIntervalCDist_apply_zero, unitIntervalScale_coe,
      ConeMetric.mat2CLM_apply_zero]
    calc a * (lam * (f y : ℝ)) ^ p
        ≤ a * (β ^ p * (lam * (y : ℝ)) ^ p) := mul_le_mul_of_nonneg_left hfy_rpow ha.le
      _ = β ^ p * (a * (lam * (y : ℝ)) ^ p) := by ring
      _ ≤ (a₁₁ + η * a₁₂) * (a * (lam * (y : ℝ)) ^ p) :=
          mul_le_mul_of_nonneg_right hrow1 hbase_nonneg
      _ = a₁₁ * (a * (lam * (y : ℝ)) ^ p) + a₁₂ * (η * a * (lam * (y : ℝ)) ^ p) := by ring
  · simp only [Fin.mk_one, Fin.isValue, unitIntervalCDist_apply_one, unitIntervalScale_coe,
      ConeMetric.mat2CLM_apply_one]
    calc η * a * (lam * (f y : ℝ)) ^ p
        ≤ (η * a) * (β ^ p * (lam * (y : ℝ)) ^ p) :=
          mul_le_mul_of_nonneg_left hfy_rpow (mul_nonneg hη_pos.le ha.le)
      _ = (η * β ^ p) * (a * (lam * (y : ℝ)) ^ p) := by ring
      _ ≤ (a₂₁ + η * a₂₂) * (a * (lam * (y : ℝ)) ^ p) :=
          mul_le_mul_of_nonneg_right hrow2 hbase_nonneg
      _ = a₂₁ * (a * (lam * (y : ℝ)) ^ p) + a₂₂ * (η * a * (lam * (y : ℝ)) ^ p) := by ring

/-- Verification of the Perov $THR_1$-contraction condition for the piecewise quadratic-linear
self-map on $[0, 1]$ relative to $T_\lambda(x) = \lambda x$ and parameter $b$. -/
theorem example2_2_perovTHR1 {a η p b lam β a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha : 0 < a) (hη : 1 ≤ η) (hp : 1 < p)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (h₁₁ : 0 ≤ a₁₁) (h₁₂ : 0 ≤ a₁₂) (h₂₁ : 0 ≤ a₂₁) (h₂₂ : 0 ≤ a₂₂)
    (hrow1 : β ^ p ≤ a₁₁ + η * a₁₂) (hrow2 : η * β ^ p ≤ a₂₁ + η * a₂₂)
    (hr : gelfandRadius (b • ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) < 1) :
    IsPerovTHR1ContractionWith ConeMetric.posConePiLpTwo b
      (unitIntervalCDist a η p) (unitIntervalScale lam hlam0.le hlam1)
      (unitIntervalQuadPiecewise β hβ0.le hβ1)
      (ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) :=
  ⟨hr, ConeMetric.mat2CLM_mapsTo_posCone h₁₁ h₁₂ h₂₁ h₂₂, fun x y ↦
    Or.inl (example2_2_tContraction_ineq ha hη hp hlam0 hlam1 hβ0 hβ1 hrow1 hrow2 x y)⟩

/-- Fixed-point existence, uniqueness at $0$, Picard orbit convergence, and vanishing self-distance
for the unit-interval $THR_1$ example for every $b \ge 2^{p - 1}$. -/
theorem example2_2_fixedPoint {α a η p b lam β a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα : 1 ≤ α) (ha : 0 < a) (hη : 1 ≤ η) (hp : 1 < p) (hb : (2 : ℝ) ^ (p - 1) ≤ b)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (h₁₁ : 0 ≤ a₁₁) (h₁₂ : 0 ≤ a₁₂) (h₂₁ : 0 ≤ a₂₁) (h₂₂ : 0 ≤ a₂₂)
    (hrow1 : β ^ p ≤ a₁₁ + η * a₁₂) (hrow2 : η * β ^ p ≤ a₂₁ + η * a₂₂)
    (hr : gelfandRadius (b • ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) < 1) :
    let u₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let T := unitIntervalScale lam hlam0.le hlam1
    let f := unitIntervalQuadPiecewise β hβ0.le hβ1
    f u₀ = u₀ ∧
    (∀ y : Set.Icc (0 : ℝ) 1, f y = y → y = u₀) ∧
    (∀ x₀ : Set.Icc (0 : ℝ) 1,
      ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo (unitIntervalRpowDist α p)
        (fun n ↦ (f^[n]) x₀) u₀) ∧
    unitIntervalCDist a η p (T u₀) (T u₀) = 0 := by
  intro u₀ T f
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hp1 : 1 ≤ p := hp.le
  obtain ⟨uStar, huStar_fix, huStar_uniq, huStar_conv, huStar_zero⟩ :=
    existsUnique_fixedPt_perovTHR1_of_seqConvergent
      ConeMetric.isCone_posConePiLpTwo ConeMetric.interior_posConePiLpTwo_nonempty
      (unitIntervalRpowDist_isConeBMetric_of_le hα0 hp1 hb)
      (unitIntervalRpowDist_isComplete hα0 hp1)
      (unitIntervalCDist_isGeneralizedCDistance hα ha hη hp hb)
      (fun u v x y hu hv ↦ unitIntervalCDist_seqContinuous hα0 hp1 hu hv)
      (example2_2_T_injective hlam0 hlam1)
      (example2_2_T_seqContinuous hα0 hp1 hlam0 hlam1)
      (example2_2_T_seqConvergent hα0 hp1 hlam0 hlam1)
      ⟨ConeMetric.mat2CLM a₁₁ a₁₂ a₂₁ a₂₂,
        example2_2_perovTHR1 ha hη hp hlam0 hlam1 hβ0 hβ1 h₁₁ h₁₂ h₂₁ h₂₂ hrow1 hrow2 hr⟩
  have hu₀_fix : f u₀ = u₀ := by
    ext
    have h0 : (u₀ : ℝ) ≠ 1 := zero_ne_one
    rw [unitIntervalQuadPiecewise_coe_ne_one hβ0.le hβ1 h0]
    simp [u₀]
  have heq : u₀ = uStar := huStar_uniq u₀ hu₀_fix
  rw [← heq] at huStar_uniq huStar_conv huStar_zero
  exact ⟨hu₀_fix, huStar_uniq, huStar_conv, huStar_zero⟩

/-- Concrete unconditional rational instantiation of the unit-interval $THR_1$ example with
$\alpha = 1$, $p = 2$, $b = 2$, $\eta = 1$, $a = 1$, $\lambda = 1/2$, $\beta = 1/4$, and
$a_{11} = a_{12} = a_{21} = a_{22} = 1/8$. -/
theorem example2_2_concrete :
    let u₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let T := unitIntervalScale (1 / 2) (by norm_num) (by norm_num)
    let f := unitIntervalQuadPiecewise (1 / 4) (by norm_num) (by norm_num)
    f u₀ = u₀ ∧
    (∀ y : Set.Icc (0 : ℝ) 1, f y = y → y = u₀) ∧
    (∀ x₀ : Set.Icc (0 : ℝ) 1,
      ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo (unitIntervalRpowDist 1 2)
        (fun n ↦ (f^[n]) x₀) u₀) ∧
    unitIntervalCDist 1 1 2 (T u₀) (T u₀) = 0 := by
  have hr : gelfandRadius ((2 : ℝ) •
      ConeMetric.mat2CLM (1 / 8) (1 / 8) (1 / 8) (1 / 8)) < 1 :=
    gelfandRadius_smul_mat2CLM_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact example2_2_fixedPoint (α := 1) (a := 1) (η := 1) (p := 2) (b := 2) (lam := 1 / 2)
    (β := 1 / 4) (a₁₁ := 1 / 8) (a₁₂ := 1 / 8) (a₂₁ := 1 / 8) (a₂₂ := 1 / 8)
    le_rfl zero_lt_one le_rfl one_lt_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hr

/-- Exact operator norm $\|A\| = 4 / 10$ for the $2 \times 2$ matrix
$\left[\begin{smallmatrix} 2/10 & 1/10 \\ 3/10 & 1/10 \end{smallmatrix}\right]$ on
$\ell^\infty(\mathrm{Fin}\ 2)$. -/
theorem example2_44_norm_A :
    ‖ConeMetric.mat2CLM (2 / 10) (1 / 10) (3 / 10) (1 / 10)‖ = 4 / 10 := by
  rw [ConeMetric.norm_mat2CLM_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Verification of the Perov $HR_1$-contraction condition for the unit-interval $HR_1$ example
with arbitrary $\alpha \ge 1$. -/
theorem example2_44_perovHR1 {α : ℝ} (hα : 1 ≤ α) :
    IsPerovHR1ContractionWith ConeMetric.posConePiLpTwo 2 (unitIntervalCDist 1 α 2)
      (unitIntervalQuadPiecewise (1 / 10) (by norm_num) (by norm_num))
      (ConeMetric.mat2CLM (2 / 10) (1 / 10) (3 / 10) (1 / 10)) := by
  have hT : unitIntervalScale 1 zero_le_one le_rfl = id := by
    ext x
    simp
  have hr : gelfandRadius ((2 : ℝ) •
      ConeMetric.mat2CLM (2 / 10) (1 / 10) (3 / 10) (1 / 10)) < 1 :=
    gelfandRadius_smul_mat2CLM_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hthr1 := example2_2_perovTHR1 (a := 1) (η := α) (p := 2) (b := 2) (lam := 1) (β := 1 / 10)
    (a₁₁ := 2 / 10) (a₁₂ := 1 / 10) (a₂₁ := 3 / 10) (a₂₂ := 1 / 10)
    zero_lt_one hα one_lt_two zero_lt_one le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) hr
  rwa [hT] at hthr1

/-- Fixed-point existence, uniqueness at $0$, Picard orbit convergence, and vanishing self-distance
for the unit-interval $HR_1$ example for arbitrary $\alpha \ge 1$. -/
theorem example2_44_fixedPoint {α : ℝ} (hα : 1 ≤ α) :
    let u₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let f := unitIntervalQuadPiecewise (1 / 10) (by norm_num) (by norm_num)
    f u₀ = u₀ ∧
    (∀ y : Set.Icc (0 : ℝ) 1, f y = y → y = u₀) ∧
    (∀ x₀ : Set.Icc (0 : ℝ) 1,
      ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo (unitIntervalRpowDist α 2)
        (fun n ↦ (f^[n]) x₀) u₀) ∧
    unitIntervalCDist 1 α 2 u₀ u₀ = 0 := by
  have hr : gelfandRadius ((2 : ℝ) •
      ConeMetric.mat2CLM (2 / 10) (1 / 10) (3 / 10) (1 / 10)) < 1 :=
    gelfandRadius_smul_mat2CLM_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hfix := example2_2_fixedPoint (α := α) (a := 1) (η := α) (p := 2) (b := 2) (lam := 1)
    (β := 1 / 10) (a₁₁ := 2 / 10) (a₁₂ := 1 / 10) (a₂₁ := 3 / 10) (a₂₂ := 1 / 10)
    hα zero_lt_one hα one_lt_two (by norm_num) zero_lt_one le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) hr
  have h0 : unitIntervalScale 1 zero_le_one le_rfl ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    ext
    simp
  simpa only [h0] using hfix

-- Non-vacuity witness for `existsUnique_fixedPt_perovTContraction` on `[0, 1]`.
private example :
    let T := unitIntervalScale (1 / 2) (by norm_num) (by norm_num)
    let f := unitIntervalQuadPiecewise (1 / 4) (by norm_num) (by norm_num)
    ∃ uStar : Set.Icc (0 : ℝ) 1,
      f uStar = uStar ∧
      (∀ y : Set.Icc (0 : ℝ) 1, f y = y → y = uStar) ∧
      (∀ x₀ : Set.Icc (0 : ℝ) 1,
        ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo (unitIntervalRpowDist 1 2)
          (fun n ↦ (f^[n]) x₀) uStar) ∧
      unitIntervalCDist 1 1 2 (T uStar) (T uStar) = 0 := by
  have hr : gelfandRadius ((2 : ℝ) •
      ConeMetric.mat2CLM (1 / 8) (1 / 8) (1 / 8) (1 / 8)) < 1 :=
    gelfandRadius_smul_mat2CLM_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact existsUnique_fixedPt_perovTContraction
    ConeMetric.isCone_posConePiLpTwo ConeMetric.interior_posConePiLpTwo_nonempty
    (unitIntervalRpowDist_isConeBMetric_of_le zero_le_one one_le_two (by norm_num))
    (unitIntervalRpowDist_isComplete zero_le_one one_le_two)
    (unitIntervalCDist_isGeneralizedCDistance le_rfl zero_lt_one le_rfl one_lt_two (by norm_num))
    (example2_2_T_injective (by norm_num) (by norm_num))
    (example2_2_T_seqContinuous zero_le_one one_le_two (by norm_num) (by norm_num))
    (ConeMetric.IsConeSequentiallyConvergent.isConeSubsequentiallyConvergent
      (example2_2_T_seqConvergent zero_le_one one_le_two (by norm_num) (by norm_num)))
    hr (ConeMetric.mat2CLM_mapsTo_posCone (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun x₁ x₂ ↦ example2_2_tContraction_ineq (a := 1) (η := 1) (p := 2) (lam := 1 / 2)
      (β := 1 / 4) (a₁₁ := 1 / 8) (a₁₂ := 1 / 8) (a₂₁ := 1 / 8) (a₂₂ := 1 / 8)
      zero_lt_one le_rfl one_lt_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) x₁ x₂)

end UnitIntervalExamples

end Papers.arxiv_2208_12575
